#!/usr/bin/env python3
"""Check FreshQuotes.lean, and send its two posts from the compiled home mixer through the compiled ranker and back.

    python3 -B checks/FreshQuotes.py UPSTREAM_ROOT [--built DIR]
    python3 -B checks/FreshQuotes.py UPSTREAM_ROOT --text

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The loop on rustc, the stand-ins, the edits and the runner in Lean are those of checks/ContentRoundTrip.py. `--built DIR` takes compiled
modules from DIR if each has the same source text there and is newer than it and its imports. `--text` does only steps 1 and 2 and compiles nothing.

1. The upstream files are the pinned ones. The switches, the default without a config, the limit for cached posts and the places of `QuoteHydrator` and of the two filters are read from them. The claims name the public
   theorems and discharge nothing, and no owned module has a forbidden construct.
2. A second model of this small case, written here in Python from the two published weights, the offset and the rule. It must give the results that are written by hand for each input, and other results for each edit.
3. FreshQuotes.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules again in a replay.
4. The loop on rustc: `VMRanker::score` runs with a ranker that fails, its request goes to the compiled gRPC method, and `score` runs again with that answer. It must send the same request again.
5. The loop in Lean on the same input, in the `Live` of the theorem. **Lean gets no result of rustc**: no request, no answer, and not what content dedup did. Every field of the requests, every row of the answers and the
   posts at the end must be those of rustc.
6. For each input the compiled programs must give the results of step 2: the quoted ids in the message, the scores of the rows, and the scores of the posts. In the settings of `three_settings` the scores must be, bit
   for bit, the numbers `final` and `weight` of the theorem. Lean computes them on its own.
7. Five edits go through both programs. Both must agree, and in each setting the two quotes must end as written here by hand.

The controls that must **not** lose a score: different quotes, one quote, no quote, a shared picture with debias inputs only, both switches off, cached scores with debias inputs only, and a server without a config.
Not compared here: the route and the filters. checks/RetrievalRoutes.py and checks/EarlySelection.py are about their texts. The viewer and the time of the request are not those of the theorem. The messages, their
bytes, the clients, the services and the switches are stand-ins. Agreement on samples is no proof about Rust. Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import sys
import time

sys.dont_write_bytecode = True
import ContentRoundTrip as C
from ContentRoundTrip import DEBIAS, DEDUP, I, P, Q, S, T, need

ROOT = Path(__file__).resolve().parent.parent
OWN = ["FreshQuotes"] + ["FreshQuotesProof." + p.stem for p in sorted((ROOT / "FreshQuotesProof").glob("*.lean"))]
WORKERS = 3
CACHE, PIPELINE = "home-mixer/query_hydrators/cached_posts_query_hydrator.rs", "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"

# The two posts of the theorem: id, original, predicted like, and the rest.
NEAR = lambda more: (1, None, 0.45, {"author": 11, **more})
FAR = lambda more: (2, None, 0.5, {"author": 12, "out": True, **more})
QUOTE, PICTURE = {"quote": 99}, {"picture": 77}
BOTH = [NEAR(QUOTE), FAR(QUOTE)]
# The posts, the switches for content dedup and debias inputs, whether the server has a config, whether the scores are cached, and by hand: "+" for a post that keeps its score, "0" for one that ends with 0.
SETTINGS = {"dedup on": (1, 1), "dedup on, debias off": (1, 0), "dedup off, debias on": (0, 1), "both off": (0, 0)}
CONTROLS = {
    "dedup on": (BOTH, 1, 1, True, False, "+0"),
    "dedup on, debias off": (BOTH, 1, 0, True, False, "+0"),
    "dedup off, debias on": (BOTH, 0, 1, True, False, "+0"),
    "both off": (BOTH, 0, 0, True, False, "++"),
    "turned": (BOTH[::-1], 1, 1, True, False, "0+"),
    "turned, dedup off, debias on": (BOTH[::-1], 0, 1, True, False, "0+"),
    "different quotes": ([NEAR(QUOTE), FAR({"quote": 98})], 1, 1, True, False, "++"),
    "different quotes, dedup off, debias on": ([NEAR(QUOTE), FAR({"quote": 98})], 0, 1, True, False, "++"),
    "one quote": ([NEAR(QUOTE), FAR({})], 1, 1, True, False, "++"),
    "no quote": ([NEAR({}), FAR({})], 1, 1, True, False, "++"),
    "a quote of the other": ([NEAR({}), FAR({"quote": 1})], 0, 1, True, False, "+0"),
    "a quote of the other, both off": ([NEAR({}), FAR({"quote": 1})], 0, 0, True, False, "++"),
    "one picture": ([NEAR(PICTURE), FAR(PICTURE)], 1, 1, True, False, "+0"),
    "one picture, dedup off, debias on": ([NEAR(PICTURE), FAR(PICTURE)], 0, 1, True, False, "++"),
    "a third post": ([*BOTH, (3, None, 0.3, {"author": 13, "quote": 98})], 1, 1, True, False, "+0+"),
    "cached, dedup off, debias on": (BOTH, 0, 1, True, True, "++"),
    "no config": (BOTH, 1, 1, False, False, "++"),
}
# Edits of checks/ContentRoundTrip.py, and how the two quotes end then in each of SETTINGS. "1" is a post that ends with 1.
EDITS = {
    "the quoted id follows its own switch only": ("+0", "+0", "++", "++"),
    "the quoted id is sent only for debias": ("+0", "++", "+0", "++"),
    "the lowest score first": ("0+", "0+", "0+", "++"),
    "content dedup is not called": ("++", "++", "++", "++"),
    "a score that was taken is sent as 1": ("+1", "+1", "+1", "++"),
}


# ---------------------------------------------------------------- text and claims

def check_text(upstream, files, items):
    C.check_text(files, items)
    need(set(EDITS) <= {e[0] for e in C.EDITS}, "checks/ContentRoundTrip.py has other edits")
    need(re.search(r"#\[arg\(long, default_value_t = false\)\]\s*pub config_sync_enabled: bool", files["vm-ranker/args.rs"]), "the default for a config is declared in another way")
    need("MIN_CACHED_POSTS_THRESHOLD: usize = 500;" in (upstream / CACHE).read_text(), "another limit for cached posts")
    text = (upstream / PIPELINE).read_text()
    text = text[text.index("let hydrators: Vec<"):text.index("let post_selection_hydrators: Vec<")]
    places = [text.find(x) for x in ("QuoteHydrator::new(", "let filters: Vec<", "DropDuplicatesFilter", "RetweetDeduplicationFilter")]
    need(-1 not in places and places == sorted(places), "QuoteHydrator is not before the two filters")
    print("source: a config is off by default, 500 cached posts are needed, and QuoteHydrator is listed before the filters", flush=True)


def check_claims(files, upstream):
    claims = json.loads((ROOT / "Inventory/claims/FreshQuotes.json").read_text())
    public = {"FreshQuotes." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "FreshQuotes.lean").read_text(), re.M)}
    named = [t for c in claims for t in c["theorems"]]
    need(set(named) == public and len(named) == len(public), f"the claims and the public theorems differ: {sorted(set(named) ^ public)}")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] and c["check"] == "checks/FreshQuotes.py" for c in claims), "a claim names no upstream source or another check")
    for c in claims:
        for path, names in c["sources"].items():
            need(path in files or c["level"] == "model", f"a claim that is compared names {path}, which is not compiled here")
            text = files.get(path) or (upstream / path).read_text()
            for n in names:
                need(re.search(rf"\b(?:fn|struct|const) {n}\b", text), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["FreshQuotes"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^(?:public )?import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    need("ContentRoundTripProof.Example" not in texts, "the example with cached scores is imported")
    return texts


# ---------------------------------------------------------------- the second model

def constants(files):
    number = lambda path, name: float(re.search(rf"param!\(\s*{name},\s*f64,\s*\"\w+\",\s*([0-9.]+)\s*\)", files[path])[1])
    like = {number(p, "FavoriteWeight") for p in ("home-mixer/params/param.rs", "vm-ranker/params.rs")}
    need(len(like) == 1, "the two programs declare another weight for a like")
    return like.pop(), number("vm-ranker/params.rs", "OonWeightFactor"), float(re.search(r"const NEGATIVE_SCORES_OFFSET: f64 = ([0-9.]+);", files["xai-value-model/weights.rs"])[1])


def model(numbers, posts, dedup, debias, config, cached, edit=None):
    """For posts with other authors and one predicted like: the quoted ids in the message, the local scores, and the final ones."""
    like, far, offset = numbers
    local = [x if cached else x * like + offset for _, _, x, _ in posts]
    inputs = debias and not cached   # Debias inputs are not sent with cached scores.
    quoted = {"the quoted id follows its own switch only": dedup, "the quoted id is sent only for debias": inputs}.get(edit, dedup or inputs)
    sent = [more.get("quote", 0) if quoted else 0 for *_, more in posts]
    if not config:
        return sent, local, local
    final = [s * far if more.get("out") else s for s, (*_, more) in zip(local, posts)]
    seen, end = set(), list(final)
    if edit != "content dedup is not called":
        for i in sorted(range(len(posts)), key=lambda i: (final[i] if edit == "the lowest score first" else -final[i], i)):
            keys = {("post", posts[i][1] or posts[i][0]), ("post", sent[i])} | ({("media", posts[i][3].get("picture", 0))} if dedup else set())
            keys = {k for k in keys if k[1]}
            if keys & seen:
                end[i] = 1.0 if edit == "a score that was taken is sent as 1" else 0.0
            else:
                seen |= keys
    return sent, local, end


def shape(before, end):
    return "".join("0" if e == 0 else "+" if e == b else "1" if e == 1 else "?" for b, e in zip(before, end))


def check_model(numbers):
    free = lambda posts, *a: model(numbers, posts, *a, "content dedup is not called")[2]
    for name, (*case, hand) in CONTROLS.items():
        got = shape(free(*case), model(numbers, *case)[2])
        need(got == hand, f"{name}: the model gives {got}, and by hand it is {hand}")
    for edit, hands in EDITS.items():
        for name, hand in zip(SETTINGS, hands):
            case = CONTROLS[name][:-1]
            got = shape(free(*case), model(numbers, *case, edit)[2])
            need(got == hand, f"{name}, {edit}: the model gives {got}, and by hand it is {hand}")
        need(hands != tuple(CONTROLS[n][-1] for n in SETTINGS), f"the edit {edit!r} changes nothing")
    ends = [[round(x, 6) for x in model(numbers, *CONTROLS[n][:-1])[2]] for n in SETTINGS]
    need(ends == [[0.3196, 0.0]] * 3 + [[0.3196, 0.26625]], f"the settings end with {ends}")
    print(f"model: {len(CONTROLS)} inputs and {len(EDITS)} edits end as written by hand. The two quotes end with 0.3196 and 0, and with both switches off with 0.3196 and 0.26625", flush=True)


# ---------------------------------------------------------------- the loop

NUMBERS = """import FreshQuotesProof.Run
open FreshQuotesProof
def main : IO Unit := do
  for p in quotes do
    IO.println s!"{p.1.tweet_id} {p.1.author_id} {p.1.in_network == some true} {(p.1.phoenix_scores.favorite_score.getD 0).toBits} {p.2.1.quoted.getD 0}"
  IO.println (" ".intercalate ([final 0, final 1, weight 0, weight 1].map fun x => toString x.toBits))
"""


def quoted_of(text, names):
    """The quoted id in each row of a request, 0 for a row without bytes. `rows_of` of checks/RankRoundTrip.py passes over it."""
    t = iter(text.split())
    opt = lambda: next(t) if next(t) == "+" else None
    skip = lambda n: [next(t) for _ in range(n)]
    many = lambda: skip(int(next(t)))

    def features():
        if next(t) == "+":
            skip(1); opt(); skip(5)
    skip(2)
    out = []
    for _ in range(int(next(t))):
        skip(3); opt(); skip(4); opt(); opt()
        if next(t) == "+":
            for n in names:
                many() if n == "continuous_values" else opt()
        opt(); many(); opt(); opt()
        quoted = 0
        if next(t) == "0":
            features(); features(); opt()
            quoted = int(skip(1)[0])
            opt(); opt(); opt(); skip(7); many(); many(); many()
        out.append(quoted)
    return out


def close(tokens, numbers):
    """Zero must be zero. The other numbers may differ in the last digits: Python adds in another order."""
    return len(tokens) == len(numbers) and all(t is not None and (S.flt(t) == x if x == 0 else abs(S.flt(t) - x) < 1e-12) for t, x in zip(tokens, numbers))


def check_runs(gen, numbers, failed, merged, answers, requests, edit=None):
    """The compiled programs against the second model."""
    for (name, (*case, _)), a, b, answer, sent in zip(CONTROLS.items(), failed, merged, answers, requests):
        what = name if edit is None else f"{name}, {edit}"
        need(sent is not None, f"{what}: no request was sent")
        quoted, local, end = model(numbers, *case, edit)
        rows, posts = T.table(answer), T.posts_of(b)
        need(quoted_of(sent, gen.names) == quoted, f"{what}: the message has the quoted ids {quoted_of(sent, gen.names)} and not {quoted}")
        need([r[0] for r in rows] == [str(p[0]) for p in case[0]] and not T.fallbacks(b), f"{what}: a row is missing, or a fallback is counted")
        need([p[0] for p in posts] == [r[1] for r in rows], f"{what}: a post has not the score of its row")
        need(close([p[0] for p in T.posts_of(a)], local), f"{what}: other local scores")
        need(close([p[0] for p in posts], end) and close([p[1] for p in posts], local), f"{what}: rustc ends with {[tuple(S.flt(x) for x in p) for p in posts]}, and the model with {end}")


def check_theorem(lines, failed, merged):
    """`final` and `weight` of the theorem, as Lean computes them, and the compiled programs in its four settings."""
    *posts, scores = lines
    want = [f"{i} {m['author']} {str(not m.get('out', False)).lower()} {S.bits(x)} {m['quote']}" for i, _, x, m in BOTH]
    need(posts == want, f"the theorem is about other posts: {posts}")
    f0, f1, w0, w1 = scores.split()
    for name, (dedup, debias) in SETTINGS.items():
        k = list(CONTROLS).index(name)
        need([p[0] for p in T.posts_of(failed[k])] == [w0, w1], f"{name}: other local scores than in the theorem")
        need([tuple(p) for p in T.posts_of(merged[k])] == [(f0, w0), (S.bits(0.0) if dedup or debias else f1, w1)], f"{name}: other scores than in the theorem")
    print(f"theorem: in its {len(SETTINGS)} settings the compiled programs give its numbers bit for bit: {S.flt(f0)} and {S.flt(f1)} or 0, with the weighted scores {S.flt(w0)} and {S.flt(w1)}", flush=True)


def compare(tmp, lean, env, files, items, gen, numbers):
    homes, rankers = tmp / "home", tmp / "ranker"
    homes.mkdir()
    rankers.mkdir()
    P.CASE = T.ranker_case(files)
    T.count_fallbacks()
    with ThreadPoolExecutor(2) as pool:
        libs = [x.result() for x in [pool.submit(Q.rust_crates, homes, files), pool.submit(P.base_program, rankers, files)]]
    edits = [e for e in C.EDITS if e[0] in EDITS]
    side = lambda k: "home" if edits[k][1] in C.HOME else "ranker"
    jobs = [("home", None), ("ranker", None)] + [(side(k), k) for k in range(len(edits))]

    def compiled(job):
        at, k = job
        name, edit = "original", None
        if k is not None:
            _, item, old, new = edits[k]
            name, edit = f"edit{k}", (items[item][0], items[item][1], items[item][1].replace(old, new))
        return Q.program(homes, libs[0], files, name, edit) if at == "home" else P.program(rankers, libs[1], files, P.embedded(), name, edit)
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = dict(zip(jobs, pool.map(compiled, jobs)))
    print(f"rust: `VMRanker::score` and the gRPC method compiled from upstream, and {len(edits)} edited copies", flush=True)
    cases = [gen.quoting(posts, {DEDUP: str(dedup), DEBIAS: str(debias)}, cached, config) for posts, dedup, debias, config, cached, _ in CONTROLS.values()]
    # Only the module with the run, so that no other name is in scope of the runner.
    (lean / "Loop.lean").write_text(P.patched(C.runner(files), ("import ContentRoundTrip\n", "import FreshQuotesProof.Run\n")))
    (lean / "Numbers.lean").write_text(NUMBERS)

    def one(k):
        tag, edit = ("original", []) if k is None else (f"edit{k}", [f"{edits[k][1]}=edit{k}.rs"])
        if k is not None:
            _, item, old, new = edits[k]
            (lean / f"edit{k}.rs").write_text(items[item][1].replace(old, new))
        failed, merged, answers, requests, lines, want, _ = C.around(tmp, tag, *(programs[s, k if k is not None and s == side(k) else None] for s in ("home", "ranker")), cases)
        (tmp / f"{tag}-lean.txt").write_text("\n".join(lines) + "\n")
        I.compare(want, S.run(["lean", "--run", "Loop.lean", tmp / f"{tag}-lean.txt", *edit], lean, env).splitlines(), lines, tag if k is None else edits[k][0])
        check_runs(gen, numbers, failed, merged, answers, requests, None if k is None else edits[k][0])
        return failed, merged, want
    with ThreadPoolExecutor(WORKERS) as pool:
        first, *rest = pool.map(one, [None, *range(len(edits))])
    print(f"loop: rustc, Lean and the second model agree on {len(cases)} inputs: the message, the rows of the answer and the posts at the end. Lean got no result of rustc", flush=True)
    check_theorem(S.run(["lean", "--run", "Numbers.lean"], lean, env).splitlines(), first[0], first[1])
    changed = [sum(a != b for a, b in zip(first[2], x[2])) for x in rest]
    need(all(changed), f"an edit changes nothing: {changed}")
    print(f"edits: the three agree on all {len(edits)}. They change {changed} of {len(cases)} runs", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args.add_argument("--text", action="store_true")
    args = args.parse_args()
    start = time.time()
    files, items = C.pinned(args.upstream)
    check_text(args.upstream, files, items)
    check_claims(files, args.upstream)
    texts = lean_modules()
    numbers = constants(files)
    check_model(numbers)
    if args.text:
        print("only the text and the second model: no Lean and no Rust was compiled")
        return
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
        Q.OWN, Q.WORKERS = OWN, 1   # One Lean module after the other.
        Q.AUDIT = P.patched(I.AUDIT, ("import ScoringInputs", "import FreshQuotes"), ("`ScoringInputs)", "`FreshQuotes)"), ("`ScoringInputProof)", "`FreshQuotesProof)"))
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, files, items, C.Gen(files), numbers), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
