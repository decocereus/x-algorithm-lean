#!/usr/bin/env python3
"""Check ContentRoundTrip.lean, and send posts with shared quotes and media from the compiled home mixer through the compiled ranker and back.

    python3 -B checks/ContentRoundTrip.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The loop on rustc, the stand-ins and most of the runner in Lean come from checks/RankRoundTrip.py. `--built DIR` takes
compiled modules from DIR if each has the same source text there and is newer than it and its imports.

1. The upstream files are the pinned ones, and the two switches are declared as true.
2. ContentRoundTrip.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules again in a replay. No forbidden
   construct appears in them. The claims name the public theorems, discharge nothing, and none of them is at `source`.
3. The loop on rustc, as in checks/RankRoundTrip.py: `VMRanker::score` runs, its request goes to the compiled gRPC method, and `score` runs again with that answer.
4. The loop in Lean on the same input, in the `Live` of the theorems. **Lean gets no result of rustc**: not the request, not the keys of a post, not the answer, and not what content dedup did. The parameter for
   content dedup stops the run if it is ever called. The lookups, every field of the requests, every row of the answers, the fallbacks and the posts at the end must be those of rustc.
5. Small inputs with results that are written here by hand: two quotes of one post with `VMRankerSendContentDedupInputs` on and off, the same with debias inputs, a shared picture, and a post with its quote.
6. Edits of the payload, of content dedup, of the answer and of the merge go through both. Each must change some run, and both must agree on every run. One edit drops the last row, so a row with 0.0 and a
   missing row can be told apart.

What rustc says about the scores before and after content dedup is compared with the posts at the end and used to count runs. Lean does not get it. Not compared: DPP, debias models, a value model with reported heads, NaN, timeouts, and all metrics but the fallbacks of
`score`. Agreement on samples is evidence about the evaluators on this platform, not a proof. The messages, their bytes, the clients, the services and the switches are stand-ins. Everything is built in a private
temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import random
import re
import sys
import time

sys.dont_write_bytecode = True
import Scoring as S
import ScoringInputs as I
import RankReplyPath as P
import RankRequestPath as Q
import RankRoundTrip as T
from ScoringInputs import need

ROOT = Path(__file__).resolve().parent.parent
OWN = ["ContentRoundTrip"] + ["ContentRoundTripProof." + p.stem for p in sorted((ROOT / "ContentRoundTripProof").glob("*.lean"))]
SEED = 20261224
WORKERS = 3
DEDUP, DEBIAS = "VMRankerSendContentDedupInputs", "VMRankerSendDebiasInputs"
DROP = "the last row is dropped"
# What it is, the item, old Rust, new Rust. The first three and the last one are in the home mixer.
EDITS = [
    ("the quoted id follows its own switch only", "candidatePayload", "if debias || content_dedup_inputs {", "if content_dedup_inputs {"),
    ("the quoted id is sent only for debias", "candidatePayload", "if debias || content_dedup_inputs {", "if debias {"),
    ("a quote alone is no reason for a payload", "requestCandidate", "c.quoted_tweet_id.is_some() || ", ""),
    ("the lowest score first", "dedupApply", "sb.total_cmp(sa)", "sa.total_cmp(sb)"),
    ("a repeat adds its keys", "dedupApply", "            continue;\n", ""),
    ("the quoted id counts as media", "dedupApply", "seen_posts.insert(quoted_post_id)", "seen_media.insert(quoted_post_id)"),
    ("content dedup is not called", "rank", "\n    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);", ""),
    ("a score that was taken is sent as 1", "rank", "s.unwrap_or(0.0)", "s.unwrap_or(1.0)"),
    (DROP, "rankedCandidates", "        .zip(final_scores)\n", "        .zip(final_scores)\n        .take(req.candidates.len() - 1)\n"),
    ("a row is looked up under the author", T.SCORE, "returned.remove(&c.tweet_id)", "returned.remove(&c.author_id)"),
]
HOME = ("candidatePayload", "requestCandidate", T.SCORE)


# ---------------------------------------------------------------- text and claims

def check_text(files, items):
    for what, item, old, new in EDITS:
        path, text = items[item]
        need(files[path].count(text) == 1 and text.count(old) == 1 and old != new, f"cannot make the edit {what!r}")
    for name in (DEDUP, DEBIAS):
        need(re.search(rf'param!\(\s*{name},\s*bool,\s*"\w+",\s*true\s*\)', files[Q.PARAMS]), f"{name} is declared in another way")
    print(f"source: the pinned files, with a place for each of {len(EDITS)} edits. Both switches are declared as true", flush=True)


def check_claims(files):
    claims = json.loads((ROOT / "Inventory/claims/ContentRoundTrip.json").read_text())
    public = {"ContentRoundTrip." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "ContentRoundTrip.lean").read_text(), re.M)}
    named = [t for c in claims for t in c["theorems"]]
    need(set(named) == public and len(named) == len(public), f"the claims and the public theorems differ: {sorted(set(named) ^ public)}")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] and c["check"] == "checks/ContentRoundTrip.py" for c in claims), "a claim names no upstream source or another check")
    for path in {p for c in claims for p in c["sources"]}:
        need(path in files, f"the claims name {path}, which is not pinned here")
        for n in {n for c in claims for n in c["sources"].get(path, [])}:
            need(re.search(rf"\bfn {n}\b", files[path]), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["ContentRoundTrip"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^(?:public )?import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return texts


# ---------------------------------------------------------------- Lean

RANK = r'''/-- The parsed `rank` around the parsed content dedup, with another text for one of them if given. -/
def rankE (I : Items) (O : ReplyPathProof.Outside Float) : ScoringInputs.Fn Float :=
  let G := ContentReplyProof.ctxWith fm O (ContentProof.callWith fm (((I "dedupApply").map ContentProof.whole).getD ContentProof.text))
'''


def runner(files):
    """The runner of checks/RankRoundTrip.py with the service of this proof, and without the record of what content dedup did."""
    text = T.runner(files)
    known = text[text.index("/-- A stage that is known on some lists only. -/"):text.index("/-- The service. Its value model is the parsed one")]
    head = text[text.index("/-- The two texts of the ranker, with another one for each if given. -/"):text.index("  ReplyPathProof.callFn { G with fns := G.fns.map fun (n, f)")]
    text = P.patched(text, ("import RankRoundTrip\n", "import ContentRoundTrip\n"), (known, ""), (head, RANK),
        ("  let W := RoundTripProof.World fm at' O E marks\n", "  let W := ContentRoundTripProof.Live fm at' O E marks\n"),
        ('if (I "requestCandidate").isSome then', 'if (I "requestCandidate").isSome || (I "candidatePayload").isSome then'),
        ('if (I "rankedCandidates").isSome || (I "rank").isSome then', 'if (I "rankedCandidates").isSome || (I "rank").isSome || (I "dedupApply").isSome then'),
        ("/-- The loop. Without an edit it is the `World` of the theorems. -/", "/-- The loop. Without an edit it is the `Live` of the theorems. -/"),
        ("loop (fun _ => none) at' O E marks = RoundTripProof.World fm at' O E marks := rfl", "loop (fun _ => none) at' O E marks = ContentRoundTripProof.Live fm at' O E marks := rfl"),
        ("def siteOf (config permit : Bool) (dedup : List (List (Option Float) × List (Option Float))) (down", "def siteOf (config permit : Bool) (down"),
        ("dedup := known dedup", 'dedup := fun _ => .stuck "the parameter"'),
        ("; let dedup ← vec (do return (← vec (opt num), ← vec (opt num)))", ""),
        ("siteOf config permit dedup", "siteOf config permit"),
        ('if name == "requestCandidate" then', 'if name == "requestCandidate" || name == "candidatePayload" then'),
        ('      pure (if name == "score" then', '      if name == "dedupApply" then unless Bridge.accepts t do throw (.userError "the edited content dedup is not accepted")\n      pure (if name == "score" then'))
    need("known" not in re.findall(r"\w+", text[text.index("def siteOf"):]), "the runner still has a recorded result")
    return text


# ---------------------------------------------------------------- cases

class Gen(T.Gen):
    """Inputs for the loop, among them posts that quote each other or one post."""

    def __init__(self, files):
        super().__init__(files)
        self.r = random.Random(SEED)

    def quoting(self, posts, flags, cached=True, config=True):
        """`small` of checks/RankRoundTrip.py, where a post can also have a quoted id, and these values for the switches."""
        marked = [(i, of, x, {**more, "picture": 990000 + k}) if "quote" in more or "picture" in more else (i, of, x, more) for k, (i, of, x, more) in enumerate(posts)]
        line, *rest = self.small(marked, config, cached)
        for k, (_, _, _, more) in enumerate(posts):
            if "quote" in more or "picture" in more:   # The quoted id stands before the media, and after them those of the quoted post.
                quote = f"+ {more['quote']}" if "quote" in more else "-"
                media = f"+ 1 {more['picture']} 0 0" if "picture" in more else "-"
                line = P.patched(line, (f" - + 1 {990000 + k} 0 0 - ", f" {quote} {media} - "))
        t, i, out = line.split(), 0, []
        for _, n in Q.FLAGS:
            now = t[i:i + 2] if t[i] == "+" else ["-"]
            i += len(now)
            out += ["+", flags[n]] if n in flags else now
        need(set(flags) <= {n for _, n in Q.FLAGS}, "an unknown switch")
        return " ".join(out + t[i:]), *rest

    def crowd(self, size):
        """Posts with different ids and few different keys, for some values of the two switches."""
        r, posts = self.r, []
        for i in r.sample(range(1, 30), size):
            more = {"author": r.randrange(50, 50 + 2 * size), "out": r.random() < 0.4}
            if r.random() < 0.7:
                more["quote"] = r.choice([99, 99, 98, *range(1, 6)])
            if r.random() < 0.4:
                more["picture"] = r.choice([77, 78, 79])
            posts.append((i, None, r.choice([r.uniform(0.01, 0.9), 0.5]), more))
        return self.quoting(posts, {DEDUP: self.flag(), DEBIAS: self.flag(0.6)}, r.random() < 0.5)


ON, OFF = {DEDUP: "1", DEBIAS: "1"}, {DEDUP: "0", DEBIAS: "1"}
FAR = lambda more: (1, None, 3.5, {"author": 11, "out": True, **more})    # From out of network.
NEAR = lambda more: (2, None, 3.3, {"author": 12, **more})                # From a followed author.
SAME = {"quote": 99}
LIKES = lambda more: [(1, None, 0.5, {"author": 11, **more}), (2, None, 0.25, {"author": 12, **more})]
# The posts, the switches, whether the request has cached scores, and the final scores by hand. Without cached scores: which posts end with 0. With cached scores no debias inputs are sent, whatever their switch says.
# The ids and authors are those of `two_quotes`, and no post is a repost.
CONTROLS = {
    "two quotes": ([FAR(SAME), NEAR(SAME)], ON, True, [0.0, 3.3]),
    "two quotes, switch off": ([FAR(SAME), NEAR(SAME)], OFF, True, [2.625, 3.3]),
    "two quotes, turned": ([NEAR(SAME), FAR(SAME)], ON, True, [3.3, 0.0]),
    "different quotes": ([FAR(SAME), NEAR({"quote": 98})], ON, True, [2.625, 3.3]),
    "one quote": ([FAR(SAME), NEAR({})], ON, True, [2.625, 3.3]),
    "a quote of the other": ([FAR({"quote": 2}), NEAR({})], ON, True, [0.0, 3.3]),
    "a quote of the other, switch off": ([FAR({"quote": 2}), NEAR({})], OFF, True, [2.625, 3.3]),
    "one picture": ([FAR({"picture": 77}), NEAR({"picture": 77})], ON, True, [0.0, 3.3]),
    "one picture, switch off": ([FAR({"picture": 77}), NEAR({"picture": 77})], OFF, True, [2.625, 3.3]),
    "fresh": (LIKES(SAME), ON, False, [False, True]),
    "fresh, switch off, debias inputs": (LIKES(SAME), OFF, False, [False, True]),
    "fresh, both off": (LIKES(SAME), {DEDUP: "0", DEBIAS: "0"}, False, [False, False]),
    "fresh, one picture, switch off, debias inputs": (LIKES({"picture": 77}), OFF, False, [False, False]),
}


def all_cases(gen):
    controls = [gen.quoting(posts, flags, cached) for posts, flags, cached, _ in CONTROLS.values()]
    return [gen.loop(n, True) for n in (1, 2, 3, 4, 6, 9) for _ in range(12)] + [gen.loop(3, False) for _ in range(8)] + [gen.crowd(n) for n in (2, 3, 4, 6) for _ in range(20)], controls


# ---------------------------------------------------------------- everything together

def check_controls(gen, failed, merged, answers, requests, dropped):
    bits = lambda xs: [S.bits(float(x)) for x in xs]
    zero = S.bits(0.0)
    for (name, (posts, _, cached, hand)), a, b, answer, sent in zip(CONTROLS.items(), failed, merged, answers, requests):
        rows, ends, local = T.table(answer), T.posts_of(b), T.posts_of(a)
        final = [p[0] for p in ends]
        need([r[0] for r in rows] == [str(p[0]) for p in posts] == [r[0] for r in T.rows_of(sent, gen.names)], f"{name}: a row is missing")
        need(final == [r[1] for r in rows] and [p[1] for p in ends] == [r[2] for r in rows] and not T.fallbacks(b), f"{name}: a post has not the scores of its row")
        if cached:
            need(final == bits(hand), f"{name}: rustc gives {[S.flt(x) for x in final]}, and by hand it is {hand}")
            need([p[0] for p in local] == [p[1] for p in ends] == bits(p[2] for p in posts), f"{name}: other local or weighted scores than the cached ones")
        else:
            need([x == zero for x in final] == hand and zero not in [p[0] for p in local] + [p[1] for p in ends], f"{name}: other posts end with 0")
    # The last row of `two quotes, turned` has 0.0. Without it the post keeps its local score and comes first.
    x, _, rows = dropped[list(CONTROLS).index("two quotes, turned")].rpartition("|")
    need([p[0] for p in T.posts_of(x)] == bits([3.3, 3.5]) and len(T.table(rows)) == 1 and T.fallbacks(x) == [["missing_candidate", "1"]], "a missing row looks like a row with 0.0")
    print(f"controls: {len(CONTROLS)} small inputs with results by hand. Two quotes of one post with 3.5 and 3.3 end with 0 and 3.3, and with the switch off with 2.625 and 3.3. In a request with debias inputs "
          "one of two quotes ends with 0 also with the switch off, and a shared picture does not count then. Without the row with 0 the post keeps 3.5, and a fallback is counted", flush=True)


def check_theorem(gen, cases, failed, merged, answers, requests, seen):
    """What `round` says about the merge, on the compiled programs, in the runs that meet its conditions. `seen` is what rustc's content dedup did. Lean never gets it."""
    met = {"runs": 0, "with a score taken": 0, "with a score taken and the switch off": 0, "with another order than after a failure": 0}
    out = {}
    for case, a, b, answer, sent, dedup in zip(cases, failed, merged, answers, requests, seen):
        if sent is None or not case[1]:
            continue
        # The recorded result is not given to `conditions`: that content dedup finds a repeat is no reason to leave a run out.
        why = "a service panics or is silent" if Q.calls(b)[1][0] != "ok" else T.conditions(case, b, T.rows_of(sent, gen.names), "0")
        if why:
            out[why] = out.get(why, 0) + 1
            continue
        rows, posts, local = T.table(answer), T.posts_of(b), T.posts_of(a)
        need([r[0] for r in rows] == [r[0] for r in T.rows_of(sent, gen.names)], "the answer has not one row for each post")
        need([tuple(p) for p in posts] == [(r[1], r[2]) for r in rows] and not T.fallbacks(b), "a post has not the two scores of its row, or a fallback is counted")
        # The first pair of `seen` is this run: the scores of the value model, and those after content dedup. The pairs after it are for other orders of the stages, with demotion as if it was on.
        s = iter(dedup.split())
        scores = lambda: [next(s) if next(s) == "+" else None for _ in range(int(next(s)))]
        need(int(next(s)) > 0, "nothing is recorded about content dedup")
        before, after = scores(), scores()
        taken = [i for i, (x, y) in enumerate(zip(before, after)) if x != y]
        need(len(before) == len(after) and all(after[i] is None for i in taken), "content dedup does something else than clear a score")
        need([p[0] for p in posts] == [S.bits(0.0) if i in taken else x for i, x in enumerate(before)], "a post ends with another score than that of the value model, or 0 for one that was taken")
        t, i, flags = case[0].split(), 0, {}
        for _, n in Q.FLAGS:
            flags[n], i = (t[i + 1], i + 2) if t[i] == "+" else (None, i + 1)
        met["runs"] += 1
        met["with a score taken"] += bool(taken)
        met["with a score taken and the switch off"] += bool(taken) and flags[DEDUP] == "0"
        order = lambda ps: sorted(range(len(ps)), key=lambda i: -S.flt(ps[i][0]))
        met["with another order than after a failure"] += order(posts) != order(local)
    need(all(met.values()), f"never reached: {met}")
    print(f"theorem: runs that meet the conditions of `round`: {met}. Other runs with a config and a request, by the first condition that fails: {out}", flush=True)


def around(tmp, tag, home, ranker, cases):
    """`around` of checks/RankRoundTrip.py. Its lines for Lean end with what rustc's content dedup did, and here that is cut off."""
    *first, lines, want, seen = T.around(tmp, tag, home, ranker, cases)
    need(all(x.endswith(" " + s) for x, s in zip(lines, seen)), "the lines for Lean have another form")
    return *first, [x[:-len(s) - 1] for x, s in zip(lines, seen)], want, seen


def compare(tmp, lean, env, files, items, gen):
    homes, rankers = tmp / "home", tmp / "ranker"
    homes.mkdir()
    rankers.mkdir()
    P.CASE = T.ranker_case(files)
    T.count_fallbacks()
    with ThreadPoolExecutor(2) as pool:
        libs = [x.result() for x in [pool.submit(Q.rust_crates, homes, files), pool.submit(P.base_program, rankers, files)]]
    side = lambda k: "home" if EDITS[k][1] in HOME else "ranker"
    jobs = [("home", None), ("ranker", None)] + [(side(k), k) for k in range(len(EDITS))]

    def compiled(job):
        at, k = job
        name, edit = "original", None
        if k is not None:
            _, item, old, new = EDITS[k]
            name, edit = f"edit{k}", (items[item][0], items[item][1], items[item][1].replace(old, new))
        return Q.program(homes, libs[0], files, name, edit) if at == "home" else P.program(rankers, libs[1], files, P.embedded(), name, edit)
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = dict(zip(jobs, pool.map(compiled, jobs)))
    print(f"rust: `VMRanker::score` and the gRPC method compiled from upstream, and {len(EDITS)} edited copies", flush=True)
    some, controls = all_cases(gen)
    cases, few, n = some + controls, some[::3] + controls, len(controls)
    (lean / "Loop.lean").write_text(runner(files))

    def ours(tag, lines, *edit):
        (tmp / f"{tag}-lean.txt").write_text("\n".join(lines) + "\n")
        return S.run(["lean", "--run", "Loop.lean", tmp / f"{tag}-lean.txt", *edit], lean, env).splitlines()
    failed, merged, answers, requests, lines, want, seen = around(tmp, "original", programs["home", None], programs["ranker", None], cases)
    known = dict(zip((c[0] for c in cases), want))

    def one(k):
        if k is None:
            I.compare(want, ours("original", lines), lines, "the loop")
            return None
        what, item, old, new = EDITS[k]
        *_, theirs, got, _ = around(tmp, f"edit{k}", *(programs[s, k if s == side(k) else None] for s in ("home", "ranker")), few)
        changed = sum(known[c[0]] != x for c, x in zip(few, got))
        need(changed, f"the edit {what!r} changes nothing")
        (lean / f"edit{k}.rs").write_text(items[item][1].replace(old, new))
        I.compare(got, ours(f"edit{k}", theirs, f"{item}=edit{k}.rs"), theirs, f"edit {what!r}")
        return changed, got[-n:]
    with ThreadPoolExecutor(WORKERS) as pool:
        results = list(pool.map(one, [None, *range(len(EDITS))]))[1:]
    print(f"loop: rustc and Lean agree on {len(cases)} runs, {sum(r is not None for r in requests)} with a request: the lookups, every field of the requests, every row of the answers, the fallbacks, and the posts at "
          "the end. Lean got no result of rustc", flush=True)
    check_controls(gen, *(x[-n:] for x in (failed, merged, answers, requests)), results[[e[0] for e in EDITS].index(DROP)][1])
    check_theorem(gen, cases, failed, merged, answers, requests, seen)
    print(f"edits: rustc and Lean agree on all {len(EDITS)}. They change {[c for c, _ in results]} of {len(few)} runs", flush=True)


def pinned(upstream):
    files = {**P.load(upstream), **Q.load(upstream)}
    score = S.body(files[Q.RANKER], "    async fn score(", "\n    }")
    need(f'r##"{score}"##' in (ROOT / "OutcomeProof/Source.lean").read_text(), "the text of `score` is not that of OutcomeProof")
    home = Q.embedded()
    return files, {**P.embedded(), **{n: home[n][1:] for n in ("requestCandidate", "candidatePayload")}, T.SCORE: (Q.RANKER, score)}


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args = args.parse_args()
    start = time.time()
    files, items = pinned(args.upstream)
    check_text(files, items)
    check_claims(files)
    texts = lean_modules()
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
        Q.OWN, Q.WORKERS = OWN, 1   # One Lean module after the other.
        Q.AUDIT = I.AUDIT.replace("import ScoringInputs", "import ContentRoundTrip").replace("`ScoringInputs)", "`ContentRoundTrip)").replace("`ScoringInputProof)", "`ContentRoundTripProof)")
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, files, items, Gen(files)), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
