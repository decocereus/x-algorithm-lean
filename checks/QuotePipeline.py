#!/usr/bin/env python3
"""Check QuotePipeline.lean, and send its two posts through the compiled filters, home mixer, ranker and selector.

    python3 -B checks/QuotePipeline.py UPSTREAM_ROOT [--built DIR]
    python3 -B checks/QuotePipeline.py UPSTREAM_ROOT --text

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. `--built DIR` takes compiled modules from DIR if each has the same source text there and is newer than it and its imports. `--text` does
only steps 1 and 2 and compiles nothing.

1. The upstream files are the pinned ones. The order of the filters, the limits, the defaults and what "related" ids are, are read from them. The claims name the public theorems and discharge nothing, and no owned
   module has a forbidden construct.
2. **A second model, in Python**: the filters, the scorer of checks/FreshQuotes.py and the selector. It is written from the rules and is no Rust. It must give the results that are written by hand for each input, and other
   results for each edit. The results that the theorems about filters state are read from QuotePipeline.lean, and must be the same.
3. QuotePipeline.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the owned modules again in a replay.
4. Upstream's filters, compiled by checks/Filters.py: all 22 of the constructor with their own `enable`, in its order. What they keep and remove must be the results of step 2.
5. Upstream's `VMRanker::score` and the gRPC method, compiled as in checks/ContentRoundTrip.py, score the posts that step 4 kept. Upstream's selector, compiled by checks/TopKSelection.py, gets those scores bit for bit.
6. Lean runs `journey` of the theorems on its own. For each setting it must return the posts, the order and the scores of step 5, bit for bit. **It gets no result of rustc.**
7. Edits of the compiled filters and of the selector must end as written by hand.

**Steps 4 and 5 use four programs**: the filters, the home mixer's scorer, the ranker and the selector. This file carries ids, scores, and the request and answer of the ranker between them, so this is no run of the
compiled pipeline. The clients, the services, the clock, the time in an id and the Bloom
filter are stand-ins. In step 4 an id gives another age than in the theorem, so inputs about age are marked. The viewer and the time in step 5 are not those of the theorem. Agreement on samples is no proof about Rust.
Everything is built in a private temporary directory.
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
import EarlySelection as E
import FreshQuotes as F
import TopKSelection as Top
from ContentRoundTrip import DEBIAS, DEDUP, I, P, Q, S, T, need

ROOT = Path(__file__).resolve().parent.parent
OWN = ["QuotePipeline"] + ["QuotePipelineProof." + p.stem for p in sorted((ROOT / "QuotePipelineProof").glob("*.lean"))]
PIPELINE, PARAMS, CONFIG = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs", "home-mixer/params/param.rs", "home-mixer/params/config.rs"
RELATED, GRAPH, RETWEET = "home-mixer/util/candidates_util.rs", "home-mixer/filters/author_socialgraph_filter.rs", "home-mixer/filters/retweet_deduplication_filter.rs"

# The filters that are on for a fresh For You request at the published defaults, in the order of the constructor. Lean runs all but the two of NOT_RUN.
ON = ["DropDuplicatesFilter", "CoreDataHydrationFilter", "AgeFilter", "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter",
      "PreviouslySeenPostsFilter", "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter", "AuthorSocialgraphFilter", "FairShareRankingFilter"]
NOT_RUN = {"PreviouslySeenPostsFilter", "ViewerMutedKeywordFilter"}


# ---------------------------------------------------------------- the inputs, and their results by hand

IN, PHOENIX = 0, 1   # Places of ForYouInNetwork and ForYouPhoenixRetrieval in `SERVED` of checks/Filters.py.


def post(id, author, near=True, quote=None, repost=None, **more):
    """A post. Its age in hours is its id, and the author of a quoted or reposted post is 13."""
    return {"id": id, "author": author, "in": near, "quote": quote, "repost": repost, "by": 13, "hours": id, "source": IN if near else PHOENIX, **more}


NEAR, FAR = post(1, 11, quote=99), post(2, 12, False, quote=99)
QUOTES, REPOSTS = [post(1, 11, quote=99), post(2, 12, quote=99)], [post(1, 11, repost=99), post(2, 12, repost=99)]
VIEWER, HABITS = 9, {"blocked": [77], "muted": [66], "served": [500], "impressed": [501], "budget": 2800}
beside = lambda **more: [{**NEAR, **more}, FAR]
# Posts, what the viewer did, a filter that is left out, and by hand: the ids that are kept, and those that are removed in the order of the filters. The name of an input is its text in QuotePipeline.lean.
STATED = {
    "twoQuotes": (QUOTES, {}, None, ([1, 2], [])),
    "twoReposts": (REPOSTS, {}, None, ([1], [2])),
    "twoReposts {} withoutRetweet": (REPOSTS, {}, "RetweetDeduplicationFilter", ([1, 2], [])),
    "twoQuotes { served := [99] }": (QUOTES, {"served": [99]}, None, ([1, 2], [])),
    "twoReposts { served := [99] }": (REPOSTS, {"served": [99]}, None, ([], [2, 1])),
    "twoQuotes { impressed := [99] }": (QUOTES, {"impressed": [99]}, None, ([1, 2], [])),
    "twoReposts { impressed := [99] }": (REPOSTS, {"impressed": [99]}, None, ([], [2, 1])),
    "twoQuotes { served := [1] }": (QUOTES, {"served": [1]}, None, ([2], [1])),
    "twoQuotes { blocked := [13] }": (QUOTES, {"blocked": [13]}, None, ([], [1, 2])),
    "twoQuotes { muted := [13] }": (QUOTES, {"muted": [13]}, None, ([1, 2], [])),
    "twoQuotes { blocked := [11] }": (QUOTES, {"blocked": [11]}, None, ([2], [1])),
    "twoQuotes { muted := [11] }": (QUOTES, {"muted": [11]}, None, ([2], [1])),
    "(beside (far (f64 pow)))": ([{**FAR, "source": IN}, FAR], {}, None, ([2], [2])),
    "(beside { near (f64 pow) with tweet_id := 49 })": (beside(id=49, hours=49), {}, None, ([2], [49])),
    "(beside { near (f64 pow) with tweet_id := 48 })": (beside(id=48, hours=48), {}, None, ([48, 2], [])),
    "(beside { near (f64 pow) with author_id := 9 })": (beside(author=9), {}, None, ([2], [1])),
    "(beside { near (f64 pow) with author_id := 0 })": (beside(author=0), {}, None, ([2], [1])),
}
# These are not in the theorems. The last three are for the ages of the compiled stand-in: id 4 is a minute younger than the limit, and id 5 a minute older.
MORE = {
    "the two posts": ([NEAR, FAR], {}, None, ([1, 2], [])),
    "the two posts, lookup failed": ([post(1, 11), post(2, 12, False)], {}, None, ([1, 2], [])),
    "a repost from out of network": ([NEAR, post(2, 12, False, repost=99)], {}, None, ([1], [2])),
    "a post and a quote of it": ([post(1, 11), post(2, 12, quote=1)], {}, None, ([1, 2], [])),
    "a post and a repost of it": ([post(1, 11), post(2, 12, repost=1)], {}, None, ([1], [2])),
    "a budget of one": ([NEAR, FAR], {"budget": 1}, None, ([1], [2])),
    "a budget of none": ([NEAR, FAR], {"budget": 0}, None, ([], [1, 2])),
    "just young enough": ([{**NEAR, "id": 4, "hours": 47.9}, FAR], {}, None, ([4, 2], [])),
    "just too old": ([{**NEAR, "id": 5, "hours": 48.1}, FAR], {}, None, ([2], [5])),
}
INPUTS = {**STATED, **MORE}

# What changes, where, old Rust, new Rust, and by hand how some inputs end then.
FILTER_EDITS = [
    ("quotes of one post count as copies", RETWEET, "candidate.retweeted_tweet_id.unwrap_or(candidate.tweet_id)", "candidate.retweeted_tweet_id.or(candidate.quoted_tweet_id).unwrap_or(candidate.tweet_id)",
     {"twoQuotes": ([1], [2]), "twoReposts": ([1], [2]), "the two posts": ([1], [2]), "the two posts, lookup failed": ([1, 2], [])}),
    ("the quoted post counts as related", RELATED, ".chain(candidate.in_reply_to_tweet_id)", ".chain(candidate.in_reply_to_tweet_id)\n        .chain(candidate.quoted_tweet_id)",
     {"twoQuotes": ([1, 2], []), "twoQuotes { served := [99] }": ([], [1, 2]), "twoQuotes { impressed := [99] }": ([], [1, 2])}),
    ("the author of a quote is not checked", GRAPH, "                || viewer_blocks_quoted_author\n", "",
     {"twoQuotes { blocked := [13] }": ([1, 2], []), "twoQuotes { blocked := [11] }": ([2], [1])}),
]
# (item, old, new, unused), as checks/TopKSelection.py takes it.
SELECTOR_EDIT = ("select", "let mut selected = self.sort(candidates);", "let mut selected = self.sort(candidates);\n        selected.retain(|c| c.score != Some(0.0));", "")
ZERO = "a post with 0 is not selected"

# Whether the quote was found, the switches for content dedup and debias inputs, whether the server has a config. By hand: the selected ids in order, and whether post 2 has the score 0.
CHAIN = {(found, dedup, debias, config): ([1, 2], found and (dedup or debias)) if config else ([2, 1], False)
         for config in (True, False) for found in (True, False) for dedup in (True, False) for debias in (True, False)}
PLACES, FILLERS, LOW = 50, [n + 3 for n in range(49)], 0.1


# ---------------------------------------------------------------- text and claims

def check_text(upstream, files, items):
    F.check_text(upstream, files, items)
    read = lambda p: (upstream / p).read_text()
    text = read(PIPELINE)
    listed = re.findall(r"Box::new\(\s*(\w+)", text[text.index("let filters: Vec<"):text.index("];", text.index("let filters: Vec<"))])
    need(len(listed) == 22 and [n for n in listed if n in ON] == ON, f"the constructor lists other filters: {listed}")
    config, params = read(CONFIG), read(PARAMS)
    need(f"TOP_K_CANDIDATES_TO_SELECT: usize = {PLACES};" in config and "MAX_POST_AGE: u64 = 48 * 60 * 60;" in config, "another number of places or another limit for the age")
    default = lambda n: re.search(rf"param!\(\s*{n},\s*\w+,\s*\"\w+\",\s*([\w.]+)\s*\)", params)[1]
    off = ["EnablePhoenixOonReplies", "PhoenixOonRepliesRootOnly", "EnableVideoCarousel", "EnableVideoCarouselMoeSource", "EnablePhoenixMOESource", "EnableSidSource", "EnableVideoCarouselMoeOnly",
           "EnableVideoCarouselPopularOnly"]
    need(all(default(n) == "false" for n in off) and default("EnableFairShareRanking") == "true" and default("PhoenixScoresResultSize") == str(HABITS["budget"]) and default("VideoCarouselExtraCandidates") == "30",
         "a switch has another default")
    lean = (ROOT / "QuotePipelineProof/Posts.lean").read_text()
    need(all(f'("{n}", .bool false)' in lean for n in off) and '("PhoenixScoresResultSize", .int .u32 2800)' in lean and '("VideoCarouselExtraCandidates", usz 30)' in lean, "the request of the theorem has other switches")
    related = E.shipped(read(RELATED))
    related = related[related.index("pub fn related_post_ids_iter("):]
    need("quoted" not in related[:related.index("\n}")], "a quoted post counts as related")
    gates = re.findall(r'^  ⟨"(\w+)", ', (ROOT / "QuotePipelineProof/Filters.lean").read_text(), re.M)
    need(gates == [n for n in ON if n not in NOT_RUN], f"Lean runs other filters: {gates}")
    for what, path, old, new, _ in FILTER_EDITS:
        need(E.shipped(read(path)).count(old) == 1 and old != new, f"cannot make the edit {what!r}")
    need(E.shipped(read(Top.TOP_K)).count(SELECTOR_EDIT[1]) == 1, f"cannot make the edit {ZERO!r}")
    print(f"source: the constructor lists 22 filters. {len(ON)} are on for this request, and Lean runs {len(gates)} of them. The selector has {PLACES} places, and a quoted post is not among the related ids", flush=True)


def check_claims(files, upstream):
    claims = json.loads((ROOT / "Inventory/claims/QuotePipeline.json").read_text())
    public = {"QuotePipeline." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "QuotePipeline.lean").read_text(), re.M)}
    named = [t for c in claims for t in c["theorems"]]
    need(set(named) == public and len(named) == len(public), f"the claims and the public theorems differ: {sorted(set(named) ^ public)}")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"differential", "model"}, "a claim says more than this check shows")
    need(all(c["sources"] and c["check"] == "checks/QuotePipeline.py" for c in claims), "a claim names no upstream source or another check")
    for c in claims:
        for path, names in c["sources"].items():
            text = (upstream / path).read_text()
            for n in names:
                need(re.search(rf"\b(?:fn|struct|const) {n}\b", text), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, none of them at source", flush=True)


def lean_modules():
    texts, todo = {}, ["QuotePipeline"]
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
    return texts


def check_stated():
    """The results in the theorems about filters are those that are written here by hand."""
    text = (ROOT / "QuotePipeline.lean").read_text()
    text = re.sub(r"/-.*?-/", "", text[text.index("theorem quotes_or_reposts"):text.index("theorem two_quotes")], flags=re.S)
    found = {k.strip(): tuple(json.loads(f"[{x}]") for x in v) for k, *v in re.findall(r"\bends (.+?) = some \(\[([\d, ]*)\], \[([\d, ]*)\]\)", text)}
    need(found == {k: v[-1] for k, v in STATED.items()}, f"the theorems state other results: {sorted(k for k in found.keys() | STATED.keys() if found.get(k) != STATED.get(k, [None])[-1])}")
    return len(found)


# ---------------------------------------------------------------- the second model

def filtered(posts, habits, without=None, edit=None):
    """The ids that are kept, and those that are removed, filter after filter. A post is removed by the first rule that it breaks."""
    h, kept, gone = {**HABITS, **habits}, list(posts), []

    def rule(name, bad):
        nonlocal kept
        if name != without:
            marks = [bad(p, kept[:i]) for i, p in enumerate(kept)]
            gone.extend(p["id"] for p, b in zip(kept, marks) if b)
            kept = [p for p, b in zip(kept, marks) if not b]
    original = lambda p: p["repost"] or (p["quote"] if edit == "quotes of one post count as copies" else None) or p["id"]
    related = lambda p: {p["id"], p["repost"]} | ({p["quote"]} if edit == "the quoted post counts as related" else set())
    rule("DropDuplicatesFilter", lambda p, before: any(b["id"] == p["id"] for b in before))
    rule("CoreDataHydrationFilter", lambda p, _: p["author"] == 0)
    rule("AgeFilter", lambda p, _: p["hours"] > 48)
    rule("SelfTweetFilter", lambda p, _: p["author"] == VIEWER)
    rule("OONRetweetReplyFilter", lambda p, _: not p["in"] and p["repost"])
    rule("RetweetDeduplicationFilter", lambda p, before: any(original(b) == original(p) for b in before))
    rule("PreviouslySeenPostsBackupFilter", lambda p, _: related(p) & set(h["impressed"]))
    rule("PreviouslyServedPostsFilter", lambda p, _: related(p) & set(h["served"]))
    linked = lambda p: p["repost"] or p["quote"] and edit != "the author of a quote is not checked"
    rule("AuthorSocialgraphFilter", lambda p, _: p["author"] in h["muted"] + h["blocked"] or linked(p) and p["by"] in h["blocked"])
    # Each source gets its share of the budget, rounded down. What is left goes to the largest remainders, and for equal ones to the source that comes first.
    if len(kept) > h["budget"]:
        groups = list(dict.fromkeys(p["source"] for p in kept))
        size = {g: sum(p["source"] == g for p in kept) for g in groups}
        share = {g: size[g] * h["budget"] // len(kept) for g in groups}
        for g in sorted(groups, key=lambda g: -(size[g] * h["budget"] % len(kept)))[:h["budget"] - sum(share.values())]:
            share[g] += 1
        rule("FairShareRankingFilter", lambda p, before: sum(b["source"] == p["source"] for b in before) >= share[p["source"]])
    return [p["id"] for p in kept], gone


def selected(rows, edit=None):
    """The first 50 by score, equal scores in the order of the list, and the others. `rows` are (id, score)."""
    order = sorted(rows, key=lambda r: -r[1])
    if edit == ZERO:
        order = [r for r in order if r[1] != 0]
    return order[:PLACES], order[PLACES:]


def for_scorer(kept, found):
    """The posts that the filters kept, in the form of checks/FreshQuotes.py."""
    more = F.QUOTE if found else {}
    return [{1: F.NEAR, 2: F.FAR}[i](more) for i in kept]


def chained(numbers, key, edit=None):
    """One setting in this model: (selected, left out), and the same with the 49 others beside the two posts."""
    found, dedup, debias, config = key
    kept, _ = filtered(*MORE["the two posts" if found else "the two posts, lookup failed"][:3])
    end = F.model(numbers, for_scorer(kept, found), dedup, debias, config, False)[2]
    rows = list(zip(kept, end))
    return selected(rows, edit), selected(rows + [(i, LOW) for i in FILLERS], edit)


def check_model(numbers):
    for name, (posts, habits, without, hand) in INPUTS.items():
        got = filtered(posts, habits, without)
        need(got == hand, f"{name}: the model gives {got}, and by hand it is {hand}")
    for what, *_, hands in FILTER_EDITS:
        for name, hand in hands.items():
            got = filtered(*INPUTS[name][:3], what)
            need(got == hand, f"{name}, {what}: the model gives {got}, and by hand it is {hand}")
        need(any(hand != INPUTS[name][-1] for name, hand in hands.items()), f"the edit {what!r} changes nothing")
    for key, (order, zero) in CHAIN.items():
        (top, rest), (_, out) = chained(numbers, key)
        need([i for i, _ in top] == order and not rest and [i for i, s in top if s == 0] == ([2] if zero else []), f"{key}: the model ends with {top} and {rest}")
        need([i for i, _ in out] == [2 if zero else 51], f"{key}: beside the others the model leaves out {out}")
        need(([i for i, _ in chained(numbers, key, ZERO)[0][0]] == order) == (not zero), f"{key}: the edit of the selector changes the wrong thing")
    ends = {tuple(round(s, 6) for _, s in chained(numbers, k)[0][0]) for k in CHAIN}
    need(ends == {(0.3196, 0.0), (0.3196, 0.26625), (0.355, 0.3196)}, f"the settings end with {ends}")
    print(f"model (Python): {len(INPUTS)} inputs of the filters, {len(FILTER_EDITS)} edits of them and {len(CHAIN)} settings of the chain end as written by hand. {check_stated()} of the inputs are in the theorems, with the same results",
          flush=True)


# ---------------------------------------------------------------- the compiled filters

def same_age(p):
    """Whether the age that the stand-in of checks/Filters.py gives this id is on the same side of the limit."""
    return p["id"] % 8 in (0, 1, 2, 3, 4) if p["hours"] <= 48 else p["id"] % 8 == 5


def filter_case(names, posts, habits):
    h = {**HABITS, **habits}
    many = lambda xs: "".join(f";{x}" for x in xs)
    lines = ["\t".join(["post", *names]), "\t".join(["q", f"user={VIEWER}", "hasSequence=true", *(f"{k}={many(h[v])}" for k, v in {"servedIds": "served", "impressed": "impressed", "blocked": "blocked", "muted": "muted"}.items()),
                                                        f"p.PhoenixScoresResultSize={h['budget']}"])]
    for i, p in enumerate(posts):
        cells = [f"text=#{i}", f"id={p['id']}", f"author={p['author']}", f"inNetwork={str(p['in']).lower()}", f"served={p['source']}", f"sources=;{p['source']}"]
        cells += [f"quoted={p['quote']}", f"quotedUser={p['by']}"] if p["quote"] else []
        cells += [f"retweetOf={p['repost']}", f"retweetUser={p['by']}"] if p["repost"] else []
        lines.append("\t".join(["c", *cells]))
    return "\n".join(lines)


def compare_filters(tmp, upstream):
    """Runs the compiled filters, and gives back what they keep of the two posts, by whether the quote was found."""
    src = E.load(upstream)
    text = src[PIPELINE]
    names = re.findall(r"Box::new\(\s*(\w+)", text[text.index("let filters: Vec<"):text.index("];", text.index("let filters: Vec<"))])
    usable = {n: x for n, x in INPUTS.items() if all(map(same_age, x[0]))}
    need(INPUTS.keys() - usable.keys() == {"(beside { near (f64 pow) with tweet_id := 49 })"}, f"other inputs are left out: {sorted(INPUTS.keys() - usable.keys())}")
    with ThreadPoolExecutor(2) as pool:
        drivers = list(pool.map(lambda k: E.build(src, tmp / f"filters{k}", None if k is None else FILTER_EDITS[k][1:4]), [None, *range(len(FILTER_EDITS))]))
    ran, two = 0, {}
    for driver, edit in zip(drivers, [None, *FILTER_EDITS]):
        wanted = {n: x[-1] for n, x in usable.items()} if edit is None else edit[-1]
        cases, orders = [], []
        for n in wanted:
            posts, habits, without, _ = INPUTS[n]
            orders.append([x for x in names if x != without])
            cases.append(filter_case(orders[-1], posts, habits))
        for n, order, line in zip(wanted, orders, E.answers(driver, cases, tmp, "filters-" + (edit[0].replace(" ", "-") if edit else "original"))):
            on = [x for x, bit in zip(order, line.split("|")[0]) if bit == "1"]
            need(on == [x for x in ON if x in order], f"{n}: other filters are on: {on}")
            got = E.ids({"posts": INPUTS[n][0]}, line)
            need(got == wanted[n], f"{n}{', ' + edit[0] if edit else ''}: the compiled filters give {got}, and by hand it is {wanted[n]}")
            ran += 1
            if edit is None and n in ("the two posts", "the two posts, lookup failed"):
                two[n == "the two posts"] = got[0]
    print(f"filters: all 22 compiled from upstream, with the {len(ON)} on that are named here. {len(usable)} inputs and {len(FILTER_EDITS)} edits end as written by hand, in {ran} runs. The input with an age of 49 hours is not run",
          flush=True)
    return two


# ---------------------------------------------------------------- the compiled scorer and selector

def compiled_scores(tmp, files, gen, kept):
    """{setting: [(id, bits of the score, bits of the weighted score)]} for the posts that the compiled filters kept."""
    homes, rankers = tmp / "home", tmp / "ranker"
    homes.mkdir()
    rankers.mkdir()
    P.CASE = T.ranker_case(files)
    T.count_fallbacks()
    with ThreadPoolExecutor(2) as pool:
        home, ranker = [x.result() for x in [pool.submit(Q.rust_crates, homes, files), pool.submit(P.base_program, rankers, files)]]
        home, ranker = [x.result() for x in [pool.submit(Q.program, homes, home, files, "original", None), pool.submit(P.program, rankers, ranker, files, P.embedded(), "original", None)]]
    posts = {k: for_scorer(kept[k[0]], k[0]) for k in CHAIN}
    cases = [gen.quoting(posts[k], {DEDUP: str(int(k[1])), DEBIAS: str(int(k[2]))}, False, k[3]) for k in CHAIN]
    _, merged, answers, requests, *_ = C.around(tmp, "chain", home, ranker, cases)
    out = {}
    for k, line, answer, sent in zip(CHAIN, merged, answers, requests):
        need(sent is not None and not T.fallbacks(line), f"{k}: no request, or a fallback")
        need([r[0] for r in T.table(answer)] == [str(p[0]) for p in posts[k]], f"{k}: a row is missing")
        out[k] = [(p[0], *x) for p, x in zip(posts[k], T.posts_of(line))]
    return out


def selector_programs(tmp, upstream):
    base = tmp / "crates"
    base.mkdir()
    Top.rustc(base, "xai_stats_macro", Top.ATTRIBUTES, "--crate-type", "proc-macro")
    for name, text in Top.CRATES.items():
        Top.rustc(base, name, text, "--crate-type", "rlib", "-L", base, *(x for n in ["xai_stats_macro", *(["calls"] if name != "calls" else [])] for x in ["--extern", n]))
    return [Top.build_rust(upstream, base, tmp / name, edit) for name, edit in (("selector", None), ("selector-edit", SELECTOR_EDIT))]


def compiled_select(driver, lists):
    """The selected posts and the others, as (id, bits of the score), for lists of (id, bits)."""
    items = [(Top.request(), [Top.post(i, S.flt(b)) for i, b in rows]) for rows in lists]
    out = []
    for rows, line in zip(lists, Top.results(driver, Top.encode(items), len(items))):
        need(line != "panic", "the compiled selector panics")
        out.append(tuple([(rows[int(x.split(":")[0])][0], x.split(":")[1]) for x in part.split()] for part in line.split("|")[:2]))
    return out


# Runs the definitions of the theorems. It prints for each setting what is selected and left out, and the same with the 49 others beside the two posts.
RUNNER = """import QuotePipeline
open QuotePipelineProof Bridge.Machine
open LocalValueProof.Witness (pow outside)
open OutcomeProof (Outside Built Past)
def show' (v : Bridge.Val Float) : String :=
  let one := fun p => s!"{idOf p}:{((scoreIn p).map Float.toBits).getD 0}"
  " ".intercalate ((listIn "selected" v).map one) ++ "|" ++ " ".intercalate ((listIn "non_selected" v).map one)
def out (r : OutcomeProof.Out Float (Bridge.Val Float)) : String := match r with
  | .ok v _ => show' v
  | .panic _ => "panic"
  | .never _ => "never"
  | .stuck w => "stuck: " ++ w
def crowdRun (O : Outside Float) (found : Bool) (q : OutcomeProof.Req Float) (b : Built) : OutcomeProof.M Float (Bridge.Val Float) := fun t =>
  match before found q.enc with
  | none => .stuck "before the scorer"
  | some vs => match OutcomeProof.stageFn O (OutcomeProof.scoreFn O) (OutcomeProof.updateFn O OutcomeProof.Src.update) b.enc q.enc .unit vs t with
    | .ok (.list ws) t' => selector 512 [SelectorProof.me, q.enc, .list (ws ++ ((List.range 49).map filler).map seat.enc), Bridge.ctorV selectorStage] t'
    | _ => .stuck "the scorer"
def main : IO Unit := do
  let b : Built := ⟨false, false⟩
  for config in [true, false] do
    let O := if config then ContentRoundTripProof.Live (f64 pow) RoundTripProof.configured outside RequestPathProof.named RoundTripProof.plainMarks
      else RoundTripProof.World (f64 pow) unconfigured outside RequestPathProof.named RoundTripProof.plainMarks
    for found in [true, false] do
      for dedup in [true, false] do
        for debias in [true, false] do
          let q := query dedup debias
          IO.println (out (journey O 512 found q b .unit {}) ++ "#" ++ out (crowdRun O found q b {}))
"""


def compare(tmp, lean, env, upstream, files, gen, numbers):
    kept = compare_filters(tmp, upstream)
    with ThreadPoolExecutor(3) as pool:
        jobs = [pool.submit(compiled_scores, tmp, files, gen, kept), pool.submit(selector_programs, tmp, upstream)]
        (lean / "Journey.lean").write_text(RUNNER)
        jobs.append(pool.submit(S.run, ["lean", "--run", "Journey.lean"], lean, env))
        scores, (driver, edited), said = [j.result() for j in jobs]
    low = S.bits(LOW)
    pairs = [[(i, s) for i, s, _ in scores[k]] for k in CHAIN]
    crowds = [rows + [(i, low) for i in FILLERS] for rows in pairs]
    alone, beside_others, without = compiled_select(driver, pairs), compiled_select(driver, crowds), compiled_select(edited, pairs)
    said = said.splitlines()
    need(len(said) == len(CHAIN), f"Lean printed {len(said)} lines")
    show = lambda r: "|".join(" ".join(f"{i}:{b}" for i, b in part) for part in r)
    for k, line, a, c, e in zip(CHAIN, said, alone, beside_others, without):
        order, zero = CHAIN[k]
        need(line == f"{show(a)}#{show(c)}", f"{k}: Lean and the compiled programs differ\nLean {line}\nRust {show(a)}#{show(c)}")
        for got, want in zip((a, c), chained(numbers, k)):
            need(all([i for i, _ in x] == [i for i, _ in y] and F.close([b for _, b in x], [s for _, s in y]) for x, y in zip(got, want)), f"{k}: the compiled programs end with {got}, and the model with {want}")
        need([i for i, _ in a[0]] == order and not a[1] and [i for i, _ in c[1]] == [2 if zero else 51], f"{k}: the compiled programs do not end as written by hand")
        need([i for i, _ in e[0]] == ([1] if zero else order), f"{k}: the edited selector selects {e[0]}")
    zeros = sum(z for _, z in CHAIN.values())
    print(f"chain: in {len(CHAIN)} settings the compiled filters, scorer and selector, one after the other, select the same posts as `journey` in Lean, in the same order and with the same bits. Lean got no result of rustc. In "
          f"{zeros} settings post 2 has the score 0 and is still selected. With 49 others beside it it is left out in those, and in no other", flush=True)
    print(f"edit: a selector that takes no post with 0 leaves post 2 out in {zeros} settings and changes no other", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args.add_argument("--text", action="store_true")
    args = args.parse_args()
    start, upstream = time.time(), args.upstream.resolve()
    files, items = C.pinned(upstream)
    check_text(upstream, files, items)
    check_claims(files, upstream)
    texts = lean_modules()
    numbers = F.constants(files)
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
        Q.AUDIT = P.patched(I.AUDIT, ("import ScoringInputs", "import QuotePipeline"), ("`ScoringInputs)", "`QuotePipeline)"), ("`ScoringInputProof)", "`QuotePipelineProof)"))
        Q.build(lean, env, texts, args.built and args.built.resolve())
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare, tmp, lean, {**env, "LEAN_NUM_THREADS": "1"}, upstream, files, C.Gen(files), numbers), pool.submit(Q.replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
