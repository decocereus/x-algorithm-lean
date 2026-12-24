#!/usr/bin/env python3
"""Run the four requests of ReplyFeed through X's compiled Rust, and compare each step with the runs in Lean.

    python3 -B checks/ReplyFeed.py UPSTREAM_ROOT [--built DIR]
    python3 -B checks/ReplyFeed.py --rust-only UPSTREAM_ROOT

Needs rustc on PATH, and without `--rust-only` also lean, plus the Python standard library. `--rust-only` neither reads nor compiles ReplyFeed.lean or ReplyFeedProof. Without it the Rust runs first and is
printed, so its results are there even if Lean then fails. `--built DIR` takes compiled modules from DIR if each has the same source text there and is newer than it and its imports.

A request is seven made-up posts, one like for each original post, and `exclude_videos`. 3 is a reply to 1. The programs are those of other checks, over the pinned files:
1. The 22 early filters, in upstream's `run_filters`, each asked by its own `enable`. Also with the first 1, 2, ... of them, which tells which filter removes a post.
2. `PhoenixScorer`, in upstream's `score` of the pipeline, on the posts that are left.
3. `VMRanker::score` and `update` with the value model, on the likes that `PhoenixScorer` wrote. Its request goes to the compiled gRPC method of the ranker, on a server without a config, and `score` runs again
   with that answer. Every post must have a row, and a fallback is an error.
4. `TopKScoreSelector`, the late filters, each asked by its own `enable`, and the cut, on the scores that `VMRanker` wrote.
One value in Python is `exclude_videos` of both programs with filters. A result goes to the next program as it is, with all bits of a number. **This is a chain of four programs that Python joins, and not
one compiled `execute_stages`.**

Every step is compared with results written here by hand, and the scores with a second model in Python. Lean gets nothing of that and nothing of rustc: it runs `report` and `trips` of the theorems, and
prints its inputs too. Those must be the inputs here, and its steps must be those of rustc, bit for bit.

Two more requests have videos, with the setting off and on. Four edits of the Rust must change what is written here for them.

notes/ReplyFeedRust.md lists the stand-ins and what is not run. Agreement on these requests is no proof about others, and says nothing about the reach of a post.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import shutil
import sys
import time

sys.dont_write_bytecode = True
import ActivePhoenix as AP
import ContentRoundTrip as C
import EarlySelection as E
import FreshQuotes as F
import LateSelection as Late
from ContentRoundTrip import I, P, Q, S, T, need

ROOT = Path(__file__).resolve().parent.parent
Attach, Five, Filters = AP.Attach, AP.Five, E.Filters
# Files that are compiled here and that the other checks compile without a digest, or pin only for another program.
DIGESTS = {
    "candidate-pipeline/scorer.rs": "73b338f21634d09cc0247a788ffe96d675e1a385921eb6a8dbcb4961ac17e7a6",
    "candidate-pipeline/selector.rs": "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "candidate-pipeline/util.rs": "8f61c5ea4f3807b8b70e74a022fb36c4037989a9959ddd498ddf32d50a49435f",
    "home-mixer/scorers/immersive_video_scorer.rs": "d4725cb7365bfc9cce3b09ecc8e5f7ab0adbb270028b15aaed84382e030fc2af",
    "home-mixer/scorers/vm_ranker.rs": "bbe55d2ef59fa7c6e4f18f2c3870dd7ee45900a57bcbe8e3e6636cc6fdc12359",
    "home-mixer/scorers/author_cold_start.rs": "3fc9d0fcf3c5636a175e8b3ab3196dc869e46808e9da898add0de4038e6f698a",
    "home-mixer/scorers/page_decode_rerank_scorer.rs": "a26bc847b390c4847a1a66a5858ca22c6985f5ea75c8f13d603a1ccb554b131f",
    "home-mixer/scorers/page_rl_exploration_scorer.rs": "08834e003dfc17164ec8418eaa8853bcd2f9aabe8bb07c158fb46d68cb1f6bc8",
    "home-mixer/selectors/top_k_score_selector.rs": "fa94e7289bb2ef56ac6b420dc3f560b914132949e94f5529e14bec4beddfd98a",
    "home-mixer/sources/sid_source.rs": "f7f8054e9fdc77c5b96c19692e32a938e9fc52880dd4ed19818b98f0c48c6a0d",
}

# ---------------------------------------------------------------- the requests, and their results by hand

VIEWER, FOLLOWERS, TIME, BUDGET, COLD = 9, 120, 1000, 2800, "EnableViewerColdStart"
THUNDER, PHOENIX = 0, 1   # Places of ForYouInNetwork and ForYouPhoenixRetrieval in `SERVED` of checks/Filters.py.


def post(id, author, near=True, source=THUNDER, **more):
    """`hide`: the visibility service drops it. `above`: an ancestor has a video."""
    return {"id": id, "author": author, "near": near, "source": source, "repost": None, "reply": None, "ancestors": [], "hide": False, "video": False, "above": None, **more}


POSTS = [post(2, 12, repost=900), post(1, 11), post(30, 13, repost=900), post(3, 16, reply=1, ancestors=[1]),
         post(1, 11, source=PHOENIX), post(5, 15, False, PHOENIX, repost=800), post(4, 14, False, PHOENIX, hide=True)]
FILMED = [{**p, "video": p["id"] == 2, "above": True if p["id"] == 3 else None} for p in POSTS]   # The repost 2 has a video, and so has an ancestor of the reply 3.
LIKES = {1: 0.25, 900: 0.125, 3: 0.0625, 4: 0.5}   # By the id of the original post.


def request(likes=(), no_videos=False, posts=POSTS):
    return {"posts": posts, "likes": {**LIKES, **dict(likes)}, "no_videos": no_videos}


CASES = {"parentAhead": request(), "replyMore": request({3: 0.375}), "parentLess": request({1: 0.03125}), "withoutVideos": request(no_videos=True)}
MORE = {"videos": request({3: 0.375}, posts=FILMED), "videos, excluded": request({3: 0.375}, True, FILMED)}

ON = ["DropDuplicatesFilter", "CoreDataHydrationFilter", "AgeFilter", "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter",
      "PreviouslySeenPostsFilter", "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter", "AuthorSocialgraphFilter", "FairShareRankingFilter"]
ON_WITHOUT = ON[:-1] + ["VideoFilter", ON[-1]]
SCORERS = ["PhoenixScorer", "VMRanker"]
# What the early filters remove: the second copy of 1, then the repost from outside the network, then the second repost of 900.
GONE = {"DropDuplicatesFilter": [1], "OONRetweetReplyFilter": [5], "RetweetDeduplicationFilter": [30]}


def hand(chosen, late, response, removed, on=ON, gone=GONE, kept=(2, 1, 3, 4)):
    """The filters that are on, what each removes, what is left for the scorers, the order of the selector, how many posts each late filter keeps and removes, the response, and all that was removed."""
    return {"on": on, "gone": gone, "kept": list(kept), "chosen": chosen, "late": late, "response": response, "removed": removed}


THREE = [("VFFilter", 3, 1), ("AncillaryVFFilter", 3, 0), ("DedupConversationFilter", 2, 1)]
HAND = {
    "parentAhead": hand([4, 1, 2, 3], THREE, [1, 2], [1, 5, 30, 4, 3]),
    "replyMore": hand([4, 3, 1, 2], THREE, [3, 2], [1, 5, 30, 4, 1]),
    "parentLess": hand([4, 2, 3, 1], THREE, [2, 3], [1, 5, 30, 4, 1]),
    "withoutVideos": hand([4, 1, 2, 3], [*THREE[:2], ("AncestorVideoFilter", 3, 0), THREE[2]], [1, 2], [1, 5, 30, 4, 3], ON_WITHOUT),
    "videos": hand([4, 3, 1, 2], THREE, [3, 2], [1, 5, 30, 4, 1]),
    # `VideoFilter` removes 2, and `AncestorVideoFilter` removes 3. So the parent stays, although the reply has the better score.
    "videos, excluded": hand([4, 3, 1], [("VFFilter", 2, 1), ("AncillaryVFFilter", 2, 0), ("AncestorVideoFilter", 1, 1), ("DedupConversationFilter", 1, 0)], [1], [1, 5, 30, 2, 4, 3], ON_WITHOUT,
                             {**GONE, "VideoFilter": [2]}, (1, 3, 4)),
}
CONVERSATION, OWN_ID, LOSES, NO_ROW = "DedupConversationFilter keeps the lower score", "PhoenixScorer looks a repost up by its own id", "VMRanker::update loses the score", "the ranker drops its last row"
# The response and the removed posts after an edit.
EDITED = {
    CONVERSATION: {"parentAhead": ([3, 2], [1, 5, 30, 4, 1]), "replyMore": ([1, 2], [1, 5, 30, 4, 3]), "parentLess": ([2, 1], [1, 5, 30, 4, 3]), "withoutVideos": ([3, 2], [1, 5, 30, 4, 1])},
    # 2 has no like then, and comes last.
    OWN_ID: {"parentAhead": ([1, 2], [1, 5, 30, 4, 3]), "replyMore": ([3, 2], [1, 5, 30, 4, 1]), "parentLess": ([3, 2], [1, 5, 30, 4, 1]), "withoutVideos": ([1, 2], [1, 5, 30, 4, 3])},
}


# ---------------------------------------------------------------- the programs

def scorer_main(files):
    """The program of checks/ActivePhoenix.py. Its `PhoenixScores` has a field `other` for the scores that no scorer names. Here that field is `favorite_score`."""
    return P.patched(AP.scorer_main(files), ("pub other: Option<f64>", "pub favorite_score: Option<f64>"), ("o(s.other, bits)", "o(s.favorite_score, bits)"),
                     ("other: r.opt(Read::f)", "favorite_score: r.opt(Read::f)"))


def same_age():
    """The stand-in clock of checks/Filters.py makes the age of a post from its id, and 5 and 30 would be too old or from the future. Here every post is one hour old."""
    Filters.STUBS["xai_candidate_pipeline"] = P.patched(Filters.STUBS["xai_candidate_pipeline"], ("match id % 8 {", "match id % 1 {"))


def with_update():
    """The driver of `VMRanker::score` also gives each result to upstream's `update`, and prints the post after it."""
    Q.MAIN = P.patched(Q.MAIN, ('format!("ok {} {}", out.len(), out.iter()', 'let head = format!("ok {} {}", out.len(), out.iter()'),
        ('c.top_heads.len().to_string()].join(" ")).collect::<Vec<_>>().join(" ")) } };', """c.top_heads.len().to_string()].join(" ")).collect::<Vec<_>>().join(" "));
    let after: Vec<String> = posts.iter_mut().zip(out).map(|(p, s)| { ranker.update(p, s); [p.tweet_id.to_string(), p.phoenix_scores.favorite_score.show(), p.score.show()].join(" ") }).collect();
    head + " updated " + &after.join(" ") } };"""))


class Programs:
    def __init__(self, up, tmp, src, files, items):
        self.names, self.gen = Filters.boxed(src[E.PIPELINE], "filters"), C.Gen(files)
        need(len(self.names) == 22 and [n for n in self.names if n in ON_WITHOUT] == ON_WITHOUT, f"the constructor lists other filters: {self.names}")
        same_age()
        P.CASE = T.ranker_case(files)
        T.count_fallbacks()
        with_update()

        def scorers():
            texts = AP.texts(up)
            Five.main_rs, base = scorer_main, Five.stubs(tmp / "scorer-crates")
            own = AP.cut_line(texts, Attach.PHOENIX, AP.LOOKUP, AP.LOOKUP.replace("c.get_original_tweet_id()", "c.tweet_id"))
            return Five.build(base, tmp / "scorers", texts), Five.build(base, tmp / "scorers-own", own)

        def home():
            (tmp / "home").mkdir()
            libs = Q.rust_crates(tmp / "home", files)
            return [Q.program(tmp / "home", libs, files, name, edit) for name, edit in (("original", None), ("loses", (Q.RANKER, "        candidate.score = scored.score;\n", "")))]

        def ranker():
            (tmp / "ranker").mkdir()
            libs = P.base_program(tmp / "ranker", files)
            _, item, old, new = next(e for e in C.EDITS if e[0] == C.DROP)
            path, text = items[item]
            return [P.program(tmp / "ranker", libs, files, P.embedded(), name, edit) for name, edit in (("original", None), ("drops", (path, text, P.patched(text, (old, new)))))]

        def late():
            crates = Late.libraries(tmp / "late-crates")
            edit = (Late.FILES["dedup_conversation_filter"], "score > *best_score", "score < *best_score")
            return Late.build(up, crates, tmp / "late"), Late.build(up, crates, tmp / "late-edit", edit)
        with ThreadPoolExecutor(3) as pool:
            jobs = [pool.submit(f) for f in (lambda: E.build(src, tmp / "early"), scorers, home, ranker, late)]
            early, *pairs = [j.result() for j in jobs]
        self.published = dict(zip(("scorers", "home", "ranker", "late"), (p[0] for p in pairs)), early=early)
        self.edits = {what: {**self.published, part: pair[1]} for what, part, pair in zip((OWN_ID, LOSES, NO_ROW, CONVERSATION), ("scorers", "home", "ranker", "late"), pairs)}


# ---------------------------------------------------------------- the chain

opt = lambda x: "-" if x is None else f"+ {x}"
flag = lambda b: str(b).lower()


def early_text(names, case):
    lines = ["\t".join(["post", *names]), f"q\tuser={VIEWER}\thasSequence=true\texcludeVideos={flag(case['no_videos'])}\tp.PhoenixScoresResultSize={BUDGET}"]
    for i, p in enumerate(case["posts"]):
        cells = {"text": f"#{i}", "id": p["id"], "author": p["author"], "inNetwork": flag(p["near"]), "served": p["source"], "sources": f";{p['source']}", "retweetOf": p["repost"], "replyTo": p["reply"],
                 "conversation": p["reply"], "ancestors": "".join(f";{a}" for a in p["ancestors"]) or None, "minVideoMs": 1000 if p["video"] else None}
        lines.append("\t".join(["c", *(f"{k}={v}" for k, v in cells.items() if v is not None)]))
    return "\n".join(lines)


def early(driver, names, cases, tmp, tag):
    """For each request the filters that are on, what each of them removes, and the places of the posts that are left."""
    counts = range(1, len(names) + 1)
    lines = iter(E.answers(driver, [early_text(names[:k], c) for c in cases.values() for k in counts], tmp, f"{tag}-early"))
    places, out = lambda xs: [int(x[1:].split(".")[0]) for x in xs], {}
    for name, case in cases.items():
        gone, before = {}, []
        for k in counts:
            on, kept, removed = E.parts(next(lines))
            kept, removed = places(kept), places(removed)
            need(removed[:len(before)] == before and sorted(kept + removed) == list(range(len(case["posts"]))), f"{name}: {names[k - 1]} loses a post or takes one back")
            if removed != before:
                gone[names[k - 1]] = [case["posts"][i]["id"] for i in removed[len(before):]]
            before = removed
        out[name] = {"on": [n for n, bit in zip(names, on, strict=True) if bit == "1"], "gone": gone, "left": [case["posts"][i] for i in kept], "removed": [case["posts"][i]["id"] for i in removed]}
    return out


def predict(driver, cases, left, tmp):
    """For each request the scorers that ran and the posts that each got, as (id, bits of the like, bits of the score). Only what `VMRanker` gets is used: its own answer in this program is that of a stand-in."""
    lines = [Five.request([Attach.post(p["id"], p["author"], p["repost"], p["reply"]) for p in left[n]], home=Attach.answer([(i, Attach.scores(other=x), None, None) for i, x in c["likes"].items()]))
             for n, c in cases.items()]
    said, out = Five.run([driver], tmp, "\n".join(lines) + "\n").splitlines(), {}
    need(len(said) == len(lines) and all(x.startswith("ok ") for x in said), f"the program with the scorers gives {said[:2]}")
    cell = lambda x: None if x == "-" else x
    for name, line in zip(cases, said):
        runs = []
        for entry, posts in Five.entered(line):
            who, *how = entry.split(".")
            if how[:1] == ["run"]:
                runs.append((AP.RUST_NAMES[who], [(int(p[0]), cell(p[1].split("/")[-1]), cell(p[Five.SCORE])) for p in posts]))
            elif how:
                need(how == ["update_all", "1" * len(posts)], f"{name}: {who} fails for a post")
        need(sum(c.startswith("predict:") for c in Five.split(line)[4]) == 1, f"{name}: Phoenix is not asked once")
        out[name] = runs
    return out


UNKNOWN = 0.0123456789   # Stands for a missing like until the line is made.


def ranker_line(gen, posts, likes, cold):
    """A line for `VMRanker::score`: `quoting` of checks/ContentRoundTrip.py with these posts and the viewer of the theorems. Every switch but the cold start of viewers has its published default."""
    line, *rest = gen.quoting([(p["id"], p["repost"], UNKNOWN if x is None else S.flt(x), {"author": p["author"], "out": not p["near"]}) for p, x in zip(posts, likes, strict=True)], {}, False, False)
    words, i = line.split(), 0
    for _ in Q.FLAGS:
        i += 2 if words[i] == "+" else 1
    line = " ".join(["-"] * len(Q.FLAGS) + words[i:])
    missing = f" + {S.bits(UNKNOWN)} "
    need(line.count(missing) == likes.count(None), "a like is lost")
    line = line.replace(missing, " - ")
    head = lambda p, reply, video: f" {p['id']} {p['author']} {opt(p['repost'])} + {int(p['near'])} {opt(reply)} - {opt(video)} "
    draws = f"0 0 1 0 1 {S.bits(0.5)} "
    return P.patched(line, *((head(p, None, None), head(p, p["reply"], 1000 if p["video"] else None)) for p in posts),
                     (" 7 1790000000000 0 0 0 0 0 0 - 1 3 - 5 0 1 ", f" {VIEWER} {TIME} 0 0 0 0 0 0 - 0 - 5 0 1 "),
                     (f" 0 0 0 0 - - {draws}", f" 0 0 0 1 {COLD} {gen.keys[COLD]} b {int(cold)} + {FOLLOWERS} - {draws}")), *rest


def rank(home, ranker, gen, cases, left, likes, tmp, tag):
    """For each request the rows that were asked for and that came back, the fallbacks, and the posts after `update`, as (id, like, score)."""
    lines = [ranker_line(gen, left[n], likes[n], cold) for cold in (False, True) for n in cases]
    failed, merged, answers, requests, *_ = T.around(tmp, tag, home, ranker, lines)
    out = []
    for before, line, answer, sent in zip(failed, merged, answers, requests):
        need(sent is not None, "VMRanker sends no request")
        asked, words = [(int(i), score) for i, _, score in T.rows_of(sent, gen.names)], iter(line.split(" updated ")[1].split())
        need([s for _, s in asked] == [s for s, _ in T.posts_of(before)], "the request has not the local scores")
        cell = lambda: next(words) if next(words) == "+" else None
        after = [(int(i), cell(), cell()) for i in words]
        rows = T.table(answer)
        need(all(weighted is None and not heads for *_, weighted, heads in rows), "a ranker without a config has weighted scores or heads")
        out.append({"asked": asked, "answered": [(int(i), score) for i, score, *_ in rows], "fallbacks": T.fallbacks(line), "after": after})
    off, on = out[:len(cases)], out[len(cases):]
    need(off == on, f"the published value of {COLD} changes a score")
    return dict(zip(cases, off))


def finish(driver, cases, left, after):
    """For each request the order of the selector, how many posts each late filter keeps and removes, the response, and what is removed."""
    items = [(Late.request(no_videos=c["no_videos"]), [Late.post(p["id"], None if score is None else S.flt(score), retweet=p["repost"], reply=p["reply"], ancestors=p["ancestors"], author=p["author"],
                                                                 action="Drop" if p["hide"] else "-", above=p["above"]) for p, (_, _, score) in zip(left[n], after[n], strict=True)]) for n, c in cases.items()]
    out = {}
    for name, item, line in zip(cases, items, Late.Top.results(driver, Late.encode(items), len(items)), strict=True):
        need(line != "panic", f"{name}: the program with the late filters panics")
        chosen, others, _, removed, _ = Late.ids(item, line)
        parts = line.split("|")
        counts = re.findall(r"(\w+Filter)\.run (kept|removed) (\d+)", parts[2])
        need([k for _, k, _ in counts] == ["kept", "removed"] * (len(counts) // 2) and not others, f"{name}: other counts, or a post without a place: {line}")
        end = [x.split(":") for x in parts[5].split()]
        response = [after[name][int(i)] for i, *_ in end]
        need([(None if s == "-" else s) for _, s, _ in end] == [s for *_, s in response], f"{name}: a late filter changes a score")
        out[name] = {"chosen": chosen, "late": [(a, int(x), int(y)) for (a, _, x), (_, _, y) in zip(counts[::2], counts[1::2])], "response": response, "removed": removed}
    return out


def chain(programs, names, gen, cases, tmp, tag):
    first = early(programs["early"], names, cases, tmp, tag)
    left = {n: r["left"] for n, r in first.items()}
    runs = predict(programs["scorers"], cases, left, tmp)
    for n in cases:
        need([w for w, _ in runs[n]] == SCORERS and all([i for i, *_ in posts] == [p["id"] for p in left[n]] for _, posts in runs[n]), f"{n}: other scorers ran, or on other posts: {runs[n]}")
    ranked = rank(programs["home"], programs["ranker"], gen, cases, left, {n: [x for _, x, _ in runs[n][1][1]] for n in cases}, tmp, tag)
    last = finish(programs["late"], cases, left, {n: r["after"] for n, r in ranked.items()})
    return {n: {"on": first[n]["on"], "gone": first[n]["gone"], "kept": [p["id"] for p in left[n]], "runs": runs[n], **ranked[n], **last[n], "removed": first[n]["removed"] + last[n]["removed"]} for n in cases}


# ---------------------------------------------------------------- what must come out

ids = lambda posts: [p[0] for p in posts]


def check_run(name, case, got, numbers):
    want = HAND[name]
    for key, value in want.items():
        found = ids(got[key]) if key == "response" else got[key]
        need(found == value, f"{name}: in compiled Rust `{key}` is {found}, and by hand it is {value}")
    original = {p["id"]: p["repost"] or p["id"] for p in case["posts"]}
    likes = [(i, S.bits(case["likes"][original[i]])) for i in want["kept"]]
    need(got["runs"] == [("PhoenixScorer", [(i, None, None) for i, _ in likes]), ("VMRanker", [(i, x, None) for i, x in likes])], f"{name}: the scorers got {got['runs']}")
    need([p[:2] for p in got["after"]] == likes, f"{name}: VMRanker::update changes an id or a like")
    # A row for each post, in order, with the score that was sent, and that is the score of the post in the end.
    need(got["asked"] == got["answered"] == [(i, s) for i, _, s in got["after"]] and ids(got["asked"]) == want["kept"] and got["fallbacks"] == [], f"{name}: a row is missing or has another score: {got}")
    weight, _, offset = numbers
    need(F.close([s for _, s in got["asked"]], [weight * case["likes"][original[i]] + offset for i in want["kept"]]), f"{name}: other scores than those of the model: {got['asked']}")


def check_inputs():
    """The controls differ from the first request in what they say, and in nothing else."""
    first = CASES["parentAhead"]
    changed = lambda c: ([i for i in LIKES if c["likes"][i] != first["likes"][i]], c["no_videos"], c["posts"] == first["posts"])
    need({n: changed(c) for n, c in CASES.items()} == {"parentAhead": ([], False, True), "replyMore": ([3], False, True), "parentLess": ([1], False, True), "withoutVideos": ([], True, True)},
         "a control changes something else")


def check_edits(programs, plain, numbers, tmp):
    run = lambda what: chain(programs.edits[what], programs.names, programs.gen, CASES, tmp, f"edit{list(programs.edits).index(what)}")
    end = lambda r: (ids(r["response"]), r["removed"])
    for what, hands in EDITED.items():
        got = {n: end(r) for n, r in run(what).items()}
        need(got == hands, f"{what}: compiled Rust gives {got}, and by hand it is {hands}")
        need(any(got[n] != end(plain[n]) for n in CASES), f"{what}: this changes nothing")
        print(f"edit: {what}. Responses: " + ", ".join(f"{n} {r}" for n, (r, _) in got.items()), flush=True)
    lost = run(LOSES)
    need(all(s is None for r in lost.values() for *_, s in r["after"]) and len({str(end(lost[n])) for n in ("parentAhead", "replyMore", "parentLess")}) == 1, f"{LOSES}: the likes still decide")
    print(f"edit: {LOSES}. Then the three requests with other likes have one response, {end(lost['parentAhead'])[0]}", flush=True)
    short = run(NO_ROW)
    need(all(r["answered"] == plain[n]["answered"][:-1] and r["fallbacks"] == [["missing_candidate", "1"]] for n, r in short.items()), f"{NO_ROW}: no fallback is counted")
    need(all(r["after"] == plain[n]["after"] for n, r in short.items()), f"{NO_ROW}: a post has another score")
    print(f"edit: {NO_ROW}. Each request counts one fallback, and the post keeps its local score. So the responses alone would not show it", flush=True)


def check_rust(up, src, files, items, tmp):
    numbers = F.constants(files)
    programs = Programs(up, tmp, src, files, items)
    print("rust: the four programs are compiled from upstream, and one edited copy of each of four files", flush=True)
    cases = {**CASES, **MORE}
    got = chain(programs.published, programs.names, programs.gen, cases, tmp, "published")
    for name, case in cases.items():
        check_run(name, case, got[name], numbers)
        r, number = got[name], lambda b: round(S.flt(b), 6)
        print(f"rust: {name}: filters keep {r['kept']}, scores {[number(s) for *_, s in r['after']]}, selector {r['chosen']}, response {ids(r['response'])}, removed {r['removed']}", flush=True)
    ends = {n: ids(got[n]["response"]) for n in cases}
    need(ends["replyMore"] != ends["parentAhead"] != ends["parentLess"] and 3 not in ends["parentAhead"] and all(3 in ends[n] and 1 not in ends[n] for n in ("replyMore", "parentLess")), f"no like decides: {ends}")
    print("rust: every step is as written by hand. The ranker gives a row for each post, and no fallback is counted. Another like for the reply alone, or for its parent alone, changes which of the two is in "
          "the response of these requests. One `exclude_videos` puts both video filters on or off", flush=True)
    check_edits(programs, got, numbers, tmp)
    return {n: got[n] for n in CASES}


# ---------------------------------------------------------------- Lean

# It runs the definitions that the theorems are about, and prints their inputs, the switches, and each step.
RUNNER = """import ReplyFeed
open ReplyFeedProof
open WiringProof (phoenix)
namespace ReplyFeedCheck
def o {α : Type} [ToString α] : Option α → String
  | some x => toString x
  | none => "-"
def words (xs : List String) : String := " ".intercalate xs
def row (r : ActivePhoenixProof.Examples.Row) : String :=
  "/".intercalate [toString r.id, o r.repost, o r.reply, ",".intercalate (r.ancestors.map toString), toString r.author, o r.network, toString r.hide]
def seen (s : ReplyFeedProof.Seen) : String := "/".intercalate [toString s.id, o s.like, o s.score]
def steps (r : ReplyFeedProof.Report) : List String :=
  r.calls.map (fun t => words ("call" :: t.who :: t.posts.map seen)) ++ [words ("response" :: r.response.map seen), words ("removed" :: r.removed.map toString)]
def rows (t : ReplyFeedProof.Trip) : List String :=
  [words ("asked" :: t.asked.map fun x => toString x.1 ++ "/" ++ o x.2), words ("answered" :: t.answered.map fun x => toString x.1 ++ "/" ++ toString x.2), "fallbacks " ++ toString t.fallbacks]
def lines (name : String) (c : ReplyFeedProof.Case) : List String :=
  ["case " ++ name, "exclude_videos " ++ toString c.noVideos, words ("followed" :: c.followed.map row), words ("retrieved" :: c.retrieved.map row),
    words ("likes" :: c.likes.map fun l => toString l.1 ++ "/" ++ toString l.2.toBits),
    words ("early" :: onIn phoenix.filters c.query), words ("scorers" :: onIn phoenix.scorers c.query), words ("late" :: onIn phoenix.postFilters c.query)] ++
  (match ReplyFeedProof.report c with
    | some r => steps r
    | none => ["no report"]) ++
  (match ReplyFeedProof.trips c with
    | some [some t] => rows t
    | _ => ["not one call to the ranker"])
end ReplyFeedCheck
def main : IO Unit := do
  for (name, c) in [CASES] do
    for l in ReplyFeedCheck.lines name c do IO.println l
"""


def expected(name, case, got):
    """What Lean must print, from the inputs here and the steps of rustc."""
    o = lambda x: "-" if x is None else str(x)
    row = lambda p: "/".join([str(p["id"]), o(p["repost"]), o(p["reply"]), ",".join(map(str, p["ancestors"])), str(p["author"]), flag(p["near"]), flag(p["hide"])])
    seen = lambda posts: ["/".join(map(o, p)) for p in posts]
    calls = [*got["runs"], ("TopKScoreSelector", got["after"])]
    lines = [["case", name], ["exclude_videos", flag(case["no_videos"])], *([word, *(row(p) for p in case["posts"] if p["source"] == source)] for word, source in (("followed", THUNDER), ("retrieved", PHOENIX))),
             ["likes", *(f"{i}/{S.bits(x)}" for i, x in case["likes"].items())], ["early", *got["on"]], ["scorers", *(w for w, _ in got["runs"])], ["late", *(n for n, *_ in got["late"])],
             *(["call", who, *seen(posts)] for who, posts in calls), ["response", *seen(got["response"])], ["removed", *map(str, got["removed"])],
             ["asked", *seen(got["asked"])], ["answered", *seen(got["answered"])], ["fallbacks", str(len(got["fallbacks"]))]]
    return [" ".join(x) for x in lines]


def lean_modules():
    own = ["ReplyFeed"] + ["ReplyFeedProof." + p.stem for p in sorted((ROOT / "ReplyFeedProof").glob("*.lean"))]
    texts, todo = {}, ["ReplyFeed"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^(?:public )?import (\S+)", texts[name], re.M)
    for name in own:
        need(name in texts, f"{name} is missing or not imported")
        need(not re.search(I.FORBIDDEN, re.sub(r"/-.*?-/|--[^\n]*", "", texts[name], flags=re.S)), f"{name} uses a construct this check forbids")
    return own, texts


def check_lean(got, built, tmp):
    own, texts = lean_modules()
    lean = tmp / "lean"
    lean.mkdir()
    env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
    Q.OWN, Q.WORKERS = own, 1   # One module after the other.
    Q.AUDIT = P.patched(I.AUDIT, ("import ScoringInputs", "import ReplyFeed"), ("`ScoringInputs)", "`ReplyFeed)"), ("`ScoringInputProof)", "`ReplyFeedProof)"))
    Q.build(lean, env, texts, built)
    (lean / "ReplyFeedRun.lean").write_text(P.patched(RUNNER, ("[CASES]", "[" + ", ".join(f'("{n}", ReplyFeedProof.{n})' for n in CASES) + "]")))
    said = S.run(["lean", "--run", "ReplyFeedRun.lean"], lean, env).splitlines()
    want = [x for n, c in CASES.items() for x in expected(n, c, got[n])]
    where = "?"
    for a, b in zip(said, want):
        where = b if b.startswith("case ") else where
        need(a == b, f"{where}: Lean and compiled Rust differ\nLean {a}\nRust {b}")
    need(len(said) == len(want), f"Lean prints {len(said)} lines and not {len(want)}")
    print(f"lean: the {len(CASES)} requests of ReplyFeedProof are the ones here. The same filters and scorers are on. The posts that both scorers and the selector get, the rows of the ranker, the response and the "
          "removed posts are those of the compiled programs, in the same order and with the same bits. Lean got no result of rustc", flush=True)


# ---------------------------------------------------------------- everything together

def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--rust-only", action="store_true")
    args.add_argument("--built", type=Path)
    args = args.parse_args()
    need(not (args.rust_only and args.built), "--built is for Lean, and --rust-only runs none")
    for tool in ["rustc"] if args.rust_only else ["rustc", "lean"]:
        need(shutil.which(tool), f"{tool} is not on PATH")
    start, up = time.time(), args.upstream.resolve()
    for path, digest in DIGESTS.items():
        need(sha256((up / path).read_bytes()).hexdigest() == digest, f"{path} is not the pinned file")
    src = E.load(up)
    files, items = C.pinned(up)
    check_inputs()
    with TemporaryDirectory(prefix="reply-feed-") as folder:
        tmp = Path(folder).resolve()
        got = check_rust(up, src, files, items, tmp)
        if args.rust_only:
            print(f"PASS for compiled Rust in {time.time() - start:.0f} s. **Lean did not run, and nothing of ReplyFeed was compared**")
            return
        check_lean(got, args.built and args.built.resolve(), tmp)
    print(f"PASS in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
