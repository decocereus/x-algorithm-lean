#!/usr/bin/env python3
"""Check FullPostFeed.lean and FullPostFeedProof/ against an upstream checkout. Text and Python only.

    python3 -B checks/FullPostFeed.py /path/to/x-algorithm

1. No text is new in these files. The texts that they reach must equal upstream, by the comparisons of checks/PhoenixSelection.py and OuterComposition.py. The lines that carry the posts from Phoenix to the first
   source of For You must be there: one run, its selected candidates, their `tweet_id`, one item for each post, and the two comparisons of the filter for a pushed post.
2. `request_to_run` must be about one call of a method, must assume exactly what is written in ASSUMED, and must end with `FromRun`. `Sound`, `Full` and `FromRun` must have the fields that are written here. No
   premise may speak of a finished run, of posts in the feed, or of different ids. The adapter must get the response of the run and no other list.
3. The feeds in the theorems must be what a small copy in Python gives for the posts, answers and scores in the Lean files of the cases.
4. Altered copies of the Lean and Rust files must fail in 1 to 3, each for its reason, and altered pipelines must give other feeds.

This needs neither Lean nor Rust, and it proves nothing. The proofs are compiled by VerifyAll.py. **No request is compared with compiled Rust here**, neither a whole one nor a part.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import OuterComposition  # noqa: E402
import PhoenixSelection  # noqa: E402
from PhoenixSelection import bare, binders, fail, once, original, pipeline, read, replaced, squash  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TOP = "FullPostFeed.lean"
SERVE, FEED, EXAMPLE, COPIES, PUSHED, CHANGED, SCORED, ANSWERS = (f"FullPostFeedProof/{n}.lean" for n in ("Server", "Feed", "Example", "Copies", "Pushed", "Changed", "Scored", "Answers"))
QUIET, ACTIVE = PhoenixSelection.CASES, "ActivePhoenixProof/Cases.lean"
SERVER, SOURCE, PUSH = "home-mixer/scored_posts_server.rs", "home-mixer/sources/scored_posts_source.rs", "home-mixer/filters/push_to_home_dedup_filter.rs"

# --- 1. Upstream ------------------------------------------------------------------

# The way of a post. Each text is in its file once, after the spaces are squashed.
WAY = {
    SERVER: ["self.phoenix_candidate_pipeline.execute_traced(query).await;",
             "let scored_posts = candidates_to_scored_posts( &pipeline_result.query, &pipeline_result.selected_candidates, );",
             "candidates .iter() .map(|candidate| { let screen_names = candidate.get_screen_names(); ScoredPost { tweet_id: candidate.tweet_id,",
             "retweeted_tweet_id: candidate.retweeted_tweet_id.unwrap_or(0),"],
    SOURCE: [".run_pipeline(query.clone())", "let posts = output.scored_posts.into_iter().map(|post| FeedItem { position: 0, item: Some(feed_item::Item::Post(post)), });"],
    PUSH: ["post.tweet_id != push_to_home_id && post.retweeted_tweet_id != push_to_home_id"],
}


def way_problems(up):
    return [f"{path} does not have once: {text}" for path, texts in WAY.items() for text in texts if squash(read(up / path)).count(text) != 1]


# --- 2. The statement -------------------------------------------------------------

ASSUMED = [
    "U : Rest A", "c : Full Q C A", "link : Links U s", "d : Sound c.stages s", "T : OuterComposition.FromTexts D W s", "e : Method", "n : Nat", "meta_ : Held A", "p : Option Entry.ProtoQuery",
    "os : List (String × String)",
    "done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t",
]
SAYS = ("(∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨ ∃ p' q₀ f t₀ t₁ t₂, Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ "
        "(tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀)")
# What is assumed of For You.
SOUND = {
    "outer": "∀ h, Conditioned (s.outer h).on (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h)",
    "outerSorts": "∀ h, (forYou.crew (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped).Sorts",
    "join": "∀ h, KeepsOrder (s.outerRun h).fetches.join fun v r => ∀ q, v = sourceCall q scoredPosts → ∃ u, SourceGives P s (h ++ u) q r",
}
# A Phoenix on full posts. Only `sorts` is a condition.
FULL = {
    "flag": "History (Held A) Built → String → Q → Bool", "leaves": "History (Held A) Built → StageProof.Leaves Q C Built", "fetches": "History (Held A) Built → StageProof.Fetches Q C Built",
    "query": "History (Held A) Built → StageProof.Trace Q C Built → Built → HydrationProof.QueryComp Q", "part": "History (Held A) Built → StageProof.Trace Q C Built → Built → Hydration.Part Q C",
    "sched": "History (Held A) Built → StageProof.Trace Q C Built → HydrationProof.Sched Q C", "dropped": "History (Held A) Built → StageProof.Trace Q C Built → Bool",
    "sorts": "∀ h, (phoenix.crew (query h) (part h) (sched h) (dropped h)).Sorts",
    "enter": "History (Held A) Built → Query (Held A) → Q", "back": "Query (Held A) → Q → Query (Held A)", "read": "C → Entry.Candidate",
}
# What is said of the feed.
FROM_RUN = {
    "viewer": "q.userId ∉ Entry.testUsers",
    "ran": "∃ v t₀, c.run (Site.asked (h ++ v) q) q = .ok (StageProof.ResponseV r₀, []) t₀",
    "joined": "∃ u after rs items, t = u.map ServerProof.Event.stage ++ after ∧ WiringProof.Within [] u ((s.outerRun h).fetches.join ((OuterComposition.asked s h q).map (sourceCall q))) rs ∧ "
              "rs[0]? = some (some items) ∧ postsOf items = r₀.selected.map (c.post U s q r₀.query)",
    "fewer": "(tweets f.items).length ≤ r₀.selected.length",
    "count": "∀ i, (tweets f.items).count i ≤ (r₀.selected.map fun v => (c.read v).tweetId).count i",
    "posts": "∀ p, ((postsOf f.items).map OuterComposition.bare).count p ≤ (r₀.selected.map (c.post U s q r₀.query)).count p",
}
# Definitions that the statements rest on, each once in its file.
TEXTS = {
    SERVE: [
        # The run, and what the server gets of it.
        "StageProof.run (RunnerProof.composed (phoenix.leaves (c.flag h) (c.leaves h)) (phoenix.fetches (c.fetches h)) (phoenix.crew (c.query h) (c.part h) (c.sched h) (c.dropped h))) "
        "StageProof.Src.executeStages [.self, .query (c.enter h q)] []",
        "⟨c.back q r.query, r.retrieved.map c.put, r.filtered.map c.put, r.selected.map c.put, []⟩",
        "match c.run h q with | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s), (_, .arc (.query q'))], []) _ => .ok (Site.found {} (c.handed q ⟨q', r, f, s, []⟩)) [] "
        "| .ok _ _ => .stuck | .panic _ => .panic [] | .never _ => .never [] | .stuck => .stuck",
        "{ s.servers with stages := fun p => if p = .phoenix then P else s.servers.stages p }",
        "∃ r' t, ServerProof.run (outerWorld (servers P s) s.ads PathProof.Src.source 5) PathProof.Src.sourceRun [PathProof.self (servers P s), ServerProof.queryV q, .tag \"PipelineStage::Source\"] h = "
        ".ok (PathProof.replyV r', []) t ∧ r = r'.map (·.map s.item)",
    ],
    EXAMPLE: [
        "{ tweetId := idOf v, authorId := number \"author_id\" v, retweetedTweetId := optional \"retweeted_tweet_id\" v, brandSafetyVerdict := some 1 }",
        "(full c).run h q = ran_ c := rfl",
        "OuterComposition.assembled (fun _ => OuterComposition.Example.world around) (fun _ _ => OuterComposition.Example.clients around) 1000 (wire P (OuterComposition.Example.base around))",
        "OuterComposition.ends U .plain [] (ServerProof.run ((server P).server.world 6) Method.plain.text [(server P).server.server, ServerProof.requestV caller (some (message id)) (Method.plain.given [])] [])",
        "match answer P id with | .ok (v, _) _ => postsIn v | _ => none", "| .ok f t => .ok { f with selected := f.filtered } t",
    ],
    SCORED: ["(full c).run h q = ran_ c := rfl", "read := seen"],
}
# The feeds of the theorems: the file, the value of `posts`, and the feed.
FEEDS = {
    "copies": (COPIES, "posts (full copies).stages 0"), "1 pushed": (PUSHED, "posts (full copies).stages 1"), "900 pushed": (PUSHED, "posts (full copies).stages 900"),
    "nobody muted": (CHANGED, "posts (full heard).stages 0"), "all visible": (CHANGED, "posts (full visible).stages 0"), "removed posts": (CHANGED, "posts (removed (full copies).stages) 0"),
    "scored": (SCORED, "posts (full active).stages 0"), "Phoenix predicts more": (ANSWERS, "posts (full predictedMore).stages 0"), "the ranker gives less": (ANSWERS, "posts (full rankedLess).stages 0"),
}


def fields(text, name):
    """The fields of a structure, with their types."""
    found = re.findall(rf"^structure {re.escape(name)} .*? where\n(.*?)(?=^\S)", bare(text), re.M | re.S)
    if len(found) != 1:
        return {}
    parts = re.split(r"^  (\w+) :", found[0], flags=re.M)
    return {k: squash(v) for k, v in zip(parts[1::2], parts[2::2])}


def statement(text, name):
    """Without the longer names that the public file uses for the same things."""
    found = re.findall(rf"^theorem {name} (.*?) :=\s", bare(text), re.M | re.S)
    return squash(found[0]).replace("ForYou.Entry.", "Entry.").replace("PathProof.Got", "Got") if len(found) == 1 else ""


def statement_problems(root):
    top, serve, feed = (read(root / p) for p in (TOP, SERVE, FEED))
    said, problems = statement(top, "request_to_run"), []
    if not said:
        return ["request_to_run is not there once"]
    inner = statement(feed, "request_from_run")
    if (args := binders(said)) != binders(inner):
        problems.append("the public statement is not that of the proof")
    args, body = args
    if args != ASSUMED:
        problems.append("other assumptions about the request")
    if said.count("ServerProof.run ") != 1 or "StageProof.run" in said:
        problems.append("not one call of a method")
    if body != SAYS:
        problems.append("it does not end with FromRun")
    for name, text, wanted in (("Sound", serve, SOUND), ("Full", serve, FULL), ("FromRun", feed, FROM_RUN)):
        if fields(text, name) != wanted:
            problems.append(f"{name} has other fields")
    premises = " ".join([*args, *fields(serve, "Sound").values(), *fields(serve, "Full").values()])
    if re.search(r"Nodup|Pairwise|\.count\b|tweets|postsOf|ResponseV|FromRun|Traced|False", premises):
        problems.append("a premise speaks of the goal")
    case, _ = binders(statement(top, "request_to_case") or ":")
    if case != ["c : Case", "small : c.rows.length < 999", ASSUMED[0], *(a.replace("c.stages", "(full c).stages") for a in ASSUMED[2:])]:
        problems.append("other assumptions about the case")
    for path, texts in TEXTS.items():
        have = squash(bare(read(root / path)))
        problems += [f"{path} does not have once: {text}" for text in texts if have.count(text) != 1]
    for path in [root / TOP, *sorted((root / "FullPostFeedProof").glob("*.lean"))]:
        text = bare(read(path))
        if bad := re.findall(r"\b(sorry|admit|native_decide|unsafe|axiom|opaque|partial|implemented_by|extern|csimp)\b|linter\.|debug\.|warningAsError|autoImplicit", text):
            problems.append(f"{path.name} uses {bad}")
        if re.search(r"^\s*\w+_items?\s+\w+", text, re.M):
            problems.append(f"{path.name} embeds text")
        if re.search(r"^import PhoenixToFeed|\bBehind\b|\bMatches\b", text, re.M):
            problems.append(f"{path.name} compares two runs")
    return problems


# --- 3. The feeds -----------------------------------------------------------------

def numbers(text):
    return [int(x) for x in re.findall(r"\d+", text)]


def said_feeds(root):
    """What the theorems say, in the proof and in the public file. A feed that is not there, or not the same in both, is None."""
    top, out = squash(bare(read(root / TOP))), {}
    for name, (path, call) in FEEDS.items():
        inner = re.findall(re.escape(call) + r" = some \[([\d, ]*)\]", squash(bare(read(root / path))))
        outer = re.findall(re.escape(call.replace("(full", "(Scored.full") if path in (SCORED, ANSWERS) else call) + r" = some \[([\d, ]*)\]", top)
        # `copies` is also stated through `answer`, and there once more in each file.
        out[name] = numbers(inner[0]) if len(inner) == 1 and set(outer) == set(inner) else None
    return out


def scored_case(text):
    """The posts of `active`, its predictions and its ranked rows. The two controls replace one of these."""
    body = re.search(r"^def active : Case where\n  rows := \[(.*?)\]\n  predicted := \[(.*?)\]\n  ranked := \[(.*?)\]\n", text, re.M | re.S)
    pairs = lambda t: {int(a): float(b) for a, b in re.findall(r"\((\d+), ([\d.]+)\)", t)}
    rows = []
    for row in re.findall(r"\{(.*?)\}", body[1]):
        r = {"id": 0, "score": None, "repost": None, "author": 1, "network": None, "hide": False, "ancestors": []}
        for key, value in re.findall(r"(\w+) := (\[[^\]]*\]|[^,]+)", row):
            value = value.strip().removeprefix("some ")
            r[key] = numbers(value) if key == "ancestors" else {"true": True, "false": False}[value] if key in ("network", "hide") else int(value)
        rows.append(r)
    more = re.search(r"^def predictedMore : Case := \{ active with predicted := \[(.*?)\] \}$", text, re.M)
    less = re.search(r"^def rankedLess : Case := \{ active with ranked := \[(.*?)\] \}$", text, re.M)
    return rows, pairs(body[2]), pairs(body[3]), pairs(more[1]), pairs(less[1])


def scored_answer(rows, predicted, ranked, rank=True):
    """Phoenix goes by the original post. The ranker goes by the post, and without a row the prediction stays. The best post of a conversation is kept, and it is named by its first ancestor."""
    early = PhoenixSelection.cut(once(rows, lambda p: p["id"])[0], lambda p: not (p["network"] is False and p["repost"] is not None))[0]
    posts = [{**p, "score": (ranked if rank else {}).get(p["id"], predicted.get(original(p), 0.0))} for p in once(early, original)[0]]
    order = [p for p in sorted(posts, key=lambda p: p["score"], reverse=True)[:50] if not p["hide"]]
    return [p["id"] for p in once(order, lambda p: min(p["ancestors"], default=original(p)))[0]][:35]


def for_you(selected, rows, pushed):
    """The ordinary posts of the feed: the pushed post goes, and so does a repost of it. 0 is none."""
    reposts = {r["id"]: r["repost"] for r in rows}
    return [i for i in selected if not pushed or pushed not in (i, reposts[i])]


def feeds(root, muted=None, answer=pipeline, scored=scored_answer, last=for_you):
    rows, off = PhoenixSelection.rows_of(read(root / QUIET))
    seven, predicted, ranked, more, less = scored_case(read(root / ACTIVE))
    seen = [{**r, "hide": False} for r in rows]
    chosen, removed = answer(rows, off)
    return {"copies": last(chosen, rows, 0), "1 pushed": last(chosen, rows, 1), "900 pushed": last(chosen, rows, 900), "nobody muted": last(answer(rows, [])[0], rows, 0),
            "all visible": last(answer(seen, off)[0], rows, 0), "removed posts": last(removed, rows, 0), "scored": last(scored(seven, predicted, ranked), seven, 0),
            "Phoenix predicts more": last(scored(seven, more, ranked), seven, 0), "the ranker gives less": last(scored(seven, predicted, less), seven, 0)}


def feed_problems(root):
    said, found = said_feeds(root), feeds(root)
    return [f"the feed {name!r}: the theorem says {said[name]}, and Python gives {found[name]}" for name in FEEDS if said[name] != found[name]]


# --- 4. Controls ------------------------------------------------------------------

def test_pipelines():
    """Each altered pipeline must change the feeds that are named, and no other. Returns how many there were. `EARLY` and `late` are the filters of checks/PhoenixSelection.py."""
    early, right = PhoenixSelection.EARLY, feeds(ROOT)
    without = lambda *names: lambda rows, muted: pipeline(rows, muted, early=[n for n in early if n not in names], late=[n for n in ("visible", "conversations") if n not in names])
    quiet = {"copies", "1 pushed", "900 pushed", "nobody muted", "all visible"}
    wanted = [
        ("no filter for reposts from outside", {"answer": without("network")}, quiet | {"removed posts"}),
        ("no filter for muted authors", {"answer": without("graph")}, {"copies", "1 pushed", "900 pushed", "all visible", "removed posts"}),
        ("no visibility filter", {"answer": without("visible")}, {"copies", "1 pushed", "900 pushed", "nobody muted", "removed posts"}),
        # Three filters remove a second copy or a second repost. Without the first the second one takes its place, so the feed changes only when all are gone.
        ("no filter for copies", {"answer": without("duplicates")}, {"removed posts"}),
        ("no filter for copies and reposts", {"answer": without("duplicates", "reposts", "conversations")}, quiet | {"removed posts"}),
        ("no ranker", {"scored": lambda *a: scored_answer(*a, rank=False)}, {"scored", "the ranker gives less"}),
        ("no filter for a pushed post", {"last": lambda s, r, p: s}, {"1 pushed", "900 pushed"}),
        ("reposts of a pushed post stay", {"last": lambda s, r, p: [i for i in s if i != p]}, {"900 pushed"}),
        ("each post twice", {"last": lambda s, r, p: [i for i in for_you(s, r, p) for _ in (0, 1)]}, set(FEEDS)),
    ]
    for name, how, changed in wanted:
        now = feeds(ROOT, **how)
        if (found := {k for k in FEEDS if now[k] != right[k]}) != changed:
            fail(f"{name}: wanted other feeds for {sorted(changed)}, found {sorted(found)}")
    return len(wanted)


def test_files(up, tmp):
    """Every altered copy must be refused, for the reason given with it. Returns how many there were."""
    src, root = tmp / "upstream", tmp / "repo"
    for base, target, paths in ((up, src, WAY), (ROOT, root, [TOP, QUIET, ACTIVE])):
        for path in paths:
            (target / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(base / path, target / path)
    shutil.copytree(ROOT / "FullPostFeedProof", root / "FullPostFeedProof")
    every = lambda: way_problems(src) + statement_problems(root) + feed_problems(root)
    if problems := every():
        fail(problems[0])
    edits = [
        # Upstream: other candidates, another id, another run, posts in another order, a filter that forgets reposts.
        ("scored_posts_server.rs does not", src, SERVER, "        let scored_posts = candidates_to_scored_posts(\n            &pipeline_result.query,\n            &pipeline_result.selected_candidates,",
         "        let scored_posts = candidates_to_scored_posts(\n            &pipeline_result.query,\n            &pipeline_result.filtered_candidates,"),
        ("scored_posts_server.rs does not", src, SERVER, "tweet_id: candidate.tweet_id,", "tweet_id: candidate.retweeted_tweet_id.unwrap_or(candidate.tweet_id),"),
        ("scored_posts_server.rs does not", src, SERVER, "self.phoenix_candidate_pipeline.execute_traced(query).await;", "self.phoenix_candidate_pipeline.execute_traced(query.clone()).await;"),
        ("scored_posts_source.rs does not", src, SOURCE, "output.scored_posts.into_iter().map(", "output.scored_posts.into_iter().rev().map("),
        ("push_to_home_dedup_filter.rs does not", src, PUSH, " && post.retweeted_tweet_id != push_to_home_id", ""),
        # Premises that would give the goal away.
        *[("assumptions about the request", root, TOP, "(link : Links U s)\n    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (e : Method)",
           f"(link : Links U s)\n    (d : Sound c.stages s) ({more}) (T : OuterComposition.FromTexts D W s) (e : Method)")
          for more in ("ran : ∀ h q, ∃ r t, c.run h q = .ok (StageProof.ResponseV r, []) t", "no : False", "one : ∀ f : ServerProof.Feed (Held A), (tweets f.items).Nodup")],
        ("not that of the proof", root, FEED, "theorem request_from_run {D", "theorem request_from_run (no : False) {D"),
        ("assumptions about the case", root, TOP, "(small : c.rows.length < 999)", "(small : c.rows.length < 999) (once : (c.rows.map (·.id)).Nodup)"),
        ("Sound has other fields", root, SERVE, "  outerSorts : ∀ h, (forYou", "  ran : ∀ h q, ∃ r t, P q h = .ok r t\n  outerSorts : ∀ h, (forYou"),
        ("speaks of the goal", root, SERVE, "  outerSorts : ∀ h, (forYou", "  few : ∀ f : ServerProof.Feed X, (ServerProof.tweets f.items).length ≤ 35\n  outerSorts : ∀ h, (forYou"),
        ("Full has other fields", root, SERVE, "  read : C → Entry.Candidate\n", "  read : C → Entry.Candidate\n  apart : ∀ a b, (read a).tweetId = (read b).tweetId → a = b\n"),
        # An adapter that hands on another list, or a response without a run.
        ("Server.lean does not", root, SERVE, "r.filtered.map c.put, r.selected.map c.put, []⟩", "r.filtered.map c.put, r.retrieved.map c.put, []⟩"),
        ("Server.lean does not", root, SERVE, "  | .panic _ => .panic []\n  | .never _ => .never []\n  | .stuck => .stuck\n", "  | _ => .ok (Site.found {} (c.handed q ⟨c.enter h q, [], [], [], []⟩)) []\n"),
        ("Server.lean does not", root, SERVE, "[.self, .query (c.enter h q)] []", "[.self, .query (c.enter [] q)] []"),
        ("Example.lean does not", root, EXAMPLE, "{ tweetId := idOf v,", "{ tweetId := 1,"),
        # Conclusions that are gone or weaker.
        ("does not end with FromRun", root, TOP, "(tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀) :=", "(tweets f.items = [] ∨ ∃ q r₀ g, FromRun U c s (h ++ t₀) t₁ g q r₀) :="),
        ("FromRun has other fields", root, FEED, "  fewer : (tweets f.items).length ≤ r₀.selected.length\n", ""),
        ("FromRun has other fields", root, FEED, "rs[0]? = some (some items) ∧\n    postsOf", "\n    postsOf"),
        ("FromRun has other fields", root, FEED, "  ran : ∃ v t₀, c.run (Site.asked (h ++ v) q) q", "  ran : ∃ v q' t₀, c.run (Site.asked (h ++ v) q) q'"),
        # Feeds that are not those of the cases, and cases that are not those of the feeds.
        ("the feed 'copies'", root, COPIES, "stages 0 = some [1, 2] :=", "stages 0 = some [1, 2, 4] :="),
        ("the feed '900 pushed'", root, TOP, "stages 900 = some [1]", "stages 900 = some [1, 2]"),
        ("the feed 'nobody muted'", root, QUIET, "{ id := 6, author := 7, score := some 7 }", "{ id := 6, author := 7, score := some 4 }"),
        ("the feed 'scored'", root, ACTIVE, "  ranked := [(3, 0.875), (4, 0.75), (2, 0.5)]\n\n", "  ranked := [(3, 0.375), (4, 0.75), (2, 0.5)]\n\n"),
        # Shortcuts.
        ("uses ['sorry']", root, COPIES, "some [1, 2] := by decide +kernel", "some [1, 2] := by sorry"),
        ("uses ['native_decide']", root, PUSHED, "by decide +kernel", "by native_decide"),
        ("uses ['axiom']", root, SCORED, "theorem scored_feed", "axiom scored_feed"),
        ("compares two runs", root, EXAMPLE, "import FullPostFeedProof.Feed\n", "import FullPostFeedProof.Feed\nimport PhoenixToFeedProof.Feed\n"),
    ]
    for reason, base, path, old, new in edits:
        saved = read(base / path)
        (base / path).write_text(replaced(saved, old, new), encoding="utf-8")
        found = every()
        if not any(reason in p for p in found):
            fail(f"an altered copy passed or failed for another reason. {old!r} to {new!r}: wanted {reason!r}, found {found}")
        (base / path).write_text(saved, encoding="utf-8")
    if problems := every():
        fail(f"after the controls: {problems[0]}")
    return len(edits)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    count = OuterComposition.check_texts(up)
    if problems := PhoenixSelection.peers(up) + PhoenixSelection.upstream_problems(up, PhoenixSelection.ROOT) + PhoenixSelection.statement_problems(PhoenixSelection.ROOT) + way_problems(up):
        fail("; ".join(problems))
    print(f"ok    the texts of Phoenix and {count} texts of For You match upstream, and so do the {sum(map(len, WAY.values()))} places that carry a post", flush=True)
    if problems := statement_problems(ROOT):
        fail("; ".join(problems))
    print("ok    the statement is about one call of a method and assumes what is written here. No premise speaks of a finished run or of the goal", flush=True)
    if problems := feed_problems(ROOT):
        fail("; ".join(problems))
    print(f"ok    the {len(FEEDS)} feeds of the theorems are those that Python gives: {'; '.join(f'{n} {f}' for n, f in feeds(ROOT).items())}", flush=True)
    with TemporaryDirectory(prefix="full-post-feed-") as folder:
        print(f"ok    {test_files(up, Path(folder).resolve())} altered copies are refused, each for its reason", flush=True)
    print(f"ok    {test_pipelines()} altered pipelines change the feeds that they should", flush=True)
    print("PASS for the texts and the examples in Python. Lean and Rust did not run, and no request was compared with compiled Rust")


if __name__ == "__main__":
    main()
