#!/usr/bin/env python3
"""Check PhoenixToFeed.lean and PhoenixToFeedProof/ against an upstream checkout. Text and Python only.

    python3 -B checks/PhoenixToFeed.py /path/to/x-algorithm

1. No text is new in these files. The texts that they reach must equal upstream, by the comparisons of checks/PhoenixSelection.py and OuterComposition.py. The lines that carry a post id from Phoenix to the
   timeline must be there: one run of Phoenix, its selected candidates, `tweet_id` as a `u64`, and the cast to `i64`.
2. The statement of `request_to_feed` must be about one call of a method, must assume exactly what is written in ASSUMED, and must end with `Origin`. The premises in `Behind`, `Matches`, `Full.Sound`,
   `Full.Arrived` and `Full.After` must be those that are written here. The last three must be the assumptions of `PhoenixSelection.request_to_response`, no more and no less. None may speak of different ids.
3. A small copy in Python runs both sides on lists of posts: full posts with all fields, and live posts that are only ids. It must show what `Ordinary` says, for two requests.
4. Altered copies of the Lean and Rust files must fail in 1 and 2, and altered components must break 3 in the way that is named.

This needs neither Lean nor Rust, and it proves nothing. The proofs are compiled by VerifyAll.py. **No request is compared with compiled Rust here**, neither a whole one nor a part. The texts of For You are run in
Rust by checks/OuterComposition.py, with a made-up Phoenix.
"""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import OuterComposition  # noqa: E402
import PhoenixSelection  # noqa: E402
from PhoenixSelection import bare, binders, fail, read, replaced, squash  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TOP = "PhoenixToFeed.lean"
SIM, RUNS, FEED, EXAMPLE = (f"PhoenixToFeedProof/{n}.lean" for n in ("Sim", "Runs", "Feed", "Example"))
MODEL, SERVER, SOURCE, POST = "home-mixer/models/candidate.rs", "home-mixer/scored_posts_server.rs", "home-mixer/sources/scored_posts_source.rs", "home-mixer/util/urt/post_marshaller.rs"

# --- 1. Upstream ------------------------------------------------------------------

# The way of an id. Each text is in its file once, after the spaces are squashed.
WAY = {
    MODEL: ["pub tweet_id: u64,"],
    SERVER: ["self.phoenix_candidate_pipeline.execute_traced(query).await;",
             "let scored_posts = candidates_to_scored_posts( &pipeline_result.query, &pipeline_result.selected_candidates, );",
             "candidates .iter() .map(|candidate| { let screen_names = candidate.get_screen_names(); ScoredPost { tweet_id: candidate.tweet_id,"],
    SOURCE: [".run_pipeline(query.clone())", "let posts = output.scored_posts.into_iter().map(|post| FeedItem { position: 0, item: Some(feed_item::Item::Post(post)), });"],
    POST: ["pub(super) fn make_tweet_helper( id: u64,", "Tweet { id: id as i64,"],
}


def way_problems(up):
    return [f"{path} does not have once: {text}" for path, texts in WAY.items() for text in texts if squash(read(up / path)).count(text) != 1]


# --- 2. The statement -------------------------------------------------------------

ASSUMED = [
    "U : Rest A", "K : History (Held A) Built → Knobs A", "s : Live (Held A)", "d : (liveLinked U s).Sound", "T : FromTexts D W s", "J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)", "z : Quiet s",
    "B : ∀ h q t r, (liveLinked U s).PhoenixDid h q t r → Behind U s h q (c h q) (R h q)", "e : Method", "n : Nat", "meta_ : Held A", "p : Option Entry.ProtoQuery", "os : List (String × String)",
    "done : OuterComposition.ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t",
]
ENDS = "S.feed q (h ++ t₀) = .ok f t₁ ∧ Response U s e meta_ q f (h ++ t) v ∧ (tweets f.items = [] ∨ Origin U s c (h ++ t₀) q f)"
# What `Behind` asks. `ids` is the one place where two ids are compared.
BEHIND = {
    "sound": "c.Sound",
    "parts": "Matches S phoenix (s.inner h).on c.parts (s.innerRun h).leaves c.G (s.innerRun h).fetches c.crew (phoenix.crew (s.innerQuery h) (s.innerPart h) (s.innerRun h).sched (s.innerRun h).dropped)",
    "start": "S.start c.q₀ q", "moment": "S.moments.same c.h₀ []", "ids": "∀ as' as, S.late [] as' as → as'.map tweetOf = as.map fun x => some (U.reads.candidate x).tweetId",
}
# One field for each kind of call. Each must be about `Sim`, except `filtered`, which is no call.
MATCHES = ["first", "second", "hydrate", "hydratePost", "sourceOn", "join", "filterOn", "filter", "filtered", "scorerOn", "scorer", "selectorOn", "selector", "lateFilter", "telemetry", "spawn"]
# The assumptions of PhoenixSelection by the field that has them here. `done` and the choice of `R` are no premises of components.
SOUND = {"on": 0, "selects": 1, "sorts": 2, "texts": 3}
ARRIVED = ["read", "typed", "replies", "fits", "setting", "ranking", "new"]
AFTER = ["read", "asks", "picks", "rule"]
ORDINARY = ["distinct", "source", "fewer", "after_fifty", "filtered"]


def fields(text, name):
    """The fields of a structure, with their types."""
    found = re.findall(rf"^structure {re.escape(name)} .*? where\n(.*?)(?=^\S)", bare(text), re.M | re.S)
    if len(found) != 1:
        return {}
    parts = re.split(r"^  (\w+) :", found[0], flags=re.M)
    return {k: squash(v) for k, v in zip(parts[1::2], parts[2::2])}


def plain(text):
    """An assumption, without what the two files write in another way."""
    text = re.sub(r"\b[cC]\.(?=X|P)", "", text)
    for old, new in (("LateSelectionProof.", ""), ("(wanted q₂ k l ids)", "r")):
        text = text.replace(old, new)
    text = re.sub(r"^\((.*)\)$", r"\1", text)
    return text


def statement(text, name):
    found = re.findall(rf"^theorem {name} (.*?) := by$", bare(text), re.M | re.S)
    return squash(found[0]) if len(found) == 1 else ""


def statement_problems(root):
    top, feed, runs = (read(root / p) for p in (TOP, FEED, RUNS))
    said, problems = statement(top, "request_to_feed"), []
    if not said:
        return ["request_to_feed is not there once"]
    args, body = binders(said)
    if args != ASSUMED:
        problems.append("other assumptions about the request")
    if said.count("ServerProof.run ") != 1 or "StageProof.run" in said:
        problems.append("not one call of a method")
    if not body.endswith(ENDS):
        problems.append("it does not end with Origin")
    if fields(feed, "Behind") != BEHIND:
        problems.append("Behind asks for something else")
    matches = fields(runs, "Matches")
    if list(matches) != MATCHES or any(("Sim S.moments" in v) == (k == "filtered") for k, v in matches.items()):
        problems.append("Matches asks for something else")
    # The three structures against the statement of the other file.
    calls, posts, late = PhoenixSelection.ASSUMED
    sound = fields(feed, "Full.Sound")
    shapes = {"on": "WiringProof.Conditioned c.on c.parts c.G c.query c.part", "selects": "∀ q, c.on phoenix.selector q = true", "sorts": "c.crew.Sorts", "texts": "∀ h q, Published (c.on · q) (c.part h)"}
    live = PhoenixSelection.LIVE
    opened = {k: v.replace("c.crew", "(phoenix.crew c.query c.part c.sched c.dropped)").replace("c.parts", "PARTS").replace("c.", "") for k, v in shapes.items()}
    if sound != shapes or any(opened[k] != calls[i].split(" : ", 1)[1].replace(live, "PARTS") for k, i in SOUND.items()):
        problems.append("Full.Sound is not what PhoenixSelection assumes")
    if squash(bare(feed)).count("abbrev Full.parts (c : Full F) : Components F := c.X.live c.b c.past (stack c.X.fm c.wrap c.inner c.w c.P c.meters c.L)") != 1:
        problems.append("the components are not X's texts")
    for name, names, wanted in (("Full.Arrived", ARRIVED, posts), ("Full.After", AFTER, late)):
        have = fields(feed, name)
        if list(have) != names or [plain(v) for v in have.values()] != [plain(v) for v in wanted]:
            problems.append(f"{name} is not what PhoenixSelection assumes")
    premises = " ".join([*args, *fields(feed, "Behind").values(), *matches.values(), *sound.values(), *fields(feed, "Full.Arrived").values(), *fields(feed, "Full.After").values()])
    if re.search(r"Nodup|Pairwise|distinct|\.count\b|PhoenixDid h q t r →.*Final|Ordinary|Origin|Traced", premises):
        problems.append("a premise speaks of the goal")
    if list(fields(feed, "Ordinary")) != ORDINARY or fields(feed, "Ordinary")["distinct"] != "ids.Nodup":
        problems.append("Ordinary has other fields")
    traced = squash(bare(feed)).split("def Traced ")[-1].split("theorem traced")[0]
    if traced.count("Ordinary c.X.fm R ws₀ ws order hs ids") != 1 or traced.count("Steps c.parts c.on c.G c.query c.part c.q₀ c.h₀ t₀ q₂ hydrated kept removed scored sel post gone") != 1:
        problems.append("Traced does not end with Ordinary")
    origin = squash(bare(feed)).split("def Origin ")[-1].split("theorem feed_traced")[0]
    for part in ("(liveLinked U s).PhoenixDid h' r.query t r'", "(c h' r.query).run = .ok (StageProof.ResponseV r₀, []) t₀", "Traced (c h' r.query) r₀ t₀ (tweets f.items)", "rs[0]? = some (some "):
        if origin.count(part) != 1:
            problems.append(f"Origin does not say once: {part}")
    for path in [root / TOP, *sorted((root / "PhoenixToFeedProof").glob("*.lean"))]:
        text = bare(read(path))
        if bad := re.findall(r"\b(sorry|admit|native_decide|unsafe|axiom|opaque|partial|implemented_by|extern|csimp)\b|linter\.|debug\.|warningAsError|autoImplicit", text):
            problems.append(f"{path.name} uses {bad}")
        if re.search(r"^\s*\w+_items?\s+\w+", text, re.M):
            problems.append(f"{path.name} embeds text")
    return problems


# --- 3. Both sides on lists -------------------------------------------------------

def full_side(rows, muted):
    """The run on full posts. For each step: the posts that it got and those that it gave, in order, by their place among the hydrated ones. The names are those of checks/PhoenixSelection.py."""
    did, posts = [], [{**r, "place": n} for n, r in enumerate(rows)]

    def step(name, give):
        nonlocal posts
        got, posts = posts, give(posts)
        did.append((name, [p["place"] for p in got], [p["place"] for p in posts]))
    once, cut, original = PhoenixSelection.once, PhoenixSelection.cut, PhoenixSelection.original
    step("duplicates", lambda l: once(l, lambda p: p["id"])[0])
    step("network", lambda l: cut(l, lambda p: not (p["network"] is False and p["repost"] is not None))[0])
    step("reposts", lambda l: once(l, original)[0])
    step("graph", lambda l: cut(l, lambda p: p["author"] not in muted)[0])
    early = [p["id"] for p in posts]
    order = sorted(posts, key=lambda p: -float("inf") if p["score"] is None else p["score"], reverse=True)
    step("select", lambda _: order[:50])
    step("visible", lambda l: cut(l, lambda p: not p["hide"])[0])
    step("conversations", lambda l: once(l, original)[0])
    return did, early, [p["id"] for p in order], [p["id"] for p in posts[:35]]


def live_side(ids, did, wrong=None):
    """The run on ids. A live component answers for each post as the full one with its name does: this is `Matches`. It keeps a post that the full one did not get. `wrong` is a step whose live component
    passes on all that it gets."""
    posts = list(range(len(ids)))
    for name, got, gave in did:
        if name != wrong:
            posts = [n for n in gave if n in posts] + [n for n in posts if n not in got]
    return [ids[n] for n in posts[:35]]


def for_you(selected, pushed, how=None):
    """The ordinary posts of the feed: a pushed post goes. The two other ways are no texts of X."""
    kept = [i for i in selected if i != pushed]
    return {None: kept, "copies": [i for i in kept for _ in (0, 1)], "another run": [i + 1000 for i in kept]}[how]


def broken(hydrated, early, places, answer, feed):
    """The parts of `Ordinary` that do not hold."""
    return {name for name, holds in {
        "distinct": len(set(feed)) == len(feed), "source": all(i in answer and i in places[:50] and i in hydrated for i in feed), "fewer": len(feed) <= len(answer),
        "after_fifty": not set(places[50:]) & set(feed), "filtered": all(i in early for i in feed)}.items() if not holds}


def requests():
    rows, muted = PhoenixSelection.rows_of(read(PhoenixSelection.ROOT / PhoenixSelection.CASES))
    return {"copies": (rows, muted, 2), "51 posts": (PhoenixSelection.fifty_one(), [], 3)}


def both(rows, muted, pushed, wrong=None, how=None):
    did, early, places, answer = full_side(rows, muted)
    ids = [r["id"] for r in rows]
    selected = live_side(ids, did, wrong)
    feed = for_you(selected, pushed, how)
    return selected == answer, broken(ids, early, places, answer, feed), answer, feed


def run_problems():
    problems, feeds = [], {}
    for name, (rows, muted, pushed) in requests().items():
        same, lost, answer, feed = both(rows, muted, pushed)
        if answer != PhoenixSelection.pipeline(rows, muted)[0]:
            problems.append(f"{name}: not the answer of checks/PhoenixSelection.py")
        if not same or lost:
            problems.append(f"{name}: the sides differ, or {lost} does not hold")
        if not feed or len(feed) != len(answer) - 1 or Counter(feed) - Counter(answer):
            problems.append(f"{name}: the feed is not the answer without the pushed post")
        feeds[name] = feed
    return problems, feeds


# --- 4. Controls ------------------------------------------------------------------

def test_runs():
    """Each altered part must break what is named, and nothing else. Returns how many there were."""
    wanted = [
        # A live component that does not do what the full one does. The lists are not the same, and with that parts of `Ordinary` go.
        ("copies", "duplicates", None, {"distinct"}), *[("copies", name, None, {"source", "filtered"}) for name in ("network", "reposts", "graph")], ("copies", "visible", None, {"source"}),
        ("51 posts", "visible", None, {"source", "fewer"}), ("51 posts", "select", None, {"source", "after_fifty"}),
        # A For You that copies posts, or shows another run.
        ("copies", None, "copies", {"distinct"}), ("51 posts", None, "copies", {"distinct", "fewer"}), ("copies", None, "another run", {"source", "filtered"}), ("51 posts", None, "another run", {"source", "filtered"}),
    ]
    given = requests()
    for name, wrong, how, lost in wanted:
        same, found, _, _ = both(*given[name], wrong, how)
        if same == bool(wrong) or found != lost:
            fail(f"{name} with {wrong or how}: wanted {lost}, found {found}, sides {'equal' if same else 'different'}")
    return len(wanted)


def test_files(up, tmp):
    """Every altered copy must be refused, for the reason given with it. Returns how many there were."""
    src, root = tmp / "upstream", tmp / "repo"
    for path in WAY:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    shutil.copytree(ROOT / "PhoenixToFeedProof", root / "PhoenixToFeedProof")
    shutil.copy(ROOT / TOP, root / TOP)
    every = lambda: way_problems(src) + statement_problems(root)
    if problems := every():
        fail(problems[0])
    b = "(B : ∀ h q t r, (liveLinked U s).PhoenixDid h q t r → Behind U s h q (c h q) (R h q))"
    edits = [
        # Upstream: another id, another cast, other candidates, a second run.
        ("candidate.rs does not", src, MODEL, "    pub tweet_id: u64,", "    pub tweet_id: i64,"),
        ("scored_posts_server.rs does not", src, SERVER, "tweet_id: candidate.tweet_id,", "tweet_id: candidate.retweeted_tweet_id.unwrap_or(candidate.tweet_id),"),
        ("scored_posts_server.rs does not", src, SERVER, "        let scored_posts = candidates_to_scored_posts(\n            &pipeline_result.query,\n            &pipeline_result.selected_candidates,",
         "        let scored_posts = candidates_to_scored_posts(\n            &pipeline_result.query,\n            &pipeline_result.retrieved_candidates,"),
        ("scored_posts_server.rs does not", src, SERVER, "self.phoenix_candidate_pipeline.execute_traced(query).await;", "self.phoenix_candidate_pipeline.execute_traced(query.clone()).await;"),
        ("scored_posts_source.rs does not", src, SOURCE, "output.scored_posts.into_iter().map(", "output.scored_posts.into_iter().rev().map("),
        ("post_marshaller.rs does not", src, POST, "        id: id as i64,", "        id: id as i32 as i64,"),
        # Premises that would give the goal away, or that are about lists instead of calls.
        *[("assumptions about the request", root, TOP, b, f"{b} ({more})") for more in
          ("once : ∀ h q t r, (liveLinked U s).PhoenixDid h q t r → (r.selected.map fun x => (U.reads.candidate x).tweetId).Nodup", "same : ∀ h q, (c h q).run = (c h q).run", "no : False")],
        ("assumptions about the request", root, TOP, "(z : Quiet s) {c :", "(z : Quiet s) [Fact (1 = 1)] {c :"),
        ("Behind asks", root, FEED, "  start : S.start c.q₀ q\n", "  start : S.start c.q₀ q\n  ran : ∃ r₀ t₀, c.run = .ok (StageProof.ResponseV r₀, []) t₀\n"),
        ("speaks of the goal", root, FEED, "  start : S.start c.q₀ q\n", "  start : S.start c.q₀ q\n  once : ∀ as' as, S.late [] as' as → (as'.map tweetOf).Nodup\n"),
        ("Behind asks", root, FEED, "as'.map tweetOf = as.map fun x => some (U.reads.candidate x).tweetId\n", "as' = as.map fun x => c.fill x\n"),
        ("Matches asks", root, RUNS, "  /-- The selector is on. -/\n", "  whole : ∀ cs' cs, S.fetched cs' cs → S.late [] cs' cs\n  /-- The selector is on. -/\n"),
        ("Full.Arrived is not", root, FEED, "  typed : ∀ w ∈ ws₀, Typed w\n", "  typed : ∀ w ∈ ws₀, Typed w\n  apart : (ws₀.map Whole.id).Nodup\n"),
        ("speaks of the goal", root, FEED, "  typed : ∀ w ∈ ws₀, Typed w\n", "  typed : ∀ w ∈ ws₀, Typed w\n  apart : (ws₀.map Whole.id).Nodup\n"),
        ("Full.Arrived is not", root, FEED, "  new : ∀ w ∈ ws₀, w.post.marks.attached = none\n", ""),
        ("Full.After is not", root, FEED, "  read : post = hs.map LateSelectionProof.Late.enc\n", "  read : post = hs.map LateSelectionProof.Late.enc\n  short : hs.length ≤ 35\n"),
        ("Full.Sound is not", root, FEED, "  selects : ∀ q, c.on phoenix.selector q = true\n", "  selects : ∀ k q, c.on k q = true\n"),
        ("not X's texts", root, FEED, "(stack c.X.fm c.wrap c.inner c.w c.P c.meters c.L)", "c.L"),
        # Conclusions that are gone or weaker.
        ("does not end with Origin", root, TOP, "      (tweets f.items = [] ∨ Origin U s c (h ++ t₀) q f) := by", "      True := by"),
        ("does not end with Origin", root, TOP, "(tweets f.items = [] ∨ Origin U s c (h ++ t₀) q f)", "(tweets f.items = [] ∨ Origin U s c h q f)"),
        ("other fields", root, FEED, "  distinct : ids.Nodup\n", "  distinct : ids = ids\n"),
        ("does not end with Ordinary", root, FEED, "∧ Ordinary c.X.fm R ws₀ ws order hs ids\n", "\n"),
        ("Origin does not say once: Traced", root, FEED, "      Traced (c h' r.query) r₀ t₀ (tweets f.items)\n", "      ∃ ids, Traced (c h' r.query) r₀ t₀ ids\n"),
        ("Origin does not say once: rs[0]", root, FEED, "    rs[0]? = some (some ((liveLinked U s).items", "    rs[1]? = some (some ((liveLinked U s).items"),
        # Shortcuts.
        ("uses ['sorry']", root, EXAMPLE, "selected.map Card.id = [] := by decide +kernel", "selected.map Card.id = [] := by sorry"),
        ("uses ['native_decide']", root, TOP, "some (1, 1) := by decide +kernel", "some (1, 1) := by native_decide"),
        ("uses ['axiom']", root, SIM, "theorem of_map", "axiom of_map"),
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
    print(f"ok    the texts of Phoenix and {count} texts of For You match upstream, and so do the {sum(map(len, WAY.values()))} places that carry an id", flush=True)
    if problems := statement_problems(ROOT):
        fail("; ".join(problems))
    print("ok    the statement is about one call of a method and assumes what is written here. No premise speaks of different ids or of the goal", flush=True)
    problems, feeds = run_problems()
    if problems:
        fail("; ".join(problems))
    print(f"ok    in Python both sides select the same ids, and the feeds have {', '.join(f'{len(f)} posts for {n}' for n, f in feeds.items())}", flush=True)
    with TemporaryDirectory(prefix="phoenix-to-feed-") as folder:
        print(f"ok    {test_files(up, Path(folder).resolve())} altered copies are refused, each for its reason", flush=True)
    print(f"ok    {test_runs()} altered parts break what they should", flush=True)
    print("PASS for the texts and the examples in Python. Lean and Rust did not run, and no request was compared with compiled Rust")


if __name__ == "__main__":
    main()
