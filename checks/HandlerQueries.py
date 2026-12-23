#!/usr/bin/env python3
"""Check HandlerQueries.lean and HandlerProof/ against an upstream checkout.

    python3 -B checks/HandlerQueries.py /path/to/x-algorithm

1. The 16 items in HandlerProof/Source.lean must equal upstream byte for byte. The comparison must notice each edit below.
   The 28 items of ServerProof/Source.lean, which the same requests run, are compared too.
2. What HandlerProof/ takes from upstream without parsing it: where the bare `info!` comes from, which functions are `async`,
   that `server.rs` has these twelve gRPC methods, that none of the five pipelines replaces `execute` or what it calls, and that
   only these methods and two sources hand a query to a pipeline. Altered copies must be noticed.
3. The pinned servers are compiled with the stand-ins of checks/Entry.py and checks/ServerPath.py. A stand-in replaces
   `execute_stages` of each pipeline. It records its name and the query, then answers, hangs or panics. Random requests go to all
   twelve methods. Lean runs `Servers.handle`, the subject of the theorems, on the same requests. The pipelines that
   received a query, the query, the response and the calls must agree. `ViewerData::default()` opts out in half of the requests.
4. The same with edits of the text. Each must change what compiled Rust does, on the methods that it names and on no other,
   and Lean must follow it.

No proof is checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms. Standard
library only, plus `lean` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
from ServerPath import RUNNER, SERVER, grab, once, swap  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 6000, 1200, min(4, os.cpu_count() or 1)
SCORED, RANKED, FOLLOWING, PHOENIX = (f"home-mixer/{n}_server.rs" for n in ("scored_posts", "ranked_following_feed", "following_feed", "phoenix_scores"))
PIPELINES = {f"home-mixer/candidate_pipeline/{f}_candidate_pipeline.rs": n for f, n in {
    "for_you": "ForYouCandidatePipeline", "ranked_following": "RankedFollowingCandidatePipeline", "following": "FollowingCandidatePipeline",
    "phoenix": "PhoenixCandidatePipeline"}.items()} | {"home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs": "PhoenixScoresPipeline"}
# Name in HandlerProof.Src, file, how the item starts.
ITEMS = [
    ("scoredPostsHandler", SERVER, "    async fn get_scored_posts("),
    ("debugScoredPostsHandler", SERVER, "    async fn get_debug_scored_posts("),
    ("rankedUrtHandler", SERVER, "    async fn get_ranked_following_feed_urt("),
    ("debugRankedHandler", SERVER, "    async fn get_debug_ranked_following_feed("),
    ("followingUrtHandler", SERVER, "    async fn get_following_feed_urt("),
    ("debugFollowingHandler", SERVER, "    async fn get_debug_following_feed("),
    ("phoenixScoresHandler", SERVER, "    async fn get_phoenix_scores("),
    ("debugPhoenixScoresHandler", SERVER, "    async fn get_debug_phoenix_scores("),
    ("runScoredPosts", SCORED, "    pub(crate) async fn run_pipeline("),
    ("getRankedFeed", RANKED, "    pub(crate) async fn get_ranked_following_feed("),
    ("getRankedFeedUrt", RANKED, "    pub(crate) async fn get_ranked_following_feed_urt("),
    ("getFollowingFeed", FOLLOWING, "    pub(crate) async fn get_following_feed("),
    ("getFollowingFeedUrt", FOLLOWING, "    pub(crate) async fn get_following_feed_urt("),
    ("runPhoenixScores", PHOENIX, "    pub(crate) async fn run_pipeline("),
    ("builderInput", PHOENIX, "pub(crate) fn build_query_builder_input("),
    ("execute", RUNNER, "    async fn execute("),
]
METHODS = ["get_scored_posts", "get_debug_scored_posts", "get_for_you_feed", "get_for_you_feed_urt", "get_debug_for_you_feed", "get_debug_for_you_feed_urt",
           "get_ranked_following_feed_urt", "get_debug_ranked_following_feed", "get_following_feed_urt", "get_debug_following_feed",
           "get_phoenix_scores", "get_debug_phoenix_scores"]
NO_NETWORK = ("        query.in_network_only = true;\n", "")
NO_SCORES = ("        query.return_backbone_scores = true;\n", "")
NO_SEEDS = ("        query.seed_candidate_post_ids = candidate_tweet_ids;\n", "")
NO_OVERRIDES = ("                fs_overrides,\n", "                Default::default(),\n")
NO_CURSOR = ("            cursor.as_ref(),\n", "            None,\n")
TURNED = ("if params::TEST_USER_IDS", "if !params::TEST_USER_IDS")
# Each group is one program. Its edits touch different methods, so each change is due to one edit. Name of the item, text in it,
# replacement, and the methods whose answers must change, by their place in METHODS. Those of all others must not.
GROUPS = [
    [("scoredPostsHandler", "RequestType::ScoredPosts", "RequestType::ForYou", [0]), ("debugScoredPostsHandler", *NO_SCORES, [1]),
     ("rankedUrtHandler", "query.in_network_only = true", "query.in_network_only = false", [6]), ("debugRankedHandler", *NO_NETWORK, [7]),
     ("followingUrtHandler", *NO_NETWORK, [8]), ("debugFollowingHandler", *NO_NETWORK, [9]), ("phoenixScoresHandler", *NO_SEEDS, [10]),
     ("debugPhoenixScoresHandler", *NO_OVERRIDES, [11])],
    [("debugScoredPostsHandler", "        query.is_debug_request = true;\n", "", [1]),
     ("rankedUrtHandler", "strato_ctx.is_polling || proto_query.is_polling", "proto_query.is_polling", [6]), ("debugRankedHandler", *NO_SCORES, [7]),
     ("followingUrtHandler", "        query.request_context = request_context;\n", "", [8]), ("debugFollowingHandler", *NO_SCORES, [9]),
     ("phoenixScoresHandler", "RequestType::PhoenixScores", "RequestType::ScoredPosts", [10]), ("debugPhoenixScoresHandler", *NO_SEEDS, [11])],
    [("runScoredPosts", *TURNED, [0, 1]), ("getRankedFeed", *TURNED, [6, 7]), ("getFollowingFeed", *TURNED, [8, 9]), ("runPhoenixScores", *TURNED, [10, 11])],
    [("debugScoredPostsHandler", *NO_OVERRIDES, [1]), ("getRankedFeedUrt", *NO_CURSOR, [6]), ("debugRankedHandler", *NO_OVERRIDES, [7]),
     ("getFollowingFeedUrt", *NO_CURSOR, [8]), ("debugFollowingHandler", *NO_OVERRIDES, [9]),
     ("builderInput", "    proto_query.query.unwrap_or_default()\n", "    let mut query = proto_query.query.unwrap_or_default();\n    query.in_network_only = true;\n    query\n", [10, 11])],
    [("runScoredPosts", "\n                .filter(|_| pipeline_result.query.is_under_the_hood_request)", "", [1]),
     ("rankedUrtHandler", "                    query.cursor = Some(c);\n", "", [6]),
     ("followingUrtHandler", "Some(CursorType::BOTTOM)", "Some(CursorType::TOP)", [8])],
    # Two edits in the text of ServerProof. All methods share it.
    [("viewerTimeout", "200", "300", range(12))],
    [("build", " || viewer_data.allow_for_you_recommendations == Some(false)", "", [0, 1, 2, 3, 4, 5, 10, 11])],
]
ALL_ITEMS = ITEMS + [i for i in ServerPath.ITEMS if i[0] != "execute"]
# Every call outside tests that hands a query to a pipeline, or to a method that does: file, method, how often. The last two are the
# sources that run a pipeline inside a pipeline. Their query is the hydrated one, which HandlerQueries.lean does not describe.
CALLS = {
    (SERVER, "run_pipeline"): 4, (SERVER, "get_for_you_feed"): 2, (SERVER, "get_for_you_feed_urt"): 2, (SERVER, "get_ranked_following_feed"): 1,
    (SERVER, "get_ranked_following_feed_urt"): 1, (SERVER, "get_following_feed"): 1, (SERVER, "get_following_feed_urt"): 1,
    ("home-mixer/for_you_server.rs", "get_for_you_feed"): 1, ("home-mixer/for_you_server.rs", "execute_traced"): 1,
    (RANKED, "get_ranked_following_feed"): 1, (RANKED, "execute"): 1, (FOLLOWING, "get_following_feed"): 1, (FOLLOWING, "execute"): 1,
    (SCORED, "execute_traced"): 1, (PHOENIX, "execute"): 1,
    (RUNNER, "execute_traced"): 1, (RUNNER, "execute_instrumented"): 1, (RUNNER, "execute_stages"): 1,
    ("home-mixer/sources/scored_posts_source.rs", "run_pipeline"): 1, ("home-mixer/sources/reverse_chron_posts_source.rs", "execute"): 1,
}
# Changes outside the embedded text that `structure` must notice.
ALTERED = [
    (SCORED, "use tracing::info;\n", "use log::info;\n"),
    (PHOENIX, "use tracing::info;\n", ""),
    (PHOENIX, "pub(crate) fn build_query_builder_input(", "pub(crate) async fn build_query_builder_input("),
    (RANKED, "    pub(crate) async fn get_ranked_following_feed(", "    pub(crate) fn get_ranked_following_feed("),
    (SERVER, "    async fn get_debug_phoenix_scores(", "    async fn get_more_phoenix_scores() {}\n    async fn get_debug_phoenix_scores("),
    *((f, "    fn sources(&self)", f"    async fn {m}(&self) {{}}\n    fn sources(&self)")
      for f, m in zip(PIPELINES, ("execute_stages", "execute_traced", "execute", "execute_instrumented", "execute_stages"))),
]


def fail(text):
    raise SystemExit(f"HandlerQueries: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def upstream(files):
    return {name: grab(files[file], start, file) for name, file, start in ITEMS}


def embedded():
    text = (ROOT / "HandlerProof/Source.lean").read_bytes().decode()
    found = re.findall(r'^-- (\S+)\nhandler_item (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(text.count("\nhandler_item") == len(found) == len(ITEMS), "HandlerProof/Source.lean does not hold the 16 items alone")
    return {name: (file, body) for file, name, body in found}


def different(files, have):
    """The items whose text is not upstream's."""
    want = upstream(files)
    return [n for n, file, _ in ITEMS if have.get(n) != (file, want[n])]


def edited(files, edit):
    """The files and the item after one edit."""
    name, old, new = edit[:3]
    file, start = next((f, s) for n, f, s in ALL_ITEMS if n == name)
    item = grab(files[file], start, file)
    once(item, old, name)
    text = item.replace(old, new)
    return {**files, file: files[file].replace(item, text)}, text


def structure(files):
    """What the Lean files say about upstream outside the embedded text."""
    for file in (SCORED, PHOENIX):
        need("\nuse tracing::info;\n" in files[file], f"{file}: info! is not that of tracing")
    need(not re.search(r"(?<!tracing::)\binfo!\(", files[SERVER] + files[RANKED] + files[FOLLOWING]), "a bare info! elsewhere")
    world = (ROOT / "HandlerProof/World.lean").read_text()
    marks = world[once(world, "def future ", "World"):once(world, "/-- Functions without effects", "World")]
    marked = set(re.findall(r'm == "(\w+)"', marks)) - {"execute_traced", "execute_instrumented", "execute_stages"}
    known = {n: re.search(r"fn (\w+)", t).group(1) for n, t in upstream(files).items() if not n.endswith("Handler")}
    is_async = {known[n] for n, t in upstream(files).items() if n in known and re.match(r"\s*(pub(\(crate\))? )?async fn", t)}
    need(marked == is_async == set(known.values()) - {"build_query_builder_input"}, f"`future` does not name the async functions: {sorted(marked ^ is_async)}")
    handlers = re.findall(r"^    async fn (get_\w+)\(", files[SERVER], re.M)
    need(handlers == METHODS, f"server.rs has other gRPC methods: {handlers}")
    for file, name in PIPELINES.items():
        text = files[file]
        impls = [text[m.start():text.index("\n}\n", m.start())] for m in re.finditer(rf"^impl[^\n]*(?:\n    )?CandidatePipeline<[^{{]* for {name}\b", text, re.M)]
        need(len(impls) == 1, f"{file}: {len(impls)} implementations of CandidatePipeline for {name}")
        own = set(re.findall(r"\bfn (\w+)", impls[0]))
        need("sources" in own, f"{name} has no sources")
        taken = own & {"execute", "execute_traced", "execute_instrumented", "execute_stages"}
        need(not taken, f"{name} replaces {sorted(taken)}")


def calls(files):
    """`CALLS`, read from all files of Home Mixer and the runner. A test module ends its file. One file has nothing but tests."""
    found = {}
    for file, text in files.items():
        if file.endswith("/performance_tests.rs"):
            continue
        for m in re.finditer(r"\.\s*(run_pipeline|execute(?:_traced|_instrumented|_stages)?|get_(?:for_you|ranked_following|following)_feed(?:_urt)?)\(",
                             re.split(r"^#\[cfg\(test\)\]\n(?:#\[[^\n]*\n)*mod \w+ \{", text, maxsplit=1, flags=re.M)[0]):
            found[file, m[1]] = found.get((file, m[1]), 0) + 1
    return found


# --- Rust ---------------------------------------------------------------------------

def harness(files):
    """The program of checks/ServerPath.py, with a record of each query that a pipeline receives. The prediction ID decides what a
    pipeline does, whether `ViewerData::default()` opts out, and whether the inner query of a debug request is missing."""
    ext, main = PLAIN(files)
    ext = swap(ext, "pub calls: Vec<String>,", "pub calls: Vec<String>, pub received: Vec<String>,")
    main = swap(main, "#[derive(Clone, Default)] pub struct ViewerData {", "impl Default for ViewerData { fn default() -> Self { ViewerData { roles: vec![], muted_keywords: vec![], follower_count: None, "
                "subscription_level: None, has_phone_number: false, age_in_years: None, created_at_msec: None, allow_for_you_recommendations: if world(|w| w.prediction_id % 2 == 1) { Some(false) } else { None } } } }\n"
                "    #[derive(Clone)] pub struct ViewerData {")
    main = swap(main, "world(|w| { w.calls.push(\"pipeline\".into()); w.$f.clone() });", "world(|w| { w.calls.push(\"pipeline\".into()); w.received.push(stringify!($t).into()); w.$f.clone() });")
    main = swap(main, "pipeline_summary::collected(t); r }", "pipeline_summary::collected(t);\n"
                "      match world(|w| w.prediction_id % 20) { 11 => std::future::pending().await, 12 => panic!(), _ => r } }")
    main = swap(main, "query: Some(pb::PhoenixScoresQuery { query, candidate_tweet_ids: seeds })",
                "query: if world(|w| w.prediction_id % 10 == 4) { None } else { Some(pb::PhoenixScoresQuery { query, candidate_tweet_ids: seeds }) }")
    main = swap(main, 'x => format!("{} -", x.scored_posts.p())', "x => x.scored_posts.p()")
    main = swap(main, 'x => format!("{} {}", x.scored_posts.p(), x.pipeline_trace.p())', 'x => format!("{} {} {}", x.scored_posts.p(), x.debug_json, x.pipeline_trace.p())')
    main = swap(main, "feature_switch_overrides: o }, x => scores(x.scores)", 'feature_switch_overrides: o }, x => format!("{} {}", scores(x.scores), x.debug_json)')
    # The source behind For You runs the server of scored posts again. That is no part of a request.
    start = once(main, "  let source = match &seen {", "MAIN")
    main = main[:start] + main[main.index("\n", start) + 1:]
    return ext, swap(main, '  format!("{} | {} | {}", seen.as_ref()', '  format!("{} | {} | {} | {}", world(|w| w.received.join(" ")), seen.as_ref()')


PLAIN = ServerPath.harness


def build_rust(tmp, files, env):
    """`ServerPath.build_rust` with this harness. It gets the harness from its globals, so it runs on a copy of them. `build_debug_json` is a
    stand-in of checks/Entry.py. Here it gives the number of selected candidates."""
    def run(args, *rest):
        server = tmp / "src/scored_posts_server.rs"
        if "src/main.rs" in args:
            server.write_text(swap(server.read_text(), "fn build_debug_json(_: &PipelineResult<ScoredPostsQuery, PostCandidate>) -> String { String::new() }",
                                   "fn build_debug_json(r: &PipelineResult<ScoredPostsQuery, PostCandidate>) -> String { format!(\"json{}\", r.selected_candidates.len()) }"))
        return Entry.run(args, *rest)
    entry = type(Entry)("Entry")
    entry.__dict__.update({**vars(Entry), "run": run})
    build = type(ServerPath.build_rust)(ServerPath.build_rust.__code__, {**vars(ServerPath), "harness": harness, "Entry": entry})
    build.__defaults__ = ServerPath.build_rust.__defaults__
    return build(tmp, files, env, False)


# --- Lean ---------------------------------------------------------------------------

DRIVER = r'''
/-- What only the other methods use of a request. -/
structure More where
  seeds : List Nat
  candidates : List Candidate
  carousel : Option (List Candidate)
  page : Option Pagination

open HandlerProof (Servers Ask Pipe)
abbrev T' := Servers Ext Unit
def feedOf : Ext → Option FeedItem | .feed i => some i | _ => none
def candidatesOf (xs : List Ext) : List Candidate := xs.filterMap fun | .candidate c => some c | _ => none
def pageOf : Ext → Pagination | .page p => p | _ => {}
def optedOut : ViewerData := { allowForYouRecommendations := some false }

/-- What `make_urt_timeline` gets, as Entry.lean reads it. Ranked Following uses that of For You, the Following feed its own. -/
def Case.urt (c : Case) (e : Endpoint) (page : Ext) : List VX → Ext
  | items :: cursor :: .str context :: .int app :: .nat viewer :: _ =>
    match HandlerProof.asExts items, ServerProof.dec cursor with
    | some items, some cursor => .timeline (ForYou.Entry.timeline client c.nowId e.surface
        { cursor, context := client.context context, clientAppId := app, viewerId := viewer, pagination := pageOf page
          page := if e.requestType = .following then "following" else "ranked_following" } (items.filterMap feedOf))
    | _, _ => .none
  | _ => .none

/-- The pipeline of the compiled program: it answers, hangs or panics. -/
def Case.answers {α : Type} (c : Case) (a : α) : ServerProof.M (ServerProof.Event Ext Unit) Empty α :=
  if c.predictionId % 20 = 11 then ServerProof.never else if c.predictionId % 20 = 12 then ServerProof.panic else pure a

def Case.servers (c : Case) (m : More) (E : Edits) : T' :=
  let hydrated (q : ServerProof.Query Ext) := { q with underTheHoodSettingEnabled := c.setting, underTheHoodTraceLimited := c.limited }
  let base := c.services E fun q => c.answers ⟨[], [], c.items.map toItem, hydrated q⟩
  { base := { base with
      viewerDefault := if c.predictionId % 2 = 1 then optedOut else {}
      timeline := fun as h => if (as[8]?.bind ServerProof.dec : Option RequestType) = some .rankedFollowing then c.urt .rankedFollowingUrt .none as else base.timeline as h }
    stages := fun p q => c.answers
      { selected := match p with | .phoenix | .scores => m.candidates.map .candidate | _ => c.items.map .feed
        query := hydrated q, carousel := m.carousel.map (·.map .candidate), page := m.page.map .page }
    blank := base.queryAt {} [] .scoredPosts {} none []
    pageLogging := fun x => ((pairsOf x).reverse.lookup "rust_home_mixer_enable_page_logging") == some "true"
    noPage := .page {}
    posts := fun q xs => (toPosts ((c.reading E c.given).query q) label (candidatesOf xs)).map .post
    scores := id
    debugJson := fun | .struct "PipelineResult" [_, _, (_, .list xs), _] => s!"json{xs.length}" | _ => "no result"
    chronological := fun as _ => match as.getLast? with | some (.ext p) => c.urt .followingUrt p as | _ => .none }

section
variable (T : T') (E : Edits)
def worldQ (query : VX) (f : ServerProof.Call Ext → ServerProof.M (ServerProof.Event Ext Unit) Empty (VX × List VX)) : ServerProof.World Ext (ServerProof.Event Ext Unit) :=
  { T.worldOf query f with const := fun n => (constants.lookup n).bind fun c => ServerProof.Services.valueOf (E.of c) }
/-- `Servers.reach`, with edited functions. -/
def reachQ : Nat → ServerProof.Call Ext → ServerProof.M (ServerProof.Event Ext Unit) Empty (VX × List VX)
  | 0, _ => ServerProof.stuck
  | n+1, c => match Servers.text c.who c.name with
    | some f => ServerProof.run (worldQ T E (ServerProof.protoV {}) (reachQ n)) (E.of f) (ServerProof.Services.withSelf c.who c.args)
    | none => match T.outside c with
      | some m => m
      | none => reachEdited T.S E (n+1) c
/-- Without edits this is `Servers.handle`, the subject of the theorems. -/
def handleQ (e : Endpoint) (m : Ext) (a : Ask) : ServerProof.M (ServerProof.Event Ext Unit) Empty (VX × List VX) :=
  if E.isEmpty then T.handle 0 e m a else
  let world := match e.requestType, e with
    | .forYou, _ => worldOn T.S E (reachEdited T.S E 6)
    | _, .debugPhoenixScores => worldQ T E (HandlerProof.phoenixMessage none []) (reachQ T E 7)
    | _, _ => worldQ T E (ServerProof.protoV {}) (reachQ T E 7)
  ServerProof.run world (E.of (HandlerProof.textOf e)) (T.argsOf e m a)
end

def bodyText : VX → String
  | .struct "ForYouFeedResponse" [(_, is), (_, trace)] => s!"{((ServerProof.asItems is).map fun is => p (is.map fromItem)).getD "no items"} {traceText trace}"
  | .struct "ScoredPostsResponse" [(_, ps)] => posts ps
  | .struct "DebugScoredPostsResponse" [(_, ps), (_, .str j), (_, trace)] => s!"{posts ps} {j} {traceText trace}"
  | .struct "PhoenixScoresResponse" [(_, cs)] => scores cs
  | .struct "DebugPhoenixScoresResponse" [(_, cs), (_, .str j)] => s!"{scores cs} {j}"
  | .struct n [(_, .con _ (.ext (.timeline l)))] => if n.endsWith "UrtResponse" then p l else "OTHER"
  | .struct n [(_, is)] => if n = "RankedFollowingFeedResponse" ∨ n = "FollowingFeedResponse" then ((HandlerProof.asExts is).map fun is => p (is.filterMap feedOf)).getD "no items" else "OTHER"
  | _ => "OTHER"
where
  traceText : VX → String | .some (.ext x) => p (some (wireOf x)) | _ => p (none : Option WireTrace)
  posts (v : VX) : String := ((HandlerProof.asExts v).map fun xs => p (xs.filterMap fun | .post x => some x | _ => none)).getD "no posts"
  scores (v : VX) : String := ((HandlerProof.asExts v).map fun xs => ",".intercalate ((candidatesOf xs).map fun c => rec' [p c.tweetId, p c.score, p c.authorId])).getD "no scores"

def Case.showQ (c : Case) (m : More) (E : Edits) (q : Option ProtoQuery) (overrides : List (String × String)) : String :=
  let e := endpoints.getD c.endpoint .forYou
  let ask : Ask := { query := q, overrides, candidateIds := m.seeds, scoresQuery := !(e == .debugPhoenixScores && c.predictionId % 10 == 4) }
  let out := handleQ (c.servers m E) E e (.context c.strato) ask []
  let got := HandlerProof.receptions (HandlerProof.eventsOf out)
  let head := s!"{" ".intercalate (got.map (·.1.name))} | {(got.head?.map fun x => p ((c.reading E c.given).query x.2)).getD "none"}"
  let names (t : List (ServerProof.Event Ext Unit)) := " ".intercalate (t.filterMap fun | .call c => callText c | .stage _ => none)
  match out with
  | .ok (.ok (.struct "Response" [(_, body), _]), []) t => s!"{head} | {bodyText body} | {names t}"
  | .ok (.err (.con "Status::invalid_argument" (.str m)), []) t => s!"{head} | {statusText (.invalidArgument m)} | {names t}"
  | .ok (.err (.con "Status::internal" _), []) t => s!"{head} | {statusText .internal} | {names t}"
  | .never t => s!"{head} | hangs | {names t}"
  -- What ran beside a call that panics is not recorded, so the calls are not compared.
  | .panic _ => s!"{head} | PANIC | {match c.trace with | .hangs => "- trace hangs" | _ => "-"}"
  | .stuck => "STUCK"
  | _ => "OTHER"

def request : R (Edits → String) := do
  let endpoint ← n
  let tick ← n
  let predictionId ← n
  let nowId ← z
  let encodes ← b
  let base ← l (both' s s)
  let q ← o query
  let overrides ← l (both' s s)
  let strato ← o (do return ({ adId := ← s, isPolling := ← b, mobileDeviceId := ← s } : StratoContext))
  let seeds ← l n
  let c : Case := {
    endpoint, tick, predictionId, nowId, encodes, base, strato, viewer := ← remote viewer, revived := ← remote (o z), trace := ← remote (o s),
    cards := ← l (both' n (remote (o s))), setting := ← b, limited := ← b, items := ← l item, collected := none }
  let candidates ← l candidate
  let carousel ← o (l candidate)
  let c := { c with collected := ← o trace }
  let page := (← o (both' b (o n))).map fun x => ({ truncated := x.1, bottomTweetId := x.2 } : Pagination)
  return fun E => c.showQ { seeds, candidates, carousel, page } E q overrides

def published : List (String × Rs) := [NAMES]

/-- Arguments: a file of requests, then for each run a file with lines `item file`, or `-` for the published text. -/
def main (args : List String) : IO Unit := do
  let requests ← (← IO.FS.lines (args.headD "")).mapM fun line => do
    let toks := (line.splitOn " ").toArray
    let (out, _, used) := (do let _ ← t; request).run (toks, 0)
    unless used == toks.size do throw (.userError "unread tokens")
    return out
  for run in args.tail do
    let E : Edits ← if run = "-" then pure [] else (← IO.FS.lines run).toList.mapM fun line => do
      let [f, file] := line.splitOn " " | throw (.userError line)
      let some old := published.lookup f | throw (.userError s!"no item {f}")
      let text ← IO.FS.readFile file
      let some new := (if (HandlerProof.Src.NAMES'.contains f) then HandlerProof.parseItem text else ServerProof.parseItem text)
        | throw (.userError s!"{f}: outside the Rust fragment")
      pure (old, new)
    for r in requests do IO.println (r E)
'''


def driver(labels):
    """Readers, printers and services of checks/ServerPath.py, then the driver above."""
    head = ServerPath.driver(labels)
    head = head[:once(head, "/-! ## The components of the joined program -/", "checks/ServerPath.py")]
    head = swap(head, "import ServerPath\n", "import HandlerQueries\n")
    head = swap(head, "  | timeline (t : Timeline)\n", "  | timeline (t : Timeline)\n  | feed (i : FeedItem)\n  | candidate (c : Candidate)\n  | post (p : Post)\n  | page (p : Pagination)\n")
    mine = {n for n, _, _ in ITEMS}
    names = ", ".join(f'("{n}", {"HandlerProof" if n in mine else "ServerProof"}.Src.{n})' for n, _, _ in ALL_ITEMS)
    listed = "([" + ", ".join(f'"{n}"' for n, _, _ in ITEMS) + "] : List String)"
    return head + DRIVER.replace("HandlerProof.Src.NAMES'", listed).replace("NAMES", names)


# --- Comparison ---------------------------------------------------------------------

def requests(labels):
    """Entry.py's random requests, sent to the twelve methods in turn."""
    cases = Entry.Cases(labels)
    out = []
    for k in range(CASES):
        c = cases.serve(k)
        c[1] = k % 12
        out.append(" ".join(map(str, c)))
    return out


FLAG = 6  # Place of in_network_only in the text of a query.


def coverage(cases, out):
    """The requests must reach each behaviour that the theorems name, on every method where it is possible."""
    def fields(q):
        depth, parts = 0, [""]
        for ch in q[1:-1]:
            depth += ch in "([" and 1 or ch in ")]" and -1 or 0
            parts = [*parts, ""] if ch == "," and depth == 0 else [*parts[:-1], parts[-1] + ch]
        return parts
    seen = {}
    for c, o in zip(cases, out):
        c = c.split()
        e, pid = int(c[1]), int(c[3])
        pipe, query, answer, calls = o.split(" | ")
        kinds = {"viewer 0": "viewer_id must be" in answer and not calls, "missing query": "query must be" in answer and not calls,
                 "test user": not pipe and re.fullmatch(r"viewer:(123|234):8 revived:\1", calls) and "error" not in answer and answer != "hangs",
                 "hung pipeline": pipe and answer == "hangs" and pid % 20 == 11, "panicking pipeline": pipe and answer == "PANIC" and pid % 20 == 12,
                 "panicking client": not pipe and answer == "PANIC", "encoder failure": "error Internal" in answer,
                 "query and answer": pipe and answer not in ("PANIC", "hangs") and "error" not in answer}
        if pipe:
            flag = fields(query)[FLAG]
            kinds.update({"flag on": flag == "1", "flag off": flag == "0"})
        for k, ok in kinds.items():
            if ok:
                seen.setdefault(k, set()).add(e)
        need(pipe in ("", list(PIPELINES.values())[[3, 3, 0, 0, 0, 0, 1, 1, 2, 2, 4, 4][e]]), f"method {e} reached {pipe}")
    every, following, urt = set(range(12)), {6, 7, 8, 9}, {3, 5, 6, 8}
    # `unwrap_or_default` makes viewer 0 of a missing query.
    want = {k: every for k in ("viewer 0", "test user", "hung pipeline", "panicking pipeline", "panicking client", "query and answer", "flag on")}
    want.update({"missing query": every - {0, 1, 10, 11}, "encoder failure": urt, "flag off": every - following})
    need(seen == want, f"reached {({k: sorted(seen.get(k, set()) ^ v) for k, v in want.items() if seen.get(k) != v})}")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    files = {**Entry.read_sources(up), **{f: (up / f).read_bytes().decode() for f in [*PIPELINES, *(f for _, f, _ in ALL_ITEMS)]}}
    have = embedded()
    need(not different(files, have), f"not upstream's text: {different(files, have)}")
    need(not ServerPath.different(files, ServerPath.embedded()), "ServerProof/Source.lean is not upstream's text")
    structure(files)
    for file, old, new in ALTERED:
        once(files[file], old, file)
        try:
            structure({**files, file: files[file].replace(old, new)})
        except SystemExit:
            continue
        fail(f"the structure test does not notice {new!r} in {file}")
    every = {str(f.relative_to(up)): f.read_text() for d in ("home-mixer", "candidate-pipeline") for f in sorted((up / d).rglob("*.rs"))}
    need(calls(every) == CALLS, f"other calls hand a query to a pipeline: {sorted(calls(every).items() ^ CALLS.items())}")
    hidden = "home-mixer/sources/ads_source.rs"
    need(calls({**every, hidden: "fn f() { p.execute(q); }\n" + every[hidden]}) != CALLS, "a new call is not noticed")
    mutants = []
    for group in GROUPS:
        changed, texts = files, []
        for edit in group:
            alone = different(edited(files, edit)[0], have)
            need(alone == ([edit[0]] if edit[0] in have else []), f"the comparison does not notice the edit {edit}")
            changed, text = edited(changed, edit)
            texts.append(text)
        mutants.append((changed, texts))
    with TemporaryDirectory(prefix="handler-queries-") as name:
        tmp = Path(name)
        lib = tmp / "lean"
        lib.mkdir()
        os.environ["LEAN_NUM_THREADS"] = "1"
        env = {**os.environ, "LEAN_PATH": str(lib)}
        RunnerComposition.TOP = "HandlerQueries"
        # `other` runs compile_all, which only waits for its jobs in `pool`. In `pool` it would hold the only worker on one CPU.
        with ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as other:
            # Compiled Rust takes a worker too, so at most WORKERS processes run.
            answers = lambda *args: pool.submit(Entry.answers, *args).result()
            pinned = pool.submit(build_rust, tmp / "pinned", files, env)
            built = [pool.submit(build_rust, tmp / f"edit{i}", changed, env) for i, (changed, _) in enumerate(mutants)]
            modules = other.submit(RunnerComposition.compile_all, pool, lib)
            labels = pinned.result()
            cases = requests(labels)
            some = cases[:EDIT_CASES]
            (lib / "Driver.lean").write_text(driver(labels))
            (lib / "some.txt").write_text("\n".join(some) + "\n")
            for k in range(WORKERS):
                (lib / f"part{k}.txt").write_text("\n".join(cases[k::WORKERS]) + "\n")
            for i, (_, texts) in enumerate(mutants):
                for j, text in enumerate(texts):
                    (lib / f"edit{i}_{j}.txt").write_text(text)
                (lib / f"edit{i}.txt").write_text("".join(f"{e[0]} edit{i}_{j}.txt\n" for j, e in enumerate(GROUPS[i])))
            modules.result()
            lean_run = lambda *args: Entry.run(["lean", "--run", "Driver.lean", *args], lib, env).splitlines()
            leans = [pool.submit(lean_run, f"part{k}.txt", "-") for k in range(WORKERS)]
            groups = [range(k, len(GROUPS), WORKERS) for k in range(WORKERS)]
            edits = [pool.submit(lean_run, "some.txt", *(f"edit{i}.txt" for i in g)) for g in groups]
            rust = answers([tmp / "pinned/pinned"], tmp, env, cases)
            coverage(cases, rust)
            for k, job in enumerate(leans):
                ServerPath.agree("published text", cases[k::WORKERS], rust[k::WORKERS], job.result())
            lean = {i: job.result()[n * len(some):(n + 1) * len(some)] for g, job in zip(groups, edits) for n, i in enumerate(g)}
            changes = []
            for i, group in enumerate(GROUPS):
                built[i].result()
                out = answers([tmp / f"edit{i}/pinned"], tmp, env, some)
                moved = [sum(a != b for a, b in zip(rust[e:len(some):12], out[e::12])) for e in range(12)]
                for edit in group:
                    need(all(moved[e] for e in edit[3]), f"compiled Rust does not show the edit {edit}: {moved}")
                    changes.append(sum(moved[e] for e in edit[3]))
                named = {e for edit in group for e in edit[3]}
                need(not any(n for e, n in enumerate(moved) if e not in named), f"edits {i} change other methods: {moved}")
                ServerPath.agree(f"edits {[e[:3] for e in group]}", some, out, lean[i])
    received = sum(1 for o in rust if not o.startswith(" |"))
    print(f"{len(ITEMS)} items equal upstream, and the {len(ServerPath.ITEMS)} of ServerProof. {len(ALTERED) + 1} altered copies are noticed.\n"
          f"The parsed text and compiled Rust agree on {CASES} requests to the twelve methods. A pipeline received a query in {received} of them.\n"
          f"They agree on {EDIT_CASES} requests for each of {len(GROUPS)} programs with {len(changes)} edits. Each edit changes {min(changes)} to {max(changes)} answers, "
          "on each method that it names and on no other.")


if __name__ == "__main__":
    main()
