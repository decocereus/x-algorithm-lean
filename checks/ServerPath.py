#!/usr/bin/env python3
"""Check ServerPath.lean and ServerProof/ against an upstream checkout.

    python3 -B checks/ServerPath.py /path/to/x-algorithm

1. The 28 items in ServerProof/Source.lean must equal upstream byte for byte. The comparison must notice each edit below.
2. What ServerProof/ takes from upstream without parsing it: the fields of a query and of a feed, which functions are
   `async`, and that the For You pipeline replaces neither a wrapper of the runner nor `spawned_hydrators`.
3. The pinned request path is compiled with the stand-ins of checks/Entry.py, except that `execute_traced`,
   `execute_instrumented` and `scope` are upstream's here. `execute_stages` is a stand-in that returns random items.
   Random requests go to the four For You methods. Lean runs the parsed text, in the world of the theorems, on the same
   requests. The query that the pipeline receives, the response and the calls to the profile services, the pipeline and
   Jetfuel must agree. Clients may also hang or panic.
4. The same with deliberate edits of the text. Each must change what compiled Rust does, and Lean must follow it.
5. **Server and runner together.** The same server is compiled with X's whole candidate-pipeline crate, so that the
   real `execute_stages` answers it. The For You pipeline then has test components of each kind that the published one
   has. Lean runs `around` of ServerPath.lean, the server of `around_text`, with the same components. The query on
   entry, the response, the calls and the input of the side effects must agree. Edits of the server and of the runner
   must show in it.
6. **Patterns.** `for_request` in ServerProof/Refused.lean must equal upstream, and the theorem about it must list what
   compiled Rust returns for each `RequestType`. Compiled Rust also runs every function of `patterns_read` on every value
   there and must give the listed answers. It takes the first arm for patterns of `patterns_refused` that the evaluator
   leaves without a meaning, so going on to the next arm would be wrong.

No proof is checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms. This
script compiles the same definitions with their proofs left out, because it only runs them. Standard library only, plus
`lean` and `rustc`. Work happens in a temporary folder.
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
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 4000, 600, min(4, os.cpu_count() or 1)
JOINED_CASES = 2000
SERVER, FOR_YOU, QUERY = "home-mixer/server.rs", "home-mixer/for_you_server.rs", "home-mixer/models/query.rs"
CONFIG, HOOD, HEADS = "home-mixer/params/config.rs", "home-mixer/util/under_the_hood.rs", "home-mixer/util/heads_card.rs"
RUNNER, SUMMARY = "candidate-pipeline/candidate_pipeline.rs", "candidate-pipeline/pipeline_summary.rs"
CRATE = ["candidate_pipeline", "filter", "hydrator", "pipeline_summary", "query_hydrator", "scorer", "selector", "side_effect", "source", "util"]
PIPELINE = "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs"
# Name in ServerProof.Src, file, how the item starts.
ITEMS = [
    ("viewerTimeout", SERVER, "const VIEWER_ROLES_TIMEOUT_MS"),
    ("traceUsers", CONFIG, "pub const TRACE_USER_IDS"),
    ("testUsers", CONFIG, "pub const TEST_USER_IDS"),
    ("build", SERVER, "    pub async fn build("),
    ("evaluateFeatureSwitches", SERVER, "    fn evaluate_feature_switches("),
    ("fetchViewerData", SERVER, "    async fn fetch_viewer_data("),
    ("fetchResurrectionTime", SERVER, "    async fn fetch_resurrection_time("),
    ("newQuery", QUERY, "    pub fn new("),
    ("currentTimeMs", QUERY, "pub fn current_time_ms("),
    ("forYouHandler", SERVER, "    async fn get_for_you_feed("),
    ("debugForYouHandler", SERVER, "    async fn get_debug_for_you_feed("),
    ("forYouUrtHandler", SERVER, "    async fn get_for_you_feed_urt("),
    ("debugForYouUrtHandler", SERVER, "    async fn get_debug_for_you_feed_urt("),
    ("getForYouFeed", FOR_YOU, "    pub(crate) async fn get_for_you_feed("),
    ("getForYouFeedUrt", FOR_YOU, "    pub(crate) async fn get_for_you_feed_urt("),
    ("isViewerVisible", HOOD, "pub fn is_viewer_visible_request("),
    ("traceRoute", HOOD, "pub const TRACE_FRAME_ROUTE"),
    ("traceFrame", HOOD, "pub async fn trace_frame("),
    ("cardRoute", HEADS, "pub const HEADS_CARD_ROUTE"),
    ("budget", HEADS, "const BUDGET"),
    ("eligible", HEADS, "pub fn eligible("),
    ("shows", HEADS, "pub fn shows("),
    ("addCards", HEADS, "pub async fn add_cards("),
    ("cardFrame", HEADS, "fn card_frame("),
    ("execute", RUNNER, "    async fn execute("),
    ("executeTraced", RUNNER, "    async fn execute_traced("),
    ("executeInstrumented", RUNNER, "    async fn execute_instrumented("),
    ("scope", SUMMARY, "pub async fn scope<"),
]
# Name of the item, text in it, replacement.
EDITS = [
    ("viewerTimeout", "200", "300"),
    ("testUsers", "123, 234", "123"),
    ("build", "proto_query.in_network_only || viewer_data.allow_for_you_recommendations == Some(false)", "proto_query.in_network_only"),
    ("build", "is_under_the_hood_request && query.params.get(params::EnableUnderTheHood)", "is_under_the_hood_request"),
    ("build", "            proto_query.seen_ids,\n            proto_query.served_ids,", "            proto_query.served_ids,\n            proto_query.seen_ids,"),
    ("evaluateFeatureSwitches", "if !inputs.fs_overrides", "if inputs.fs_overrides"),
    ("fetchViewerData", "Ok(Ok(data)) => data", "Ok(Ok(_)) => ViewerData::default()"),
    ("fetchResurrectionTime", "Ok(Ok(ts)) => ts", "Ok(Ok(_)) => None"),
    ("newQuery", "is_top_request: false", "is_top_request: true"),
    ("debugForYouHandler", "        query.return_backbone_scores = true;\n", ""),
    ("debugForYouUrtHandler", "                fs_overrides,\n", "                Default::default(),\n"),
    ("forYouUrtHandler", "strato_ctx.is_polling || proto_query.is_polling", "proto_query.is_polling"),
    ("getForYouFeed", "                0,\n", "                items.len(),\n"),
    ("getForYouFeed", "filter(|_| show_frame)", "filter(|_| true)"),
    ("getForYouFeed", "            && !result.query.under_the_hood_trace_limited\n", ""),
    ("getForYouFeed", "if params::TEST_USER_IDS", "if !params::TEST_USER_IDS"),
    ("getForYouFeed", "rendered.filter(|_| result.query.is_under_the_hood_request)", "rendered"),
    ("getForYouFeedUrt", ".then_some(query.request_id)", ".then_some(query.user_id)"),
    ("isViewerVisible", "!query.is_polling\n        && ", ""),
    ("traceFrame", "Ok(None) => return None", "Ok(None) => String::new()"),
    ("eligible", "        && !query.is_under_the_hood_request\n", ""),
    ("shows", "|| query.under_the_hood_setting_enabled", "|| !query.under_the_hood_setting_enabled"),
    ("budget", "300", "200"),
    ("addCards", "|&(j, _)| j == i", "|&(j, _)| j + 1 == i"),
    ("addCards", "            occurrence += 1;\n", ""),
    ("cardFrame", "        occurrence,\n", "        occurrence: 0,\n"),
    ("scope", "    (output, trace)\n}", "    (output, None)\n}"),
]
# Edits for the server with the real runner: file, text in it, replacement, and the item that Lean edits too, if it is one of ITEMS.
JOINED_EDITS = [
    (FOR_YOU, "let mut items = result.selected_candidates;", "let mut items = result.retrieved_candidates;", "getForYouFeed"),
    (FOR_YOU, "let mut items = result.selected_candidates;", "let mut items = result.filtered_candidates;", "getForYouFeed"),
    (SERVER, "proto_query.in_network_only || viewer_data.allow_for_you_recommendations == Some(false)", "false", "build"),
    (RUNNER, "self.hydrate_query(query).await", "query", None),
    (RUNNER, "        let hydrated_query = self.hydrate_dependent_query(hydrated_query).await;\n", "", None),
    (RUNNER, "self.filter_post_selection(&hydrated_query, post_selection_hydrated_candidates)", "(post_selection_hydrated_candidates, Vec::new())", None),
    (RUNNER, "self.result_size_for(&hydrated_query)\n                .min(final_candidates.len()),", "final_candidates.len(),", None),
    (RUNNER, "non_selected_candidates.extend(truncated_candidates);", "", None),
    (RUNNER, "        self.run_side_effects(input);\n", "", None),
]
# Changes outside the embedded text that `structure` must notice.
ALTERED = [
    (QUERY, "    pub in_network_only: bool,\n    pub request_type: RequestType,\n", "    pub request_type: RequestType,\n    pub in_network_only: bool,\n"),
    (QUERY, "    pub is_preview: bool,\n    pub is_polling: bool,\n", "    pub is_preview: bool,\n    pub is_polling: bool,\n    pub is_new: bool,\n"),
    (FOR_YOU, "    pub items: Vec<FeedItem>,\n", "    pub items: Vec<FeedItem>,\n    pub more: bool,\n"),
    (SERVER, "    async fn fetch_viewer_data(", "    fn fetch_viewer_data("),
    (PIPELINE, "    fn sources(&self)", "    fn spawned_hydrators(&self, _: &ScoredPostsQuery) {}\n    fn sources(&self)"),
    (PIPELINE, "    fn sources(&self)", "    async fn execute_traced(&self) {}\n    fn sources(&self)"),
]


def fail(text):
    raise SystemExit(f"ServerPath: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def once(text, part, where):
    need(text.count(part) == 1, f"{where}: {part!r} occurs {text.count(part)} times")
    return text.index(part)


def grab(text, start, where):
    """The item that begins with `start`. A constant ends with its semicolon, a function with the brace at its own indent."""
    i = once(text, start, where)
    if "const " in start:
        return text[i:text.index(";\n", i) + 1]
    close = "\n" + " " * (len(start) - len(start.lstrip())) + "}\n"
    return text[i:text.index(close, i) + len(close) - 1]


def upstream(files):
    return {name: grab(files[file], start, file) for name, file, start in ITEMS}


def embedded():
    text = (ROOT / "ServerProof/Source.lean").read_bytes().decode()
    found = re.findall(r'^-- (\S+)\nserver_item (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(text.count("server_item") == len(found) == len(ITEMS), "ServerProof/Source.lean does not hold the 28 items alone")
    return {name: (file, body) for file, name, body in found}


def different(files, have):
    """The items whose text is not upstream's."""
    want = upstream(files)
    return [n for n, file, _ in ITEMS if have.get(n) != (file, want[n])]


def edited(files, edit):
    """The files and the item after one edit."""
    name, old, new = edit
    file, start = next((f, s) for n, f, s in ITEMS if n == name)
    item = grab(files[file], start, file)
    once(item, old, name)
    text = item.replace(old, new)
    return {**files, file: files[file].replace(item, text)}, text


def fields(text, start, where):
    return re.findall(r"^    (?:pub )?(\w+):", grab(text, start, where), re.M)


def structure(files):
    """What the Lean files say about upstream outside the embedded text."""
    values, semantics = ((ROOT / f"ServerProof/{n}.lean").read_text() for n in ("Values", "Semantics"))
    listed = values[once(values, "def Query.fields ", "Values"):once(values, "/-- Read a query back.", "Values")]
    want = fields(files[QUERY], "pub struct ScoredPostsQuery {", QUERY)
    need(len(want) > 80 and re.findall(r'\("(\w+)", ', listed) == want, "Query.fields are not the fields of ScoredPostsQuery")
    need(fields(files[FOR_YOU], "pub(crate) struct ForYouFeedOutput {", FOR_YOU) == ["items", "pipeline_trace"], "ForYouFeedOutput has other fields")
    marks = semantics[once(semantics, "def isAsync ", "Semantics"):once(semantics, "abbrev Ev (X E", "Semantics")]
    marked = {m.split("::")[-1] for m in re.findall(r'm == "([\w:]+)"', marks)}
    unparsed = {"get_viewer_data_with_fields", "fetch", "post_frame", "join_all", "execute_stages"}
    parsed = {re.search(r"fn (\w+)", t).group(1) for t in upstream(files).values() if re.match(r"\s*(pub(\(crate\))? )?async fn", t)}
    need(marked == unparsed | {n for n in parsed if "debug" not in n}, f"isAsync does not name the async functions: {sorted(marked ^ (unparsed | parsed))}")
    # The runner's wrappers are default methods. Only one pipeline of the release replaces `spawned_hydrators`.
    pipeline = files[PIPELINE]
    body = pipeline[once(pipeline, "CandidatePipeline<ScoredPostsQuery, FeedItem> for ForYouCandidatePipeline", PIPELINE):]
    own = set(re.findall(r"\bfn (\w+)", body))
    need("sources" in own, "the For You pipeline has no sources")
    taken = own & {"execute", "execute_traced", "execute_instrumented", "execute_stages", "spawned_hydrators", "hydrate_query",
                   "hydrate_dependent_query", "fetch_candidates", "hydrate", "filter", "score", "select", "hydrate_post_selection", "filter_post_selection"}
    need(not taken, f"the For You pipeline replaces {sorted(taken)}")


# --- Rust ---------------------------------------------------------------------------

LOCAL = r"""
  /// A task-local value: it is there while the future of its scope is polled.
  pub struct LocalKey<T: 'static>(pub &'static std::thread::LocalKey<std::cell::RefCell<Option<T>>>);
  impl<T> LocalKey<T> {
    pub fn try_with<R>(&'static self, f: impl FnOnce(&T) -> R) -> Result<R, ()> { self.0.with(|c| c.borrow().as_ref().map(f).ok_or(())) }
    pub fn with<R>(&'static self, f: impl FnOnce(&T) -> R) -> R { self.try_with(f).unwrap() }
    pub async fn scope<F: std::future::Future>(&'static self, v: T, f: F) -> F::Output {
      let mut v = Some(v); let mut f = std::pin::pin!(f);
      std::future::poll_fn(move |cx| { let old = self.0.with(|c| c.replace(v.take())); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f.as_mut().poll(cx)));
        v = self.0.with(|c| c.replace(old)); r.unwrap_or_else(|e| std::panic::resume_unwind(e)) }).await } }
  macro_rules! task_local { (static $n:ident: $t:ty;) => { static $n: tokio::LocalKey<$t> = {
    std::thread_local! { static CELL: std::cell::RefCell<Option<$t>> = const { std::cell::RefCell::new(None) }; } tokio::LocalKey(&CELL) }; } }
  pub(crate) use task_local;
"""


def swap(text, old, new, count=1):
    need(text.count(old) == count, f"checks/Entry.py: {old!r} occurs {text.count(old)} times")
    return text.replace(old, new)


# What X's candidate-pipeline crate uses beyond the stand-ins of checks/Entry.py. A spawned task is kept for later.
SPAWN = r"""
  std::thread_local! { pub static SPAWNED: std::cell::RefCell<Vec<std::pin::Pin<Box<dyn std::future::Future<Output = ()>>>>> = const { std::cell::RefCell::new(vec![]) }; }
  pub fn spawn<F: std::future::Future<Output = ()> + 'static>(f: F) { crate::ext::world(|w| w.calls.push("spawn".into())); SPAWNED.with(|s| s.borrow_mut().push(Box::pin(f))) }
  /// Only `run_spawned_hydrators` uses this. The For You pipeline does not get there, as `structure` checks.
  pub mod task { pub struct JoinError; impl JoinError { pub fn is_panic(&self) -> bool { false } pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { unreachable!() } }
    pub struct JoinSet<T>(Option<T>); impl<T> JoinSet<T> { pub fn new() -> Self { Self(None) } pub fn spawn(&mut self, _: impl std::future::Future<Output = T>) { unreachable!() }
      pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> { None } } }
"""
TRACING = r"""
  pub mod field { pub struct Empty; }
  #[derive(Clone, Copy)] pub struct Level; impl Level { pub const INFO: Level = Level; }
  impl Span { pub fn current() -> Span { Span } pub fn record<T>(&self, _: &str, _: T) {} }
  pub use helper::instrument;
"""
STATS = r"""
  pub enum HistogramBuckets { Bucket0To50 } impl R { pub fn observe(&self, _: &str, _: &[(&str, &str)], _: f64, _: HistogramBuckets) {} }
  pub fn with_scoped_metric_labels<F>(_: Vec<(String, String)>, f: F) -> F { f }
"""
RPC = r"""
  pub fn current_deadline() -> Option<std::time::Instant> { None }
  #[derive(Clone, Copy)] pub struct CallContext { pub deadline: Option<std::time::Instant> } impl CallContext { pub fn scope<F>(self, f: F) -> F { f } }
"""
# The For You pipeline of the joined program. Each kind of component that the published pipeline has is here, and it has
# no others. What they do is made up. It depends on the query, on the item and on what the stage before did.
COMPONENTS = r"""
  use crate::ext::{world, xai_candidate_pipeline::{filter::*, hydrator::*, query_hydrator::*, scorer::*, selector::*, side_effect::*, source::*}}; use std::sync::Arc;
  type Q = ScoredPostsQuery; type C = FeedItem;
  fn leak<T: ?Sized>(v: Vec<Box<T>>) -> &'static [Box<T>] { Box::leak(v.into_boxed_slice()) }
  struct Setting; struct Limited; struct Third(usize); struct Keep(i32, i32, bool); struct Turned; struct Record;
  #[helper::boxed] impl QueryHydrator<Q> for Setting {
    fn enable(&self, q: &Q) -> bool { world(|w| { w.calls.push("pipeline".into()); w.seen_query = Some(q.clone()) }); true }
    async fn hydrate(&self, q: &Q) -> Result<Q, String> { if q.prediction_id % 5 == 0 { return Err("down".into()) } Ok(Q { under_the_hood_setting_enabled: world(|w| w.setting), ..q.clone() }) }
    fn update(&self, q: &mut Q, h: Q) { q.under_the_hood_setting_enabled = h.under_the_hood_setting_enabled } }
  #[helper::boxed] impl QueryHydrator<Q> for Limited {
    fn enable(&self, q: &Q) -> bool { q.under_the_hood_setting_enabled || q.prediction_id % 7 != 0 }
    async fn hydrate(&self, q: &Q) -> Result<Q, String> { Ok(Q { under_the_hood_trace_limited: world(|w| w.limited), ..q.clone() }) }
    fn update(&self, q: &mut Q, h: Q) { q.under_the_hood_trace_limited = h.under_the_hood_trace_limited } }
  #[helper::boxed] impl Source<Q, C> for Third {
    fn enable(&self, q: &Q) -> bool { self.0 != 2 || !q.in_network_only }
    async fn source(&self, q: &Q) -> Result<Vec<C>, String> { if self.0 == 1 && q.prediction_id % 4 == 0 { return Err("down".into()) }
      Ok(world(|w| w.items.iter().enumerate().filter(|(i, _)| i % 3 == self.0).map(|(_, x)| x.clone()).collect())) } }
  impl Filter<Q, C> for Keep {
    fn enable(&self, q: &Q) -> bool { !self.2 || q.in_network_only }
    fn filter(&self, _: &Q, cs: Vec<C>) -> FilterResult<C> { FilterResult::partition(cs, |c| c.position.rem_euclid(self.0) != self.1) } }
  impl Selector<Q, C> for Turned { fn score(&self, _: &C) -> f64 { 0.0 }
    fn select(&self, _: &Q, mut cs: Vec<C>) -> SelectResult<C> { cs.reverse(); let non_selected = cs.split_off(cs.len().min(7)); SelectResult { selected: cs, non_selected } } }
  #[helper::boxed] impl SideEffect<Q, C> for Record {
    async fn side_effect(&self, i: Arc<SideEffectInput<Q, C>>) -> Result<(), String> {
      use crate::P; let q = &i.query;
      world(|w| w.effects = format!("{} {} {} {} {} {} {}", q.user_id, q.prediction_id, q.in_network_only.p(), q.under_the_hood_setting_enabled.p(), q.under_the_hood_trace_limited.p(), i.selected_candidates.p(), i.non_selected_candidates.p())); Ok(()) } }
  pub mod for_you_candidate_pipeline { pub struct ForYouCandidatePipeline; }
  #[helper::boxed] impl CandidatePipeline<Q, C> for for_you_candidate_pipeline::ForYouCandidatePipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { leak(vec![Box::new(Setting)]) }
    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { leak(vec![Box::new(Limited)]) }
    fn sources(&self) -> &[Box<dyn Source<Q, C>>] { leak(vec![Box::new(Third(0)), Box::new(Third(1)), Box::new(Third(2))]) }
    fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &[] }
    fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { leak(vec![Box::new(Keep(5, 3, false)), Box::new(Keep(4, 1, true))]) }
    fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { &[] }
    fn selector(&self) -> &dyn Selector<Q, C> { &Turned }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &[] }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { leak(vec![Box::new(Keep(7, 5, false))]) }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { Arc::new(vec![Box::new(Record)]) }
    fn result_size(&self) -> usize { 5 } }
  macro_rules! pipe { ($($m:ident $t:ident $c:ident)*) => { $(pub mod $m { pub struct $t; } #[helper::boxed] impl CandidatePipeline<Q, $c> for $m::$t {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { unreachable!() } fn sources(&self) -> &[Box<dyn Source<Q, $c>>] { unreachable!() }
    fn hydrators(&self) -> &[Box<dyn Hydrator<Q, $c>>] { unreachable!() } fn filters(&self) -> &[Box<dyn Filter<Q, $c>>] { unreachable!() }
    fn scorers(&self) -> &[Box<dyn Scorer<Q, $c>>] { unreachable!() } fn selector(&self) -> &dyn Selector<Q, $c> { unreachable!() }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, $c>>] { unreachable!() } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, $c>>] { unreachable!() }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, $c>>>> { unreachable!() } fn result_size(&self) -> usize { unreachable!() } })* } }
  pipe! { following_candidate_pipeline FollowingCandidatePipeline FeedItem ranked_following_candidate_pipeline RankedFollowingCandidatePipeline FeedItem
    phoenix_candidate_pipeline PhoenixCandidatePipeline PostCandidate phoenix_scores_pipeline PhoenixScoresPipeline PostCandidate } }
"""


def recorded():
    """Entry.py's stand-ins, with a record of the calls and with clients that may panic."""
    ext = swap(Entry.EXT, "pub mod tokio {\n", "pub mod tokio {\n" + LOCAL)
    ext = swap(ext, "pub struct World {\n", "pub struct World { pub calls: Vec<String>, pub effects: String,\n")
    ext = swap(ext, "  pub fn answer<'a, T: Clone + 'a>(", "  /// A client that is `on` panics instead of answering with an error.\n"
               "  pub fn grim<'a, T: 'a>(on: bool, f: super::Fut<'a, Result<T, String>>) -> super::Fut<'a, Result<T, String>> {\n"
               "    Box::pin(async move { let r = f.await; if on && r.is_err() { panic!() } r }) }\n"
               "  pub fn answer<'a, T: Clone + 'a>(")
    ext = swap(ext, "w.trace_reply.clone() }", "w.calls.push(\"trace:stages\".into()); w.trace_reply.clone() }")
    ext = swap(ext, "next().unwrap().parse().unwrap();", "next().unwrap().parse().unwrap(); let has = |s: &str| body.contains(s);\n"
               "w.calls.push(format!(\"card:{id}:{}:{}\", if has(\"\\\"placement\\\":\\\"post\\\"\") { \"post\" } else if has(\"\\\"placement\\\":\\\"row\\\"\") { \"row\" } else { \"?\" }, has(\"\\\"value_model\\\"\")));")
    ext = swap(ext, "clock::answer(world(|w| match route {", "clock::grim(if route.ends_with(\"trace\") { world(|w| w.prediction_id % 10 == 5) } else {\n"
               "body.split(\"\\\"tweet_id\\\":\\\"\").nth(1).unwrap().split('\"').next().unwrap().parse::<u64>().unwrap() % 3 == 0 }, clock::answer(world(|w| match route {")
    ext = swap(ext, "_ => panic!(\"{route}\") })) }", "_ => panic!(\"{route}\") }))) }")
    main = swap(Entry.MAIN, "fn get_viewer_data_with_fields<'a>(&'a self, _: u64, _: &'a [i32]) -> Fut<'a, Result<ViewerData, String>> { clock::answer(world(|w| w.viewer.clone()))",
                "fn get_viewer_data_with_fields<'a>(&'a self, id: u64, fields: &'a [i32]) -> Fut<'a, Result<ViewerData, String>> { world(|w| w.calls.push(format!(\"viewer:{id}:{}\", fields.len()))); clock::grim(world(|w| w.prediction_id % 10 == 7), clock::answer(world(|w| w.viewer.clone())))")
    main = swap(main, "for MockResurrectionDateClient { fn fetch(&self, _: u64) -> Fut<'_, Result<Option<i64>, String>> { clock::answer(world(|w| w.revived.clone()))",
                "for MockResurrectionDateClient { fn fetch(&self, id: u64) -> Fut<'_, Result<Option<i64>, String>> { world(|w| w.calls.push(format!(\"revived:{id}\"))); clock::grim(world(|w| w.prediction_id % 10 == 8), clock::answer(world(|w| w.revived.clone())))")
    main = swap(main, "let out = match endpoint {", "let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match endpoint {")
    main = swap(main, "    _ => unreachable!() };\n  let seen", "    _ => unreachable!() })).unwrap_or_else(|_| Some(\"PANIC\".into()));\n  let seen")
    main = swap(main, "fn main() {\n", "fn main() { std::panic::set_hook(Box::new(|_| {}));\n")
    # The calls beside a panic are not compared.
    main = swap(main, "| {source}\", seen.as_ref().map_or(\"none\".into(), query_text), out.unwrap_or(\"hangs\".into()))",
                "| {}\", seen.as_ref().map_or(\"none\".into(), query_text), out.clone().unwrap_or(\"hangs\".into()), if out.as_deref() == Some(\"PANIC\") { if world(|w| w.trace_reply.hangs) { \"- trace hangs\" } else { \"-\" }.into() } else { world(|w| w.calls.join(\" \")) })")
    return ext, main


def harness(files):
    """The program whose `execute_stages` is a stand-in, inside upstream's wrappers."""
    texts = upstream(files)
    summary = files[SUMMARY]
    ext, main = recorded()
    ext = swap(ext, "pub mod pipeline_summary { TRACE_STRUCTS }", "\n".join([
        "pub mod pipeline_summary { use std::cell::RefCell; use std::future::Future; use crate::ext::tokio::{self, time::Instant};",
        "TRACE_STRUCTS", "tokio::task_local! { static ACTIVE: RefCell<Option<PipelineSummary>>; }", texts["scope"],
        grab(summary, "struct PipelineSummary {", SUMMARY), "impl PipelineSummary {", grab(summary, "    fn new(pipeline:", SUMMARY),
        grab(summary, "    fn finish(mut self) -> PipelineTrace {", SUMMARY), "}", grab(summary, "fn with_active(", SUMMARY),
        "/// What the stages of the pipeline would have collected.",
        "pub fn collected(t: Option<PipelineTrace>) { ACTIVE.with(|s| *s.borrow_mut() = t.map(|trace| PipelineSummary { start: Instant::now(), trace })) } }"]))
    ext = swap(ext, "      async fn execute_traced(&self, query: Q) -> (PipelineResult<Q, C>, Option<super::pipeline_summary::PipelineTrace>);\n"
               "      async fn execute(&self, query: Q) -> PipelineResult<Q, C> { self.execute_traced(query).await.0 } } }",
               "fn name(&self) -> &'static str { \"pipeline\" }\nasync fn execute_stages(&self, query: Q) -> PipelineResult<Q, C>;\n"
               + "\n".join(texts[n] for n in ("execute", "executeTraced", "executeInstrumented")) + "} }")
    ext = swap(ext, "pub mod candidate_pipeline { use std::sync::Arc;", "pub mod candidate_pipeline { use std::{any::type_name_of_val, sync::Arc}; "
               "use super::pipeline_summary::{self, PipelineTrace};\n"
               "mod xai_stats_receiver { pub fn with_scoped_metric_labels<F>(_: Vec<(String, String)>, f: F) -> F { f } }")
    main = swap(main, "async fn execute_traced(&self, q: ScoredPostsQuery) -> (PipelineResult<ScoredPostsQuery, $c>, Option<PipelineTrace>) { let v = world(|w| w.$f.clone()); answer(q, v) }",
                "async fn execute_stages(&self, q: ScoredPostsQuery) -> PipelineResult<ScoredPostsQuery, $c> { let v = world(|w| { w.calls.push(\"pipeline\".into()); w.$f.clone() });\n"
                "      let (r, t) = answer(q, v); crate::ext::xai_candidate_pipeline::pipeline_summary::collected(t); r }")
    return ext, main


def joined_harness(files):
    """The program with X's whole candidate-pipeline crate. Its files become modules here, so `crate` gets a longer path,
    and `async_trait` boxes futures as the real macro does, without `Send`. Nothing else in them is changed."""
    ext, main = recorded()
    ext = swap(ext, "pub mod tokio {\n", "pub mod tokio {\n" + SPAWN)
    ext = swap(ext, "pub mod tracing {\n", "pub mod tracing {\n" + TRACING)
    ext = swap(ext, "quiet as info, quiet as warn", "quiet as info, quiet as warn, quiet as error")
    ext = swap(ext, "pub mod xai_stats_receiver { ", "pub mod xai_stats_receiver { " + STATS)
    ext = swap(ext, "pub mod xai_x_rpc { ", "pub mod xai_x_rpc { " + RPC)
    ext = swap(ext, "pub mod strum { pub use helper::Display; }", "pub mod strum { pub use helper::{Display, IntoStaticStr}; }")
    home = "crate::ext::xai_candidate_pipeline::"
    crate = "pub const SPAN_LEVEL: crate::ext::tracing::Level = crate::ext::tracing::Level::INFO;\n"
    for name in CRATE:
        text = files[f"candidate-pipeline/{name}.rs"].replace("crate::", home).replace("use tonic::async_trait;", "use helper::boxed as async_trait;")
        crate += f"pub mod {name} {{ use crate::ext::*;\n{text}}}\n"
    start, end = once(ext, "  pub mod pipeline_summary { TRACE_STRUCTS }", "EXT"), once(ext, "  pub mod component_library {", "EXT")
    ext = ext[:start] + crate + ext[end:]
    start, end = once(main, "  /// Records the query, then returns", "MAIN"), once(main, "pub mod side_effects {", "MAIN")
    main = main[:start] + COMPONENTS + main[end:]
    # The stages time themselves, so only whether there is a trace is compared.
    main = swap(main, "x => format!(\"{} {}\", x.items.p(), x.pipeline_trace.p())", "x => format!(\"{} {}\", x.items.p(), x.pipeline_trace.is_some().p())", 2)
    main = swap(main, "  let seen = world(|w| w.seen_query.take());\n", "  let seen = world(|w| w.seen_query.take());\n"
                "  assert!(world(|w| w.effects.is_empty()), \"the response waited for the side effects\");\n"
                "  for task in ext::tokio::SPAWNED.take() { clock::run(1, task).unwrap(); }\n")
    main = swap(main, "| {}\", seen.as_ref()", "| {} | {}\", seen.as_ref()")
    main = swap(main, "world(|w| w.calls.join(\" \")) })", "world(|w| w.calls.join(\" \")) }, world(|w| w.effects.clone()))")
    main = swap(main, "pub trait ResurrectionDateClient {", "pub trait ResurrectionDateClient: Send + Sync {")  # as upstream
    source = "home-mixer/sources/scored_posts_source.rs"
    return ext, main, {**files, source: swap(files[source], "use tonic::async_trait;", "use helper::boxed as async_trait;")}


def build_rust(tmp, files, env, optimize, joined=False):
    """Compile Entry.py's program with the stand-ins above. Its other text comes from `files`."""
    class Run:
        @staticmethod
        def run(args, *rest):
            return Entry.run([a for a in args if optimize or a != "-O"], *rest)
    tmp.mkdir()
    helper = Entry.HELPER
    if joined:
        ext, main, files = joined_harness(files)
        macros = StageRunner.MACROS[once(StageRunner.MACROS, "#[proc_macro_attribute] pub fn instrument", "MACROS"):]
        helper += "use proc_macro::{Delimiter, Group, TokenTree as T};\n" + swap(swap(macros, "pub fn async_trait(", "pub fn boxed("), " + Send + 'at>>", " + 'at>>")
    else:
        ext, main = harness(files)
    # The function reads its templates and its runner from its globals. Give it a copy of those.
    build = type(Entry.build_rust)(Entry.build_rust.__code__, {**vars(Entry), "HELPER": helper, "EXT": ext, "MAIN": main, "run": Run.run})
    return build(tmp, files, env)


# --- Lean ---------------------------------------------------------------------------

DRIVER = r'''
open Bridge (Rs)

/-- What the unpublished crates hold. -/
inductive Ext
  | none
  | context (s : Option StratoContext)
  | switches (l : List (String × String))
  | trace (t : Trace)
  | wire (t : WireTrace)
  | item (i : Item)
  | timeline (t : Timeline)
abbrev VX := ServerProof.V Ext
abbrev Runner (K : Type) := ServerProof.Query Ext → ServerProof.M (ServerProof.Event Ext K) Empty (ServerProof.Answer Ext)

/-- The outside of one request. -/
structure Case where
  endpoint : Nat
  tick : Nat
  predictionId : Nat
  nowId : Int
  encodes : Bool
  base : List (String × String)
  strato : Option StratoContext
  viewer : Remote ViewerData
  revived : Remote (Option Int)
  trace : Remote (Option String)
  cards : List (Nat × Remote (Option String))
  setting : Bool
  limited : Bool
  items : List FeedItem
  collected : Option Trace

/-- A task that wakes only at multiples of `tick` polls at the first one after the limit. A reply that is there by then is used. -/
def Case.reply {α : Type} (c : Case) (grim : Bool) (limit : Nat) : Remote α → ServerProof.Remote (Option α)
  | .returns ms a =>
    let late := decide (ms ≤ (limit + c.tick - 1) / c.tick * c.tick)
    -- A client that is `grim` panics instead of answering with an error.
    if a.isNone && grim then .panics ms late else .returns ms late a
  | .hangs => .hangs

def pairsOf : Ext → List (String × String) | .switches l => l | _ => []
def toItem : FeedItem → ServerProof.FeedItem Ext
  | ⟨n, .post p⟩ => ⟨n, .post p⟩
  | ⟨n, .frame f⟩ => ⟨n, .frame f⟩
  | ⟨n, .unset⟩ => ⟨n, .unset⟩
  | ⟨n, i⟩ => ⟨n, .other (.item i)⟩
def otherItem : Ext → Item
  | .item (.post _) => .unset
  | .item i => i
  | _ => .unset
def itemOf : ServerProof.Item Ext → Item | .post p => .post p | .frame f => .frame f | .other x => otherItem x | .unset => .unset
def fromItem (i : ServerProof.FeedItem Ext) : FeedItem := ⟨i.position, itemOf i.item⟩
def wireOf : Ext → WireTrace | .wire t => t | _ => .mk "" 0 [] ""
def traceOf : Ext → Trace | .trace t => t | _ => .mk "" "" 0 []

/-- `make_urt_timeline` is not parsed. Entry.lean stands for it, on the arguments that the text gives it. -/
def Case.timeline (c : Case) : List VX → Ext
  | [items, cursor, .str context, .int app, .nat viewer, _, _, nonce, _, _, _, _] =>
    match ServerProof.asItems items, ServerProof.dec cursor, ServerProof.dec nonce with
    | some items, some cursor, some nonce => .timeline (ForYou.Entry.timeline client c.nowId .home
        { cursor, context := client.context context, clientAppId := app, viewerId := viewer, nonce, page := "for_you" } (items.map fromItem))
    | _, _, _ => .none
  | _ => .none

/-- Deliberate edits: the published tree and the new one. -/
abbrev Edits := List (Rs × Rs)
def Edits.of (E : Edits) (f : Rs) : Rs := ((E.find? fun e => e.1 == f).map (·.2)).getD f
/-- A limit in ms, read from its text. -/
def Edits.limit (E : Edits) (f : Rs) : Nat := match (ServerProof.Services.valueOf (E.of f) : Option VX) with
  | some (.nat n) | some (.dur n) => n
  | _ => 0

/-- The stand-in for `execute_stages`. -/
def Case.given (c : Case) : Runner Unit := fun q =>
  ServerProof.record (.call ⟨.obj "ForYouCandidatePipeline", "execute_stages", [ServerProof.queryV q]⟩) <|
    pure ⟨[], [], c.items.map toItem, { q with underTheHoodSettingEnabled := c.setting, underTheHoodTraceLimited := c.limited }⟩

def Case.services {K : Type} (c : Case) (E : Edits) (runner : Runner K) : ServerProof.Services Ext K where
  viewer _ _ := c.reply (c.predictionId % 10 == 7) (E.limit ServerProof.Src.viewerTimeout) c.viewer
  revived _ _ := c.reply (c.predictionId % 10 == 8) (E.limit ServerProof.Src.viewerTimeout) c.revived
  jetfuel route body _ _ :=
    -- The trace call has no limit.
    if route = traceRoute then c.reply (c.predictionId % 10 == 5) 0 c.trace
    else
      let id := ((body.splitOn ":").headD "").toNat!
      c.reply (id % 3 == 0) (E.limit ServerProof.Src.budget) ((c.cards.reverse.lookup id).getD (.returns 0 (some none)))
  stages := runner
  clock _ := some 0
  predictionId _ := c.predictionId
  requestId n _ := if n = 0 then 777 else n
  matched _ _ := .switches c.base
  override x k v := .switches (pairsOf x ++ [(k, v)])
  toParams x := x
  flags x := ⟨evalSwitches (pairsOf x) ServerProof.noInputs, false, false⟩
  viewerDefault := {}
  datacenter := "mock"
  decider := .none
  decide _ _ := .none
  isShadow _ n := n % 2 == 1
  timeZone := String.length
  networkType := (·.length + 1)
  nonZero := ForYou.Entry.nonZero
  context := client.context
  cardBody p exact placement := if wantsCard (.post p) then some s!"{cardTweetId p}:{placement}:{exact}" else none
  traceBody _ := "stages"
  forceSample x := x
  traceInfo x := x
  traceHeader x := x
  strato | .context s => s | _ => none
  cursor := decode
  summary _ := c.collected.map .trace
  finishTrace x := match x with | .trace (.mk a b _ d) => .trace (.mk a b 0 d) | x => x
  wireTrace x := .wire (traceOf x).wire
  timeline as _ := c.timeline as
  serialize x := if c.encodes then some x else none

/-- These services satisfy what `Reading` asks, so the theorems about Entry.lean apply to every case. -/
def Case.reading {K : Type} (c : Case) (E : Edits) (runner : Runner K) : ServerProof.Reading (c.services E runner) where
  other := otherItem
  other_post x p := by unfold otherItem; split <;> simp_all
  trace := traceOf
  wire := wireOf
  wire_trace _ := rfl
  body p e s := by simp only [Case.services]; split <;> simp_all
  viewerDefault := rfl
  nonZero := rfl

def constants : List (String × Rs) := [("params::TEST_USER_IDS", ServerProof.Src.testUsers), ("params::TRACE_USER_IDS", ServerProof.Src.traceUsers),
  ("VIEWER_ROLES_TIMEOUT_MS", ServerProof.Src.viewerTimeout), ("BUDGET", ServerProof.Src.budget), ("HEADS_CARD_ROUTE", ServerProof.Src.cardRoute),
  ("TRACE_FRAME_ROUTE", ServerProof.Src.traceRoute)]
section
variable {K : Type} (S : ServerProof.Services Ext K) (E : Edits)
def worldOn (f : ServerProof.Call Ext → ServerProof.M (ServerProof.Event Ext K) Empty (VX × List VX)) : ServerProof.World Ext (ServerProof.Event Ext K) :=
  { S.base f with const := fun n => (constants.lookup n).bind fun c => ServerProof.Services.valueOf (E.of c) }
/-- `Services.reach`, with edited functions. -/
def reachEdited : Nat → ServerProof.Call Ext → ServerProof.M (ServerProof.Event Ext K) Empty (VX × List VX)
  | 0, _ => ServerProof.stuck
  | n+1, c => match ServerProof.Services.program c.who c.name with
    | some f => ServerProof.run (worldOn S E (reachEdited n)) (E.of f) (ServerProof.Services.withSelf c.who c.args)
    | none => S.outside c
/-- Without edits this is the world of the theorems. -/
def worldOf : ServerProof.World Ext (ServerProof.Event Ext K) := if E.isEmpty then S.world 6 else worldOn S E (reachEdited S E 6)
end

/-- The calls of the server, as main.rs records them. -/
def callText (c : ServerProof.Call Ext) : Option String := match c.name, c.args with
  | "get_viewer_data_with_fields", [.nat id, .list fs] => some s!"viewer:{id}:{fs.length}"
  | "fetch", [.nat id] => some s!"revived:{id}"
  | "execute_stages", _ => some "pipeline"
  | "post_frame", [.str route, .str body, _] => some (if route = traceRoute then s!"trace:{body}" else s!"card:{body}")
  | _, _ => none

/-! ## The components of the joined program -/

abbrev Part := ServerProof.Part' Ext
/-- `Keep` of the compiled program: a filter that is `narrow` runs only for queries with the in-network flag. -/
def keep (m r : Int) (narrow : Bool) : Delivery.Filter (ServerProof.Query Ext) (ServerProof.FeedItem Ext) where
  enable q := !narrow || q.inNetworkOnly
  run _ cs := cs.partition fun c => c.position % m != r
def Case.pipe (c : Case) : ServerProof.Pipe Ext where
  queryHydrators := [{ run := fun q => if q.predictionId % 5 = 0 then none else some { q with underTheHoodSettingEnabled := c.setting }
                       update := fun q h => { q with underTheHoodSettingEnabled := h.underTheHoodSettingEnabled } }]
  dependentQueryHydrators := [{ enable := fun q => q.underTheHoodSettingEnabled || q.predictionId % 7 != 0
                                run := fun q => some { q with underTheHoodTraceLimited := c.limited }
                                update := fun q h => { q with underTheHoodTraceLimited := h.underTheHoodTraceLimited } }]
  sources := (List.range 3).map fun k =>
    { enable := fun q => k != 2 || !q.inNetworkOnly
      run := fun q => if k = 1 ∧ q.predictionId % 4 = 0 then none else some ((c.items.zipIdx.filter (·.2 % 3 == k)).map (toItem ·.1)) }
  filters := [keep 5 3 false, keep 4 1 true]
  selector := { run := fun _ cs => cs.reverse.splitAt 7 }
  postFilters := [keep 7 5 false]
  resultSize _ := 5

/-- The server of `around_text` in ServerPath.lean. Its runner is the parsed `execute_stages`, and `OnText` holds for it. -/
def Case.joined (c : Case) (E : Edits) : ServerProof.Services Ext Part :=
  ServerProof.around (c.services E fun _ => ServerProof.stuck) (fun _ => c.pipe) RunnerComposition.sortKeys
def Case.joinedReading (c : Case) (E : Edits) : ServerProof.Reading (c.joined E) :=
  { c.reading (K := Part) E (fun _ => ServerProof.stuck) with }

def Case.show {K : Type} (c : Case) (E : Edits) (S : ServerProof.Services Ext K) (R : ServerProof.Reading S) (whole : Bool)
    (q : Option ProtoQuery) (overrides : List (String × String)) : String :=
  let (f, os) := match c.endpoint with
    | 2 => (ServerProof.Src.forYouHandler, none)
    | 3 => (ServerProof.Src.forYouUrtHandler, none)
    | 4 => (ServerProof.Src.debugForYouHandler, some overrides)
    | _ => (ServerProof.Src.debugForYouUrtHandler, some overrides)
  let out := ServerProof.run (worldOf S E) (E.of f) [S.server, ServerProof.requestV (.context c.strato) q os] []
  let query (q : ServerProof.Query Ext) := p (R.query q)
  let seen (t : List (ServerProof.Event Ext K)) : String := (t.findSome? fun
    | .call c => match c.name, c.args with
      | "execute_stages", [q] => (ServerProof.asQuery q).map query
      | _, _ => none
    | .stage e => match e.name, e.args with
      | "hydrate_query", [.query q] => some (query q)
      | _, _ => none).getD "none"
  let names (t : List (ServerProof.Event Ext K)) := " ".intercalate (t.filterMap fun
    | .call c => callText c
    | .stage e => if e.name = "hydrate_query" then some "pipeline" else if e.name = "tokio::spawn" then some "spawn" else none)
  let items (cs : List (ServerProof.FeedItem Ext)) := p (cs.map fromItem)
  let effects (t : List (ServerProof.Event Ext K)) : String := if !whole then "" else " | " ++ ((t.findSome? fun
    | .stage ⟨_, "run_side_effects", [.arc (.struct _ [(_, .arc (.query q)), (_, .cands a), (_, .cands b)])]⟩ =>
      some s!"{q.userId} {q.predictionId} {p q.inNetworkOnly} {p q.underTheHoodSettingEnabled} {p q.underTheHoodTraceLimited} {items a} {items b}"
    | _ => none).getD "")
  match out with
  | .ok (.ok (.struct "Response" [(_, .struct "ForYouFeedResponse" [(_, is), (_, trace)]), _]), _) t =>
    let trace := match trace with | .some (.ext x) => some (wireOf x) | _ => none
    s!"{seen t} | {((ServerProof.asItems is).map items).getD "no items"} {if whole then p trace.isSome else p trace} | {names t}{effects t}"
  | .ok (.ok (.struct "Response" [(_, .struct "ForYouFeedUrtResponse" [(_, .con _ (.ext (.timeline l)))]), _]), _) t => s!"{seen t} | {p l} | {names t}{effects t}"
  | .ok (.err (.con "Status::invalid_argument" (.str m)), _) t => s!"{seen t} | {statusText (.invalidArgument m)} | {names t}{effects t}"
  | .ok (.err (.con "Status::internal" _), _) t => s!"{seen t} | {statusText .internal} | {names t}{effects t}"
  | .never t => s!"{seen t} | hangs | {names t}{effects t}"
  -- What ran beside a call that panics is not recorded, so the calls are not compared.
  | .panic t => s!"{seen t} | PANIC | {match c.trace with | .hangs => "- trace hangs" | _ => "-"}{effects t}"
  | .stuck => "STUCK"
  | _ => "OTHER"

/-- The trace, after candidates that only other methods use. -/
def collected : R (Option Trace) := do
  let _ ← l candidate
  let _ ← o (l candidate)
  o trace

def request : R (Bool → Edits → String) := do
  let endpoint ← n
  let tick ← n
  let predictionId ← n
  let nowId ← z
  let encodes ← b
  let base ← l (both' s s)
  let q ← o query
  let overrides ← l (both' s s)
  let strato ← o (do return ({ adId := ← s, isPolling := ← b, mobileDeviceId := ← s } : StratoContext))
  let _ ← l n
  let c : Case := {
    endpoint, tick, predictionId, nowId, encodes, base, strato, viewer := ← remote viewer, revived := ← remote (o z), trace := ← remote (o s),
    cards := ← l (both' n (remote (o s))), setting := ← b, limited := ← b, items := ← l item, collected := ← collected }
  let _ ← o (both' b (o n))
  return fun whole E =>
    if whole then
      -- The stages record a trace that nothing here models. Only its presence is compared.
      let c := { c with collected := some (.mk "" "" 0 []) }
      c.show E (c.joined E) (c.joinedReading E) true q overrides
    else c.show E (c.services E c.given) (c.reading E c.given) false q overrides

def published : List (String × Rs) := [NAMES]

/-- Arguments: `seam` or `joined`, a file of requests, then for each run the name of an item and a file with its new text, or `- -`. -/
def main (args : List String) : IO Unit := do
  let whole := args.head? == some "joined"
  let requests ← (← IO.FS.lines (args.getD 1 "")).mapM fun line => do
    let toks := (line.splitOn " ").toArray
    let (out, _, used) := (do let _ ← t; request).run (toks, 0)
    unless used == toks.size do throw (.userError "unread tokens")
    return out
  let rec go : List String → IO Unit
    | f :: file :: rest => do
      let E : Edits ← if f = "-" then pure [] else do
        let some old := published.lookup f | throw (.userError s!"no item {f}")
        let some new := ServerProof.parseItem (← IO.FS.readFile file) | throw (.userError s!"{f}: outside the Rust fragment")
        pure [(old, new)]
      for r in requests do IO.println (r whole E)
      go rest
    | _ => pure ()
  go (args.drop 2)
'''


def driver(labels):
    """Entry.py's printers and readers, then the driver above."""
    head = Entry.DRIVER[:once(Entry.DRIVER, "def serve : R String", "checks/Entry.py")]
    names = ", ".join(f'("{n}", ServerProof.Src.{n})' for n, _, _ in ITEMS)
    return swap(head, "import Entry\n", "import ServerPath\n").replace("LABELS", str(labels)) + DRIVER.replace("NAMES", names)


# --- Patterns ------------------------------------------------------------------------

HISTORY = "home-mixer/clients/served_history_client.rs"
# Patterns of `patterns_refused` for which Rust takes the first arm: what they need, the type and the value.
UNREAD = {
    "LIMIT": ("const LIMIT: u8 = 3;", "u8", "3"),
    "params::LIMIT": ("mod params { pub const LIMIT: u8 = 3; }", "u8", "3"),
    "Kind::FIRST": ("#[derive(PartialEq, Eq)] struct Kind(u8); impl Kind { const FIRST: Kind = Kind(0); const DEFAULT: Kind = Kind(0); }", "Kind", "Kind::DEFAULT"),
    "Following": ("enum RequestType { ForYou, Following } use RequestType::*;", "RequestType", "RequestType::Following"),
    "Alias::Following": ("enum RequestType { ForYou, Following } use RequestType as Alias;", "RequestType", "RequestType::Following"),
    "[a, b]": ("", "&[u8]", "&[1, 2]"),
    "Some(LIMIT)": ("const LIMIT: u8 = 3;", "Option<u8>", "Some(3)"),
    "(true, LIMIT)": ("const LIMIT: u8 = 3;", "(bool, u8)", "(true, 3)"),
    "LIMIT | 3": ("const LIMIT: u8 = 3;", "u8", "3"),
}


def rust_values(text):
    """A Lean list of values of `V` as Rust expressions."""
    toks = re.findall(r'"[^"]*"|\.?\w+|-|[()\[\],]', text)

    def many(close):
        out = []
        while toks[0] != close:
            out.append(one())
            if toks[0] == ",":
                toks.pop(0)
        toks.pop(0)
        return out

    def one():
        t = toks.pop(0)
        if t == "[":
            return many("]")
        if t == "(":
            inside = many(")")
            return inside[0] if len(inside) == 1 else tuple(inside)
        if t == "-":
            return "-" + one()
        if t in (".bool", ".nat", ".int", ".str"):
            return one()
        if t == ".tag":
            return one().strip('"')
        if t == ".none":
            return "None"
        if t in (".some", ".ok", ".err"):
            return f"{t[1:].capitalize()}({one()})"
        if t == ".con":
            return f"{one().strip(chr(34))}({one()})"
        if t == ".tup":
            return f"({', '.join(one())})"
        if t == ".struct":
            name = one().strip('"')
            return f"{name} {{ {', '.join(f'{f.strip(chr(34))}: {v}' for f, v in one())} }}"
        need(re.fullmatch(r'\d+|true|false|"[^"]*"', t), f"Refused.lean: no Rust for {t}")
        return t

    return one()


def patterns(up, tmp, env):
    """Step 6. The kernel checks what the evaluator gives. This compares the same tables with compiled Rust."""
    text = (ROOT / "ServerProof/Refused.lean").read_text()
    part = lambda name: text[once(text, f"theorem {name} ", "Refused"):].split("\n/-- ")[0]
    history, query = ((up / f).read_text() for f in (HISTORY, QUERY))
    source = grab(history, "    pub fn for_request(", HISTORY)
    need(re.search(r'def forRequest : String := "(.*?)"\n', text, re.S).group(1) == source, "forRequest is not upstream's text")
    names = lambda t, start, where: re.findall(r"^    ([A-Z]\w+),", grab(t, start, where), re.M)
    kinds, lines = names(query, "pub enum RequestType {", QUERY), names(history, "pub enum TimelineType {", HISTORY)
    listed = {}
    for left, right in re.findall(r'^    ((?:\| \.\w+ ?)+)=> "TimelineType::(\w+)"', part("for_request"), re.M):
        listed |= {k[0].upper() + k[1:]: right for k in re.findall(r"\.(\w+)", left)}
    need(set(listed) == set(kinds), f"for_request does not list {kinds}")
    rows = re.findall(r'one "((?:[^"\\]|\\.)*)"\s+(\[.*?\]) =\s+(\[some .*?\])', part("patterns_read"), re.S)
    need(len(rows) == part("patterns_read").count("one \"") == 11, "patterns_read has another form")
    refused = part("patterns_refused")
    code = ["#![allow(warnings)]", f"#[derive(Clone, Copy)] enum RequestType {{ {', '.join(kinds)} }}", f"#[derive(Debug)] enum TimelineType {{ {', '.join(lines)} }}",
            f"impl TimelineType {{\n{source}\n}}", "enum Kind { Ab, Cd, Ef(u8), low, with(u8) }", "struct Point { a: u8, b: u8 }"]
    calls, want = [f'println!("{{:?}}", TimelineType::for_request(RequestType::{k}));' for k in kinds], [listed[k] for k in kinds]
    for i, (fn, values, answers) in enumerate(rows):
        code.append(f"mod row{i} {{ use super::*; pub {fn.replace(chr(92) + chr(34), chr(34))} }}")
        values, answers = rust_values(values), re.findall(r'some "(\d+)"', answers)
        need(len(values) == len(answers), f"patterns_read, row {i}: {len(values)} values and {len(answers)} answers")
        calls += [f'println!("{{}}", row{i}::f({v}));' for v in values]
        want += answers
    for i, (pat, (needs, ty, value)) in enumerate(UNREAD.items()):
        need(re.search(rf'one "{re.escape(pat)}" .* = some "stuck"', refused), f"patterns_refused does not list {pat}")
        code.append(f"mod unread{i} {{ {needs} fn f(x: {ty}) -> u8 {{ match x {{ {pat} => 1, _ => 2 }} }} pub fn go() -> u8 {{ f({value}) }} }}")
        calls.append(f'println!("{{}}", unread{i}::go());')
        want.append("1")
    (tmp / "patterns.rs").write_text("\n".join([*code, "fn main() {", *calls, "}"]) + "\n")
    Entry.run(["rustc", "--edition", "2021", "-o", "patterns", "patterns.rs"], tmp, env)
    got = Entry.run([tmp / "patterns"], tmp, env).split()
    need(got == want, f"patterns: Rust gives {got}, Refused.lean says {want}")
    return len(want)


# --- Comparison ---------------------------------------------------------------------

def requests(labels):
    """Entry.py's random requests, sent to the four For You methods in turn."""
    cases = Entry.Cases(labels)
    out = []
    for k in range(CASES):
        c = cases.serve(k)
        c[1] = 2 + k % 4
        out.append(" ".join(map(str, c)))
    return out


def agree(what, cases, rust, lean):
    need(len(cases) == len(rust) == len(lean), f"{what}: {len(cases)} requests, {len(rust)} answers from Rust, {len(lean)} from Lean")
    for case, a, b in zip(cases, rust, lean):
        if a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            fail(f"{what}\ncase: {case[:2500]}\nRust: ..{a[max(0, at - 200):at + 200]}\nLean: ..{b[max(0, at - 200):at + 200]}")


def coverage(cases, out, wanted):
    """The requests must reach each behaviour that the theorems and the notes name."""
    seen = [(int(c.split()[1]), *o.split(" | ")) for c, o in zip(cases, out)]
    missing = [k for k, f in wanted.items() if not any(f(*s) for s in seen)]
    need(not missing, f"never reached: {missing}")


def is_test(query):
    return re.match(r"\((123|234),", query)


# Behaviour, and a test for it on the endpoint and the parts of the answer: query on entry, response, calls, side effects.
REACHED = {
    "viewer 0": lambda e, q, r, c: "viewer_id must be specified" in r and c == "",
    "missing query": lambda e, q, r, c: "query must be specified" in r and c == "",
    "test user": lambda e, q, r, c: e in (2, 4) and r == "[] -" and re.fullmatch(r"viewer:(123|234):8 revived:\1", c),
    "encoder failure": lambda e, q, r, c: "error Internal" in r,
    "hung trace call": lambda e, q, r, c: r == "hangs" and "card:" not in c,
    "hung trace call beside cards": lambda e, q, r, c: r == "hangs" and "card:" in c,
    "panic of a profile client": lambda e, q, r, c: q == "none" and r == "PANIC",
    "panic after the pipeline": lambda e, q, r, c: q != "none" and r == "PANIC" and c == "-",
    "panic of a card beside a hung trace call": lambda e, q, r, c: q != "none" and r == "PANIC" and c == "- trace hangs",
    "trace frame": lambda e, q, r, c: e == 2 and r.startswith("[0:frame(~") and "trace:" in c,
    "trace in the response": lambda e, q, r, c: e in (2, 4) and not r.endswith(" -"),
    "row cards": lambda e, q, r, c: e == 2 and "under_the_hood/heads,1" in r and ":row:" in c,
    "cards on posts": lambda e, q, r, c: ":post:" in c and ":row:" not in c,
    "exact cards": lambda e, q, r, c: ":true" in c,
    "no cards": lambda e, q, r, c: c.endswith("pipeline"),
    "a timeline": lambda e, q, r, c: e in (3, 5) and "entries[" in r,
}
JOINED_REACHED = {
    "test user without a pipeline": lambda e, q, r, c, x: e in (2, 4) and r == "[] 0" and re.fullmatch(r"viewer:(123|234):8 revived:\1", c) and x == "",
    "side effects with items left over": lambda e, q, r, c, x: "pipeline spawn" in c and x != "" and not x.endswith("[]"),
    "side effects although the feed hangs": lambda e, q, r, c, x: r == "hangs" and x != "",
    "side effects although the feed panics": lambda e, q, r, c, x: r == "PANIC" and x != "",
    "five items and a trace frame": lambda e, q, r, c, x: e in (2, 4) and r.startswith("[0:frame(~") and "trace:" in c and r.endswith(" 1"),
    "an in-network query": lambda e, q, r, c, x: x.split(" ")[2:3] == ["1"],
    "an open query": lambda e, q, r, c, x: x.split(" ")[2:3] == ["0"],
    "a timeline": lambda e, q, r, c, x: e in (3, 5) and "entries[" in r,
}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    files = {**Entry.read_sources(up), **{f: (up / f).read_bytes().decode() for f in [PIPELINE, *(f"candidate-pipeline/{n}.rs" for n in CRATE), *(f for _, f, _ in ITEMS)]}}
    have = embedded()
    need(not different(files, have), f"not upstream's text: {different(files, have)}")
    structure(files)
    for file, old, new in ALTERED:
        once(files[file], old, file)
        try:
            structure({**files, file: files[file].replace(old, new)})
        except SystemExit:
            continue
        fail(f"the structure test does not notice {new!r} in {file}")
    mutants = [edited(files, e) for e in EDITS]
    for edit, (changed, _) in zip(EDITS, mutants):
        need(different(changed, have) == [edit[0]], f"the comparison does not notice the edit {edit}")
    joined_mutants = []
    for file, old, new, item in JOINED_EDITS:
        once(files[file], old, file)
        changed = {**files, file: files[file].replace(old, new)}
        joined_mutants.append((changed, item and upstream(changed)[item]))
    with TemporaryDirectory(prefix="server-path-") as name:
        tmp = Path(name)
        lib = tmp / "lean"
        lib.mkdir()
        os.environ["LEAN_NUM_THREADS"] = "1"
        env = {**os.environ, "LEAN_PATH": str(lib)}
        RunnerComposition.TOP = "ServerPath"
        read = patterns(up, tmp, env)
        # `other` runs compile_all, which only waits for its jobs in `pool`. In `pool` it would hold the only worker on one CPU.
        with ThreadPoolExecutor(WORKERS) as pool, ThreadPoolExecutor(1) as other:
            # Compiled Rust takes a worker too, so at most WORKERS processes run.
            answers = lambda *args: pool.submit(Entry.answers, *args).result()
            pinned = pool.submit(build_rust, tmp / "pinned", files, env, True)
            built = [pool.submit(build_rust, tmp / f"edit{i}", changed, env, False) for i, (changed, _) in enumerate(mutants)]
            joined = pool.submit(build_rust, tmp / "joined", files, env, True, True)
            joined_built = [pool.submit(build_rust, tmp / f"joined{i}", changed, env, False, True) for i, (changed, _) in enumerate(joined_mutants)]
            modules = other.submit(RunnerComposition.compile_all, pool, lib)
            labels = pinned.result()
            cases = requests(labels)
            (lib / "Driver.lean").write_text(driver(labels))
            some = cases[:EDIT_CASES]
            both = cases[:JOINED_CASES]
            (lib / "some.txt").write_text("\n".join(some) + "\n")
            parts = [cases[k::WORKERS] for k in range(WORKERS)]
            for k, part in enumerate(parts):
                (lib / f"part{k}.txt").write_text("\n".join(part) + "\n")
            for k in range(WORKERS):
                (lib / f"both{k}.txt").write_text("\n".join(both[k::WORKERS]) + "\n")
            for i, (_, text) in enumerate(joined_mutants):
                (lib / f"joined{i}.txt").write_text(text or "")
            for i, (_, text) in enumerate(mutants):
                (lib / f"edit{i}.txt").write_text(text)
            modules.result()
            lean_run = lambda *args: Entry.run(["lean", "--run", "Driver.lean", *args], lib, env).splitlines()
            # Each process starts once and runs several edits.
            groups = [range(k, len(EDITS), WORKERS) for k in range(WORKERS)]
            leans = [pool.submit(lean_run, "seam", f"part{k}.txt", "-", "-") for k in range(WORKERS)]
            edits = [pool.submit(lean_run, "seam", "some.txt", *(x for i in g for x in (EDITS[i][0], f"edit{i}.txt"))) for g in groups]
            joined_leans = [pool.submit(lean_run, "joined", f"both{k}.txt", "-", "-") for k in range(WORKERS)]
            followed = [i for i, e in enumerate(JOINED_EDITS) if e[3]]
            joined_edits = pool.submit(lean_run, "joined", "some.txt", *(x for i in followed for x in (JOINED_EDITS[i][3], f"joined{i}.txt")))
            rust = answers([tmp / "pinned/pinned"], tmp, env, cases)
            coverage(cases, rust, REACHED)
            for k, job in enumerate(leans):
                agree("published text", parts[k], rust[k::WORKERS], job.result())
            changes = []
            lean = {i: job.result()[n * len(some):(n + 1) * len(some)] for g, job in zip(groups, edits) for n, i in enumerate(g)}
            for i, edit in enumerate(EDITS):
                built[i].result()
                out = answers([tmp / f"edit{i}/pinned"], tmp, env, some)
                changes.append(sum(a != b for a, b in zip(rust, out)))
                need(changes[-1], f"compiled Rust does not show the edit {edit}")
                agree(f"edit {edit}", some, out, lean[i])
            joined.result()
            whole = answers([tmp / "joined/pinned"], tmp, env, both)
            coverage(both, whole, JOINED_REACHED)
            for k, job in enumerate(joined_leans):
                agree("server and runner", both[k::WORKERS], whole[k::WORKERS], job.result())
            joined_changes, out_of = [], joined_edits.result()
            for i, edit in enumerate(JOINED_EDITS):
                joined_built[i].result()
                out = answers([tmp / f"joined{i}/pinned"], tmp, env, some)
                joined_changes.append(sum(a != b for a, b in zip(whole, out)))
                need(joined_changes[-1], f"the joined program does not show the edit {edit}")
                if i in followed:
                    n = followed.index(i)
                    agree(f"server and runner, edit {edit}", some, out, out_of[n * len(some):(n + 1) * len(some)])
    print(f"{len(ITEMS)} items equal upstream. The parsed text and compiled Rust agree on {CASES} requests to the four For You methods, "
          f"and on {EDIT_CASES} requests for each of {len(EDITS)} edits, which change {min(changes)} to {max(changes)} answers.\n"
          f"With X's runner behind the server, they agree on {JOINED_CASES} requests. Of {EDIT_CASES} requests, "
          f"{len(JOINED_EDITS)} edits of server or runner change {', '.join(map(str, joined_changes))}. Lean follows the {len(followed)} of the server.\n"
          f"Compiled Rust gives the {read} answers for patterns that Refused.lean lists.")


if __name__ == "__main__":
    main()
