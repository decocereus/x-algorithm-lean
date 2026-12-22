#!/usr/bin/env python3
"""Check ForYouPath.lean and PathProof/ against an upstream checkout.

    python3 -B checks/ForYouPath.py /path/to/x-algorithm

1. The texts that this path adds must equal upstream byte for byte, and so must the two conditions of
   Activation.lean that it runs again. What the theorems take from the text around them must hold: nothing replaces
   `Source::run`, the source holds the server that server.rs builds once and hands to For You, and it is the first
   source there. Each of a list of altered copies must be noticed.
2. **The whole path in compiled Rust.** One program has upstream's server.rs with its handlers, for_you_server.rs, the
   constructor and `impl` of both pipelines, scored_posts_source.rs, `run_pipeline` with `candidates_to_scored_posts`,
   and the whole candidate-pipeline crate. Components and clients are stand-ins. What they do is made up, and it
   depends on their type, on the query and on the item, so the order of the components and the query that Phoenix gets
   show in the feed. Lean runs the parsed texts of `Live.joined` with the same components, for all four methods. The
   feed, what the URT methods hand to `make_urt_timeline`, and the side effects of both pipelines must agree.
   Hydrators, sources and scorers may fail, query hydrators may panic or never return, and tasks of spawned hydrators
   may be cancelled. As upstream, `ThunderSource` fills a cell of the query and `FollowingRepliedUsersHydrator` reads it.
   Lean without that cell must give other feeds.
3. The same with edits of the text of the source. Compiled Rust must change, and Lean must follow it.
4. Edits elsewhere on the path, which Lean does not read here: they must show in the feed of compiled Rust. So the
   program really goes through these places.
5. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

The theorems are not checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms.
This script compiles the same definitions with their proofs left out, because it only runs them. Standard library
only, plus `lean`, `leanchecker` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import PipelineWiring  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 480, 60, 3
SOURCE = "home-mixer/sources/scored_posts_source.rs"
TRAIT = "candidate-pipeline/source.rs"
QUERY = "home-mixer/models/query.rs"
SCORED = "home-mixer/scored_posts_server.rs"
SERVER = "home-mixer/server.rs"
FEED = "home-mixer/for_you_server.rs"
URT = "home-mixer/util/urt/mod.rs"
RUNNER = "candidate-pipeline/candidate_pipeline.rs"
FOR_YOU = PipelineWiring.HOME + PipelineWiring.PIPES["forYou"][1]
PHOENIX = PipelineWiring.HOME + PipelineWiring.PIPES["phoenix"][1]
# Lean file, item, upstream file, how the function starts.
ITEMS = [
    ("PathProof/Source.lean", "source", SOURCE, "    async fn source("),
    ("PathProof/Source.lean", "sourceRun", TRAIT, "    async fn run("),
    ("Activation.lean", "ScoredPostsSource", SOURCE, "    fn enable("),
    ("Activation.lean", "query_is_ads_only_timeline", QUERY, "    pub fn is_ads_only_timeline("),
]
# Text that must be there once.
AROUND = {
    SOURCE: ["use crate::models::query::ScoredPostsQuery;\n", "use crate::scored_posts_server::ScoredPostsServer;\n",
             "use xai_candidate_pipeline::source::Source;\n", "use xai_home_mixer_proto::{feed_item, FeedItem};\n",
             "pub struct ScoredPostsSource {\n    pub scored_posts_server: Arc<ScoredPostsServer>,\n}\n",
             "#[async_trait]\nimpl Source<ScoredPostsQuery, FeedItem> for ScoredPostsSource {\n"],
    TRAIT: ["use tracing::error;\n", "use crate::pipeline_summary::ComponentStats;\n",
            "    #[xai_stats_macro::receive_stats(size=Bucket500To1000)]\n"
            "    #[tracing::instrument(level = SPAN_LEVEL, skip_all, name = \"source\", fields(name = self.name()))]\n"
            "    async fn run(&self, query: &Q, stage: PipelineStage)"],
    FOR_YOU: ["        let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec![\n            Box::new(ScoredPostsSource {\n"
              "                scored_posts_server,\n            }),\n",
              "use crate::sources::scored_posts_source::ScoredPostsSource;\n"],
    SERVER: ["        let scored_posts = Arc::new(ScoredPostsServer::new(\n            query_builder.clone(),\n            phoenix_candidate_pipeline,\n        ));\n",
             "            ForYouCandidatePipeline::new(\n                Arc::clone(&scored_posts),\n"],
}


def fail(text):
    raise SystemExit(f"ForYouPath: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def upstream(files):
    return {name: ServerPath.grab(files[file], start, file) for _, name, file, start in ITEMS}


def embedded():
    """The items in the Lean files, with the upstream file that the line above names in PathProof/Source.lean."""
    mine = (ROOT / "PathProof/Source.lean").read_bytes().decode()
    found = re.findall(r'^-- ([\w/.-]+?)(?:,[^\n]*)?\npath_item (\w+) r##"(.*?)"##$', mine, re.M | re.S)
    need(mine.count("path_item") == 2 == len(found), "PathProof/Source.lean does not hold the two items alone")
    out = {name: (file, text) for file, name, text in found}
    for _, name, file, _ in ITEMS[2:]:
        text = (ROOT / "Activation.lean").read_bytes().decode()
        hits = re.findall(rf'^rust_item {name} r##"(.*?)"##$', text, re.M | re.S)
        need(len(hits) == 1, f"Activation.lean has {len(hits)} items {name}")
        out[name] = (file, hits[0].rstrip("\n"))
    return out


def problems(files, have):
    """What is not as the theorems take it."""
    try:
        want = upstream(files)
    except SystemExit as e:
        return [str(e)]
    out = [f"{name} is not upstream's text" for _, name, file, _ in ITEMS if have.get(name) != (file, want[name])]
    for file, texts in AROUND.items():
        out += [f"{file}: {t[:70]!r} occurs {files[file].count(t)} times" for t in texts if files[file].count(t) != 1]
    # No component has a `Source::run` of its own, so the default one runs.
    for file, text in files.items():
        for m in re.finditer(r"^impl(?:<[^{]*?>)? Source<[^{]*\{\n(.*?)^\}$", text, re.M | re.S) if "/sources/" in file else []:
            if own := set(re.findall(r"^    (?:async )?fn (\w+)", m[1], re.M)) - {"enable", "source", "name"}:
                out.append(f"{file}: a source replaces {sorted(own)}")
    if n := sum(len(re.findall(r"\bScoredPostsServer::new\(", t.split("#[cfg(test)]\nmod ")[0])) for f, t in files.items() if f.startswith("home-mixer/")) - 1:
        out.append(f"{n + 1} places build a ScoredPostsServer")
    return out


def altered(files, have):
    """Copies with one change each. All must be noticed."""
    changes = [(file, t, t.replace(w, w[:-1] + ("X" if w[-1] != "X" else "Y"), 1)) for file, texts in AROUND.items() for t in texts
               for w in [max(re.findall(r"\w+", t), key=len)]]
    want = upstream(files)
    for _, name, file, _ in ITEMS:
        w = re.findall(r"\w+", want[name])[-1]
        changes.append((file, want[name], want[name][::-1].replace(w[::-1], w[::-1].swapcase() if w.swapcase() != w else "7", 1)[::-1]))
    changes += [
        (SOURCE, "    async fn source(", "    async fn run(&self, _: &ScoredPostsQuery, _: PipelineStage) -> Result<Vec<FeedItem>, String> {\n        Ok(vec![])\n    }\n\n    async fn source("),
        (FOR_YOU, "            Box::new(AdsSource { ad_index_client }),\n", "            Box::new(ScoredPostsSource {\n                scored_posts_server: Arc::new(ScoredPostsServer::new(a, b)),\n            }),\n"),
    ]
    for file, old, new in changes:
        ServerPath.once(files[file], old, file)
        need(old != new and problems({**files, file: files[file].replace(old, new)}, have), f"a change to {file} is not noticed: {new[:90]!r}")
    return len(changes)


# --- Rust ---------------------------------------------------------------------------

# Tasks of `run_spawned_hydrators`, one after another. Their futures need not be `Send` here.
JOINSET = r"""  pub mod task { use std::{future::Future, pin::Pin};
    pub struct JoinError; impl JoinError { pub fn is_panic(&self) -> bool { false } pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { unreachable!() } }
    impl std::fmt::Display for JoinError { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { Ok(()) } }
    /// The last task finishes first. The runtime cancels some, by their number, for some seeds.
    pub struct JoinSet<T>(Vec<(u64, Pin<Box<dyn Future<Output = T>>>)>); impl<T: 'static> JoinSet<T> { pub fn new() -> Self { Self(vec![]) }
      pub fn spawn(&mut self, f: impl Future<Output = T> + 'static) { self.0.push((self.0.len() as u64, Box::pin(f))) }
      pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> { let (k, f) = self.0.pop()?;
        if crate::ext::world(|w| w.seed % 8 == 3 && (w.seed / 8 + k) % 4 == 0) { return Some(Err(JoinError)) } Some(Ok(f.await)) } } }
"""
# Both pipelines. A component knows its type, and `DRIVER` has the same functions.
COMPONENTS = r"""
  use crate::ext::{world, xai_candidate_pipeline::{filter::*, hydrator::*, query_hydrator::*, scorer::*, selector::*, side_effect::*, source::*}}; use std::sync::Arc;
  use crate::ext::xai_home_mixer_proto as pb; use crate::models::in_network_reply::InNetworkReply;
  type Q = ScoredPostsQuery;
@SHOW@
  macro_rules! plain { ($($t:ty)*) => { $(impl Show for $t { fn show(&self) -> String { self.to_string() } })* } } plain!(u64 usize i64 i32 f64 bool);
  pub struct Duration; impl Duration { pub fn from_secs<A: Show>(x: A) -> Named { Named(x.show()) } }
  impl Show for VmRankerXdsConfig { fn show(&self) -> String { String::new() } }
  pub async fn build_vm_ranker_xds_client<A: Show>(x: A) -> Named { Named(x.show()) }
  pub fn code(t: &str) -> u64 { t.bytes().fold(7, |h, b| (h * 31 + b as u64) % 1000003) }
  /// Something that happens in one of `n` cases.
  fn coin(t: &str, tag: u64, n: u64) -> bool { (code(t) * 7919 + world(|w| w.seed) * 104729 + tag * 31337) % 10007 % n == 0 }
  fn on(t: &str) -> bool { world(|w| w.on.contains(t)) }
  fn sum(q: &Q) -> u64 { q.served_ids.iter().fold(1, |h, x| (h * 31 + x) % 1000003) }
  pub trait One: Clone { fn key(&self) -> u64; fn bump(&mut self, by: u64); fn make(id: u64) -> Self; }
  impl One for PostCandidate { fn key(&self) -> u64 { self.tweet_id } fn bump(&mut self, by: u64) { self.tweet_id = (self.tweet_id * 31 + by) % 100003 + 1 }
    fn make(id: u64) -> Self { PostCandidate { tweet_id: id, ..Default::default() } } }
  impl One for FeedItem { fn key(&self) -> u64 { match &self.item { Some(pb::feed_item::Item::Post(p)) => p.tweet_id, Some(pb::feed_item::Item::Prompt(p)) => p.kind, _ => 0 } }
    fn bump(&mut self, _: u64) { unreachable!() } // no component of For You changes an item
    fn make(id: u64) -> Self { FeedItem { position: (id % 5) as i32, item: Some(pb::feed_item::Item::Prompt(pb::PromptModule { kind: id, entry: String::new() })) } } }
  fn drops<C: One>(t: &str, q: &Q, c: &C) -> bool { (c.key() + code(t) + sum(q)) % 37 == 3 }
  /// The filter that fills the cell of the query. It takes the first two posts that it keeps.
  fn fill(t: &str, q: &Q, kept: Vec<PostCandidate>) { if t == "VideoCarouselFilter" { let _ = q.video_carousel.set(kept.into_iter().take(2).collect()); } }
  /// The cell that one component of Phoenix fills and another one reads, as in thunder_source.rs and
  /// following_replied_users_hydrator.rs. What is in it and what the reader makes of it is made up.
  fn found(t: &str, q: &Q) { if t == "ThunderSource" { let _ = q.in_network_replies.set((0..sum(q) % 5 + 1).map(|i| InNetworkReply { author_id: i, in_reply_to_tweet_id: i }).collect()); } }
  fn replied<C: One>(t: &str, q: &Q, mut c: C) -> C { if t == "FollowingRepliedUsersHydrator" { c.bump(q.in_network_replies.get().map_or(0, |r| r.len() as u64)) } c }
  macro_rules! component {
    (QueryHydrator, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> QueryHydrator<Q> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn hydrate(&self, q: &Q) -> Result<Q, String> { if world(|w| w.seed % 8 == 5) && coin($n, 2, 12) { panic!() }
        if world(|w| w.seed % 8 == 6) && coin($n, 4, 12) { std::future::pending::<()>().await } if coin($n, 1, 5) { return Err("down".into()) } Ok(q.clone()) }
      fn update(&self, q: &mut Q, _: Q) { q.served_ids.push(code($n)) } } };
    (Hydrator, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Hydrator<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn hydrate(&self, q: &Q, cs: &[Item]) -> Vec<Result<Item, String>> { cs.iter().map(|c| if (c.key() + code($n)) % 9 == 2 { Err("down".into()) } else { Ok(replied($n, q, c.clone())) }).collect() }
      fn update(&self, c: &mut Item, h: Item) { c.bump(code($n) + h.key()) } } };
    (Filter, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Filter<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      fn filter(&self, q: &Q, cs: Vec<Item>) -> FilterResult<Item> { let (removed, kept): (Vec<_>, Vec<_>) = cs.into_iter().partition(|c| drops($n, q, c));
        fill($n, q, kept.iter().map(|c| PostCandidate::make(c.key())).collect()); FilterResult { kept, removed } } } };
    (Scorer, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Scorer<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn score(&self, _: &Q, cs: &[Item]) -> Vec<Result<Item, String>> { cs.iter().map(|c| if (c.key() + code($n)) % 9 == 4 { Err("down".into()) } else { Ok(c.clone()) }).collect() }
      fn update(&self, c: &mut Item, s: Item) { c.bump(code($n) + s.key()) } } };
    (Selector, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Selector<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) } fn score(&self, _: &Item) -> f64 { 0.0 }
      fn select(&self, _: &Q, mut cs: Vec<Item>) -> SelectResult<Item> { cs.reverse(); let (non_selected, selected) = cs.into_iter().partition(|c| c.key() % 13 == 5); SelectResult { selected, non_selected } } } };
    (Source, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Source<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn source(&self, q: &Q) -> Result<Vec<Item>, String> { found($n, q); if coin($n, 3, 6) { return Err("down".into()) }
        Ok((0..2 + code($n) % 5).map(|i| Item::make((code($n) * 1000 + sum(q) * 7 + i) % 100003 + 1)).collect()) } } };
    (SideEffect, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> SideEffect<Q, Item> for $t {
      fn enable(&self, _: Arc<Q>) -> bool { on($n) }
      async fn side_effect(&self, i: Arc<SideEffectInput<Q, Item>>) -> Result<(), String> { let s = format!("{}{}:{}:{}:{}", PREFIX, $n, sum(&i.query), i.selected_candidates.len(), i.non_selected_candidates.len()); world(|w| { w.effects += &s; w.effects += " " }); Ok(()) } } };
  }
"""
OTHERS = "  macro_rules! pipe {"
NOTE = r"""    crate::ext::world(|w| w.timeline = Some((items.to_vec(), format!("{} {request_context:?} {client_app_id} {viewer_id} {language_code} {} {} {request_type:?} {request_id} {video_carousel_header_icon} {video_carousel_see_less_often}",
      cursor.map_or("-".into(), |c| format!("{}/{}/{}/{}", c.initial_sort_index, c.id.map_or("-".into(), |x| x.to_string()), c.cursor_type.map_or("-".into(), |x| x.0.to_string()), c.gap_boundary_id.map_or("-".into(), |x| x.to_string()))),
      country_code.unwrap_or("-"), entry_id_nonce.map_or("-".into(), |x| x.to_string())))));
"""
NEST = r"""
fn nest(r: &mut R) -> String {
  let (endpoint, viewer, seed) = (r.n(), r.n(), r.n());
  let ads: Vec<u64> = r.l(R::n); let on: HashSet<String> = r.l(R::t).into_iter().collect();
  let mut switches = vec![];
  if !ads.is_empty() { switches.push(("rust_home_mixer_enable_ads_only_timeline".to_string(), "true".to_string()));
    switches.push(("rust_home_mixer_ads_only_timeline_viewer_ids".into(), ads.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))) }
  let flag = |k: u64| seed / 4 % (k + 1) == k;
  for (k, name) in [(1, "enable_entry_id_random_hash"), (2, "enable_video_carousel_header_icon"), (3, "enable_video_carousel_see_less_often")] {
    if flag(k) { switches.push((format!("rust_home_mixer_{name}"), "true".into())) } }
  world(|x| *x = World { seed, on, switches, now_id: 1000, encodes: seed % 9 != 4, viewer: Reply { hangs: false, ms: 10, value: Some(Default::default()) }, revived: Reply { hangs: false, ms: 3, value: Some(Some(5)) }, ..Default::default() });
  let b = server::QueryBuilder::mock();
  let phoenix = clock::run(1, candidate_pipeline::phoenix_candidate_pipeline::make()).unwrap();
  let scored = Arc::new(scored_posts_server::ScoredPostsServer::new(b.clone(), Arc::new(phoenix)));
  let pipeline = clock::run(1, candidate_pipeline::for_you_candidate_pipeline::make(scored)).unwrap();
  let for_you = for_you_server::ForYouFeedServer::new(b, pipeline, Arc::new(xai_candidate_pipeline::component_library::clients::ProdJetfuelClient));
  let pick = |v: &[&str]| v[seed as usize % v.len()].to_string();
  let query = Some(pb::ScoredPostsQuery { viewer_id: viewer, client_app_id: seed as i32 % 3, country_code: pick(&["", "in", "br"]), language_code: pick(&["en", "pt"]),
    request_context: pick(&["launch", "", "ptr"]), request_id: 4000 + seed, cursor: if seed % 5 == 1 { format!("C{seed},7,{},-", seed % 4) } else { String::new() }, ..Default::default() });
  let one = |i: &pb::FeedItem| format!("{}:{}", i.position, match &i.item { Some(Item::Post(p)) => format!("post {}", p.tweet_id), Some(Item::Prompt(p)) => format!("own {}", p.kind),
    Some(Item::VideoCarousel(c)) => format!("carousel {}", c.videos.iter().map(|p| p.tweet_id.to_string()).collect::<Vec<_>>().join("+")), _ => "?".into() });
  let all = |v: &Vec<pb::FeedItem>| format!("[{}]", v.iter().map(one).collect::<Vec<_>>().join(", "));
  use pb::for_you_feed_service_server::*; let meta = tonic::metadata::MetadataMap(None);
  // What the URT method handed over, and whether its reply has bytes.
  let urt = |ok: bool| match world(|w| w.timeline.take()) { Some((items, rest)) => format!("{} {} {rest}", if ok { "urt" } else { "failed urt" }, all(&items)), None if ok => "?".into(), None => "refused".into() };
  let o = Default::default();
  let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| clock::run(1, async { match endpoint {
    2 => ForYouFeedService::get_for_you_feed(&for_you, Request { meta, body: pb::ForYouFeedQuery { query } }).await.map_or("refused".into(), |x| all(&x.0.items)),
    3 => urt(ForYouFeedService::get_for_you_feed_urt(&for_you, Request { meta, body: pb::ForYouFeedQuery { query } }).await.is_ok()),
    4 => ForYouFeedService::get_debug_for_you_feed(&for_you, Request { meta, body: pb::DebugForYouFeedQuery { query, feature_switch_overrides: o } }).await.map_or("refused".into(), |x| all(&x.0.items)),
    _ => urt(ForYouFeedService::get_debug_for_you_feed_urt(&for_you, Request { meta, body: pb::DebugForYouFeedQuery { query, feature_switch_overrides: o } }).await.is_ok()) } })))
    .map_or("panic".into(), |x| x.unwrap_or("hangs".into()));
  for task in ext::tokio::SPAWNED.take() { clock::run(1, task).unwrap(); }
  format!("{out} | {}", world(|w| w.effects.trim().to_string()))
}
"""


def pipeline_module(files, name, item):
    """One pipeline with the text of its constructor and `impl` as it is, and stand-ins for what it is made of."""
    kind, file, first = PipelineWiring.PIPES[name]
    text = files[PipelineWiring.HOME + file]
    build = ServerPath.grab(text, first, file)
    struct = PipelineWiring.cut(text, f"pub struct {kind} {{", "\n}\n")
    impl = PipelineWiring.cut(text, f"impl CandidatePipeline<ScoredPostsQuery, {item}> for {kind} {{", "\n}\n")
    items, args = PipelineWiring.stand_ins(build, kind)
    given = ""
    if name == "forYou":  # The server and the source between the pipelines are upstream's.
        items = [i for i in items if not re.search(r"\bScoredPosts(Source|Server)\b", i)]
        need(sum("ScoredPostsServer" in a for a in args) == 1, "the constructor takes another number of servers")
        args = ["scored" if "ScoredPostsServer" in a else a for a in args]
        given = "scored: Arc<ScoredPostsServer>"
    build = re.sub(r"\b(?:crate::util::egress|crate::scorers::author_cold_start|xai_feature_switches)::(?=[A-Z])", "", build)
    fn = re.search(r"fn (\w+)", build)[1]
    waits = ".await" if "async fn" in build[:build.index("(", build.index("fn "))] else ""
    return f"""  pub mod {file[:-3]} {{ use super::{{*, Duration}}; use helper::boxed as async_trait; use crate::params;
{"use crate::{scored_posts_server::ScoredPostsServer, sources::scored_posts_source::ScoredPostsSource};" if given else ""}
pub type Item = {item}; const PREFIX: &str = "{"" if name == "forYou" else "phoenix/"}";
{chr(10).join(items)}
{struct}
impl {kind} {{
{build}
}}
#[async_trait]
{impl}
pub async fn make({given}) -> {kind} {{ {kind}::{fn}({", ".join(args)}){waits} }}
}}
"""


def nested_harness(joined):
    """The joined program of checks/ServerPath.py with both real pipelines in place of its made-up one."""
    def harness(files):
        ext, main, files = joined(files)
        # `make_urt_timeline` notes what it gets. The rest of it runs as it is.
        files = {**files, URT: ServerPath.swap(files[URT], ") -> TimelineResponse {\n    let page = urt_page(request_type);\n", ") -> TimelineResponse {\n" + NOTE + "    let page = urt_page(request_type);\n")}
        start, end = ServerPath.once(ext, "  pub mod task {", "EXT"), ServerPath.once(ext, "async fn join_next(&mut self)", "EXT")
        ext = ext[:start] + JOINSET + ext[ext.index("\n", end) + 1:]
        ext = ServerPath.swap(ext, "pub struct World { ", "pub struct World { pub seed: u64, pub on: std::collections::HashSet<String>, "
                              "pub timeline: Option<(Vec<xai_home_mixer_proto::FeedItem>, String)>, ")
        ext = ServerPath.swap(ext, "impl<T> Text for Vec<T> { fn read(_: &str) -> Self { unimplemented!() } }",
                              "impl<T: Text> Text for Vec<T> { fn read(s: &str) -> Self { s.split(',').map(T::read).collect() } }")
        old = ServerPath.COMPONENTS
        need(main.count(old) == 1, "ServerPath.py has its components elsewhere")
        others = ServerPath.swap(old[ServerPath.once(old, OTHERS, "COMPONENTS"):], "phoenix_candidate_pipeline PhoenixCandidatePipeline PostCandidate ", "")
        shared = PipelineWiring.SHARED
        show = shared[ServerPath.once(shared, "pub trait Show", "SHARED"):ServerPath.once(shared, "/// A source or a post", "SHARED")]
        main = main.replace(old, COMPONENTS.replace("@SHOW@", show) + pipeline_module(files, "forYou", "FeedItem") + pipeline_module(files, "phoenix", "PostCandidate") + others)
        main = ServerPath.swap(main, "pub struct VmRankerXdsConfig;", "pub struct VmRankerXdsConfig(pub String);")
        start, end = ServerPath.once(main, "fn serve(r: &mut R) -> String {", "MAIN"), ServerPath.once(main, "fn ids(v: &[PostCandidate])", "MAIN")
        main = ServerPath.swap(main[:start] + NEST + main[end:], '"serve" => serve(r)', '"nest" => nest(r)')
        return ext, main, files
    return harness


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import PathProof.Shared
open PathProof PathProof.Example ServerProof HandlerProof WiringProof RouteProof ForYou

/-! `Live.joined` with the components of the compiled program. A post is its id. The item with the carousel `[a, b]` is
`10^12 + (a+1) * 10^6 + b+1`, and an item that For You made itself is `2 * 10^12 + id`. -/

def code (t : String) : Nat := t.toUTF8.toList.foldl (fun h b => (h * 31 + b.toNat) % 1000003) 7

structure Case where
  method : Method
  viewer : Nat
  seed : Nat
  ads : List Nat

def Case.coin (c : Case) (t : String) (tag n : Nat) : Bool := (code t * 7919 + c.seed * 104729 + tag * 31337) % 10007 % n == 0
def Case.viewers (c : Case) : Viewers := if c.ads.isEmpty then none else some c.ads

/-- Fields and switches from the seed. Seed 0 has the published defaults. -/
def Case.store (c : Case) : Store where
  field f := .ofBool (if f == "video_carousel_eligible" then true else if f == "video_carousel_hidden" || f == "is_bottom_request" then false else c.seed ≠ 0 && c.coin f 4 2)
  switch p := if p = "EnableVideoCarousel" then .ofBool (c.seed % 2 == 1) else if p = "EnableAdsOnlyTimeline" then .ofBool !c.ads.isEmpty
    else if p = "AdsOnlyTimelineViewerIds" then .other
    else match Activation.published p with
      | some (.lit (.bool b)) => .ofBool (if c.seed ≠ 0 && c.coin p 5 3 then !b else b)
      | some v => v
      | none => .ofBool (c.coin p 6 2)

/-- What a condition reads beside those. -/
def Case.other (c : Case) (only : Bool) (t : String) (π : List Nat) : Activation.V :=
  .ofBool (if t == "ScoredPostsSource" then only else t == "VideoCarouselFilter" || c.coin (t ++ toString π) 7 2)

def Case.says (c : Case) (only : Bool) (t : String) : Option Bool := (components.find? (·.name == t)).bind (c.store.enabled (c.other only t))

/-- Some values of `f`, each computed once. -/
structure Memo (f : String → Option Bool) where
  list : List (String × Option Bool)
  right : ∀ x v, list.lookup x = some v → v = f x

theorem lookup_map (f : String → Option Bool) (x : String) (v : Option Bool) : ∀ ts : List String,
    (ts.map fun t => (t, f t)).lookup x = some v → v = f x
  | [], h => by cases h
  | t :: ts, h => by
    rw [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i e; rw [eq_of_beq e]; exact (Option.some.inj h).symm
    · exact lookup_map f x v ts h

def Memo.of (f : String → Option Bool) (ts : List String) : Memo f := ⟨ts.map fun t => (t, f t), fun x v => lookup_map f x v ts⟩
def Memo.get {f : String → Option Bool} (m : Memo f) (x : String) : Option Bool := (m.list.lookup x).getD (f x)
theorem Memo.get_eq {f : String → Option Bool} (m : Memo f) (x : String) : m.get x = f x := by
  unfold Memo.get
  cases h : m.list.lookup x with
  | none => rfl
  | some v => exact m.right x v h

def sum (q : Query X) : Nat := q.servedIds.foldl (fun h x => (h * 31 + x) % 1000003) 1
def drops (t : String) (q : Query X) (key : Nat) : Bool := (key + code t + sum q) % 37 == 3

def Case.works (c : Case) (no : Memo (c.says false)) (yes : Memo (c.says true)) {C : Type} (key : C → Nat) (bump : C → Nat → C) (make : Nat → C) :
    Works (Query X) C where
  store _ := c.store
  other k q := c.other (c.ads.contains q.userId) k.type
  on k q := ((if c.ads.contains q.userId then yes.get k.type else no.get k.type)).getD false
  on_text k x q b h e := by
    have s : c.says (c.ads.contains q.userId) k.type = some b := by
      show (condition k).bind _ = _
      rw [h]; exact e
    cases o : c.ads.contains q.userId <;> rw [o] at s <;> simp [Memo.get_eq, s]
  flag f _ := c.store.field f == .ofBool true
  flag_store f q b h := by rw [h]; cases b <;> rfl
  query k := { hydrate := fun q => if c.seed % 8 == 5 && c.coin k.type 2 12 then none else some (if c.coin k.type 1 5 then .error "down" else .ok q)
               update := fun q _ => { q with servedIds := q.servedIds ++ [code k.type] } }
  part k := .one { hydrate := fun _ cs => some (cs.map fun x => if (key x + code k.type) % 9 == 2 then .error "down" else .ok x)
                   update := fun x h => bump x (code k.type + key h) }
  source k q := if c.coin k.type 3 6 then none else
    some ((List.range (2 + code k.type % 5)).map fun i => make ((code k.type * 1000 + sum q * 7 + i) % 100003 + 1))
  filter k q cs := cs.partition fun x => !drops k.type q (key x)
  score k _ cs := cs.map fun x => if (key x + code k.type) % 9 == 4 then none else some x
  update k x s := bump x (code k.type + key s)
  select _ _ cs := cs.reverse.partition fun x => key x % 13 != 5

def itemKey (i : FeedItem X) : Nat := match i.item with
  | .post p => p.tweetId
  | .other x => if x ≥ 2 * 10 ^ 12 then x - 2 * 10 ^ 12 else 0
  | _ => 0

/-- What `VideoCarouselFilter` left in the cell: the first two posts that it kept. -/
def cellsOf (W : Works (Query X) X) (t : StageProof.Trace (Query X) X Built) : Cells X where
  carousel := t.findSome? fun e => match e.who, e.args with
    | .comp .filter k, .query q :: .cands cs :: _ => if k.type == "VideoCarouselFilter" && e.name == "run" then some ((W.filter k q cs).1.take 2) else none
    | _, _ => none

def allTypes : List String :=
  ((forYou.stages ++ phoenix.stages).flatMap (·.2)).map (·.type) |>.foldr (fun t r => if r.contains t then r else t :: r) []

def Case.flag (c : Case) (k : Nat) : Bool := c.seed / 4 % (k + 1) == k
def Case.pick (c : Case) (v : List String) : String := v.getD (c.seed % v.length) ""

def cursorType : Nat → Entry.CursorType
  | 0 => .top | 1 => .bottom | 2 => .gap | _ => .other

/-- The message. Lean gets the cursor decoded, as the function for that is not published. -/
def Case.proto (c : Case) : Entry.ProtoQuery :=
  { viewerId := c.viewer, clientAppId := (c.seed % 3 : Nat), countryCode := c.pick ["", "in", "br"], languageCode := c.pick ["en", "pt"]
    requestContext := c.pick ["launch", "", "ptr"], requestId := 4000 + c.seed, cursor := if c.seed % 5 == 1 then "C" else "" }

/-- How many replies `ThunderSource` left in the cell, if it ran. -/
def replies (t : StageProof.Trace (Query X) X Built) : Nat := (t.findSome? fun e => match e.who, e.args with
  | .comp .source k, .query q :: _ => if k.type == "ThunderSource" && e.name == "run" then some (sum q % 5 + 1) else none
  | _, _ => none).getD 0

/-- The hydrators of Phoenix. One of them reads that cell. If `blind`, it does not see it. -/
def reader (blind : Bool) (W : Works (Query X) X) (t : StageProof.Trace (Query X) X Built) (k : Built) : Hydration.Part (Query X) X :=
  let mark (x : X) : X := if k.type == "FollowingRepliedUsersHydrator" then (x * 31 + if blind then 0 else replies t) % 100003 + 1 else x
  let part : Built → Hydration.Part (Query X) X := fun k =>
    .one { hydrate := fun _ cs => some (cs.map fun x => if (x + code k.type) % 9 == 2 then .error "down" else .ok (mark x))
           update := fun x h => (x * 31 + (code k.type + h)) % 100003 + 1 }
  { W with part }.hydrator k

/-- Some query hydrator of the pipeline never returns. No other stage has one. -/
def Case.hangs (c : Case) (on : Built → Bool) (w : Wiring) : Bool := c.seed % 8 == 6 && (w.query ++ w.dependent).any fun k => on k && c.coin k.type 4 12

def Case.site (c : Case) (no : Memo (c.says false)) (yes : Memo (c.says true)) (text : Bridge.Rs) (blind : Bool) : Live X :=
  let outer := c.works no yes itemKey (fun i _ => i) (fun id => ⟨((id % 5 : Nat) : Int), .other (2 * 10 ^ 12 + id)⟩)
  let inner := c.works no yes id (fun (x : X) by' => (x * 31 + by') % 100003 + 1) id
  let on (k : Built) : Bool := ((if c.ads.contains c.viewer then yes.get k.type else no.get k.type)).getD false
  let s := Example.site c.viewers
  let s : Site X := { s with
    servers := { s.servers with
      posts := fun _ xs => xs
      base := { s.servers.base with
        flags := fun _ => ⟨{ entryIdRandomHash := c.flag 1 }, c.flag 2, c.flag 3⟩
        cursor := fun _ => some (some ⟨c.seed, some 7, some (cursorType (c.seed % 4)), none⟩)
        serialize := fun x => if c.seed % 9 == 4 then none else some x } }
    carousel := fun vs => match vs with | [a, b] => 10 ^ 12 + (a + 1) * 10 ^ 6 + b + 1 | [a] => 10 ^ 12 + a + 1 | _ => 0
    outer := fun _ => outer, inner := fun _ => inner
    outerRun := fun _ => calmRun outer
    innerRun := fun _ => { calmRun inner with
      sched := fun _ => { unstable := RunnerComposition.sortKeys, cancelled := fun k => c.seed % 8 == 3 && (c.seed / 8 + k) % 4 == 0 }
      dropped := fun _ => c.hangs on phoenix }
    cells := fun _ _ t => cellsOf inner t }
  let S := { s.live with innerPart := fun _ => reader blind inner }.joined text
  { S with outerRun := fun h => { S.outerRun h with dropped := fun _ => c.hangs on forYou } }

def showItem (i : FeedItem X) : String := s!"{i.position}:" ++ match i.item with
  | .post p => s!"post {p.tweetId}"
  | .other x => if x ≥ 2 * 10 ^ 12 then s!"own {x - 2 * 10 ^ 12}" else
      let x := x - 10 ^ 12
      if x ≥ 10 ^ 6 then s!"carousel {x / 10 ^ 6 - 1}+{x % 10 ^ 6 - 1}" else s!"carousel {x - 1}"
  | _ => "?"

/-- The tasks that a runner spawned for its side effects: those that are on, in order, and what they got. -/
def effects {C : Type} (pre : String) (W : Works (Query X) C) (t : StageProof.Trace (Query X) C Built) : List String := t.flatMap fun
  | ⟨_, "tokio::spawn", [.task _ [("side_effects", .arc (.comps _ ks)), _, ("input", .arc (.struct _
      [("query", .arc (.query q)), ("selected_candidates", .cands sel), ("non_selected_candidates", .cands non)]))]]⟩ =>
    (ks.filter (W.on · q)).map fun k => s!"{pre}{k.type}:{sum q}:{sel.length}:{non.length}"
  | _ => []

/-- Those of both pipelines. Phoenix runs again on the query that its source got. -/
def allEffects (S : Live X) (h : History X Built) : String :=
  let t := h.filterMap fun | .stage e => some e | _ => none
  let inner := t.flatMap fun e => match e.who, e.args with
    | .comp .source k, .query q :: _ => if k = scoredPosts && e.name == "run" && !Entry.testUsers.contains q.userId then
        (match S.phoenixText [] q with | .ok _ t => effects "phoenix/" (S.inner []) t | _ => []) else []
    | _, _ => []
  " ".intercalate (inner ++ effects "" (S.outer []) t)

def opt : V X → String
  | .some (.nat n) => toString n
  | .some (.str s) => s
  | .none => "-"
  | _ => "?"

def cursorText (v : V X) : String := match ServerProof.dec (α := Option Entry.Cursor) v with
  | some (some c) => let o := fun (x : Option Int) => x.elim "-" toString
      s!"{c.initialSortIndex}/{o c.id}/{c.cursorType.elim "-" fun t => toString (((List.range 9).find? (cursorType · == t)).getD 99)}/{o c.gapBoundaryId}"
  | some none => "-"
  | none => "?"

/-- What `make_urt_timeline` got. -/
def timelineOf (h : History X Built) : Option String := h.findSome? fun
  | .call ⟨_, "urt::make_urt_timeline", [items, cursor, .str ctx, .int app, .nat viewer, .str lang, country, nonce, kind, .nat id, .bool icon, .bool less]⟩ =>
    let kind := match ServerProof.dec (α := Entry.RequestType) kind with | some k => k.product | none => "?"
    some s!"[{", ".intercalate (((asItems items).getD []).map showItem)}] {cursorText cursor} {repr ctx} {app} {viewer} {lang} {opt country} {opt nonce} {kind} {id} {icon} {less}"
  | _ => none

def Case.run (c : Case) (no : Memo (c.says false)) (yes : Memo (c.says true)) (text : Bridge.Rs) (blind : Bool := false) : String :=
  let L := c.site no yes text blind
  let S := L.server
  let out := ServerProof.run (S.world 6) c.method.text [S.server, requestV 1 (some c.proto) (c.method.given [])] []
  let (said, t) := match out with
    | .ok (.ok (.struct "Response" ((_, .struct _ ((_, v) :: _)) :: _)), _) t =>
      (match c.method with
        | .urt | .urtDebug => (timelineOf t).elim "stuck" ("urt " ++ ·)
        | _ => (asItems v).elim "stuck" fun is => s!"[{", ".intercalate (is.map showItem)}]", t)
    | .ok (.err _, _) t => ((timelineOf t).elim "refused" ("failed urt " ++ ·), t)
    | .panic t => ("panic", t)
    | .never t => ("hangs", t)
    | _ => ("stuck", [])
  if said == "stuck" then said else s!"{said} | {allEffects L t}"

/-- `run FILE TEXT..`: the requests, with each text of the source. `-` is the published one, and `blind` the same without the cell. -/
def main (args : List String) : IO Unit := do
  let file :: texts := args | throw (.userError "arguments")
  let texts ← texts.mapM fun f => do
    if f = "-" || f = "blind" then return (some Src.source, f == "blind") else return (PathProof.parseItem (← IO.FS.readFile f), false)
  for l in (← IO.FS.readFile file).splitOn "\n" do
    if let m :: viewer :: seed :: ads := (l.splitOn " ") then
      let c : Case := ⟨if m = "2" then .plain else if m = "3" then .urt else if m = "4" then .debug else .urtDebug, viewer.toNat!, seed.toNat!, ads.map String.toNat!⟩
      let (no, yes) := (Memo.of (c.says false) allTypes, Memo.of (c.says true) allTypes)
      let on := if c.ads.contains c.viewer then yes.list else no.list
      IO.println (" ".intercalate (on.filterMap fun (t, b) => if b.getD false then some t else none))
      IO.println s!"{(on.filter (·.2.isSome)).length} {on.length}"
      for (t, blind) in texts do IO.println (match t with | some t => c.run no yes t blind | none => "refused text")
"""


# Two theorems that skip the kernel: `text` parses to the published `source`, and so does `Source::run`.
FORGED = r"""import PathProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``PathProof.Src.@NAME@
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``PathProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, texts):
    """The kernel must accept the claim about each published text, and reject it about an altered one."""
    for name, was, other in [("source", "position: 0,\n            item: Some(feed_item::Item::Post", "position: 1,\n            item: Some(feed_item::Item::Post"),
                             ("sourceRun", "Ok(candidates)\n", "Err(candidates)\n")]:
        for text, ok in [(texts[name], True), (ServerPath.swap(texts[name], was, other), False)]:
            module = f"Forged{name}{'' if ok else 'Other'}"
            (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
            RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
            done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
            need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Edits --------------------------------------------------------------------------

POSTS = "        let posts = output.scored_posts.into_iter().map(|post| FeedItem {\n            position: 0,\n"
CAROUSEL = "        let video_carousel = output.video_carousel.map(|carousel| FeedItem {\n            position: 0,\n"
# Edits of `source`. Lean parses and runs each.
EDITS = {
    "posts at position 1": (POSTS, POSTS.replace("position: 0", "position: 1")),
    "the carousel at position 3": (CAROUSEL, CAROUSEL.replace("position: 0", "position: 3")),
    "no carousel": ("Ok(posts.chain(video_carousel).collect())", "Ok(posts.collect())"),
}
# Edits of other places on the path. Lean does not run them. They show that the compiled program goes through these places.
ELSEWHERE = {
    "`enable` of the source without its negation": (SOURCE, "        !query.is_ads_only_timeline()\n", "        query.is_ads_only_timeline()\n"),
    "Phoenix gets a query without what For You wrote": (SOURCE, ".run_pipeline(query.clone())", ".run_pipeline(ScoredPostsQuery { served_ids: vec![], ..query.clone() })"),
    "`Source::run` loses what came": (TRAIT, "                Ok(candidates)\n", "                Ok(vec![])\n"),
    "`run_pipeline` gives what was retrieved": (SCORED, "            &pipeline_result.selected_candidates,\n        );\n        if", "            &pipeline_result.retrieved_candidates,\n        );\n        if"),
    "`run_pipeline` keeps one video": (SCORED, "videos: candidates_to_scored_posts(&pipeline_result.query, videos),", "videos: candidates_to_scored_posts(&pipeline_result.query, &videos[..1]),"),
    "two sources of For You change places": (FOR_YOU, "            Box::new(ScoredPostsSource {\n                scored_posts_server,\n            }),\n            Box::new(AdsSource { ad_index_client }),\n",
                                            "            Box::new(AdsSource { ad_index_client }),\n            Box::new(ScoredPostsSource {\n                scored_posts_server,\n            }),\n"),
    "two sources of Phoenix change places": (PHOENIX, "            thunder_source,\n            popular_posts_source,\n", "            popular_posts_source,\n            thunder_source,\n"),
    "Phoenix without its first filter": (PHOENIX, "            Box::new(DropDuplicatesFilter),\n", ""),
    "Phoenix without a side effect": (PHOENIX, "                Box::new(RerankingKafkaSideEffect::new(reranking_kafka_client)),\n", ""),
    "a cancelled hydrator ends the request": (RUNNER, "                Err(error) => warn!(%error, \"hydrator task cancelled\"),\n", "                Err(error) => panic!(\"{error}\"),\n"),
    "the URT method swaps two switches": (FEED, "            video_carousel_header_icon,\n            video_carousel_see_less_often,\n        );\n", "            video_carousel_see_less_often,\n            video_carousel_header_icon,\n        );\n"),
}
# for_you_server.rs already answers test users, so the same test in `run_pipeline` does not show on this path.
UNSEEN = {"`run_pipeline` without test users": (SCORED, "if params::TEST_USER_IDS.contains(&query.user_id) {", "if false {")}
# Edits that Rust accepts and Lean does not follow. It must say so.
REFUSED = {
    "the carousel first": ("Ok(posts.chain(video_carousel).collect())", "Ok(video_carousel.into_iter().chain(posts).collect())"),
    "posts in the other order": ("output.scored_posts.into_iter().map(", "output.scored_posts.into_iter().rev().map("),
}


def all_files(up):
    """Upstream's Rust text by path. Entry.py also compares the digests of the files that it compiles."""
    out = Entry.read_sources(up)
    for folder in ("home-mixer", "candidate-pipeline"):
        for path in sorted((up / folder).rglob("*.rs")):
            out.setdefault(path.relative_to(up).as_posix(), path.read_bytes().decode(errors="replace"))
    return out


def requests():
    """Method, viewer, seed and the viewers with an ads-only feed. The rest follows from the seed."""
    viewers = [5, 6, 7, 5, 6, 7, 5, 123, 6, 7, 234, 5, 6, 0, 7]
    ads = [[], [], [], [5], [], [], [6, 7]]
    return [" ".join(map(str, [2 + k // 3 % 4, viewers[k % len(viewers)], k, *ads[k % len(ads)]])) for k in range(CASES)]


REACHED = {
    "items of both pipelines": lambda c, r: "post" in r and "own" in r,
    "a carousel of two between posts and own items or alone": lambda c, r: re.search(r"carousel \d+\+\d+", r),
    "posts and a carousel": lambda c, r: "post" in r and "carousel" in r,
    "a full feed": lambda c, r: r.count(",") >= 20,
    "a test user without anything": lambda c, r: c.split()[1] in ("123", "234") and r == "[] | ",
    "a refused request": lambda c, r: r.startswith("refused"),
    "a panic": lambda c, r: r.startswith("panic"),
    "an ads-only feed": lambda c, r: c.split()[1] in c.split()[3:] and "own" in r and "post" not in r,
    "a viewer beside an ads-only list": lambda c, r: c.split()[3:] and c.split()[1] not in c.split()[3:] and "post" in r,
    "posts for the debug method": lambda c, r: c[0] == "4" and "post" in r,
    "side effects with items that were not selected": lambda c, r: re.search(r"SideEffect:\d+:\d+:[1-9]", r),
    "side effects of both pipelines": lambda c, r: re.search(r"phoenix/\w+:", r) and re.search(r" (?!phoenix/)\w+:\d+:\d+:", r),
    "a hang": lambda c, r: r.startswith("hangs"),
    "posts although a hydrator was cancelled": lambda c, r: int(c.split()[2]) % 8 == 3 and "post" in r,
    "a timeline with posts of both URT methods": lambda c, r: c[0] in "35" and r.startswith("urt") and "post" in r,
    "a timeline that could not be encoded": lambda c, r: r.startswith("failed urt"),
    "a timeline with a cursor, a country and a nonce": lambda c, r: re.search(r"\] \d+/7/\d/- \"\w*\" \d \d+ \w+ \w+ 4\d+ ForYou", r),
}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = all_files(up), embedded()
    need(not (bad := problems(files, have)), "\n".join(bad))
    noticed = altered(files, have)
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {noticed} altered copies are noticed")
    texts = upstream(files)

    ServerPath.joined_harness = nested_harness(ServerPath.joined_harness)
    RunnerComposition.TOP = "PathProof.Shared"
    os.environ["LEAN_NUM_THREADS"] = "1"
    cases = requests()
    mutants = [(SOURCE, *e) for e in EDITS.values()] + [(SOURCE, *e) for e in REFUSED.values()] + list(ELSEWHERE.values()) + list(UNSEEN.values())
    with TemporaryDirectory(prefix="for-you-path-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib)}
        built = [pool.submit(ServerPath.build_rust, tmp / "published", files, env, False, True)]
        for i, (file, old, new) in enumerate(mutants):
            ServerPath.once(files[file], old, file)
            built.append(pool.submit(ServerPath.build_rust, tmp / f"edit{i}", {**files, file: files[file].replace(old, new)}, env, False, True))
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(DRIVER)
        followed = list(EDITS.values()) + list(REFUSED.values())
        for i, (old, new) in enumerate(followed):
            (lib / f"text{i}.rs").write_text(ServerPath.swap(texts["source"], old, new))
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
        (lib / "some").write_text("\n".join(cases[:EDIT_CASES]))
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}", "-", "blind") for k in range(WORKERS)]
        edits = [pool.submit(lean, "some", f"text{i}.rs") for i in range(len(followed))]
        forged = pool.submit(replay_forged, lib, texts)

        # Lean says which components are on. Everything else comes from the case.
        given, answers = [None] * len(cases), [None] * len(cases)
        decided = blind = 0
        for k, job in enumerate(jobs):
            lines = job.result()
            need(len(lines) == 4 * len(cases[k::WORKERS]), f"{len(lines)} lines from Lean")
            for i, c in enumerate(cases[k::WORKERS]):
                on, count, answer, without = lines[4 * i:4 * i + 4]
                blind += answer != without
                method, viewer, seed, *ads = c.split()
                need(count.split()[0] == count.split()[1], f"a condition is open in {c}: {count}")
                decided += int(count.split()[0])
                given[k + WORKERS * i] = " ".join(["nest", method, viewer, seed, str(len(ads)), *ads, str(len(on.split())), on])
                answers[k + WORKERS * i] = answer
        for b in built:
            b.result()
        rust = Entry.answers([tmp / "published/pinned"], tmp, env, given)
        for c, r, l in zip(cases, rust, answers):
            need(r == l, f"case {c}\n  rust {r}\n  lean {l}")
        missing = [n for n, f in REACHED.items() if not any(f(c, r) for c, r in zip(cases, rust))]
        need(not missing, f"never reached: {missing}")
        need(blind > 0, "the cell of the query never shows")
        full = sum("post" in r for r in rust)
        urt = sum(c[0] in "35" for c in cases)
        print(f"ok    {len(cases)} requests to all four methods give the same feed and start the same side effects of both pipelines in compiled Rust and in "
              f"Lean. For {urt} of them the feed is what `make_urt_timeline` got. {full} feeds have posts of Phoenix. {blind} are another one if "
              f"`FollowingRepliedUsersHydrator` does not see the cell. All {decided} conditions were decided by their text")

        some = given[:EDIT_CASES]
        shown = {}
        for i, name in enumerate([*EDITS, *REFUSED, *ELSEWHERE, *UNSEEN]):
            out = Entry.answers([tmp / f"edit{i}/pinned"], tmp, env, some)
            shown[name] = sum(a != b for a, b in zip(rust, out))
            need((shown[name] > 0) == (name not in UNSEEN), f"{name}: {shown[name]} answers of compiled Rust change")
            if i < len(followed):
                theirs = edits[i].result()[2::3]
                need(len(theirs) == len(some), f"{name}: {len(theirs)} answers from Lean")
                if name in EDITS:
                    for c, r, l in zip(cases, out, theirs):
                        need(r == l, f"{name}, case {c}\n  rust {r}\n  lean {l}")
                else:
                    wrong = [(c, r, l) for c, r, l in zip(cases, out, theirs) if r != l and l not in ("stuck", "refused text", "panic | ", "hangs | ")]
                    need(not wrong, f"{name}: Lean gives another answer: {wrong[:1]}")
                    need(any(l in ("stuck", "refused text") for l in theirs), f"{name}: Lean follows it, so it belongs to EDITS")
        print(f"ok    {len(EDITS)} edits of the source change {', '.join(str(shown[n]) for n in EDITS)} of {len(some)} answers, and Lean follows each. "
              f"{len(REFUSED)} more are not followed, and Lean says so")
        print(f"ok    {len(ELSEWHERE)} edits elsewhere on the path change {', '.join(str(shown[n]) for n in ELSEWHERE)} of {len(some)} answers of compiled Rust. "
              "One changes none: test users never get to `run_pipeline`")
        forged.result()
        print("ok    the kernel accepts the claims about both published texts, and rejects the same claims about altered ones")
    print(f"PASS  {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
