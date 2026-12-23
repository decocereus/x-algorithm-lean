#!/usr/bin/env python3
"""Check FollowingPath.lean and FollowingProof/ against an upstream checkout.

    python3 -B checks/FollowingPath.py /path/to/x-algorithm

1. The texts in FollowingProof/Source.lean must equal upstream byte for byte. FollowingProof/Edited.lean must hold them
   with one change each. What the theorems take from the text around them must hold: only one file writes the cell of the
   page and only one reads it, no pipeline or source replaces a wrapper of the runner, and the source is the first one of
   Following and holds the pipeline that the constructor got. Each of a list of altered copies must be noticed.
2. **The whole path in compiled Rust.** One program has upstream's server.rs with its handlers, following_feed_server.rs,
   the constructor and `impl` of both pipelines, reverse_chron_posts_source.rs, the URT code of the Following feed and the
   whole candidate-pipeline crate. Other components and clients are stand-ins. `enable` of Night Owl and `enable` and
   `update` of the three query hydrators are upstream's text. Lean runs the parsed texts through `Servers.handle` and
   `Host.running`, the subjects of the theorems, with the same components. These must agree: the query that Night Owl got,
   the page that the server read, the response with every field of each post, or the timeline with its cursors, and the calls.
   Night Owl may fail, panic or never return, and the source may finish first or last. Scores may be NaN or infinite.
   Requests with each kind of cursor also get a full page of which the filters leave nothing. Then there must be no gap cursor.
   In Rust alone, upstream's own SelfReplyChainFilter must be able to empty the page.
3. The same with each text of FollowingProof/Edited.lean. Compiled Rust must change, and Lean must follow it. Two edits that
   the Lean fragment does not cover must be refused.
4. Edits elsewhere on the path, which Lean does not read here, must show in compiled Rust. So the program goes through these
   places.
5. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.
6. The `if let` of the theorem `patterns` in FollowingProof/Changed.lean must give in compiled Rust what the theorem lists. Where
   Lean is stuck, Rust must take the first branch, so going on to `else` would be wrong.

The theorems are not checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms.
This script compiles the same definitions with their proofs left out, because it only runs them. Standard library
only, plus `lean`, `leanchecker` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import struct
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import PipelineWiring  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 600, 120, 3
SOURCE = "home-mixer/sources/reverse_chron_posts_source.rs"
OWL = "home-mixer/sources/following_night_owl_source.rs"
QUERY, CANDIDATE, CONFIG = "home-mixer/models/query.rs", "home-mixer/models/candidate.rs", "home-mixer/params/config.rs"
SAFETY = "home-mixer/models/brand_safety.rs"
CHAIN = "home-mixer/filters/self_reply_chain_filter.rs"
FEED = "home-mixer/following_feed_server.rs"
OUTER = PipelineWiring.HOME + PipelineWiring.PIPES["following"][1]
INNER = PipelineWiring.HOME + PipelineWiring.PIPES["reverseChron"][1]
HYDRATORS = {n: f"home-mixer/query_hydrators/{n}_query_hydrator.rs" for n in ("served_history", "past_request_timestamps", "followed_user_ids")}
HISTORY, TIMES, FOLLOWED = HYDRATORS.values()
ENABLE, UPDATE = "    fn enable(", "    fn update("
# Name in FollowingProof.Src, upstream file, how the item starts.
ITEMS = [
    ("enable", SOURCE, ENABLE), ("source", SOURCE, "    async fn source("), ("toScoredPost", SOURCE, "fn post_candidate_to_scored_post("),
    ("isAdsOnly", QUERY, "    pub fn is_ads_only_timeline("), ("screenNames", CANDIDATE, "    fn get_screen_names(&self) -> HashMap<u64, String> {"),
    ("nightOwlEnable", OWL, ENABLE), ("maxResultSize", CONFIG, "pub const FOLLOWING_MAX_RESULT_SIZE"), ("adsTopK", CONFIG, "pub const FOLLOWING_ADS_TOP_K"),
    ("postFetchSize", CONFIG, "pub const FOLLOWING_POST_FETCH_SIZE"),
    ("historyEnable", HISTORY, ENABLE), ("historyUpdate", HISTORY, UPDATE), ("timestampsEnable", TIMES, ENABLE), ("timestampsUpdate", TIMES, UPDATE),
    ("followedEnable", FOLLOWED, ENABLE), ("followedUpdate", FOLLOWED, UPDATE),
]
SET = """        let _ = query
            .following_pagination_meta
            .set(FollowingPaginationMeta {
                response_truncated,
                bottom_tweet_id,
            });

"""
# Name in FollowingProof.Edited: the item, and what is replaced in it.
EDITS = {
    "strictly": ("source", ">= FOLLOWING_POST_FETCH_SIZE", "> FOLLOWING_POST_FETCH_SIZE"),
    "withZero": ("source", "            .filter(|&id| id > 0)\n", ""),
    "topId": ("source", ".min();", ".max();"),
    "fetchedIds": ("source", "let bottom_tweet_id = result\n            .selected_candidates", "let bottom_tweet_id = result\n            .retrieved_candidates"),
    "noPage": ("source", SET, ""),
    "allPosts": ("source", "Ok(result\n            .selected_candidates", "Ok(result\n            .retrieved_candidates"),
    "noGuard": ("enable", " && !query.is_ads_only_timeline()", ""),
    "otherScore": ("toScoredPost", "candidate.score.unwrap_or(0.0)", "candidate.sfa_score.unwrap_or(0.0)"),
}
# Edits that Rust accepts and Lean does not follow. It must say so.
REFUSED = {
    "posts in the other order": ("source", "            .into_iter()\n            .map(|c| FeedItem", "            .into_iter()\n            .rev()\n            .map(|c| FeedItem"),
    "a page of the other shape": ("source", "        let _ = query\n", "        if response_truncated { return Ok(vec![]); }\n        let _ = query\n"),
}
LAST = "            Box::new(PromptsSource { prompts_client }),\n"
FIRST = "            Box::new(ReverseChronPostsSource::new(reverse_chron_pipeline)),\n"
# Edits of other places on the path. Lean does not run them.
ELSEWHERE = {
    "the inner pipeline gets a query without what the outer one wrote": (SOURCE, ".execute(query.clone())", ".execute(ScoredPostsQuery { served_ids: vec![], ..query.clone() })"),
    "the inner pipeline gets a query with a cell of its own and the page is written there": (SOURCE, "        let _ = query\n", "        let query = &ScoredPostsQuery { following_pagination_meta: Default::default(), ..query.clone() };\n        let _ = query\n"),
    "`update` of the followed accounts leaves out the mark": (FOLLOWED, "        query.followed_user_ids_hydrated = hydrated.followed_user_ids_hydrated;\n", ""),
    "`update` of the served history leaves out the IDs": (HISTORY, "        query.served_ids = hydrated.served_ids;\n", ""),
    "Night Owl is on for a viewer who follows nobody": (OWL, "        !query.user_features", "        query.user_features"),
    "a page is full at 100 posts": (CONFIG, "FOLLOWING_ADS_TOP_K: usize = 9", "FOLLOWING_ADS_TOP_K: usize = 10"),
    "two sources of Following change places": (OUTER, FIRST, LAST, LAST, FIRST),
    "the inner pipeline without a filter": (INNER, "            Box::new(AuthorSocialgraphFilter),\n", ""),
    "the inner pipeline without a hydrator": (INNER, "            Box::new(TweetTypeMetricsHydrator::new()),\n", ""),
    "the server reads only full pages": (FEED, "            .cloned()\n", "            .cloned()\n            .filter(|m| m.response_truncated)\n"),
}
# Text that must be there once.
AROUND = {
    SOURCE: ["use crate::candidate_pipeline::reverse_chron_posts_pipeline::ReverseChronPostsPipeline;\n", "use crate::models::brand_safety::BrandSafetyVerdict;\n",
             "use crate::models::candidate::{CandidateHelpers, PostCandidate};\n", "use crate::models::query::{FollowingPaginationMeta, ScoredPostsQuery};\n",
             "use crate::params::FOLLOWING_POST_FETCH_SIZE;\n", "use crate::util::candidates_util::safety_label_to_proto;\n", "use xai_candidate_pipeline::candidate_pipeline::CandidatePipeline;\n",
             "use xai_candidate_pipeline::source::Source;\n", "use xai_home_mixer_proto::{feed_item, FeedItem, ScoredPost};\n",
             "pub struct ReverseChronPostsSource {\n    pipeline: Arc<ReverseChronPostsPipeline>,\n}\n",
             "    pub fn new(pipeline: Arc<ReverseChronPostsPipeline>) -> Self {\n        Self { pipeline }\n    }\n",
             "#[async_trait]\nimpl Source<ScoredPostsQuery, FeedItem> for ReverseChronPostsSource {\n"],
    OUTER: ["        let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec![\n" + FIRST, "        reverse_chron_pipeline: Arc<ReverseChronPostsPipeline>,\n",
            "use crate::sources::reverse_chron_posts_source::ReverseChronPostsSource;\n"],
    QUERY: ["    pub following_pagination_meta: Arc<OnceLock<FollowingPaginationMeta>>,\n", "            following_pagination_meta: Arc::new(OnceLock::new()),\n",
            "#[derive(Clone, Default, Debug)]\npub struct FollowingPaginationMeta {\n    pub response_truncated: bool,\n    pub bottom_tweet_id: Option<u64>,\n}\n"],
    SAFETY: ["pub enum BrandSafetyVerdict {\n    #[default]\n    Unspecified = 0,\n    Safe = 1,\n    LowRisk = 2,\n    MediumRisk = 3,\n    HighRisk = 4,\n}\n"],
    FEED: ["            .following_pagination_meta\n            .get()\n            .cloned()\n            .unwrap_or_default();\n"],
}
# How often each file names the cell.
CELL = {SOURCE: 1, FEED: 1, QUERY: 2}


def fail(text):
    raise SystemExit(f"FollowingPath: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def grab(text, start, file):
    """An item from `start`. A constant ends with its line."""
    if "const " in start:
        at = ServerPath.once(text, start, file)
        return text[at:text.index("\n", at)]
    return ServerPath.grab(text, start, file)


def upstream(files):
    return {name: grab(files[file], start, file) for name, file, start in ITEMS}


def embedded(name):
    """The items of a Lean file, with the comment above each group."""
    text = (ROOT / f"FollowingProof/{name}.lean").read_bytes().decode()
    found, where = {}, None
    for m in re.finditer(r'^-- ([^\n]+)$|^server_item (\w+) r##"(.*?)"##$', text, re.M | re.S):
        if m[1]:
            where = m[1]
        else:
            found[m[2]] = (where, m[3])
    need(text.count("server_item") == len(found), f"FollowingProof/{name}.lean has an item that this script does not read")
    return found


def edit(texts, name, old, new):
    return ServerPath.swap(texts[name], old, new)


def problems(files, have):
    """What is not as the theorems take it."""
    try:
        want = upstream(files)
    except (SystemExit, ValueError) as e:
        return [str(e)]
    out = [f"{name} is not upstream's text" for name, file, _ in ITEMS if have.get(name) != (file, want[name])]
    for file, texts in AROUND.items():
        out += [f"{file}: {t[:70]!r} occurs {files[file].count(t)} times" for t in texts if files[file].count(t) != 1]
    mine = {f: n for f, t in files.items() if (n := len(re.findall(r"\bfollowing_pagination_meta\b", t)))}
    if mine != CELL:
        out.append(f"the cell of the page is named elsewhere: {sorted(mine.items() ^ CELL.items())}")
    if made := [f for f, t in files.items() if re.search(r"\bFollowingPaginationMeta \{", t.split("#[cfg(test)]\nmod ")[0]) and f not in (SOURCE, QUERY)]:
        out.append(f"a page is made elsewhere: {made}")
    for file, text in files.items():
        for m in re.finditer(r"^impl(?:<[^{]*?>)? Source<[^{]*\{\n(.*?)^\}$", text, re.M | re.S) if "/sources/" in file else []:
            if own := set(re.findall(r"^    (?:async )?fn (\w+)", m[1], re.M)) - {"enable", "source", "name"}:
                out.append(f"{file}: a source replaces {sorted(own)}")
    for file in (OUTER, INNER):
        body = PipelineWiring.cut(files[file], "impl CandidatePipeline<", "\n}\n")
        if own := set(re.findall(r"\bfn (\w+)", body)) & {"execute", "execute_traced", "execute_instrumented", "execute_stages", "name"}:
            out.append(f"{file} replaces {sorted(own)}")
    for file in HYDRATORS.values():
        if own := set(re.findall(r"^    (?:async )?fn (\w+)", PipelineWiring.cut(files[file], "impl QueryHydrator<", "\n}\n"), re.M)) - {"enable", "hydrate", "update"}:
            out.append(f"{file} replaces {sorted(own)}")
    return out


def altered(files, have):
    """Copies with one change each. All must be noticed."""
    changes = [(file, t, t.replace(w, w[:-1] + ("X" if w[-1] != "X" else "Y"), 1)) for file, texts in AROUND.items() for t in texts
               for w in [max(re.findall(r"\w+", t), key=len)]]
    changes += [(file, t := grab(files[file], start, file), t[:-2] + " " + t[-2:]) for _, file, start in ITEMS]
    ads = "home-mixer/sources/ads_source.rs"
    changes += [
        (OUTER, FIRST + "            Box::new(AdsSource { ad_index_client }),\n", "            Box::new(AdsSource { ad_index_client }),\n" + FIRST),
        (INNER, "    fn result_size(&self)", "    async fn execute_stages(&self, _: ScoredPostsQuery) {}\n    fn result_size(&self)"),
        (OUTER, "    fn result_size(&self)", "    async fn execute(&self, _: ScoredPostsQuery) {}\n    fn result_size(&self)"),
        (SOURCE, "    async fn source(", "    async fn run() {}\n    async fn source("),
        (ads, files[ads], files[ads] + "fn f(q: &ScoredPostsQuery) { q.following_pagination_meta.set(FollowingPaginationMeta::default()); }\n"),
        (FOLLOWED, UPDATE, "    async fn run() {}\n" + UPDATE),
    ]
    for file, old, new in changes:
        ServerPath.once(files[file], old, file)
        need(old != new and problems({**files, file: files[file].replace(old, new)}, have), f"a change to {file} is not noticed: {new[:90]!r}")
    return len(changes)


# --- Rust ---------------------------------------------------------------------------

# Added to the world of checks/ServerPath.py: what the components of both pipelines do, and what they saw.
MINE = r"""
#[derive(Clone, Default)] pub struct Mine { pub seed: u64, pub slow: bool, pub ending: u64, pub posts: Option<Vec<crate::models::candidate::PostCandidate>>, pub followed: Option<Vec<i64>>,
  pub served: Option<Vec<u64>>, pub blocked: Vec<u64>, pub on: std::collections::HashSet<String>, pub cell: usize, pub received: Option<String>, pub page: Option<(bool, Option<u64>)> }
"""
# Both pipelines. A component knows its type, and `DRIVER` has the same functions.
COMPONENTS = r"""
  use crate::ext::{world, clock, Reply, xai_candidate_pipeline::{filter::*, hydrator::*, query_hydrator::*, scorer::*, selector::*, side_effect::*, source::*}}; use std::sync::Arc;
  use crate::ext::{xai_home_mixer_proto as pb, xai_x_thrift::{non_polling_timestamps::NonPollingTimestamps, served_history::ServedHistory}}; use crate::models::user_features::UserFeatures;
  type Q = ScoredPostsQuery;
@SHOW@
  macro_rules! plain { ($($t:ty)*) => { $(impl Show for $t { fn show(&self) -> String { self.to_string() } })* } } plain!(u64 usize i64 i32 f64 bool);
  pub fn code(t: &str) -> u64 { t.bytes().fold(7, |h, b| (h * 31 + b as u64) % 1000003) }
  fn on(t: &str) -> bool { world(|w| w.mine.on.contains(t)) }
  fn seed() -> u64 { world(|w| w.mine.seed) }
  fn cell(q: &Q) -> usize { Arc::as_ptr(&q.following_pagination_meta) as *const u8 as usize }
  pub trait One: Clone { fn key(&self) -> u64; fn author(&self) -> u64; fn mark(&mut self, by: u64); fn make(t: &str, i: u64) -> Self; }
  impl One for PostCandidate { fn key(&self) -> u64 { self.tweet_id } fn author(&self) -> u64 { self.author_id } fn mark(&mut self, by: u64) { self.ancestors.push(by) } fn make(_: &str, _: u64) -> Self { unreachable!() } }
  impl One for FeedItem { fn key(&self) -> u64 { match &self.item { Some(pb::feed_item::Item::Post(p)) => p.tweet_id, _ => 0 } } fn author(&self) -> u64 { 0 } fn mark(&mut self, _: u64) { unreachable!() }
    fn make(t: &str, i: u64) -> Self { FeedItem { position: 7, item: Some(pb::feed_item::Item::Prompt(pb::PromptModule { kind: 0, entry: format!("{t}-{i}") })) } } }
  fn drops<C: One>(t: &str, c: &C) -> bool { if t == "AuthorSocialgraphFilter" { world(|w| w.mine.blocked.contains(&c.author())) } else { (c.key() % 37 + code(t)) % 37 == 3 } }
  /// Another cell than the one of the request would show here.
  fn same(q: &Q) { let c = cell(q); let old = world(|w| std::mem::replace(&mut w.mine.cell, c)); assert!(old == 0 || old == c, "another cell"); }
  macro_rules! component {
    (QueryHydrator, "ServedHistoryQueryHydrator", $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> QueryHydrator<Q> for $t {
@historyEnable@
      async fn hydrate(&self, q: &Q) -> Result<Q, String> { same(q); let served_ids = world(|w| w.mine.served.clone()).ok_or("down")?;
        Ok(Q { served_ids, served_history: vec![ServedHistory], who_to_follow_eligible: true, feed_survey_eligible: seed() % 2 == 1, video_carousel_eligible: true, client_app_id: 99, ..Default::default() }) }
@historyUpdate@
    } };
    (QueryHydrator, "PastRequestTimestampsQueryHydrator", $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> QueryHydrator<Q> for $t {
@timestampsEnable@
      async fn hydrate(&self, q: &Q) -> Result<Q, String> { same(q); if seed() % 5 == 0 { return Err("down".into()) } Ok(Q { non_polling_timestamps: Some(NonPollingTimestamps), client_app_id: 99, ..Default::default() }) }
@timestampsUpdate@
    } };
    (QueryHydrator, "FollowedUserIdsQueryHydrator", $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> QueryHydrator<Q> for $t {
@followedEnable@
      async fn hydrate(&self, q: &Q) -> Result<Q, String> { same(q); let followed_user_ids = world(|w| w.mine.followed.clone()).ok_or("down")?;
        Ok(Q { user_features: UserFeatures { followed_user_ids, ..Default::default() }, followed_user_ids_hydrated: true, client_app_id: 99, ..Default::default() }) }
@followedUpdate@
    } };
    (Source, "FollowingNightOwlSource", $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Source<Q, Item> for $t {
@nightOwlEnable@
      async fn source(&self, q: &Q) -> Result<Vec<Item>, String> { same(q); let text = crate::inner_text(q); let m = world(|w| { w.mine.received = Some(text); w.mine.clone() });
        if m.slow { clock::answer(Reply { hangs: false, ms: 5, value: Some(()) }).await.unwrap() }
        match m.ending { 1 => panic!(), 2 => std::future::pending().await, _ => () }
        Ok(m.posts.ok_or("down")?.into_iter().filter(|c| q.user_features.followed_user_ids.contains(&(c.author() as i64))).collect()) } } };
    (Hydrator, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Hydrator<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn hydrate(&self, _: &Q, cs: &[Item]) -> Vec<Result<Item, String>> { cs.iter().map(|c| if (c.key() % 9 + code($n)) % 9 == 2 { Err("down".into()) } else { Ok(c.clone()) }).collect() }
      fn update(&self, c: &mut Item, _: Item) { c.mark(code($n)) } } };
    (Filter, "SelfReplyChainFilter", $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Filter<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on("SelfReplyChainFilter") || on("published") }
      fn filter(&self, q: &Q, cs: Vec<Item>) -> FilterResult<Item> { if on("published") { return crate::sources::self_reply_chain_filter::SelfReplyChainFilter.filter(q, cs) }
        let (removed, kept) = cs.into_iter().partition(|c| drops("SelfReplyChainFilter", c)); FilterResult { kept, removed } } } };
    (Filter, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Filter<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      fn filter(&self, _: &Q, cs: Vec<Item>) -> FilterResult<Item> { let (removed, kept) = cs.into_iter().partition(|c| drops($n, c)); FilterResult { kept, removed } } } };
    (Selector, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Selector<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) } fn score(&self, _: &Item) -> f64 { 0.0 }
      fn select(&self, _: &Q, mut cs: Vec<Item>) -> SelectResult<Item> { let s = seed() + code($n); if s % 4 == 3 { cs.reverse() }
        let (non_selected, selected) = cs.into_iter().partition(|c| s % 3 == 0 && c.key() % 13 == 5); SelectResult { selected, non_selected } } } };
    (Source, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Source<Q, Item> for $t {
      fn enable(&self, _: &Q) -> bool { on($n) }
      async fn source(&self, q: &Q) -> Result<Vec<Item>, String> { same(q); let s = seed() + code($n); if s % 5 == 1 { return Err("down".into()) } Ok((0..s % 3).map(|i| Item::make($n, i)).collect()) } } };
    (SideEffect, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> SideEffect<Q, Item> for $t {
      fn enable(&self, _: Arc<Q>) -> bool { on($n) } async fn side_effect(&self, i: Arc<SideEffectInput<Q, Item>>) -> Result<(), String> { same(&i.query); Ok(()) } } };
  }
"""
OTHERS = "  macro_rules! pipe {"
INNER_TEXT = r"""
/// The query that Night Owl got. `query_text` reads what Entry.lean knows, and wants the default everywhere else.
fn inner_text(q: &ScoredPostsQuery) -> String {
  let mut rest = q.clone(); assert!(q.following_pagination_meta.get().is_none()); let f = std::mem::take(&mut rest.user_features.followed_user_ids);
  let marks = [std::mem::take(&mut rest.followed_user_ids_hydrated), std::mem::take(&mut rest.who_to_follow_eligible), std::mem::take(&mut rest.feed_survey_eligible), std::mem::take(&mut rest.video_carousel_eligible),
    rest.non_polling_timestamps.take().is_some()];
  let entries = std::mem::take(&mut rest.served_history).len();
  format!("{} {} {} {}", query_text(&rest), f.p(), marks.p(), entries)
}
"""
READ_MINE = r"""  w.mine = Mine { seed: r.n(), slow: r.b(), ending: r.n(), posts: r.o(|r| { let mut v = r.l(R::candidate); let (n, top, author) = (r.n(), r.n(), r.n());
      v.extend((0..n).map(|i| PostCandidate { tweet_id: top - i, author_id: author, ..Default::default() })); v }), followed: r.o(|r| r.l(R::i)), served: r.o(|r| r.l(R::n)), blocked: r.l(R::n),
    on: r.l(R::t).into_iter().collect(), ..Default::default() };
"""
ANSWER = r"""  let out = out.unwrap_or("hangs".into());
  let (received, page) = world(|w| (w.mine.received.clone().unwrap_or("none".into()), w.mine.page.map_or("none".into(), |p| p.p())));
  if out == "PANIC" || out == "hangs" { return format!("- | - | {out} | -") }
  format!("{received} | {page} | {out} | {}", world(|w| w.calls.iter().filter(|c| *c != "spawn").cloned().collect::<Vec<_>>().join(" ")))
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
    if name == "following":  # The source and the pipeline inside are upstream's.
        items = [i for i in items if not re.search(r"\bReverseChronPosts(Source|Pipeline)\b", i)]
        need(sum("ReverseChronPostsPipeline" in a for a in args) == 1, "the constructor takes another number of pipelines")
        args = ["inner" if "ReverseChronPostsPipeline" in a else a for a in args]
        given = "inner: Arc<ReverseChronPostsPipeline>"
    fn = re.search(r"fn (\w+)", build)[1]
    waits = ".await" if "async fn" in build[:build.index("(", build.index("fn "))] else ""
    return f"""  pub mod {file[:-3]} {{ use super::*; use helper::boxed as async_trait; use crate::params::{{self, *}};
{"use super::reverse_chron_posts_pipeline::ReverseChronPostsPipeline; use crate::sources::reverse_chron_posts_source::ReverseChronPostsSource;" if given else ""}
pub type Item = {item};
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
    """The joined program of checks/ServerPath.py with both real pipelines of Following."""
    def harness(files):
        ext, main, files = joined(files)
        ext = ServerPath.swap(ext, "pub struct World {", "pub struct World { pub mine: Mine,")
        ext = ServerPath.swap(ext, "#[derive(Clone, Default)] pub struct World", MINE + "#[derive(Clone, Default)] pub struct World")
        ext = ServerPath.swap(ext, "impl<T> Text for Vec<T> { fn read(_: &str) -> Self { unimplemented!() } }",
                              "impl<T: Text> Text for Vec<T> { fn read(s: &str) -> Self { s.split(',').map(T::read).collect() } }")
        # The server notes the page that it read. The rest of its text is as it is.
        files = {**files, FEED: ServerPath.swap(files[FEED], "        Ok(FollowingFeedOutput {\n            items: result.selected_candidates,",
                                                "        world(|w| w.mine.page = Some((pagination_meta.response_truncated, pagination_meta.bottom_tweet_id)));\n"
                                                "        Ok(FollowingFeedOutput {\n            items: result.selected_candidates,")}
        old, shared = ServerPath.COMPONENTS, PipelineWiring.SHARED
        need(main.count(old) == 1, "ServerPath.py has its components elsewhere")
        others = ServerPath.swap(old[ServerPath.once(old, OTHERS, "COMPONENTS"):], "following_candidate_pipeline FollowingCandidatePipeline FeedItem ranked", "for_you_candidate_pipeline ForYouCandidatePipeline FeedItem ranked")
        show = shared[ServerPath.once(shared, "pub trait Show", "SHARED"):ServerPath.once(shared, "/// A source or a post", "SHARED")]
        mine = COMPONENTS.replace("@SHOW@", show)
        for name, file, start in ITEMS:
            mine = mine.replace(f"@{name}@", grab(files[file], start, file))
        need("@" not in re.sub(r"@\w*[^\w@]", "", mine) and not re.search(r"@\w+@", mine), "a text is missing in the components")
        main = main.replace(old, mine + pipeline_module(files, "reverseChron", "PostCandidate") + pipeline_module(files, "following", "FeedItem") + others)
        source = ServerPath.swap(files[SOURCE], "use tonic::async_trait;", "use helper::boxed as async_trait;")
        main = ServerPath.swap(main, "pub mod sources { pub mod scored_posts_source;", "pub mod sources { pub mod scored_posts_source;\n  pub mod reverse_chron_posts_source { use crate::ext::*;\n" + source + "}\n"
                               "  pub mod self_reply_chain_filter { use crate::ext::*;\n" + files[CHAIN].split("#[cfg(test)]\n")[0] + "}\n")
        main = ServerPath.swap(main, "candidate_pipeline::following_candidate_pipeline::FollowingCandidatePipeline)",
                               "clock::run(1, candidate_pipeline::following_candidate_pipeline::make(Arc::new(clock::run(1, candidate_pipeline::reverse_chron_posts_pipeline::make()).unwrap()))).unwrap())")
        main = ServerPath.swap(main, "  world(|x| *x = w);\n", READ_MINE + "  world(|x| *x = w);\n")
        start = ServerPath.once(main, '  format!("{} | {} | {} | {}", seen.as_ref()', "MAIN")
        main = main[:start] + ANSWER + main[main.index("\n}\n", start) + 1:]
        main = ServerPath.swap(main, "// Reading.\n", INNER_TEXT + "// Reading.\n")
        return ext, main, files
    return harness


# --- Lean ---------------------------------------------------------------------------

DRIVER = r'''
open HandlerProof (Servers Ask)
open WiringProof (Built Works condition)

/-- What the components of both pipelines do in one request. `ending` says whether Night Owl answers (0), panics (1) or never does. -/
structure Mine where
  seed : Nat
  slow : Bool
  ending : Nat
  posts : Option (List Candidate)
  followed : Option (List Nat)
  served : Option (List Nat)
  blocked : List Nat

def code (t : String) : Nat := t.toUTF8.toList.foldl (fun h b => (h * 31 + b.toNat) % 1000003) 7
def Mine.coin (m : Mine) (t : String) : Bool := (code t + m.seed * 7919) % 101 % 3 != 0

def switchOf (x : Ext) (name : String) : Option String := (pairsOf x).reverse.lookup ("rust_home_mixer_" ++ name)
def facts : FollowingProof.Facts Ext where
  label := label
  reason := id
  adsOnly x := switchOf x "enable_ads_only_timeline" == some "true"
  viewers x := ((switchOf x "ads_only_timeline_viewer_ids").map fun s => (s.splitOn ",").map String.toNat!).getD []
  migration x := ((switchOf x "enable_urt_migration_components").map (· == "true")).getD true

/-! ## Conditions, read from the texts of Activation.lean -/

abbrev QX := ServerProof.Query Ext
def nobody (q : QX) : Bool := match FollowingProof.followed q with | .list ids => ids.isEmpty | _ => true
def Mine.store (m : Mine) (q : QX) : RouteProof.Store where
  field f := .ofBool (m.coin f)
  switch p := if p = "EnableAdsOnlyTimeline" then .ofBool (facts.adsOnly q.params.x) else if p = "AdsOnlyTimelineViewerIds" then .other
    else if p = "EnableUrtMigrationComponents" then .ofBool (facts.migration q.params.x)
    else match Activation.published p with | some (.lit (.bool b)) => .ofBool (b == m.coin p) | some v => v | none => .ofBool (m.coin p)
/-- The conditions that compiled Rust reads for itself depend on the query. The compiled program is told the others. -/
def Mine.other (m : Mine) (t : String) (q : QX) (π : List Nat) : Activation.V :=
  if t = "ReverseChronPostsSource" ∨ t = "FollowingNightOwlSource" ∨ t = "FollowedUserIdsQueryHydrator" then
    FollowingProof.Example.more t (nobody q) ((facts.viewers q.params.x).contains q.userId) π
  else .ofBool (m.coin (t ++ toString π))
def Mine.says (m : Mine) (q : QX) (k : Built) : Option Bool := (condition k).bind ((m.store q).enabled (m.other k.type q))

def Mine.works (m : Mine) (D : Type) (key : D → Nat) (author : D → Nat) (mark : D → Nat → D) : Works QX D where
  store := m.store
  other k q := m.other k.type q
  on k q := (m.says q k).getD false
  on_text k c q b h e := by simp only [Mine.says, h, Option.bind_some, e, Option.getD_some]
  flag f _ := m.coin f
  flag_store f q b h := by injection h with h; cases b <;> cases k : m.coin f <;> simp_all
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => q }
  part k := .one { hydrate := fun _ cs => some (cs.map fun c => if (key c % 9 + code k.type) % 9 == 2 then .error "down" else .ok c), update := fun c _ => mark c (code k.type) }
  source _ _ := some []
  filter k _ cs := cs.partition fun c => !(if k.type = "AuthorSocialgraphFilter" then m.blocked.contains (author c) else (key c % 37 + code k.type) % 37 == 3)
  score _ _ cs := cs.map some
  update _ c _ := c
  select k _ cs := let s := m.seed + code k.type
    (if s % 4 = 3 then cs.reverse else cs).partition fun c => !(s % 3 == 0 && key c % 13 == 5)

def itemKey (i : ServerProof.FeedItem Ext) : Nat := match i.item with | .post q => q.tweetId | _ => 0

/-- `update` is what the texts of the three hydrators give. -/
def Mine.hydrator (m : Mine) (k : Built) : HydrationProof.QueryComp QX :=
  if k.type = "ServedHistoryQueryHydrator" then
    { hydrate := fun q => some (match m.served with
        | some ids => .ok { q with servedIds := ids, clientAppId := 99, hidden := { q.hidden with
            servedHistory := .list [.unit], whoToFollowEligible := .bool true, feedSurveyEligible := .bool (m.seed % 2 == 1), videoCarouselEligible := .bool true } }
        | none => .error "down"), update := FollowingProof.withHistory }
  else if k.type = "PastRequestTimestampsQueryHydrator" then
    { hydrate := fun q => some (if m.seed % 5 = 0 then .error "down" else .ok { q with clientAppId := 99, hidden := { q.hidden with nonPollingTimestamps := .some .unit } }), update := FollowingProof.withTimestamps }
  else
    { hydrate := fun q => some (match m.followed with
        | some ids => .ok { q with clientAppId := 99, userFeatures := { q.userFeatures with followedUserIds := FollowingProof.natsV ids }, hidden := { q.hidden with followedUserIdsHydrated := .bool true } }
        | none => .error "down"), update := FollowingProof.withFollowed }

def Mine.outer (m : Mine) : Works QX (ServerProof.FeedItem Ext) := { m.works _ itemKey (fun _ => 0) (fun c _ => c) with
  query := m.hydrator
  source := fun k _ => let s := m.seed + code k.type
    if s % 5 = 1 then none else some ((List.range (s % 3)).map fun i => ⟨7, .other (.item (.prompt (.entry s!"{k.type}-{i}")))⟩) }
def Mine.inner (m : Mine) : Works QX Candidate := { m.works _ (·.tweetId) (·.authorId) (fun c by' => { c with ancestors := c.ancestors ++ [by'] }) with
  source := fun k q => if k.type = "FollowingNightOwlSource" then
      m.posts.map (·.filter fun c => match FollowingProof.asNats (FollowingProof.followed q) with | some ids => ids.contains c.authorId | none => false)
    else some [] }

/-! ## The servers -/

def feedOf : Ext → Option FeedItem | .feed i => some i | _ => none
def pageOf : Ext → Pagination | .page p => p | _ => {}

/-- What `make_urt_timeline` of the Following feed gets, as Entry.lean reads it. -/
def Case.urt (c : Case) (page : Ext) : List VX → Ext
  | items :: cursor :: .str context :: .int app :: .nat viewer :: _ =>
    match HandlerProof.asExts items, ServerProof.dec cursor with
    | some items, some cursor => .timeline (ForYou.Entry.timeline client c.nowId (Endpoint.followingUrt).surface
        { cursor, context := client.context context, clientAppId := app, viewerId := viewer, pagination := pageOf page, page := "following" } (items.filterMap feedOf))
    | _, _ => .none
  | _ => .none

/-- `Host.running`, the subject of `running_good`. Night Owl may also panic or never return, and so does the inner pipeline then. -/
def Case.host (c : Case) (m : Mine) (source post : Rs) : FollowingProof.Host Ext Built :=
  let H := FollowingProof.Host.running (K := Built) (c.services [] fun _ => ServerProof.stuck) facts m.outer m.inner (fun i => .feed (fromItem i)) .page m.slow source post
  let A := { H.around with chron := fun q h => if m.ending = 1 then .panic [] else if m.ending = 2 then .never [] else H.around.chron q h }
  { H with around := A, F := { m.outer.fetches false with join := StageRunner.inTurn (FollowingProof.askText A m.outer) m.slow } }

def Case.servers (c : Case) (H : FollowingProof.Host Ext Built) : Servers Ext Built :=
  let base := c.services [] fun _ => ServerProof.stuck
  { base
    stages := fun p q => match p with | .following => H.stages q | _ => ServerProof.stuck
    blank := base.queryAt {} [] .scoredPosts {} none []
    pageLogging := fun x => switchOf x "enable_page_logging" == some "true"
    noPage := .page {}
    posts := fun _ xs => xs
    scores := id
    debugJson := fun _ => ""
    chronological := fun as _ => match as.getLast? with | some (.ext p) => c.urt p as | _ => .none }

def bodyText : VX → String
  | .struct n [(_, .con _ (.ext (.timeline l)))] => if n = "FollowingFeedUrtResponse" then p l else "OTHER"
  | .struct n [(_, is)] => if n = "FollowingFeedResponse" then ((HandlerProof.asExts is).map fun is => p (is.filterMap feedOf)).getD "no items" else "OTHER"
  | _ => "OTHER"

def bit : VX → String | .bool b => p b | .some _ => "1" | .none => "0" | _ => "?"
def innerText (c : Case) (q : QX) : String :=
  let entries := match q.hidden.servedHistory with | .list l => toString l.length | _ => "?"
  let marks := [q.hidden.followedUserIdsHydrated, q.hidden.whoToFollowEligible, q.hidden.feedSurveyEligible, q.hidden.videoCarouselEligible, q.hidden.nonPollingTimestamps]
  s!"{p ((c.reading (K := Built) [] fun _ => ServerProof.stuck).query q)} {((FollowingProof.asNats (FollowingProof.followed q)).map p).getD "?"} [{",".intercalate (marks.map bit)}] {entries}"

/-- What came of one request: the query that the inner pipeline got, the page that the server read, the response and the calls. -/
def Case.shows (c : Case) (m : Mine) (source post : Rs) (q : Option ProtoQuery) (overrides : List (String × String)) : String :=
  let H := c.host m source post
  let T := c.servers H
  let e := endpoints.getD c.endpoint .forYou
  let ask : Ask := { query := q, overrides }
  let names (t : List (ServerProof.Event Ext Built)) := " ".intercalate (t.filterMap fun | .call ⟨_, "execute_stages", _⟩ => none | .call c => callText c | .stage _ => none)
  let seen := match T.sent e (.context c.strato) ask [] with
    | none => "none | none"
    | some q => match H.stages q [] with
      | .ok r _ => s!"{if H.on WiringProof.reversePosts r.query then innerText c r.query else "none"} | {let g := pageOf (r.page.getD T.noPage); p (g.truncated, g.bottomTweetId)}"
      | _ => "? | ?"
  match T.handle 0 e (.context c.strato) ask [] with
  | .ok (.ok (.struct "Response" [(_, body), _]), []) t => s!"{seen} | {bodyText body} | {names t}"
  | .ok (.err (.con "Status::invalid_argument" (.str m)), []) t => s!"{seen} | {statusText (.invalidArgument m)} | {names t}"
  | .ok (.err (.con "Status::internal" _), []) t => s!"{seen} | {statusText .internal} | {names t}"
  | .never _ => "- | - | hangs | -"
  | .panic _ => "- | - | PANIC | -"
  | .stuck => "STUCK"
  | _ => "OTHER"

/-- What a text of `enable` says about the hydrated query of a request. -/
def Case.says (c : Case) (m : Mine) (enable : Rs) (q : Option ProtoQuery) (overrides : List (String × String)) : String :=
  let H := c.host { m with ending := 0 } FollowingProof.Src.source FollowingProof.Src.toScoredPost
  match (c.servers H).sent (endpoints.getD c.endpoint .forYou) (.context c.strato) { query := q, overrides } [] with
  | none => "none"
  | some q => match H.stages q [] with
    | .ok r _ => match FollowingProof.fnRun facts (FollowingProof.level facts FollowingProof.Src.toScoredPost 1) enable [.unit, ServerProof.queryV r.query] with
      | some (.bool b, []) => if b then "1" else "0"
      | _ => "STUCK"
    | _ => "STUCK"

inductive Run
  | path (source post : Rs) | enable (t : Rs) | refused

def request : R (Case × Mine × Option ProtoQuery × List (String × String)) := do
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
  let m : Mine := { seed := ← n, slow := ← b, ending := ← n
                    posts := ← o (do
                      let few ← l candidate
                      let (k, top, author) := (← n, ← n, ← n)
                      return few ++ (List.range k).map fun i => { tweetId := top - i, authorId := author })
                    followed := ← o (l n), served := ← o (l n), blocked := ← l n }
  return (c, m, q, overrides)

/-- `FILE RUN..`: for each request the components that are on and how many conditions are decided, then a line for each run. A run is `-` for the published texts, or
`source`, `toScoredPost` or `enable` and a file with another text. -/
def main (args : List String) : IO Unit := do
  let rec runs : List String → IO (List Run)
    | "-" :: rest => return .path FollowingProof.Src.source FollowingProof.Src.toScoredPost :: (← runs rest)
    | item :: file :: rest => do
      let run := match ServerProof.parseItem (← IO.FS.readFile file) with
        | none => Run.refused
        | some t => if item = "source" then .path t FollowingProof.Src.toScoredPost else if item = "enable" then .enable t else .path FollowingProof.Src.source t
      return run :: (← runs rest)
    | _ => return []
  let texts ← runs args.tail
  let all := ((WiringProof.following.stages ++ WiringProof.reverseChron.stages).flatMap (·.2))
  for line in ← IO.FS.lines (args.headD "") do
    let toks := (line.splitOn " ").toArray
    let ((c, m, q, overrides), _, used) := (do let _ ← t; request).run (toks, 0)
    unless used == toks.size do throw (.userError "unread tokens")
    let blank := (c.servers (c.host m .nil .nil)).blank
    let on := all.map fun k => (k.type, m.says blank k)
    IO.println s!"{(on.filter (·.2.isSome)).length} {on.length} {" ".intercalate (on.filterMap fun (t, b) => if b.getD false then some t else none)}"
    for t in texts do IO.println (match t with | .path s t => c.shows m s t q overrides | .enable t => c.says m t q overrides | .refused => "refused text")
'''


def driver(labels):
    """Readers, printers and services of checks/ServerPath.py, then the driver above."""
    head = ServerPath.driver(labels)
    collected = head[ServerPath.once(head, "/-- The trace, after candidates that only other methods use. -/", "ServerPath"):ServerPath.once(head, "def request : R", "ServerPath")]
    head = head[:ServerPath.once(head, "/-! ## The components of the joined program -/", "ServerPath")]
    head = ServerPath.swap(head, "import ServerPath\n", "import FollowingProof.Example\n")
    return ServerPath.swap(head, "  | timeline (t : Timeline)\n", "  | timeline (t : Timeline)\n  | feed (i : FeedItem)\n  | page (p : Pagination)\n") + collected + DRIVER


# --- Patterns -----------------------------------------------------------------------

# The patterns of the theorem `patterns` in FollowingProof/Changed.lean and NetworkProof/Refused.lean: what each needs and the type of the value.
PATTERNS = {
    "Some(n)": ("", "Option<u64>"), "None": ("", "Option<u64>"), "Some(3)": ("", "Option<u64>"), "(Some(a), Some(b))": ("", "(Option<u64>, Option<u64>)"),
    "LIMIT": ("const LIMIT: u64 = 3;", "u64"), "Some(LIMIT)": ("const LIMIT: u64 = 3;", "Option<u64>"), "(LIMIT, Some(b))": ("const LIMIT: u64 = 3;", "(u64, Option<u64>)"),
    "Kind::FIRST": (ServerPath.UNREAD["Kind::FIRST"][0], "Kind"), "Some(Following)": (ServerPath.UNREAD["Following"][0], "Option<RequestType>"),
}


def patterns(path, program, tmp, env):
    """Run each line of the theorem `patterns` of a Lean file in Rust. `program` gives the items and the call for a function, a type and a value."""
    text = (ROOT / path).read_text()
    before, after = re.search(r'\("(fn [^"]*)" \+\+ \w+ \+\+ "([^"]*)"\)', text).groups()
    part = text[ServerPath.once(text, "theorem patterns :", path):].split(":= by decide")[0]
    rows = re.findall(r'one "(.*?)" (\[.*?\]) =\s+(\[some .*?\])', part, re.S)
    need(sorted(p for p, *_ in rows) == sorted(PATTERNS) and len(rows) == part.count('one "'), f"{path}: other patterns than here")
    code, calls, want = ["#![allow(warnings)]"], [], []
    for i, (pattern, values, answers) in enumerate(rows):
        needs, ty = PATTERNS[pattern]
        values, answers = ServerPath.rust_values(values), re.findall(r'some "(\w+)"', answers)
        need(len(values) == len(answers), f"{path}, {pattern}: {len(values)} values and {len(answers)} answers")
        for j, value in enumerate(values):
            items, call = program(before + pattern + after, ty, value)
            code.append(f"mod case{i}_{j} {{ {needs} {items} pub fn go() -> u64 {{ {call} }} }}")
            calls.append(f'println!("{{}}", case{i}_{j}::go());')
        want += ["1" if a == "stuck" else a for a in answers]
    (tmp / "patterns.rs").write_text("\n".join([*code, "fn main() {", *calls, "}"]) + "\n")
    Entry.run(["rustc", "--edition", "2021", "-o", "patterns", "patterns.rs"], tmp, env)
    got = Entry.run([tmp / "patterns"], tmp, env).split()
    need(got == want, f"{path}: Rust gives {got}, the theorem says {want}")
    return len(got), part.count('"stuck"')


# --- Comparison ---------------------------------------------------------------------

class Scores(Entry.Cases):
    """Numbers that may also be NaN or -inf. Rust leaves the sign and the payload of a NaN open, so there is only the usual one."""
    def num(self):
        x = self.r.choice([None, None, None, None, None, float("nan"), float("-inf"), -1e300])
        return super().num() if x is None else [struct.unpack("<Q", struct.pack("<d", x))[0]]


def plain_request(endpoint, cursor, posts, blocked):
    """Viewer 5, who follows account 11, with a cursor in the request. `posts` are tokens: a list of posts, then how many more there are, their highest ID and their author."""
    query = [5, 0, "~", "~en", 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, cursor, "~", "-", "-"]
    outside = [0, "-", 0, "r", 0, "-", "r", 0, "-", "r", 0, "-", 0, 0, 0, 0, 0, "-", "-", "-"]
    return ["serve", endpoint, 1, 3, 10**15, 1, 0, "+", *query, *outside, 1, 0, 0, "+", *posts, "+", 1, 11, "+", 0, len(blocked), *blocked]


def foreign_reply(tweet):
    """A reply of account 11 in a chain of account 99, which the viewer does not follow."""
    return [tweet, 11, "-", "-", "+", 7, *"-----", 0, 0, 2, 11, 99, *"------", 0, "-", "-", 0, "~", *"-----", "-", 0, "-", "-", "-", 0, 0, "-", "-", "-", 0, "-", 0, "-", "-"]


# Cursors at post 400: a request without one, for older posts, for newer ones, and for a gap down to post 100.
CURSORS = {"none": "~", "bottom": "~C9000,400,1,-", "top": "~C9000,400,0,-", "gap": "~C9000,400,2,100"}


def emptied():
    """101 posts, of which the filters leave none, and the same posts without the block, for each cursor and method."""
    return {(kind, blocked, e): " ".join(map(str, plain_request(e, c, [0, 101, 390, 11], [11] * blocked)))
            for kind, c in CURSORS.items() for blocked in (True, False) for e in (8, 9)}


def wrong_cursors(answers):
    """The answers to `emptied`, and to the same requests with upstream's filter, that are not as `emptied_cursors` says."""
    bad = []
    for (kind, how, e), answer in answers.items():
        page, body = answer.split(" | ")[1:3]
        empty, asked = how in (True, "published"), "-" if kind == "none" else "+400"
        last = "gap" if kind in ("top", "gap") and not empty else "bottom"
        ok = page == ("(1,-)" if empty else "(1,+290)") and ("290" in body) != empty
        if e == 8:
            found = [(m[1], m[2]) for m in re.finditer(r"\(~cursor-(\w+)-\d+,cursor,.*?\+\(-?\d+,([^,]*),", body)]
            ok = ok and found[-1:] == [(last, asked if empty else "+290")] and (not empty or found == [("top", asked), ("bottom", asked)])
        if not ok:
            bad.append((kind, how, e, page, body[-200:]))
    return bad


def requests(labels):
    """Entry.py's random requests, sent to the two Following methods in turn, each with a setting for the components."""
    cases, scores = Entry.Cases(labels), Scores(labels)
    r, out = cases.r, []
    for k in range(CASES):
        c = cases.serve(k)
        c[1] = 8 + k % 2
        pairs = [] if r.random() < 0.8 else ["~rust_home_mixer_enable_urt_migration_components", r.choice(["~true", "~false"])]
        if r.random() < 0.3:
            pairs += ["~rust_home_mixer_enable_ads_only_timeline", "~true", "~rust_home_mixer_ads_only_timeline_viewer_ids", r.choice(["~5,77", "~1,2,5", "~9"])]
        c[6:7] = [c[6] + len(pairs) // 2, *pairs]

        def post():
            x = scores.candidate()
            x[0], x[1] = r.choice([0, x[0], r.randint(1, 400)]), r.choice([11, 11, 12, 13])
            return x
        bulk = r.choice([0, 0, 0, 98, 99, 100, 101, 102, 103])
        few = cases.many(post, 5 if not bulk else 2)
        posts = ["-"] if r.random() < 0.08 else ["+", *few, bulk, r.choice([400, 2**63 + 400]), r.choice([11, 11, 12])]
        ids = lambda options: ["+", *(lambda v: [len(v), *v])(r.choice(options))]
        c += [r.randint(0, 9999), cases.flag(0.4), r.choice([0] * 18 + [1, 2]), *posts,
              *(["-"] if r.random() < 0.07 else ids([[], [11], [11, 12], [12, 11, 13], [11, 12, 13], [11, 12]])),
              *(["-"] if r.random() < 0.15 else ids([[], [2], [2**64 - 1, 3]])), *ids([[], [], [], [12], [11], [11, 12, 13]])[1:]]
        out.append(" ".join(map(str, c)))
    return out


REACHED = {
    "a page that is not full": lambda e, q, g, a, c: g.startswith("(0,+"),
    "a full page with an ID": lambda e, q, g, a, c: g.startswith("(1,+"),
    "a full page that is empty": lambda e, q, g, a, c: g == "(1,-)" and not re.search(r"post\(|,conversation,|,post,", a),
    "a page without anything": lambda e, q, g, a, c: q != "none" and g == "(0,-)" and not re.search(r"post\(|,conversation,|,post,", a),
    "posts without an ID above 0": lambda e, q, g, a, c: g == "(0,-)" and re.search(r"post\(0,|~home-conversation-0,|~tweet-0,", a),
    "no inner pipeline for a query that ran": lambda e, q, g, a, c: q == "none" and g == "(0,-)" and "error" not in a,
    "posts beside own items": lambda e, q, g, a, c: "prompt" in a and re.search(r"post\(|,conversation,|,post,", a),
    "a hang": lambda e, q, g, a, c: a == "hangs",
    "a panic": lambda e, q, g, a, c: a == "PANIC",
    "a failed encoder": lambda e, q, g, a, c: (e == 9 or "error Internal" in a),
    "a refused request": lambda e, q, g, a, c: g == "none" and "error InvalidArgument" in a,
    "a test user": lambda e, q, g, a, c: q == g == "none" and "error" not in a and re.match(r"viewer:(123|234):", c),
    "a post with the score NaN": lambda e, q, g, a, c: e == 8 or ",2143289344," in a,
    "a post with the score -inf": lambda e, q, g, a, c: e == 8 or ",4286578688," in a,
    "a bottom cursor beside a page": lambda e, q, g, a, c: e == 9 or (g.startswith("(1,+") and "~cursor-bottom" in a),
}


FORGED = r"""import FollowingProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``FollowingProof.Src.@NAME@
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``ServerProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, texts):
    """The kernel must accept the claim that the published text parses to the published tree, and reject it about an altered one."""
    for name, old, new in [("source", ".min();", ".max();"), ("enable", "&& !query", "&& query")]:
        for text, ok in [(texts[name], True), (ServerPath.swap(texts[name], old, new), False)]:
            module = f"Forged{name}{'' if ok else 'Other'}"
            (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
            RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
            done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
            need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


def all_files(up):
    """Upstream's Rust text by path. Entry.py also compares the digests of the files that it compiles."""
    out = Entry.read_sources(up)
    for folder in ("home-mixer", "candidate-pipeline"):
        for path in sorted((up / folder).rglob("*.rs")):
            out.setdefault(path.relative_to(up).as_posix(), path.read_bytes().decode(errors="replace"))
    return out


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = all_files(up), embedded("Source")
    need(not (bad := problems(files, have)), "\n".join(bad))
    noticed = altered(files, have)
    texts = upstream(files)
    changed = {name: text for name, (_, text) in embedded("Edited").items()}
    need(changed == {name: edit(texts, *e) for name, e in EDITS.items()}, "FollowingProof/Edited.lean does not hold the edits of this script")
    print(f"ok    the {len(ITEMS)} texts equal upstream, {len(changed)} edited ones differ from them by one change each, and the text around them is as the theorems take it. "
          f"{noticed} altered copies are noticed")

    ServerPath.joined_harness = nested_harness(ServerPath.joined_harness)
    RunnerComposition.TOP = "FollowingProof.Example"
    os.environ["LEAN_NUM_THREADS"] = "1"
    where = {name: file for name, file, _ in ITEMS}
    followed = {**EDITS, **REFUSED}
    mutants = {name: [(where[item], texts[item], edit(texts, item, old, new))] for name, (item, old, new) in followed.items()}
    mutants |= {name: [(file, *pairs[i:i + 2]) for i in range(0, len(pairs), 2)] for name, (file, *pairs) in ELSEWHERE.items()}
    labels = len(re.findall(r"SafetyLabelType::(\w+) => (?:\{\s*)?HM::(\w+)", files["home-mixer/util/candidates_util.rs"]))
    random_cases, fixed = requests(labels), emptied()
    cases = random_cases + list(fixed.values())
    with TemporaryDirectory(prefix="following-path-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib)}
        count, unread = patterns("FollowingProof/Changed.lean", lambda fn, ty, v: (fn.replace("x: T", f"x: {ty}"), f"f({v})"), tmp, env)
        print(f"ok    compiled Rust takes the listed branch of `if let` for {count} values. It takes the first one for the {unread} where Lean is stuck")
        built = [pool.submit(ServerPath.build_rust, tmp / "published", files, env, False, True)]
        for i, changes in enumerate(mutants.values()):
            new = dict(files)
            if len(changes) == 2:  # Two texts of one file change places.
                (file, a, b), _ = changes
                ServerPath.once(files[file], a, file), ServerPath.once(files[file], b, file)
                new[file] = files[file].replace(a, "@@").replace(b, a).replace("@@", b)
            else:
                (file, a, b), = changes
                new[file] = ServerPath.swap(files[file], a, b)
            built.append(pool.submit(ServerPath.build_rust, tmp / f"edit{i}", new, env, False, True))
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(driver(labels))
        runs = []
        for i, (item, old, new) in enumerate(followed.values()):
            (lib / f"text{i}.rs").write_text(edit(texts, item, old, new))
            runs += [item, f"text{i}.rs"]
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
            (lib / f"some{k}").write_text("\n".join(cases[:EDIT_CASES][k::WORKERS]))
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}", "-") for k in range(WORKERS)]
        edits = [pool.submit(lean, f"some{k}", *runs) for k in range(WORKERS)]
        forged = pool.submit(replay_forged, lib, texts)

        # Lean says which components are on. Everything else comes from the case.
        given, answers = [None] * len(cases), [None] * len(cases)
        decided = 0
        for k, job in enumerate(jobs):
            lines = job.result()
            need(len(lines) == 2 * len(cases[k::WORKERS]), f"{len(lines)} lines from Lean")
            for i, c in enumerate(cases[k::WORKERS]):
                (known, count, *on), answers[k + WORKERS * i] = lines[2 * i].split(), lines[2 * i + 1]
                need(known == count, f"a condition is open in {c[:200]}: {known} of {count}")
                decided += int(known)
                given[k + WORKERS * i] = " ".join([c, str(len(on)), *on])
        for b in built:
            b.result()
        rust = Entry.answers([tmp / "published/pinned"], tmp, env, given)
        ServerPath.agree("the published texts", cases, rust, answers)
        split = [(int(c.split()[1]), *r.split(" | ")) for c, r in zip(cases, rust)]
        missing = [(n, e) for n, f in REACHED.items() for e in (8, 9) if not any(x[0] == e and f(*x) for x in split)]
        need(not missing, f"never reached: {missing}")
        ran = sum(x[1] not in ("none", "-") for x in split)
        print(f"ok    {len(cases)} requests to the two Following methods give the same response, page and calls in compiled Rust and in Lean. In {ran} of them the inner pipeline ran and "
              f"came back, on the same query. All {decided} conditions were decided by their text")

        of = dict(zip(fixed, rust[len(random_cases):]))
        replies = [x for i in range(101) for x in foreign_reply(390 - i)]
        for kind, c in CURSORS.items():
            line = " ".join(map(str, plain_request(8, c, [101, *replies, 0, 0, 0], [])))
            # Rust only: every other filter is off, and this one is upstream's text or off as well.
            of[kind, "published", 8], of[kind, "none", 8] = Entry.answers([tmp / "published/pinned"], tmp, env, [line + " 1 published", line + " 0"])
        need(not (bad := wrong_cursors(of)), f"cursors after a full page: {bad}")
        need(wrong_cursors({**of, ("top", True, 8): of["top", False, 8]}) and wrong_cursors({**of, ("top", "published", 8): of["top", "none", 8]}), "a gap cursor after an emptied page is not noticed")
        print(f"ok    a full page that the filters emptied has the page (true, None), the ID of the request in both cursors and no gap cursor, for {len(CURSORS)} cursors of the request. "
              "Upstream's own SelfReplyChainFilter can empty it. The same posts without the filter give post 290, or a gap cursor after a refresh")
        some, shown = given[:EDIT_CASES], {}
        theirs = [None] * len(some)
        for k, job in enumerate(edits):
            lines, n = job.result(), len(followed) + 1
            need(len(lines) == n * len(some[k::WORKERS]), f"{len(lines)} lines from Lean for the edits")
            for i in range(len(some[k::WORKERS])):
                theirs[k + WORKERS * i] = lines[n * i + 1:n * i + n]
        for i, name in enumerate(mutants):
            out = Entry.answers([tmp / f"edit{i}/pinned"], tmp, env, some)
            shown[name] = sum(a != b for a, b in zip(rust, out))
            need(shown[name] > 0, f"{name}: no answer of compiled Rust changes")
            if name not in followed:
                continue
            here = [t[i] for t in theirs]
            if name == "noGuard":  # This text decides whether Night Owl gets a query.
                ends = [(c, "10"[r.split(" | ")[0] == "none"], l) for c, r, l in zip(some, out, here) if not r.startswith("- |") and l != "none"]
                need(ends and all(r == l for _, r, l in ends), f"{name}: Lean gives another answer: {[(r, l) for _, r, l in ends if r != l][:1]}")
            elif name in EDITS:
                ServerPath.agree(name, some, out, here)
            else:
                wrong = [(c[:300], r, l) for c, r, l in zip(some, out, here) if r != l and l not in ("STUCK", "refused text")]
                need(not wrong, f"{name}: Lean gives another answer: {wrong[:1]}")
                need(any(l in ("STUCK", "refused text") for l in here), f"{name}: Lean follows it, so it belongs to EDITS")
        print(f"ok    {len(EDITS)} edits of the source change {', '.join(str(shown[n]) for n in EDITS)} of {len(some)} answers, and Lean follows each. "
              f"{len(REFUSED)} more are not followed, and Lean says so")
        print(f"ok    {len(ELSEWHERE)} edits elsewhere on the path change {', '.join(str(shown[n]) for n in ELSEWHERE)} of {len(some)} answers of compiled Rust")
        forged.result()
        print("ok    the kernel accepts the claims about two published texts, and rejects the same claims about altered ones")
    print(f"PASS  {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
