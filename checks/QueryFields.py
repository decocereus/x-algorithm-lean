#!/usr/bin/env python3
"""Check QueryFields.lean and FieldProof/ against an upstream checkout.

    python3 -B checks/QueryFields.py /path/to/x-algorithm

1. The 35 `hydrate` texts must equal upstream byte for byte and be all of the release. `warn!` must be the one of `tracing`, no `hydrate` may
   call `set` on a query, and the runner may not wait for a hydrator with a limit. Altered copies must be noticed.
2. **Defaults.** `ScoredPostsQuery::default()` on upstream's struct must have, in every field that a hydrator writes, the value of `dflt`.
3. **Both pipelines in compiled Rust.** Upstream's `hydrate_query`, `hydrate_dependent_query` and `run` go through For You, a clone and Phoenix, with upstream's
   `hydrate` and `update` for 30 of the 34 wired hydrators, on upstream's struct. Services answer, find nothing, fail, come too late, fail on one call
   of two, hang or panic, and hydrators are off. One hydrator with a limit hangs on its second call. Lean gets what each `hydrate` returned and must
   give every field of the query after each stage, and that of For You after Phoenix. What each `hydrate` returned must be one of its `exits`.
4. **Five texts that Lean runs itself**, for every kind of answer.
5. **The served history.** The models of `recently_served_ids` and `is_module_eligible` must give what upstream's give on made-up histories. Then
   upstream's `run_filters`, `enable` and `filter` say which posts stay after a failed, an empty, an old and a filled history, with the defaults of param.rs.
6. Edits of an `update`, a `hydrate`, the runner and the shared cell must change compiled Rust.
7. A forged proof that an altered `hydrate` parses to the published tree must fail when the kernel replays it.

Clients, their value types, and helpers outside the files of the hydrators are stand-ins. `enable` is an input, except for the served history and its
filter, whose `RequestContext` is a stand-in. The four hydrators that fetch
sequences are not run. The theorems are not checked here: VerifyAll.py does that. Standard library only, plus `lean`, `leanchecker` and `rustc`. Work happens in a
temporary folder.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import ForYouPath  # noqa: E402
import NetworkFlag  # noqa: E402
import RetrievalRoutes  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
WORKERS, CASES, EDIT_CASES, HISTORIES = 3, 1500, 300, 1500
H = "home-mixer/query_hydrators/"
RUNNER, TRAIT = "candidate-pipeline/candidate_pipeline.rs", "candidate-pipeline/query_hydrator.rs"
SERVED_FILTER, FILTER = "home-mixer/filters/previously_served_posts_filter.rs", "candidate-pipeline/filter.rs"
PARAMS = "home-mixer/params/param.rs"
QUIET = {"ScoringSequenceQueryHydrator", "ImmersiveScoringSequenceQueryHydrator", "RetrievalSequenceQueryHydrator", "RecentViewsQueryHydrator"}
# Text that must be there once.
ONCE = {
    RUNNER: ["        let results = join_all(hydrate_futures).await;\n\n        let mut hydrated_query = query;\n        for (hydrator, result) in hydrators.iter().zip(results) {\n"] * 2,
    TRAIT: ["        let result = self.hydrate(query).await;\n"],
    # `FieldProof.inner` has this type by hand.
    NetworkFlag.ADS: NetworkFlag.ONCE[NetworkFlag.ADS],
}


def fail(text):
    raise SystemExit(f"QueryFields: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def hydrates(files):
    """{type: (file, text of its `hydrate`)} from every `impl QueryHydrator` that is not in a test."""
    return {t: (file, RetrievalRoutes.method(files[file], "QueryHydrator", t, "hydrate")) for t, (file, _) in NetworkFlag.updates(files).items()}


def embedded():
    """The texts in FieldProof/Source.lean."""
    mine = (ROOT / "FieldProof/Source.lean").read_bytes().decode()
    items = {name: (file, text) for file, name, text in re.findall(r'^-- (\S+)\nfield_item (\w+) r##"(.*?)"##$', mine, re.M | re.S)}
    table = re.findall(r'^  \("(\w+)", (\w+)\)[,\]]', mine, re.M)
    need(mine.count("\nfield_item ") == len(items) == len(table) == len({n for _, n in table}), "FieldProof/Source.lean has another form")
    return {t: items[n] for t, n in table}


def problems(files, mine):
    """What is not as the theorems take it."""
    try:
        theirs = hydrates(files)
    except (SystemExit, ValueError) as e:
        return [str(e)]
    out = [f"{t}: `hydrate` is not upstream's" for t in sorted({*mine, *theirs}) if mine.get(t) != theirs.get(t)]
    for t, (file, text) in theirs.items():
        code = RetrievalRoutes.published(files[file])
        if re.search(r"\bwarn!", text) and len(re.findall(r"^use tracing::warn;$", code, re.M)) != 1 or re.search(r"macro_rules!\s*warn", code):
            out.append(f"{file}: `warn!` is another macro")
        if re.search(r"\bquery\.\w+\.set\(", text):
            out.append(f"{t}: `hydrate` writes to the query that it reads")
    for file, texts in ONCE.items():
        out += [f"{file}: {t[:60]!r} occurs {files[file].count(t)} times" for t in set(texts) if files[file].count(t) != texts.count(t)]
    return out


def altered(files, mine):
    """Copies with one change each. All must be noticed."""
    changes = [(file, text, text.replace("Ok(", "Err(", 1) if "Ok(" in text else text.replace("inner", "other", 1)) for file, text in mine.values()]
    changes += [(f, t, t.replace("hydrate", "hydrote", 1).replace("inner: User", "inner: Other", 1)) for f, ts in ONCE.items() for t in set(ts)]
    under, cached, blocked = (H + f"{n}_query_hydrator.rs" for n in ("under_the_hood_setting", "cached_posts", "blocked_user_ids"))
    changes += [(under, "use tracing::warn;\n", "use other::warn;\n"), (cached, "use tracing::warn;\n", ""),
                (RUNNER, "join_all(hydrate_futures).await", "timeout(LIMIT, join_all(hydrate_futures)).await"),
                (blocked, "#[async_trait]\nimpl QueryHydrator<", "#[async_trait]\nimpl QueryHydrator<ScoredPostsQuery> for Other {\n    async fn hydrate(&self) {}\n    fn update(&self) {}\n}\n#[async_trait]\nimpl QueryHydrator<")]
    for file, old, new in changes:
        need(old != new and old in files[file], f"cannot alter {file}: {old[:70]!r}")
        need(problems({**files, file: files[file].replace(old, new, 1)}, mine), f"a change to {file} is not noticed: {new[:90]!r}")
    return len(changes)


# --- Rust ---------------------------------------------------------------------------

# The value types that a text looks into. All others are numbers.
TYPES = r"""
#[derive(Clone, Default, Debug)] pub struct Params;
#[derive(Clone, Default, Debug)] pub struct PostCandidate { pub tweet_id: u64, pub retweeted_tweet_id: Option<u64>, pub in_reply_to_tweet_id: Option<u64>, pub weighted_score: Option<f64>, pub carousel_only: bool, pub prediction_request_id: Option<u64> }
#[derive(Clone, Default, Debug)] pub struct CtrModel { pub embedding: String }
#[derive(Clone, Copy, Default, Debug, PartialEq)] pub enum EntityIdType { #[default] TWEET, WHO_TO_FOLLOW, ANNOTATION, VIDEO_CAROUSEL_MODULE }
#[derive(Clone, Default, Debug)] pub struct Ids { pub tweet_id: Option<i64>, pub source_tweet_id: Option<i64> }
#[derive(Clone, Default, Debug)] pub struct ServedEntry { pub entity_type: EntityIdType, pub item_ids: Option<Vec<Ids>> }
#[derive(Clone, Default, Debug)] pub struct ServedHistory { pub served_time_ms: Option<i64>, pub entries: Vec<ServedEntry> }
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub enum EngagementSignalType { Reply, PhotoExpand, VideoQualityView, ImmersiveVideoQualityView }
impl EngagementSignalType { fn as_str(&self) -> &str { "" } }
type EngagementSignalsByType = HashMap<EngagementSignalType, Vec<u64>>;
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq, Hash)] pub struct RequestType(pub u64); impl Make for RequestType { fn make(n: u64) -> Self { RequestType(n) } }
impl Make for Params { fn make(_: u64) -> Self { Params } }
impl Make for PostCandidate { fn make(n: u64) -> Self { PostCandidate { prediction_request_id: Some(n), ..Default::default() } } }
impl Make for CtrModel { fn make(n: u64) -> Self { CtrModel { embedding: format!("v{n}") } } }
impl Make for EngagementSignalType { fn make(_: u64) -> Self { EngagementSignalType::Reply } }
impl Make for ServedHistory { fn make(n: u64) -> Self { ServedHistory { served_time_ms: Some(NOW_MS), entries: vec![ServedEntry { entity_type: if n == 3 { EntityIdType::VIDEO_CAROUSEL_MODULE } else { EntityIdType::TWEET },
  item_ids: Some(vec![Ids { tweet_id: Some(n as i64), source_tweet_id: None }]) }] } } }
impl TryFrom<i32> for InferredGenderLabel { type Error = (); fn try_from(n: i32) -> Result<Self, ()> { Ok(InferredGenderLabel(n as u64)) } }
"""
BASE = r"""
use std::{cell::{Cell, RefCell}, cmp::Reverse, future::{poll_fn, Future}, pin::Pin, task::{Context, Poll, Waker}, time::{Duration, Instant}};
use std::any::type_name_of_val;
type Q = ScoredPostsQuery;
const NOW_MS: i64 = 10_000_000_000;
#[derive(Default)] struct World { modes: HashMap<String, String>, calls: HashMap<String, u32>, on: HashSet<String>, answers: Vec<String>, edit: u32 }
thread_local! { static WORLD: RefCell<World> = RefCell::default(); static CLOCK: Cell<u64> = Cell::new(0); static NEXT: Cell<u64> = Cell::new(0); }
fn world<T>(f: impl FnOnce(&mut World) -> T) -> T { WORLD.with(|w| f(&mut w.borrow_mut())) }
fn edit() -> u32 { world(|w| w.edit) }
/// A timer on a clock that only moves when everything waits.
fn sleep(ms: u64) -> impl Future<Output = ()> { let until = CLOCK.get() + ms;
  poll_fn(move |_| if CLOCK.get() >= until { Poll::Ready(()) } else { NEXT.set(NEXT.get().min(until)); Poll::Pending }) }
/// `None` if nothing can wake the future any more.
fn block_on<T>(f: impl Future<Output = T>) -> Option<T> { let mut f = Box::pin(f); loop { NEXT.set(u64::MAX);
  if let Poll::Ready(v) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { return Some(v) }
  if NEXT.get() == u64::MAX { return None } CLOCK.set(NEXT.get()) } }
mod tokio { pub mod time { use super::super::*; use std::time::Duration;
  /// Like the real one it asks the future before the timer.
  pub async fn timeout<F: Future>(d: Duration, f: F) -> Result<F::Output, ()> { let (mut f, mut t) = (Box::pin(f), Box::pin(sleep(d.as_millis() as u64)));
    poll_fn(move |c| if let Poll::Ready(v) = f.as_mut().poll(c) { Poll::Ready(Ok(v)) } else { t.as_mut().poll(c).map(Err) }).await } }
  macro_rules! join { ($($f:expr),* $(,)?) => { { let all = ($(crate::Slot::new($f),)*); crate::wait_all!(all $($f),*) } } }
  pub(crate) use join; }
struct Slot<'a, T>(RefCell<Option<Pin<Box<dyn Future<Output = T> + 'a>>>>, RefCell<Option<T>>);
impl<'a, T> Slot<'a, T> { fn new(f: impl Future<Output = T> + 'a) -> Self { Slot(RefCell::new(Some(Box::pin(f))), RefCell::new(None)) }
  fn step(&self, c: &mut Context) -> bool { let mut f = self.0.borrow_mut(); if let Some(g) = f.as_mut() { match g.as_mut().poll(c) { Poll::Ready(v) => { *self.1.borrow_mut() = Some(v); *f = None; } _ => return false } } true }
  fn take(&self) -> T { self.1.borrow_mut().take().unwrap() } }
#[macro_export] macro_rules! wait_all {
  ($a:ident $x:expr, $y:expr) => { { poll_fn(|c| { let d = [$a.0.step(c), $a.1.step(c)]; if d.iter().all(|x| *x) { Poll::Ready(()) } else { Poll::Pending } }).await; ($a.0.take(), $a.1.take()) } };
  ($a:ident $x:expr, $y:expr, $z:expr) => { { poll_fn(|c| { let d = [$a.0.step(c), $a.1.step(c), $a.2.step(c)]; if d.iter().all(|x| *x) { Poll::Ready(()) } else { Poll::Pending } }).await; ($a.0.take(), $a.1.take(), $a.2.take()) } }; }
async fn join_all<T, F: Future<Output = T>>(fs: impl IntoIterator<Item = F>) -> Vec<T> { let all: Vec<_> = fs.into_iter().map(Slot::new).collect();
  poll_fn(|c| { let d: Vec<_> = all.iter().map(|f| f.step(c)).collect(); if d.iter().all(|x| *x) { Poll::Ready(()) } else { Poll::Pending } }).await; all.iter().map(|f| f.take()).collect() }
macro_rules! warn { ($($t:tt)*) => { () } } macro_rules! error { ($($t:tt)*) => { () } }

/// What a service of the hydrator `who` does with this call.
async fn answer<T: Default>(who: &str, v: T) -> Result<T, String> {
  let (mode, k) = world(|w| { let k = w.calls.entry(who.into()).or_default(); *k += 1; (w.modes.get(who).cloned().unwrap_or("ok".into()), *k) });
  match mode.as_str() { "empty" => Ok(T::default()), "err" => Err("down".into()), "late" => { sleep(1000).await; Ok(v) } "silent" => std::future::pending().await, "panic" => panic!("service"),
    "stuck" if k == 1 => Ok(T::default()), "stuck" => std::future::pending().await, "first" if k == 1 => Err("down".into()), "second" if k > 1 => Err("down".into()), _ => { sleep(1).await; Ok(v) } } }
macro_rules! client { ($name:ident { $($f:ident($($a:ty),*) -> $t:ty = $v:expr;)* }) => { #[derive(Clone)] pub struct $name(pub &'static str); impl $name { $(#[allow(unused)] async fn $f(&self, $(_: $a),*) -> Result<$t, String> { answer(self.0, $v).await })* } } }
fn m<T: Make>() -> T { T::make(2) }
client!(Social { get_blocked_user_ids(u64) -> Vec<i64> = m(); get_muted_user_ids(u64) -> Vec<i64> = m(); get_subscribed_user_ids(u64) -> Vec<i64> = m(); get_followed_user_ids(u64) -> Vec<i64> = m(); });
client!(Demographics { fetch(u64) -> Option<UserDemographics> = m(); });
client!(Past { get(u64) -> Option<NonPollingTimestamps> = m(); });
client!(Impressed { get(u64) -> Vec<u64> = m(); });
client!(Nsfw { nsfw_consumption(u64) -> Option<NsfwConsumptionLevel> = m(); });
client!(Strato { get_understandable_languages(u64) -> Vec<String> = m(); get_minhash_with_count(i64) -> Option<(Vec<i64>, i64)> = Some((m(), 1)); get_user_frame_dismissals(u64, &Vec<String>) -> HashMap<String, i64> = m();
  get_under_the_hood_trace_gate(u64) -> (bool, bool) = (true, true); get_under_the_hood_home_enabled(u64) -> bool = true; });
client!(Packs { fetch(u64) -> Option<Vec<i64>> = m(); });
client!(Search { fetch(u64) -> Option<Vec<u64>> = m(); });
client!(Apps { fetch(u64) -> Option<Vec<String>> = m(); });
client!(History { get_recent(u64, TimelineType, i32) -> Vec<ServedHistory> = if world(|w| w.on.contains("old")) { vec![ServedHistory { served_time_ms: Some(NOW_MS - 660_000), ..ServedHistory::make(2) }] } else { m() }; get_since(u64, TimelineType, i32, i64) -> Vec<ServedHistory> = vec![ServedHistory::make(5)]; });
client!(Bloom { get(i64, SurfaceArea) -> Option<ThriftFilter> = Some(ThriftFilter { entries: Some(vec![7]) }); });
client!(Gender { fetch(u64) -> Option<Predicted> = Some(Predicted { gender_label: 2, prediction_score: Some(0.5) }); predict(u64) -> Option<Predicted> = Some(Predicted { gender_label: 3, prediction_score: None }); });
client!(Signals { fetch_engaged_tweets(u64) -> Option<UserRecentEngagedTweets> = Some(UserRecentEngagedTweets(vec![2])); fetch_tweet_engagements(u64, TwistlyEngagementType) -> Vec<u64> = m(); fetch_video_view_tweets(u64, VideoViewEngagementType) -> Vec<u64> = m(); });
/// Redis. The members are account 2, then the viewer. A tap was long ago, and a view a minute ago.
#[derive(Clone)] pub struct Redis(pub &'static str); impl Redis {
  async fn get(&self, key: String) -> Result<Vec<u8>, String> { let corrupt = world(|w| w.modes.get(self.0).is_some_and(|m| m == "corrupt")); answer(self.0, if corrupt { vec![9] } else { vec![1] }).await }
  async fn get_opt(&self, key: String) -> Result<Option<Vec<u8>>, String> { let v = if key.starts_with("vcbs") { format!("1:0:{}:0", NOW_MS - 60_000) } else if key.starts_with("vcsl") { (NOW_MS - 60_000).to_string() } else { (NOW_MS - 7_200_000).to_string() }; answer(self.0, Some(v.into_bytes())).await }
  async fn zrevrangebyscore(&self, key: String, from: i64, _: i64, _: u32) -> Result<Vec<(i64, Vec<u8>)>, String> { let rows = if self.0 == "VideoCarouselTapperQueryHydrator" { vec![] } else { vec![(NOW_MS - 60_000, b"2".to_vec()), (NOW_MS - 90_000, b"1".to_vec())] }; answer(self.0, rows).await } }
/// It has no `Err`.
#[derive(Default)] pub struct Located { location: Option<LocationInfo> } pub struct GeoIp(pub &'static str); impl GeoIp { async fn fetch(&self, _: &str) -> Located { answer(self.0, Located { location: m() }).await.unwrap_or_default() } }

#[derive(Default)] pub struct ThriftFilter { entries: Option<Vec<u64>> } fn thrift_entry_to_proto(n: &u64) -> ImpressionBloomFilterEntry { ImpressionBloomFilterEntry(*n) }
pub enum SurfaceArea { HOME_TIMELINE } pub enum TwistlyEngagementType { PHOTO_EXPAND } pub enum VideoViewEngagementType { VIDEO_QUALITY_VIEW, IMMERSIVE_VIDEO_QUALITY_VIEW }
pub struct Predicted { gender_label: i32, prediction_score: Option<f32> }
pub struct UserRecentEngagedTweets(Vec<u64>); impl UserRecentEngagedTweets { fn new(v: Vec<u64>, _: Option<()>) -> Self { Self(v) } }
fn split_by_type(row: UserRecentEngagedTweets, _: i64, _: usize) -> EngagementSignalsByType { row.0.into_iter().map(|n| (EngagementSignalType::Reply, vec![n])).collect() }
fn insert_tweet_engagements(s: &mut EngagementSignalsByType, t: EngagementSignalType, v: Vec<u64>, _: usize) { s.insert(t, v); } use insert_tweet_engagements as insert_video_views;
#[derive(Clone, Copy)] pub struct TimelineType; impl TimelineType { fn for_request(_: RequestType) -> Self { Self } } fn app_id_to_served_history_id(n: i32) -> i32 { n }
pub struct Receiver; impl Receiver { fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {} } fn global_stats_receiver() -> Option<Receiver> { None }
mod redis_client { pub fn cached_posts_key(_: u64, _: &Vec<i64>, _: bool, _: bool) -> String { "posts".into() } } fn cached_critic_key(_: &str) -> String { "critic".into() }
mod zstd { pub fn decode_all(b: &[u8]) -> Result<Vec<u8>, String> { if b == [9] { Err("bytes".into()) } else { Ok(b.into()) } } }
mod serde_json { use super::*; pub fn from_slice(_: &[u8]) -> Result<Vec<PostCandidate>, String> { Ok(vec![m(); 600]) } }
fn unpack_cached_critic_entry(_: &[u8]) -> Option<(u64, prost::bytes::Bytes)> { Some((2, m())) } mod prost { pub mod bytes { pub use crate::Bytes; } } fn record_ranker_vm_rank(_: &str) {}
mod frames { pub fn fatigue_keys(_: &crate::Q) -> Vec<String> { vec![] } }
fn is_prod() -> bool { world(|w| w.on.contains("prod")) } fn may_show_trace_frame(_: &Q) -> bool { world(|w| w.on.contains("frame")) } fn is_new_user(_: u64) -> bool { world(|w| w.on.contains("new")) }
fn ids_to_bool_array<const N: usize>(ids: &[i64], all: &[i64; N]) -> [bool; N] { std::array::from_fn(|i| ids.contains(&all[i])) }
const PARENT_TOPIC_IDS: [i64; 32] = [2; 32]; const PACK_IDS: [i64; 20] = [2; 20]; const NUM_INSTALLED_APPS: usize = 64; const NUM_INSTALLED_APPS_128: usize = 128;
pub struct InstalledApp; impl InstalledApp { fn build_multi_hot(_: &[String], n: usize) -> Vec<bool> { vec![true; n] } } fn select(l: Vec<u64>, _: i64) -> RecentSearchQueries { RecentSearchQueries(l[0]) }
mod video_carousel_ctr_model { pub fn record_request(_: &str) {} } mod params { pub const MAX_POST_AGE: u64 = 172_800; }

/// `query.params.get`, with the published defaults, but for a few that `on` or a constant sets.
pub trait Param { type T; fn value() -> Self::T; } impl Params { pub fn get<P: Param>(&self, _: P) -> P::T { P::value() } }

/// The runner.
#[derive(Clone, Copy)] enum PipelineStage { QueryHydrator, DependentQueryHydrator, Filter } type C = PostCandidate;
struct ComponentStats; impl ComponentStats { fn begin<A, B>(_: PipelineStage, _: A, _: B) -> Self { Self } fn finish(self) {} fn finish_failed(self) {} fn finish_filter(self, _: usize, _: usize) {} }
struct StageStats; impl StageStats { fn begin(_: PipelineStage) -> Self { Self } fn record_components(&self, _: usize, _: usize) {} fn finish(self) {} fn finish_filters(self, _: usize, _: usize) {} }
struct Span; impl Span { fn current() -> Self { Self } fn record<T>(&self, _: &str, _: T) {} }
#[derive(PartialEq)] pub enum RequestContext { ForegroundTruncate, Other } use RequestContext::ForegroundTruncate; impl RequestContext { fn parse(s: &str) -> Self { if s == "truncate" { ForegroundTruncate } else { Self::Other } } }
fn switched_on(who: &str) -> bool { world(|w| w.modes.get(who).is_none_or(|m| m != "off")) }
trait QueryHydrator { fn who(&self) -> &'static str; fn enable(&self, _: &Q) -> bool { switched_on(self.who()) }
  fn hydrate<'a>(&'a self, q: &'a Q) -> Pin<Box<dyn Future<Output = Result<Q, String>> + 'a>>; fn update(&self, q: &mut Q, h: Q); }
struct Pipe(Vec<Box<dyn QueryHydrator>>, Vec<Box<dyn QueryHydrator>>);
impl Pipe { fn query_hydrators(&self) -> &[Box<dyn QueryHydrator>] { &self.0 } fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator>] { &self.1 } }
"""
MAIN = r"""
fn token(s: String, empty: String) -> String { if s == "true" { "T".into() } else if s == "false" { "F".into() } else if s == empty { "-".into() } else { (code(&s) + 1).to_string() } }
fn show(q: &Q) -> Vec<(&'static str, String)> { let d = Q::default(); vec![@SHOW@] }
fn all(q: &Q) -> String { show(q).iter().map(|(f, v)| format!("{f}={v}")).collect::<Vec<_>>().join(" ") }
/// The fields of a result that are not the default.
fn some(q: &Q) -> String { let d = Q::default(); show(q).into_iter().zip(show(&d)).filter(|(a, b)| a != b).map(|((f, v), _)| format!("{f}={v}")).collect::<Vec<_>>().join(",") }
fn make(t: &str) -> Box<dyn QueryHydrator> { match t { @MAKE@ _ => panic!("{t}") } }
/// The answers of a stage, in the order of the list.
fn answers(ts: &[&str]) -> String { world(|w| { let mut v = std::mem::take(&mut w.answers); w.calls.clear();
  let r: Vec<_> = ts.iter().map(|t| v.iter().find(|a| a.split(':').next() == Some(t)).cloned().unwrap_or(format!("{t}:off"))).collect(); if r.is_empty() { "-".into() } else { r.join(";") } }) }
fn pipe(r: &[&str]) -> String {
  let list = |s: &str| -> Vec<Box<dyn QueryHydrator>> { s.split(',').filter(|x| *x != "-").map(make).collect() };
  let names = |s: &'static str| s.split(',').filter(|x| *x != "-").collect::<Vec<_>>();
  let seed: u64 = r[2].parse().unwrap(); let mut q = if r[1] == "fresh" { Q { served_ids: vec![1], ..Default::default() } } else { query(seed, 1) };
  q.user_id = 1; q.request_time_ms = NOW_MS; q.device_id = if seed % 5 == 0 { "" } else { "d" }.into();
  let (f, d, p) = (list(r[3]), list(r[4]), list(r[5])); let names = |s: &str| s.split(',').filter(|x| *x != "-").map(String::from).collect::<Vec<_>>();
  let said = |s: &str| { let n = names(s); answers(&n.iter().map(|x| x.as_str()).collect::<Vec<_>>()) };
  let mut out = vec![all(&q)];
  // The two stages of For You, the clone, and Phoenix.
  let outer = Pipe(f, d); let inner = Pipe(p, vec![]);
  let Some(q1) = block_on(outer.hydrate_query(q)) else { return "never".into() }; out.push(said(r[3])); out.push(all(&q1));
  let Some(q2) = block_on(outer.hydrate_dependent_query(q1)) else { return "never".into() }; out.push(said(r[4])); out.push(all(&q2));
  let Some(q3) = block_on(inner.hydrate_query(q2.clone())) else { return "never".into() }; out.push(said(r[5])); out.push(all(&q3)); out.push(all(&q2)); out.join(" | ") }
/// What upstream's runner keeps of six posts with upstream's filter for served posts and its `enable`, after For You and Phoenix. The last two repost and answer post 1.
fn feed(r: &[&str]) -> String {
  let list = |s: &str| -> Vec<Box<dyn QueryHydrator>> { s.split(',').filter(|x| *x != "-").map(make).collect() };
  let q = Q { user_id: 1, request_time_ms: NOW_MS, device_id: "d".into(), served_ids: r[1].split(',').filter_map(|x| x.parse().ok()).collect(),
    is_bottom_request: r[5] != "top", request_context: r[5].into(), ..Default::default() };
  let (outer, inner) = (Pipe(list(r[2]), list(r[3])), Pipe(list(r[4]), vec![]));
  let q = block_on(async { let q = outer.hydrate_dependent_query(outer.hydrate_query(q).await).await; inner.hydrate_query(q.clone()).await }).unwrap();
  let mut posts = [1, 2, 40, 50, 60, 70].map(|n| PostCandidate { tweet_id: n, ..Default::default() }).to_vec();
  posts[4].retweeted_tweet_id = Some(1); posts[5].in_reply_to_tweet_id = Some(1);
  let (kept, removed) = inner.run_filters(&q, posts, &[Box::new(PreviouslyServedPostsFilter)], PipelineStage::Filter);
  assert_eq!(kept.len() + removed.len(), 6);
  format!("{:?}", kept.iter().map(|c| c.tweet_id).collect::<Vec<_>>()) }
/// Upstream's `recently_served_ids` and `is_module_eligible` on a made-up history. A response is `time@entry|entry`, an entry `kind,tweet.source,..`, and `!` stands for no `item_ids`.
fn recent(r: &[&str]) -> String {
  const KINDS: [EntityIdType; 4] = [EntityIdType::TWEET, EntityIdType::WHO_TO_FOLLOW, EntityIdType::ANNOTATION, EntityIdType::VIDEO_CAROUSEL_MODULE];
  let num = |s: &str| s.parse::<i64>().ok();
  let history: Vec<ServedHistory> = r[1].split(';').filter(|x| *x != "-").map(|b| { let (t, es) = b.split_once('@').unwrap();
    ServedHistory { served_time_ms: num(t), entries: es.split('|').filter(|x| !x.is_empty()).map(|e| { let mut p = e.split(','); let kind = KINDS[p.next().unwrap().parse::<usize>().unwrap()]; let ids: Vec<&str> = p.collect();
      ServedEntry { entity_type: kind, item_ids: if ids == ["!"] { None } else { Some(ids.iter().map(|x| { let (a, b) = x.split_once('.').unwrap(); Ids { tweet_id: num(a), source_tweet_id: num(b) } }).collect()) } } }).collect() } }).collect();
  let (now, minutes, max, gap) = (num(r[2]).unwrap(), r[3].parse().unwrap(), r[4].parse().unwrap(), num(r[5]).unwrap());
  format!("{:?} {:?}", recently_served_ids(&history, now, minutes, max), KINDS.map(|k| is_module_eligible(&history, k, gap, now))) }
fn main() { std::panic::set_hook(Box::new(|_| {})); for line in std::io::stdin().lines() { let line = line.unwrap(); let r: Vec<&str> = line.split(' ').collect();
  if r[0] == "defaults" { let q = Q::default(); println!("{}", [@DEBUG@].join(" ")); continue }
  // kind, start, seed, three lists, modes, switches, edit
  let n = r.len(); let pairs = |s: &str| s.split(',').filter(|x| *x != "-").map(|x| x.split_once('=').map(|(a, b)| (a.to_string(), b.to_string())).unwrap_or((x.into(), "".into()))).collect::<Vec<_>>();
  world(|w| *w = World { modes: pairs(r[n - 3]).into_iter().collect(), on: pairs(r[n - 2]).into_iter().map(|x| x.0).collect(), edit: r[n - 1].parse().unwrap(), ..Default::default() }); CLOCK.set(0);
  let out = std::panic::catch_unwind(|| if r[0] == "pipe" { pipe(&r) } else if r[0] == "feed" { feed(&r) } else if r[0] == "recent" { recent(&r) } else {
    let h = make(r[1]); let q = Q { user_id: 1, request_time_ms: NOW_MS, device_id: "d".into(), ..Default::default() };
    match block_on(h.hydrate(&q)) { None => "never".into(), Some(Err(_)) => "err".into(), Some(Ok(a)) => format!("ok {}", some(&a)) } });
  println!("{}", out.unwrap_or("panic".into())); } }
"""
# How each struct is made. `0` stands for the name of the type.
CLIENTS = {
    "Social": ["BlockedUserIds socialgraph_client", "MutedUserIds socialgraph_client", "SubscribedUserIds socialgraph_client", "FollowedUserIds socialgraph_client"],
    "Demographics": ["UserDemographics client"], "Past": ["PastRequestTimestamps client"], "Impressed": ["ImpressedPosts client"], "Nsfw": ["UserNsfwConsumption client"],
    "Strato": ["UnderstoodLanguages strato_client", "MutualFollow strato_client", "FrameDismissal strato_client", "UnderTheHoodSetting strato_client"],
    "Packs": ["FollowedGrokTopics client", "FollowedStarterPacks client"], "Search": ["RecentSearchQueries client"], "Apps": ["UserInstalledApps client"], "GeoIp": ["Ip client"],
    "Redis": ["VideoCarouselSeeLessOften redis_client", "VideoCarouselBackoff redis_client", "VideoCarouselBackoffSchedule redis_client", "VideoCarouselSeen redis_client",
              "VideoCarouselTapper redis_client", "CachedPosts redis_client"],
    "History": ["ServedHistory client"], "Bloom": ["ImpressionBloomFilter client"], "Signals": ["ExplicitEngagementSignals client", "ImplicitEngagementSignals client"],
}
FORMS = {f"{t.split()[0]}QueryHydrator": {t.split()[1]: c} for c, ts in CLIENTS.items() for t in ts} | {
    "UserInferredGenderQueryHydrator": {"mh_client": "Gender", "grpc_client": "Gender"}, "CrossAccountSeenQueryHydrator": {"redis_client": "Redis", "bloom_filter_client": "Bloom"},
    "AdsUserStateQueryHydrator": {"inner": "UserDemographicsQueryHydrator"}, "VideoCarouselCtrModelQueryHydrator": {}}
SET = {"VideoCarouselCtrModelName": '"lr".into()', "VideoCarouselEmbeddingVersion": '"v2".into()', "VideoCarouselBackoffIgnoredCount": "1", "VideoCarouselBackoffScheduleMinutes": "vec![60]",
       "VideoCarouselBackoffMinutes": "60", "VideoCarouselSeeLessOftenHideHours": "24"}
SWITCHES = ["EnableUnderTheHoodLimit", "RescoreCachedPostsAlways", "EnableCachedCritic", "EnableCrossPlatformServedIds", "EnableCrossAccountSeenFilter", "EnableUserInstalledAppsV2"]
ALL_REQUESTS = "EnableServedFilterAllRequests"
BLOCKED = "        query.user_features.blocked_user_ids = hydrated.user_features.blocked_user_ids;\n"
FLAG = "            followed_user_ids_hydrated: true,\n"
LIMIT = ("tokio::time::timeout(MH_GET_TIMEOUT, self.client.fetch(query.user_id))\n            .await\n            .map_err(|_| \"FollowedStarterPacks MH get timed out\".to_string())??;",
         "self.client.fetch(query.user_id)\n            .await?;")
CELL = "            let _ = query.video_carousel_ctr_model.set(Arc::clone(model));\n"
MERGE = "            if let Ok(hydrated) = result {\n                hydrator.update(&mut hydrated_query, hydrated);\n            }\n"
# number: (type, method, old, new). 4 is the runner.
EDITS = {
    1: ("BlockedUserIdsQueryHydrator", "update", BLOCKED, BLOCKED + "        query.user_features.muted_user_ids = hydrated.user_features.muted_user_ids;\n"),
    2: ("FollowedUserIdsQueryHydrator", "hydrate", FLAG, ""),
    3: ("VideoCarouselCtrModelQueryHydrator", "update", CELL, "            query.video_carousel_ctr_model = Arc::new(OnceLock::from(Arc::clone(model)));\n"),
    5: ("FollowedStarterPacksQueryHydrator", "hydrate", *LIMIT),
    # As `FieldProof.Edited.forgivingLookup`.
    6: ("ServedHistoryQueryHydrator", "hydrate", "entries.map_err(|e| e.to_string())?", "entries.unwrap_or_default()"),
}


def program(files):
    """Everything in one file. An edited method stands beside the published one, and the last word of a request picks it."""
    outer, inner, query, features = NetworkFlag.fields(files)
    leaves = [(f, f) for f, _ in outer if f != "user_features"] + [(f"user_features.{f}", f"user_features.{f}") for f, _ in inner]
    concrete = {"RequestType", "Params", "PostCandidate", "CtrModel", "ServedHistory", "EngagementSignalsByType"}
    types = {t for _, ty in outer + inner for t in re.findall(r"\b[A-Z]\w*", ty)} - NetworkFlag.STD - {"UserFeatures"} - concrete
    texts, mine = {t: u for t, (_, u) in NetworkFlag.updates(files).items()}, hydrates(files)
    value = lambda f, t: f'coin("{f}", seed, who)' if t == "bool" else "Make::make(who)"  # noqa: E731
    cell = 'if seed % 2 == 0 { Default::default() } else { Make::make(who) }'
    fill = ", ".join(f"{f}: {cell if f == NetworkFlag.CELL else value(f, t)}" for f, t in outer if f != "user_features")
    fill += ", user_features: UserFeatures { " + ", ".join(f"{f}: {value('user_features.' + f, t)}" for f, t in inner) + " }"
    params = files[PARAMS]
    impls, makes, used = [], [], set()
    for t, form in FORMS.items():
        file, hydrate = mine[t]
        used |= set(re.findall(r"params\s*\.get\((\w+)\)", files[file] + files[SERVED_FILTER]))
        extra, both = [], {"hydrate": hydrate, "update": texts[t]}
        for n, (owner, method, old, new) in EDITS.items():
            if owner == t:
                extra.append(ServerPath.swap(both[method], old, new).replace(f"fn {method}(", f"fn {method}_edited(", 1))
        pick = lambda m, args: f"if edit() == {[n for n, e in EDITS.items() if e[0] == t][0]} {{ {t}::{m}_edited(self, {args}){'.await' if m == 'hydrate' else ''} }} else {{ {t}::{m}(self, {args}){'.await' if m == 'hydrate' else ''} }}" \
            if any(e[0] == t and e[1] == m for e in EDITS.values()) else f"{t}::{m}(self, {args}){'.await' if m == 'hydrate' else ''}"  # noqa: E731, B023
        parts = ", ".join(f"pub {f}: {c}" for f, c in form.items())
        if t == "ServedHistoryQueryHydrator":
            extra.append(RetrievalRoutes.item(files[file], r"\basync fn other_platform_recent\b"))
            extra.append(RetrievalRoutes.method(files[file], "QueryHydrator", t, "enable").replace("fn enable(", "fn published_enable(", 1))
        if t == "VideoCarouselCtrModelQueryHydrator":
            # The real one reads a map that a spawned task fills.
            extra.append('    fn cached_or_refresh(&self, _: &str) -> Option<Arc<CtrModel>> { match world(|w| w.modes.get(self.who()).cloned()).as_deref() { Some("empty" | "err") => None, Some("late") => Some(Arc::new(CtrModel::make(9))), _ => Some(Arc::new(m())) } }')
        impls.append(f"pub struct {t} {{ {parts} }}\nimpl {t} {{\n" + "\n".join([hydrate, texts[t], *extra]) + f"""\n}}
impl QueryHydrator for {t} {{ fn who(&self) -> &'static str {{ "{t}" }} fn update(&self, q: &mut Q, h: Q) {{ {pick("update", "q, h")} }}{" fn enable(&self, q: &Q) -> bool { self.published_enable(q) && switched_on(self.who()) }" if t == "ServedHistoryQueryHydrator" else ""}
  fn hydrate<'a>(&'a self, q: &'a Q) -> Pin<Box<dyn Future<Output = Result<Q, String>> + 'a>> {{ Box::pin(async move {{ let r = {pick("hydrate", "q")};
    let s = format!("{t}:{{}}", match &r {{ Err(_) => "err".into(), Ok(h) => format!("ok:{{}}", some(h)) }}); world(|w| w.answers.push(s)); r }}) }} }}\n""")
        inside = ", ".join(f'{f}: UserDemographicsQueryHydrator {{ client: Demographics("{t}") }}' if f == "inner" else f'{f}: {c}("{t}")' for f, c in form.items())
        makes.append(f'"{t}" => Box::new({t} {{ {inside} }}),')
    # The limits and the keys of each file, and its own helpers. `is_module_eligible` is that of the served history.
    consts = {}
    for t in FORMS:
        code = RetrievalRoutes.published(files[mine[t][0]])
        for m in re.finditer(r"^(?:pub\(crate\) )?const (\w+): [^=]+=[^;]*;", files[mine[t][0]], re.M):
            if code[m.start():m.start() + 3].strip():
                need(consts.setdefault(m[1], m[0]) == m[0] or m[1] in ("KEY_PREFIX", "SIGNALS_METRIC", "BACKED_OFF_METRIC"), f"two constants {m[1]}")
    served, backoff, schedule = (files[H + f"{n}_query_hydrator.rs"] for n in ("served_history", "video_carousel_backoff", "video_carousel_backoff_schedule"))
    grab = RetrievalRoutes.item
    helpers = [grab(served, r"\bfn recently_served_ids\b"), grab(served, r"\bfn is_module_eligible\b"), grab(backoff, r"\bfn carousels_seen\b"),
               grab(files[H + "cross_account_seen_query_hydrator.rs"], r"\bfn device_accounts_key\b")]
    where = [f for f, x in files.items() if re.search(r"^(?:pub(?:\(crate\))? )?struct BackoffState \{", x, re.M)]
    need(len(where) == 1, f"BackoffState is in {where}")
    helpers += ["#[derive(Default)]\n" + grab(files[where[0]], r"\bstruct BackoffState\b"), grab(files[where[0]], r"\bimpl BackoffState\b")]
    gets = []
    for p in sorted(used):
        m = re.search(rf"param!\(\s*{p},\s*(.+?),\s*\"[^\"]+\",\s*(.+?),?\s*\);", params, re.S)
        need(m, f"no parameter {p}")
        given = f'world(|w| w.on.contains("{p}"))' if p in SWITCHES else f'{m[2]} && !world(|w| w.on.contains("bottom_only"))' if p == ALL_REQUESTS else SET.get(p, m[2])
        gets.append(f"pub struct {p}; impl Param for {p} {{ type T = {m[1]}; fn value() -> {m[1]} {{ use crate::params::*; {given}{".into()" if m[1] == "String" and p not in SET else ""} }} }}")
    tracing = re.compile(r"    #\[(?:tracing::instrument|xai_stats_macro)[^\n]*(?:\n        [^\n]*)*?\)?\)?\]\n")
    stages = [tracing.sub("", grab(files[RUNNER], rf"\basync fn {n}\b")).replace("query: Q)", "query: Q)") for n in ("hydrate_query", "hydrate_dependent_query")]
    first = stages[0].replace("fn hydrate_query(", "fn published_query(")
    other = ServerPath.swap(stages[0], MERGE, "            hydrator.update(&mut hydrated_query, result.unwrap_or_default());\n").replace("fn hydrate_query(", "fn edited_query(")
    runner = "\n".join([first, other, stages[1]]) + "\n    async fn hydrate_query(&self, q: Q) -> Q { if edit() == 4 { self.edited_query(q).await } else { self.published_query(q).await } }"
    asked = grab(files[TRAIT], r"\basync fn run\b")
    filters = tracing.sub("", grab(files[RUNNER], r"\bfn run_filters\b")).replace("dyn Filter<Q, C>", "dyn Filter")
    filtered = grab(files[FILTER], r"\bfn run\b")
    shown = ", ".join(f'("{n}", token(' + (f'q.{e}.get().map(|x| format!("{{x:?}}")).unwrap_or("-".into()), "-".into()))' if e == NetworkFlag.CELL else f'format!("{{:?}}", q.{e}), format!("{{:?}}", d.{e})))') for n, e in leaves)
    debug = ", ".join(f'format!("{n}={{}}", format!("{{:?}}", q.{e}).replace(" ", ""))' for n, e in leaves)
    return "\n".join([
        NetworkFlag.MAKE[:NetworkFlag.MAKE.index("trait QueryHydrator")], NetworkFlag.MAKE[NetworkFlag.MAKE.index("fn code("):NetworkFlag.MAKE.index("fn one(")], f"opaque!({' '.join(sorted(types))});",
        TYPES, BASE, f"#[derive(Clone, Default, Debug)] {features}\n#[derive(Clone, Default, Debug)] {query}", "\n".join(consts.values()), "\n".join(helpers), "\n".join(gets), "\n".join(impls),
        f"impl Pipe {{\n{runner}\n{filters}\n}}\nimpl dyn QueryHydrator {{\n    fn name(&self) -> &'static str {{ self.who() }}\n{asked}\n}}", f"fn query(seed: u64, who: u64) -> Q {{ Q {{ {fill} }} }}",
        f"trait Filter {{\n    fn enable(&self, q: &Q) -> bool;\n    fn filter(&self, q: &Q, candidates: Vec<C>) -> FilterResult<C>;\n    fn name(&self) -> &'static str {{ \"\" }}\n    fn stat(&self, _: &FilterResult<C>, _: PipelineStage) {{}}\n{filtered}\n}}",
        "pub struct PreviouslyServedPostsFilter;\nimpl Filter for PreviouslyServedPostsFilter {\n" + "\n".join(RetrievalRoutes.method(files[SERVED_FILTER], "Filter", "PreviouslyServedPostsFilter", n) for n in ("enable", "filter")) + "\n}",
        grab(files["home-mixer/util/candidates_util.rs"], r"\bfn related_post_ids_iter\b"), grab(files[FILTER], r"\bstruct FilterResult\b"), grab(files[FILTER], r"\bimpl<\w+> FilterResult\b"),
        MAIN.replace("@SHOW@", shown).replace("@DEBUG@", debug).replace("@MAKE@", " ".join(makes))])


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import FieldProof.Names
import FieldProof.Served
import WiringProof.Published
import ServerProof.NewQuery
open ForYou ServerProof NetworkProof WiringProof FieldProof
abbrev X := Nat

def name (p : Path) : String := ".".intercalate p
def readV (p : Path) (s : String) : V X :=
  if s = "T" then .bool true else if s = "F" then .bool false
  else if s = "-" then (if p ∈ collections then .list [] else .none)
  else if p ∈ collections then .list [.nat s.toNat!] else .some (.nat s.toNat!)
def showV : V X → String
  | .bool b => if b then "T" else "F" | .list [] | .none => "-" | .list [.nat n] | .some (.nat n) => toString n | _ => "?"

/-- What each `update` does, by type and field. -/
def table : List (String × List (Path × How)) := NetworkProof.Src.updates.map fun (t, _) => (t, writes t)
def ways : List (String × List Exit) := NetworkProof.Src.updates.map fun (t, _) => (t, exits t)

def pairs (s : String) (sep : String) : List (String × String) := (s.splitOn sep).filterMap fun x => match x.splitOn "=" with | [a, b] => some (a, b) | _ => none

/-- An answer, `none` if there is none. Or what is wrong with it. -/
def answer (s : String) : Except String (String × Option (Path → V X)) := match s.splitOn ":" with
  | [t, "off"] => .ok (t, none)
  | [t, "err"] => if Exit.err ∈ (ways.lookup t).getD [] then .ok (t, none) else .error s!"{t} has no Err"
  | [t, "ok", fs] =>
    let given := pairs fs ","
    if ((ways.lookup t).getD []).any fun | .made ps => given.all fun g => ps.any (name · == g.1) | _ => false then
      .ok (t, some fun p => ((given.lookup (name p)).map (readV p)).getD (if p ∈ leaves.filter (· ∈ flags) then .bool false else dflt p))
    else .error s!"{t} has no Ok with {fs}"
  | _ => .error s

/-- The right side of `get_stage` for one field. -/
def after (as : List (String × Option (Path → V X))) (p : Path) (v : V X) : V X :=
  as.foldl (fun v (t, r) => r.elim v fun r => merged (((table.lookup t).getD []).lookup p) v (r p)) v

def stages (l : String) : Except String String := match l.splitOn " | " with
  | [entry, f, d, p] => do
    let read := fun s => if s = "-" then .ok [] else (s.splitOn ";").mapM answer
    let (f, d, i) := (← read f, ← read d, ← read p)
    let given := pairs entry " "
    let q := leaves.map fun p => (p, (given.lookup (name p)).elim .unit (readV p))
    let step := fun as (q : List (Path × V X)) => q.map fun (p, v) => (p, after as p v)
    let q1 := step f q; let q2 := step d q1; let q3 := step i q2
    -- `cell_value`: the clone writes to the same cell.
    let shared := ["video_carousel_ctr_model"]
    let q4 := q2.map fun (p, v) => (p, if p = shared then (q3.lookup p).getD v else v)
    let out := fun (q : List (Path × V X)) => " ".intercalate (q.map fun (p, v) => name p ++ "=" ++ showV v)
    return " | ".intercalate [out q1, out q2, out q3, out q4]
  | _ => .error "form"

/-! ## Texts that Lean runs -/

deriving instance Inhabited for Entry.RequestType, Entry.DeviceState
instance : Inhabited (UserFeatures X) := ⟨[], .list [], .list [], .list [], .list [], none⟩
instance : Inhabited (Hidden X) := ⟨Services.emptyHidden⟩
deriving instance Inhabited for P
/-- `ScoredPostsQuery::default()`, as far as the four texts write to it. -/
def d : Query X := by constructor <;> exact default

def outcome : Out Unit Empty (V X × List (V X)) → String
  | .never _ => "never" | .panic _ => "panic" | .stuck => "stuck"
  | .ok (.err _, _) _ => "err"
  | .ok (.ok q, _) _ =>
    let at' := fun (p : Path) => (readAt (p.map .field) q)
    "ok " ++ ",".intercalate (leaves.filterMap fun p => match at' p, readAt (p.map .field) (queryV d) with
      | some (.bool true), some (.bool false) => some (name p ++ "=T")
      | some (.list (_ :: _)), some (.list []) | some (.some _), some .none => some (name p ++ "=n")
      | some _, _ => none
      | none, _ => some (name p ++ "=?"))
  | _ => "?"

def reply (mode : String) (v empty : V X) : Remote (V X) := match mode with
  | "ok" => .returns 1 false (.ok v) | "late" => .returns 1000 false (.ok v) | "empty" => .returns 1 false (.ok empty)
  | "err" => .returns 1 false (.err (.str "down")) | "panic" => .panics 0 false | _ => .hangs

/-! ## The served history -/

def kindOf (s : String) : String := match s with
  | "1" => "EntityIdType::WHO_TO_FOLLOW" | "2" => "EntityIdType::ANNOTATION" | "3" => "EntityIdType::VIDEO_CAROUSEL_MODULE" | _ => "EntityIdType::TWEET"
def batchOf (s : String) : Option Batch := match s.splitOn "@" with
  | [t, es] => some ⟨t.toInt?, ((es.splitOn "|").filter (· ≠ "")).map fun e => match e.splitOn "," with
    | k :: ids => (kindOf k, ids.filterMap fun x => match x.splitOn "." with | [a, b] => some (a.toInt?, b.toInt?) | _ => none)
    | [] => ("", [])⟩
  | _ => none
def recentLine (l : String) : String := match l.splitOn " " with
  | [_, h, now, minutes, max, gap, _, _] =>
    let h := (h.splitOn ";").filterMap batchOf
    let now := now.toInt!
    s!"{recentIds h now minutes.toNat! max.toNat!} {["0", "1", "2", "3"].map fun k => eligible h (kindOf k) gap.toInt! now}"
  | _ => "?"

def nowMs : Int := 10000000000
/-- The history that the text gets: `ext n` is a response with the post `n`, and `ext 0` one with the post 2 from eleven minutes ago. -/
def readBatch : V X → Batch
  | .ext n => if n = 0 then ⟨some (nowMs - 660000), [("EntityIdType::TWEET", [(some 2, none)])]⟩ else ⟨some nowMs, [("EntityIdType::TWEET", [(some (n : Int), none)])]⟩
  | _ => ⟨none, []⟩
def helpers : Helpers X := { platform := .int, timeline := id, duration := 10, number := 100, followHours := 30, surveyMinutes := 1440, carouselMinutes := 60
                             recent := fun h => recentIds (h.map readBatch), eligible := fun h => eligible (h.map readBatch) }
/-- The first call asks for this platform, the later ones for the others. -/
def history (mode : String) (on : List String) : String :=
  let own := if on.contains "old" then .list [.ext 0] else .list [.ext 2]
  let first := if mode = "first" then "err" else if mode = "second" then "ok" else mode
  let rest := if mode = "first" then "ok" else if mode = "second" then "err" else mode
  -- `other_platform_recent` gives a list also if its lookups fail.
  let others : Remote (V X) := if !on.contains "EnableCrossPlatformServedIds" then .returns 0 false (.list []) else match rest with
    | "ok" | "late" => .returns 1 false (.list [.ext 5, .ext 5, .ext 5]) | "empty" | "err" => .returns 1 false (.list []) | "panic" => .panics 0 false | _ => .hangs
  outcome (lookedUp d helpers (reply first own (.list [])) others { d with requestTimeMs := nowMs })

def single (type mode : String) (on : List String) : String :=
  let yes := fun t => t = "is_prod" && on.contains "prod" || t = "may_show_trace_frame" && on.contains "frame" || on.contains t
  let run := fun reply text client => outcome (hydrated (world d reply yes (fun _ => .list [.nat 1]) 300) text client d)
  match type with
  | "ServedHistoryQueryHydrator" => history mode on
  | "UserDemographicsQueryHydrator" => run (only "fetch" (reply mode (.some (.nat 2)) .none)) FieldProof.Src.userDemographicsQueryHydrator "client"
  | "FollowedUserIdsQueryHydrator" => run (only "get_followed_user_ids" (reply mode (.list [.nat 2]) (.list []))) FieldProof.Src.followedUserIdsQueryHydrator "socialgraph_client"
  | "FollowedStarterPacksQueryHydrator" => run (only "fetch" (reply mode (.some (.list [.nat 2])) .none)) FieldProof.Src.followedStarterPacksQueryHydrator "client"
  | "UnderTheHoodSettingQueryHydrator" =>
    -- The gate is the first call if it is asked at all.
    let asked := yes "is_prod" && yes "EnableUnderTheHoodLimit" && yes "may_show_trace_frame"
    let nth := fun first => if mode = "first" then (if first then "err" else "ok") else if mode = "second" then (if first then "ok" else "err") else mode
    run (hood (reply (nth true) (.tup [.bool true, .bool true]) (.tup [.bool false, .bool false])) (reply (nth !asked) (.bool true) (.bool false)))
      FieldProof.Src.underTheHoodSettingQueryHydrator "strato_client"
  | _ => "?"

def main (args : List String) : IO Unit := do
  let lines := fun f => return (← IO.FS.lines f).toList
  match args with
  | ["stages", f] => for l in ← lines f do IO.println (match stages l with | .ok s => s | .error e => "bad: " ++ e)
  | ["recent", f] => for l in ← lines f do IO.println (recentLine l)
  | ["single", f] => for l in ← lines f do match l.splitOn " " with
    | [_, t, m, on] => IO.println (single t ((m.splitOn "=").getLastD "") (on.splitOn ","))
    | _ => IO.println "?"
  | _ =>
    for w in pipelines do IO.println (",".intercalate (w.query.map (·.type)) ++ " " ++ ",".intercalate (w.dependent.map (·.type)))
    for (t, text) in FieldProof.Src.hydrates do IO.println s!"{t} {(limits text).length} {decide (Exit.err ∈ exits t)}"
    for p in leaves do IO.println s!"{name p} {if NetworkProof.Src.updates.any (fun u => p ∈ fields u.1) then (match (dflt p : V X) with | .bool _ => "false" | .list _ => "empty" | _ => "None") else "-"}"
"""
FORGED = r"""import FieldProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``FieldProof.Src.followedUserIdsQueryHydrator
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``FieldProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, text):
    """The kernel must accept the claim about the published text, and reject it about the one that does not set `followed_user_ids_hydrated`."""
    for ok, t in [(True, text), (False, ServerPath.swap(text, FLAG, ""))]:
        module = "Forged" if ok else "ForgedOther"
        (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{t}"##'))
        RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
        done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
        need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Requests -----------------------------------------------------------------------

GATE = "UnderTheHoodSettingQueryHydrator"
HISTORY = "ServedHistoryQueryHydrator"
RUN = ["UserDemographicsQueryHydrator", "FollowedUserIdsQueryHydrator", "FollowedStarterPacksQueryHydrator", GATE, HISTORY]
MODES = ["ok", "empty", "err", "late", "first", "second", "silent", "panic"]


def pipes(lists, count):
    """Each hydrator off, failing and so on beside others that answer. Then random ones."""
    r, out = random.Random(11), []
    join = lambda xs: ",".join(xs) or "-"  # noqa: E731
    for w, (query, dependent, inner) in enumerate(lists):
        every = query + dependent + inner
        row = lambda start, seed, modes, on: " ".join(["pipe", start, str(seed), join(query), join(dependent), join(inner), join(f"{t}={m}" for t, m in modes.items()), join(on)])  # noqa: E731, B023
        out += [row("fresh", 1, {}, SWITCHES), row("fresh", 1, {t: "err" for t in every}, []), row("fresh", 1, {t: "off" for t in every}, [])]
        if not every:
            continue
        for k, t in enumerate(every):
            out += [row(start, k + 1, {t: m}, SWITCHES) for start in ("fresh", "full") for m in ("off", "err", "empty", "late")]
            out.append(row("fresh", k + 1, {t: "corrupt" if t.startswith("Cached") else "first"}, SWITCHES))
        for m in ("silent", "panic"):
            out += [row("fresh", 1, {t: m}, SWITCHES) for t in every]
        for _ in range(count if inner else count // 8):
            some, bad = r.random() * .6, r.random()
            modes = {t: "off" if r.random() < some else r.choice(["err", "late", "empty", "first", "second", "corrupt"]) for t in every if r.random() < bad}
            out.append(row(r.choice(["fresh", "fresh", "full"]), r.randrange(10**6), modes, [s for s in [*SWITCHES, "prod", "frame", "new"] if r.random() < .5]))
    return out


def singles():
    three = ["prod", "EnableUnderTheHoodLimit", "frame"]
    on = [",".join(s for i, s in enumerate(three) if k >> i & 1) or "-" for k in range(8)]
    past = ["-", "old", "EnableCrossPlatformServedIds", "old,EnableCrossPlatformServedIds"]
    return [f"one {t} {t}={m} {s}" for t in RUN for m in (MODES if t in (GATE, HISTORY) else [m for m in MODES if m not in ("first", "second")])
            for s in (on if t == GATE else past if t == HISTORY else ["-"])]


def histories(count):
    """Histories for the two helpers of the served history: times around the window, equal times, no time, negative IDs, few places."""
    r, out = random.Random(29), []
    for _ in range(count):
        now, minutes, gap = r.choice([10**10, 1_700_000_000_000]), r.choice([0, 1, 10, 60]), r.choice([0, 60_000, 600_000, 86_400_000])
        times = [now, now - 1, now - minutes * 60_000, now - minutes * 60_000 - 1, now - gap, now - gap + 1, now + 5, "-"]
        num = lambda: r.choice([r.randrange(1, 60), r.randrange(1, 60), -r.randrange(1, 9), "-"])  # noqa: E731
        entry = lambda: ",".join([str(r.randrange(4)), *(["!"] if r.random() < .15 else [f"{num()}.{num()}" for _ in range(r.randrange(4))])])  # noqa: E731, B023
        rows = [f"{r.choice(times)}@{'|'.join(entry() for _ in range(r.randrange(4)))}" for _ in range(r.randrange(7))]
        out.append(f"recent {';'.join(rows) or '-'} {now} {minutes} {r.choice([0, 1, 3, 100])} {gap} - -")
    return out


def fields_of(text):
    return dict(x.split("=", 1) for x in text.split(" "))


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, mine = ForYouPath.all_files(up), embedded()
    need(not (bad := problems(files, mine)), "\n".join(bad))
    print(f"ok    {len(mine)} `hydrate` texts are upstream's and are all of the release. None sets a cell of the query. {altered(files, mine)} altered copies are noticed")

    os.environ["LEAN_NUM_THREADS"] = "1"
    with TemporaryDirectory(prefix="query-fields-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        (tmp / "main.rs").write_text(program(files))
        built = pool.submit(RunnerComposition.run, ["rustc", "--edition", "2024", "-A", "warnings", "main.rs"], tmp)
        # Everything that the driver imports.
        (lib / "Driver.lean").write_text(DRIVER)
        compile_driver(pool, lib)
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()  # noqa: E731
        forged = pool.submit(replay_forged, lib, mine["FollowedUserIdsQueryHydrator"][1])
        info = lean("info")
        built.result()
        rust = lambda lines, edit=0: Entry.answers([tmp / "main"], tmp, {**os.environ}, [f"{c} {edit}" for c in lines])  # noqa: E731

        # 2. Defaults.
        lists = [[[t for t in x.split(",") if t] for x in l.split(" ")] for l in info[:6]]
        texts = {t: (int(n), e == "true") for t, n, e in (l.split(" ") for l in info[6:6 + len(mine)])}
        kinds = [l.split(" ") for l in info[6 + len(mine):]]
        theirs = fields_of(rust(["defaults"])[0])
        kind = {"false": "false", "[]": "empty", "{}": "empty", "None": "None", "OnceLock(<uninit>)": "empty"}
        need({n for n, _ in kinds} == set(theirs) and len(kinds) == len(theirs), "Lean has other fields")
        for n, k in kinds:
            need(k == "-" or kind.get(theirs[n]) == k, f"default of {n}: rust {theirs[n]}, lean {k}")
        written = [n for n, k in kinds if k != "-"]
        print(f"ok    {len(kinds)} fields. The {len(written)} that a hydrator writes have the `Default` of upstream's struct in compiled Rust that `dflt` gives")

        # 3. The stages.
        known = lambda ts: [t for t in ts if t not in QUIET]  # noqa: E731
        lists = [[known(q), known(d)] for q, d in lists]
        need({t for l in lists for x in l for t in x} | {"ImpressedPostsQueryHydrator"} | QUIET == set(mine), "other hydrators are wired")
        lists = [[*lists[0], lists[1][0]], *([q, d, []] for q, d in lists[2:]), [["ImpressedPostsQueryHydrator"], [], []]]
        cases = pipes(lists, CASES)
        ran = before_edits = rust(cases)
        ended = [i for i, r in enumerate(ran) if r not in ("never", "panic")]
        parts = {i: ran[i].split(" | ") for i in ended}
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(" | ".join(parts[i][j] for j in (0, 1, 3, 5)) for i in ended[k::WORKERS]))
        jobs = [pool.submit(lean, "stages", f"cases{k}") for k in range(WORKERS)]
        said, moved, kept = Counter(), Counter(), 0
        for k, job in enumerate(jobs):
            for i, l in zip(ended[k::WORKERS], job.result(), strict=True):
                p = parts[i]
                need(not l.startswith("bad"), f"request {cases[i]}\n  {l}")
                for stage, r, m in zip(("For You", "dependent", "Phoenix", "For You afterwards"), (p[2], p[4], p[6], p[7]), l.split(" | "), strict=True):
                    r, m = fields_of(r), fields_of(m)
                    need(r == m and len(r) == len(kinds), f"request {cases[i]}\n  {stage}: " + "\n  ".join(f"{n}: rust {r[n]}, lean {m.get(n)}" for n in r if r[n] != m.get(n)))
                said.update(":".join(a.split(":")[:2]) for j in (1, 3, 5) if p[j] != "-" for a in p[j].split(";"))
                before, cell = fields_of(p[4]), "video_carousel_ctr_model"
                kept += fields_of(p[7])[cell] != before[cell]
                q = fields_of(p[0])
                moved.update(n for n, v in fields_of(p[6]).items() if v != q[n])
        live = [t for t in mine if t not in QUIET]
        for t in live:
            need(said[f"{t}:ok"] and said[f"{t}:off"] and bool(said[f"{t}:err"]) == texts[t][1], f"{t}: {[said[f'{t}:{x}'] for x in ('ok', 'off', 'err')]}")
        never = {m.split("=")[0] for c, r in zip(cases, ran) if r == "never" for m in c.split(" ")[6].split(",")}
        limited = {t for t, (n, _) in texts.items() if n}
        need(never and not never & limited, f"these wait for ever: {sorted(never & limited)}")
        need(never == set(live) - limited - {"VideoCarouselCtrModelQueryHydrator"}, f"hangs: {sorted(never ^ (set(live) - limited))}")
        need(kept, "Phoenix never fills the cell of For You")
        quiet = {n for n in written if n not in moved}
        print(f"ok    {len(ended)} requests give the same {len(kinds)} fields after each stage in compiled Rust and in Lean. Each of the {len(live)} hydrators was off, answered and, if it can, failed. "
              f"{len(moved)} fields changed, and {kept} times Phoenix filled the cell of For You's query")
        print(f"ok    a first call that never answers holds up the request for {len(never)} hydrators, and for none of the {len(limited & set(live))} with a limit. {sum(r == 'panic' for r in ran)} panics leave no query. {len(ran)} requests in all")

        # A limit may cover the first call only.
        later = {t: rust([f"one {t} {t}=stuck {','.join([*SWITCHES, 'new'])}"])[0] for t in sorted(limited & set(live))}
        need([t for t, r in later.items() if r == "never"] == ["UserInferredGenderQueryHydrator"], f"a second call that hangs: {later}")
        print("ok    of those, UserInferredGenderQueryHydrator waits for ever if its second call, for a new user, never answers")

        # 4. The four texts.
        rows = singles()
        (lib / "singles").write_text("\n".join(rows))
        token = lambda s: re.sub(r"=\d+", "=n", s)  # noqa: E731
        sort = lambda s: s if not s.startswith("ok ") else "ok " + ",".join(sorted(s[3:].split(",")))  # noqa: E731
        got = [sort(token(r)) for r in rust(rows)]
        for c, r, l in zip(rows, got, map(sort, lean("single", "singles")), strict=True):
            need(r == l, f"{c}\n  rust {r}\n  lean {l}")
        need({r.split(" ")[0] for r in got} == {"ok", "err", "never", "panic"}, f"ends {set(got)}")
        print(f"ok    Lean's own runs of {len(RUN)} `hydrate` texts end as compiled Rust does for {len(rows)} answers of their services")

        # 5. The counterexample, `served_after_failure`. Lean's posts are the first four of these and a hundred more.
        rows = histories(HISTORIES)
        (lib / "recent").write_text("\n".join(rows))
        got = rust(rows)
        for c, r, l in zip(rows, got, lean("recent", "recent"), strict=True):
            need(r == l, f"{c}\n  rust {r}\n  lean {l}")
        need(sum(r.startswith("[]") for r in got) > 100 and sum("false" in r for r in got) > 100 and len(set(got)) > HISTORIES // 3, "the histories are too much alike")
        print(f"ok    `recentIds` and `eligible` give what `recently_served_ids` and `is_module_eligible` give in compiled Rust for {len(rows)} histories")
        row = " ".join("-" if not x else ",".join(x) for x in lists[0])
        everything, dropped = "[1, 2, 40, 50, 60, 70]", "[2, 40, 50]"
        # What the client sent, the kind of request, the lookup, switches, posts that stay.
        table = [("1", "top", "err", "-", dropped), ("1", "top", "empty", "-", everything), ("1", "top", "ok", "-", "[1, 40, 50, 60, 70]"), ("1", "top", "ok", "old", everything), ("-", "top", "err", "-", everything),
                 ("1", "bottom", "err", "-", dropped), ("1", "truncate", "err", "-", dropped),
                 # With the switch of the filter off, only some requests for older posts get it.
                 ("1", "top", "err", "bottom_only", everything), ("1", "bottom", "err", "bottom_only", dropped), ("1", "truncate", "err", "bottom_only", everything)]
        ran = rust([f"feed {sent} {row} {kind} {HISTORY}={m} {on}" for sent, kind, m, on, _ in table])
        need(ran == [t[-1] for t in table], f"posts after a failed history: {ran}")
        # A lookup that hides its error, and a runner that writes defaults after an error.
        need([rust([f"feed 1 {row} top {HISTORY}=err -"], n)[0] for n in (6, 4)] == [everything] * 2, "the edits do not bring the post back")
        print(f"ok    upstream's runner, with upstream's `enable` of the lookup and of the filter, in {len(table)} requests: if the served history fails, the post that the client listed is dropped, with its "
              "repost and its reply. After an empty history, or one without a response in the last ten minutes, all stay. So they do if the lookup or the runner is edited to hide the error")

        # 6. Edits.
        some = [c for c in cases if "=silent" not in c and "=panic" not in c][:EDIT_CASES] + [c for c in cases if "FollowedStarterPacksQueryHydrator=silent" in c]
        plain = dict(zip(cases, before_edits))
        for n in (*EDITS, 4):
            changed = sum(a != plain[c] for c, a in zip(some, rust(some, n)))
            need(changed, f"edit {n} does not show")
        print(f"ok    {len(EDITS) + 1} edits, of two `update`, three `hydrate` and the runner, change what compiled Rust gives")
        forged.result()
        print("ok    the kernel accepts that the published `hydrate` of FollowedUserIdsQueryHydrator parses to its tree, and rejects a forged proof about one without its flag")
    print(f"done in {time.monotonic() - start:.0f} s. Fields that no request here changes: {', '.join(sorted(quiet)) or 'none'}")


def compile_driver(pool, lib):
    """`compile_all` of RunnerComposition.py takes one module. This one stands for the imports of the driver."""
    imports = "".join(l + "\n" for l in DRIVER.splitlines() if l.startswith("import "))
    was = RunnerComposition.modules

    def modules():
        found = {}
        for top in re.findall(r"import (\S+)", imports):
            RunnerComposition.TOP = top
            found.update(was())
        return found

    RunnerComposition.modules = modules
    RunnerComposition.compile_all(pool, lib)


if __name__ == "__main__":
    main()
