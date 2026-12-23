#!/usr/bin/env python3
"""Check PostCache.lean and CacheProof/ against an upstream checkout.

    python3 -B checks/PostCache.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte. What the theorems take from the text around them must
   hold: which files write `in_network` and `following_replied_user_ids`, that serde keeps both, that the time to live has one
   use here, the published defaults, that only the writer and the reader make keys with `cached_posts_key`, that only Phoenix
   has the two, and which files read `in_network`. Each of a list of altered copies must be noticed. The altered texts of
   CacheProof/Edited.lean must be upstream with one edit each.
2. Upstream's writer, reader and in-network hydrator are compiled with stand-ins for the crates around them. For random cases
   the program runs `enable` and `side_effect` of the writer, stores what it sent, and then runs `enable` and `hydrate` of the
   reader for another query and `fetch` and `apply` of the hydrator. Encoding, compression, the blocking task and Redis may
   fail or never answer. Lean runs the parsed texts on the same cases. Commands, results, posts and errors must agree.
3. The same with edits of the texts. Compiled Rust must change, and Lean must follow it.
4. Two requests, one after the other, run inside X's own `execute_stages`, with upstream's ThunderSource, CachedPostsSource,
   FollowingRepliedUsersHydrator, InNetworkCandidateHydrator, cache reader and cache writer, and a Redis with a clock. Lean
   runs the two requests of `CacheProof.Example`. The stored entry, the second answer with its user ids and `in_network`, and
   whether there was a second write must agree. Rust programs that break the link must disagree with Lean.
5. Two functions that `CacheProof.eval` would read wrongly run in Rust, and the parser must refuse them.
6. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

This tests the reading of Rust and does not prove it. serde_json, zstd, Tokio, Redis, `cached_posts_key`, `is_prod`,
`CarouselScoring` and the types are stand-ins, and so are the other components of 4.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ReplyContext  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, LARGE, EDIT_CASES, WORKERS = 2400, 48, 500, 4
HOME = "home-mixer/"
WRITER = HOME + "side_effects/redis_post_candidate_cache_side_effect.rs"
READER = HOME + "query_hydrators/cached_posts_query_hydrator.rs"
MARKER = HOME + "candidate_hydrators/in_network_candidate_hydrator.rs"
FACES, THUNDER, CACHED = ReplyContext.READER, ReplyContext.THUNDER, ReplyContext.CACHED
CANDIDATE, PARAMS, PIPELINE, RUNNER = ReplyContext.CANDIDATE, ReplyContext.PARAMS, ReplyContext.PIPELINE, ReplyContext.RUNNER
MINE = "CacheProof/Source.lean"
# Name in Lean and in the driver, upstream file, how the item starts.
ITEMS = [
    ("ttl", WRITER, "pub(crate) const REDIS_TTL_SECONDS"),
    ("level", WRITER, "const ZSTD_COMPRESSION_LEVEL"),
    ("criticKey", WRITER, "pub(crate) fn cached_critic_key("),
    ("pack", WRITER, "pub(crate) fn pack_cached_critic_entry("),
    ("unpack", WRITER, "pub(crate) fn unpack_cached_critic_entry("),
    ("toCache", WRITER, "    pub(crate) fn get_candidates_to_cache<'a>("),
    ("write", WRITER, "    async fn side_effect("),
    ("threshold", READER, "const MIN_CACHED_POSTS_THRESHOLD"),
    ("patience", READER, "const REDIS_GET_TIMEOUT"),
    ("read", READER, "    async fn hydrate("),
    ("mark", MARKER, "    async fn fetch("),
    ("put", MARKER, "    fn apply("),
]
FILE_OF = {n: f for n, f, _ in ITEMS}
# Text that must be there once.
VISIBILITY, ANSWER = HOME + "candidate_hydrators/vf_candidate_hydrator.rs", HOME + "scored_posts_server.rs"
AROUND = {
    # What a stale `in_network` still decides after the read, and what of it the answer shows.
    VISIBILITY: ["            if candidate.in_network.unwrap_or(false) {\n                in_network_ids.push(candidate.tweet_id);\n            } else {\n                oon_ids.push(candidate.tweet_id);\n"],
    ANSWER: ["                in_network: candidate.in_network.unwrap_or(false),\n", "                following_replied_user_ids: candidate.following_replied_user_ids.clone(),\n"],
    # What JSON keeps of a candidate.
    CANDIDATE: ["#[derive(Clone, Debug, Default, Serialize, Deserialize)]\npub struct PostCandidate {\n",
                "    #[serde(default)]\n    pub following_replied_user_ids: Vec<u64>,\n",
                "    #[serde(skip_serializing_if = \"Option::is_none\")]\n    pub in_network: Option<bool>,\n",
                "    #[serde(default)]\n    pub carousel_only: bool,\n",
                "    #[serde(skip)]\n    pub ranker_vm_rank: Option<Arc<RankerVmRank>>,\n"],
    WRITER: ["        is_prod() && !query.has_cached_posts\n", "impl SideEffect<ScoredPostsQuery, PostCandidate> for RedisPostCandidateCacheSideEffect {\n"],
    READER: ["        query.has_cached_posts = hydrated.has_cached_posts;\n", "        query.cached_posts = hydrated.cached_posts;\n", "use tracing::warn;\n",
             "        query.params.get(EnableCachedPosts)\n            && !(query.params.get(SkipCachedPostsOnExplicitRefresh) && is_explicit_refresh(query))\n"],
    MARKER: ["        !query.has_cached_posts\n"],
    CACHED: ["        query.has_cached_posts\n", "        Ok(query.cached_posts.clone())\n"],
    PIPELINE: ["            Box::new(InNetworkCandidateHydrator),\n", "                Box::new(RedisPostCandidateCacheSideEffect::new(redis_client)),\n",
               "            Box::new(CachedPostsQueryHydrator {\n"],
    RUNNER: ["        non_selected_candidates.extend(truncated_candidates);\n", "            selected_candidates: final_candidates.clone(),\n", "        self.finalize(&hydrated_query, &mut final_candidates);\n"],
}
DEFAULTS = {"EnableCachedCritic": ("bool", "false"), "EnableCachedPosts": ("bool", "true"), "SkipCachedPostsOnExplicitRefresh": ("bool", "false"),
            "RescoreCachedPostsAlways": ("bool", "false"), "MaxPostsToCache": ("usize", "750"), "VideoCarouselExtraCandidates": ("usize", "30"),
            "EnableFollowingRepliedUsersFacepile": ("bool", "false")}
# The only files of home-mixer that write the two fields of a candidate, outside tests.
WRITES = {"in_network": {MARKER}, "following_replied_user_ids": {FACES}}
# A source of the reverse chronological pipeline makes candidates with `in_network`. Phoenix does not have it.
MAKES = {"in_network": {MARKER, HOME + "sources/following_night_owl_source.rs"}, "following_replied_user_ids": {FACES}}
# The only files outside tests that call `cached_posts_key`, and the only ones that make the two components.
TESTS = HOME + "candidate_pipeline/performance_tests.rs"
KEYED = {READER, WRITER}
MADE = {r"RedisPostCandidateCacheSideEffect::new\(": {PIPELINE}, r"Box::new\(CachedPostsQueryHydrator\b": {PIPELINE}}
# The files that read `in_network` of a candidate, by what they do. notes/PostCache.md repeats this list.
READS = {HOME + f"{folder}/{name}.rs" for folder, names in {
    "candidate_hydrators": "in_network_candidate_hydrator vf_candidate_hydrator tweet_type_metrics_hydrator",
    "filters": "new_user_min_engagement_filter new_user_soft_nsfw_filter non_nsfw_consumer_soft_nsfw_filter oon_nsfw_simclusters_filter oon_retweet_reply_filter previously_seen_posts_filter",
    "scorers": "value_model vm_ranker_request",
    "side_effects": "author_served_metrics_side_effect phoenix_experiments_side_effect reranking_kafka_side_effect response_diversity_stats_side_effect retrieval_candidates_kafka_side_effect",
    "sources": "reverse_chron_posts_source"}.items() for name in names.split()} | {ANSWER}
# Edits that Rust and Lean both run: item, old text, new text. The first nine are the texts of CacheProof/Edited.lean.
CUT = "        all_candidates.truncate(query.params.get(MaxPostsToCache));\n"
JOIN = "        all_candidates.extend(carousel_only);\n"
BLOCK = CUT + """        let scoring = CarouselScoring::from_query(query);
        carousel_only.sort_by(|a, b| scoring.rank(a, b));
        carousel_only.truncate(query.params.get(VideoCarouselExtraCandidates));
""" + JOIN
COUNT = "        let has_cached_posts = cached_posts\n            .iter()\n"
EDITS = {
    "anyScore": ("toCache", "|s| s > 0.0", "|s| true"),
    "pickedOnly": ("toCache", "                .chain(non_selected.iter())\n", ""),
    "lowest": ("toCache", "            b.weighted_score\n                .unwrap()\n                .partial_cmp(&a.weighted_score.unwrap())",
               "            a.weighted_score\n                .unwrap()\n                .partial_cmp(&b.weighted_score.unwrap())"),
    "oneLimit": ("toCache", BLOCK, BLOCK.replace(CUT, "") + CUT),
    "ownOnly": ("mark", "candidate.author_id == query.user_id || followed_ids.contains(&candidate.author_id)", "candidate.author_id == query.user_id"),
    "othersMarked": ("put", "Some(in_network)", "Some(!in_network)"),
    "carouselToo": ("read", COUNT + "            .filter(|post| !post.carousel_only)\n", COUNT),
    "clearsOthers": ("read", "        if rescore {\n", "        if !rescore {\n"),
    "lateWrite": ("write", "compressed_payload, REDIS_TTL_SECONDS)", "compressed_payload, 3600)"),
    "a minute": ("ttl", "= 180;", "= 60;"),
    "499 posts": ("threshold", "= 500;", "= 499;"),
    "another timeout": ("patience", "from_millis(300)", "from_millis(200)"),
    "another key for the critic": ("criticKey", "critic-inputs_{", "critic_{"),
    "a blob without its request": ("pack", "    out.extend_from_slice(&prediction_id.to_le_bytes());\n", ""),
    "no blob of eight bytes less": ("unpack", "raw.len() <= 8", "raw.len() <= 9"),
    "the reader with two flags swapped": ("read", "            query.in_network_only,\n            query.exclude_videos,\n", "            query.exclude_videos,\n            query.in_network_only,\n"),
    "any blob": ("read", "if blob_pid == expected_pid =>", "if true =>"),
    "the critic with rescored posts": ("read", "query.params.get(EnableCachedCritic) && !rescore", "query.params.get(EnableCachedCritic)"),
}
NINE = list(EDITS)[:9]


def fail(text):
    raise SystemExit(f"PostCache: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def upstream(files):
    return {name: ServerPath.grab(files[file], start, file).rstrip("\n") for name, file, start in ITEMS}


def items_of(file):
    text = (ROOT / file).read_bytes().decode()
    return dict(re.findall(r'^cache_item (\w+) r##"(.*?)"##$', text, re.M | re.S))


def problems(files, have):
    """What is not as the theorems take it."""
    bad = []
    if list(have) != [n for n, _, _ in ITEMS]:
        bad.append(f"{MINE} holds {list(have)}")
    for name, file, start in ITEMS:
        if files[file].count(start) != 1:
            bad.append(f"{file}: {start!r} is not there once")
        elif ServerPath.grab(files[file], start, file).rstrip("\n") != have[name]:
            bad.append(f"{name} differs from {file}")
    bad += [f"{f}: {part!r} is not there once" for f, parts in AROUND.items() for part in parts if files[f].count(part) != 1]
    for name, (ty, value) in DEFAULTS.items():
        if not re.search(rf'param!\(\s*{name},\s*{ty},\s*"[a-z_]+",\s*{value}\s*\);', files[PARAMS]):
            bad.append(f"the default of {name} is not {value}")
    for field, writers in WRITES.items():
        found = {f for f, t in files.items() if f.startswith(HOME) and re.search(rf"\.{field}\s*(=[^=]|\.(push|extend|insert|clear|retain|take|replace|get_or_insert))", ReplyContext.untested(t))}
        if found != writers:
            bad.append(f"{field} is written by {sorted(found)}")
    where = lambda pattern: {f for f, t in files.items() if f != TESTS and re.search(pattern, ReplyContext.untested(t))}
    for pattern, there in {r"\bcached_posts_key\b": KEYED, r"\.in_network\b": READS, **MADE}.items():
        if where(pattern) != there:
            bad.append(f"{pattern} is in {sorted(where(pattern))}")
    if "FollowingNightOwlSource" in files[PIPELINE]:
        bad.append("Phoenix has FollowingNightOwlSource")
    for f, t in files.items():
        for m in re.finditer(r"\bPostCandidate \{([^{}]*)\}", ReplyContext.untested(t)):
            for field in WRITES:
                if re.search(rf"\b{field}\b", m[1]) and f not in MAKES[field] and "pub struct" not in t[max(0, m.start() - 12):m.start()]:
                    bad.append(f"{f} makes a candidate with {field}")
    return bad


def altered(files, have):
    copies = [(file, start, start.replace("fn ", "fn  ").replace("const ", "const  ")) for _, file, start in ITEMS]
    copies += [(FILE_OF[item], old, new) for item, old, new in EDITS.values()]
    copies += [(file, part, part[:-2] + "x" + part[-1]) for file, parts in AROUND.items() for part in parts]
    copies += [(PARAMS, f'"rust_home_mixer_{name}",\n    {old}', f'"rust_home_mixer_{name}",\n    {new}') for name, old, new in (
        ("enable_cached_posts", "true", "false"), ("max_posts_to_cache", "750", "400"), ("rescore_cached_posts_always", "false", "true"), ("enable_cached_critic", "false", "true"))]
    copies += [(ReplyContext.SCORED, "        let posts = ", "        candidate.in_network = None;\n        let posts = "),
               (ReplyContext.SCORED, "        let posts = ", "        let made = PostCandidate { in_network: Some(true), ..Default::default() };\n        let posts = "),
               (ReplyContext.SCORED, "        let posts = ", "        let key = cached_posts_key(1, &[], false, false);\n        let posts = "),
               (ReplyContext.SCORED, "        let posts = ", "        let writer = RedisPostCandidateCacheSideEffect::new(redis);\n        let posts = "),
               (THUNDER, "        !query.has_cached_posts\n", "        !query.has_cached_posts && candidate.in_network.is_none()\n")]
    for file, old, new in copies:
        ServerPath.once(files[file], old, file)
        need(problems({**files, file: files[file].replace(old, new)}, have), f"nothing notices {new!r} in {file}")
    return len(copies)


# --- Rust ---------------------------------------------------------------------------

TYPES = r"""
#[derive(Clone, Default, Debug, PartialEq)] pub struct Bytes(pub Vec<u8>);
impl Bytes { pub fn copy_from_slice(x: &[u8]) -> Self { Self(x.to_vec()) } } impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
#[derive(Clone, Debug)] pub struct RankerVmRank { pub critic_cache_blob: Bytes }
"""
CACHE = r"""
#[path = "@RUNNER@"] pub mod candidate_pipeline;
#[path = "@UP@filter.rs"] pub mod filter;
#[path = "@UP@hydrator.rs"] pub mod hydrator;
#[path = "@UP@pipeline_summary.rs"] pub mod pipeline_summary;
#[path = "@UP@query_hydrator.rs"] pub mod query_hydrator;
#[path = "@UP@scorer.rs"] pub mod scorer;
#[path = "@UP@selector.rs"] pub mod selector;
#[path = "@UP@side_effect.rs"] pub mod side_effect;
#[path = "@UP@source.rs"] pub mod source;
#[path = "@UP@util.rs"] pub mod util;
pub const SPAN_LEVEL: tracing::Level = tracing::Level::INFO;
use candidate_pipeline::*; use filter::*; use hydrator::*; use query_hydrator::*; use scorer::*; use selector::*; use side_effect::*; use source::*;
use std::cell::{Cell, RefCell}; use std::collections::HashMap;
type Q = ScoredPostsQuery; type C = PostCandidate;
static NONE: xai_feature_switches::Params = xai_feature_switches::Params;
impl PipelineQuery for Q { fn params(&self) -> &xai_feature_switches::Params { &NONE } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
thread_local! { static MODES: Cell<[i128; 5]> = const { Cell::new([0; 5]) }; static PROD: Cell<bool> = const { Cell::new(true) }; static SENT: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
  static STORE: RefCell<HashMap<String, (Vec<u8>, u64)>> = RefCell::new(HashMap::new()); static NOW: Cell<u64> = const { Cell::new(0) }; }
fn mode(i: usize) -> i128 { MODES.get()[i] }
pub fn is_prod() -> bool { PROD.get() }
/// A text for bytes: their number and a digest.
fn digest(b: &[u8]) -> String { format!("{}:{}", b.len(), b.iter().fold(7u64, |h, x| (h * 31 + *x as u64) % 1000003)) }
pub mod serde_json { use super::*;
  fn o<T: std::fmt::Display>(x: Option<T>) -> String { x.map_or("-".into(), |x| x.to_string()) }
  /// The fields that this check has, apart from the one with `#[serde(skip)]`.
  pub fn text(c: &C) -> String { format!("{} {} {} {} {} {} {} {}", c.tweet_id, c.author_id, o(c.in_reply_to_tweet_id), o(c.weighted_score), c.carousel_only as u8, o(c.prediction_request_id), o(c.in_network.map(|b| b as u8)),
    c.following_replied_user_ids.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")) }
  pub fn to_vec(cs: &Vec<&C>) -> Result<Vec<u8>, String> { if mode(0) == 1 { return Err("json".into()) } Ok(cs.iter().map(|c| text(c) + ";").collect::<String>().into_bytes()) }
  pub fn from_slice(b: &[u8]) -> Result<Vec<C>, String> { let s = String::from_utf8(b.to_vec()).map_err(|_| "json")?;
    s.split_terminator(';').map(|t| { let v: Vec<&str> = t.split(' ').collect(); if v.len() != 8 { return Err("json".to_string()) }
      let n = |i: usize| -> Option<u64> { (v[i] != "-").then(|| v[i].parse().unwrap()) };
      Ok(C { tweet_id: n(0).unwrap(), author_id: n(1).unwrap(), in_reply_to_tweet_id: n(2), weighted_score: (v[3] != "-").then(|| v[3].parse().unwrap()), carousel_only: v[4] == "1", prediction_request_id: n(5), in_network: n(6).map(|x| x == 1),
        following_replied_user_ids: v[7].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect(), ..Default::default() }) }).collect() } }
pub mod zstd { use super::*;
  pub fn encode_all(b: &[u8], _: i32) -> Result<Vec<u8>, String> { if mode(0) == 3 { return Err("zstd".into()) } Ok([&[90], b].concat()) }
  pub fn decode_all(b: &[u8]) -> Result<Vec<u8>, String> { if b[0] == 90 { Ok(b[1..].to_vec()) } else { Err("zstd".into()) } } }
pub mod redis_client { use super::*;
  /// Not in the release. This one shows all four values.
  pub fn cached_posts_key(user: u64, topics: &[i64], flag: bool, no_videos: bool) -> String { format!("{user}/{}/{flag}/{no_videos}", topics.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")) }
  pub trait RedisClient: Send + Sync { fn get(&self, k: String) -> Boxed<Result<Vec<u8>, String>>; fn set_ex(&self, k: String, v: Vec<u8>, ttl: u64) -> Boxed<Result<(), String>>; fn del(&self, k: String) -> Boxed<Result<(), String>>; }
  /// Whether this command is about the critic. `MODES` has one mode for it and one for the posts.
  fn critic(k: &str) -> usize { k.starts_with("critic") as usize }
  fn ends<T: Send + 'static>(m: i128, x: T) -> Boxed<Result<T, String>> { Box::pin(async move { match m { 1 => Err("redis".into()), 2 => { Never.await; unreachable!() } _ => Ok(x) } }) }
  pub struct Redis;
  impl RedisClient for Redis {
    fn get(&self, k: String) -> Boxed<Result<Vec<u8>, String>> { SENT.with(|s| s.borrow_mut().push(format!("GET {k}"))); let m = mode(3 + critic(&k));
      let there = STORE.with(|s| s.borrow().get(&k).filter(|x| NOW.get() < x.1).map_or(vec![], |x| x.0.clone()));
      ends(m, match m { 3 => vec![], 4 => vec![1, 2, 3], 5 => vec![90, 65], _ => there }) }
    fn set_ex(&self, k: String, v: Vec<u8>, ttl: u64) -> Boxed<Result<(), String>> { SENT.with(|s| s.borrow_mut().push(format!("SET {k} {} {ttl}", digest(&v)))); let m = mode(1 + critic(&k));
      STORE.with(|s| s.borrow_mut().insert(k, (v, NOW.get() + ttl * 1000))); ends(m, ()) }
    fn del(&self, k: String) -> Boxed<Result<(), String>> { SENT.with(|s| s.borrow_mut().push(format!("DEL {k}"))); let m = mode(1 + critic(&k)); STORE.with(|s| s.borrow_mut().remove(&k)); ends(m, ()) } } }
pub fn blocked() -> bool { mode(0) == 2 }
pub fn record_ranker_vm_rank(_: &str) {}
#[derive(PartialEq)] pub enum RequestContext { PullToRefresh, ManualRefresh, Other }
impl RequestContext { pub fn parse(s: &str) -> Self { match s { "ptr" => Self::PullToRefresh, "manual" => Self::ManualRefresh, _ => Self::Other } } }
/// The published one ranks by many scores. All that matters here is that it is an order with ties.
pub struct CarouselScoring; impl CarouselScoring { pub fn from_query(_: &Q) -> Self { Self } pub fn rank(&self, a: &C, b: &C) -> std::cmp::Ordering { (b.tweet_id % 7).cmp(&(a.tweet_id % 7)) } }
pub mod writer { use super::*; use super::params::*; use super::redis_client::RedisClient; use tonic::async_trait; use std::sync::Arc;
@WRITER@
}
pub mod cache_reader { use super::*; use super::params::*; use super::redis_client::RedisClient; use super::writer::{cached_critic_key, unpack_cached_critic_entry}; use tonic::async_trait; use tracing::warn; use std::sync::Arc; use std::time::{Duration, Instant};
@CACHE_READER@
}
pub mod marker { use super::*; use tonic::async_trait; use std::collections::HashSet as FxHashSet;
@MARKER@
}
pub mod cached { use super::*; use tonic::async_trait;
@CACHED@
}
struct In(std::vec::IntoIter<i128>);
impl In { fn n(&mut self) -> i128 { self.0.next().unwrap() } fn b(&mut self) -> bool { self.n() == 1 } fn o(&mut self) -> Option<i128> { let b = self.b(); let x = self.n(); b.then_some(x) }
  fn l<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> { let n = self.n(); (0..n).map(|_| f(self)).collect() }
  fn post(&mut self) -> C { C { tweet_id: self.n() as u64, author_id: self.n() as u64, weighted_score: match self.n() { 0 => { self.n(); None } 1 => { self.n(); Some(f64::NAN) } 2 => { self.n(); Some(f64::INFINITY) } 3 => { self.n(); Some(f64::NEG_INFINITY) } _ => Some(self.n() as f64) },
      carousel_only: self.b(), prediction_request_id: self.o().map(|x| x as u64), ranker_vm_rank: self.b().then(|| ()).map(|_| Arc::new(RankerVmRank { critic_cache_blob: Bytes(self.l(|i| i.n() as u8)) })).or_else(|| { self.l(|i| i.n()); None }),
      in_network: self.o().map(|x| x == 1), following_replied_user_ids: self.l(|i| i.n() as u64), ..Default::default() } }
  fn query(&mut self) -> Q { let mut q = Q { user_id: self.n() as u64, topic_ids: self.l(|i| i.n() as i64), in_network_only: self.b(), exclude_videos: self.b(), has_cached_posts: self.b(), prediction_id: self.n() as u64, ..Default::default() };
    q.params.cap = self.n() as usize; q.params.extras = self.n() as usize; q.params.critic = self.b(); q.params.rescore = self.b(); q.params.cached = self.b(); q.params.skip = self.b();
    q.request_context = ["ptr", "manual", "other"][self.n() as usize].into(); q.user_features.followed_user_ids = self.l(|i| i.n() as i64); q } }
fn sent() -> String { SENT.with(|s| s.borrow_mut().drain(..).collect::<Vec<_>>().join(", ")) }
fn posts(cs: &[C]) -> String { cs.iter().map(|c| serde_json::text(c) + ";").collect() }
fn body_case(i: &mut In) -> String {
  PROD.set(i.b()); let (q, r) = (i.query(), i.query()); let (a, b) = (i.l(|i| i.post()), i.l(|i| i.post())); MODES.set([i.n(), i.n(), i.n(), i.n(), i.n()]); tokio::DIES.set(MODES.get()[0] == 2);
  STORE.with(|s| s.borrow_mut().clear()); NOW.set(0);
  let w = writer::RedisPostCandidateCacheSideEffect::new(Arc::new(redis_client::Redis)); let qa = Arc::new(q.clone());
  let mut out = format!("{} ", w.enable(qa.clone()));
  let done = tokio::once(w.side_effect(Arc::new(SideEffectInput { query: qa, selected_candidates: a.clone(), non_selected_candidates: b.clone() })));
  out += &format!("{} [{}]", match done { None => "never".into(), Some(Ok(())) => "ok".into(), Some(Err(e)) => format!("error {e}") }, sent());
  let c = cache_reader::CachedPostsQueryHydrator { redis_client: Arc::new(redis_client::Redis) };
  out += &format!(" | {} ", c.enable(&r));
  out += &match tokio::once(c.hydrate(&r)) { None => "never".into(), Some(Err(e)) => format!("error {e}"),
    Some(Ok(x)) => format!("{} {} {} {}", x.has_cached_posts, x.rescore_cached_posts, x.cached_critic_blob.map_or("-".into(), |b| digest(&b.0)), posts(&x.cached_posts)) };
  out += &format!(" [{}]", sent());
  let h = marker::InNetworkCandidateHydrator; let mut all = [a, b].concat();
  let bs = tokio::once(h.fetch(&r, &all)).unwrap().unwrap(); h.apply(&r, &mut all, bs.clone());
  out + &format!(" | {} {:?} {}", TwoPhaseHydrator::enable(&h, &q), bs, posts(&all)) }

// Two requests in X's runner, as `CacheProof.Example` has them.
struct Lists(Vec<i64>);
#[tonic::async_trait] impl QueryHydrator<Q> for Lists { async fn hydrate(&self, _: &Q) -> Result<Q, String> { let mut q = Q::default(); q.user_features.followed_user_ids = self.0.clone(); Ok(q) }
  fn update(&self, q: &mut Q, h: Q) { q.user_features.followed_user_ids = h.user_features.followed_user_ids; } }
struct Rest(u64);
#[tonic::async_trait] impl Source<Q, C> for Rest { fn enable(&self, q: &Q) -> bool { !q.has_cached_posts }
  async fn source(&self, _: &Q) -> Result<Vec<C>, String> { Ok((1..=self.0).filter(|n| ![1, 2, 38, 45].contains(n)).map(|n| C { tweet_id: n, author_id: 11, ..Default::default() }).collect()) } }
struct Score(bool, u64);
#[tonic::async_trait] impl Scorer<Q, C> for Score {
  async fn score(&self, _: &Q, cs: &[C]) -> Vec<Result<C, String>> { cs.iter().map(|c| Ok(C { weighted_score: Some(if !self.0 { 1.0 } else if c.tweet_id == self.1 { 0.0 } else { 2000.0 - c.tweet_id as f64 }), ..c.clone() })).collect() }
  fn update(&self, c: &mut C, s: C) { c.weighted_score = s.weighted_score; } }
struct Take(bool);
impl Selector<Q, C> for Take { fn score(&self, _: &C) -> f64 { 0.0 }
  fn select(&self, _: &Q, cs: Vec<C>) -> SelectResult<C> { let (selected, non_selected) = cs.into_iter().partition(|c| if self.0 { c.tweet_id <= 40 } else { [1, 2, 38, 45].contains(&c.tweet_id) }); SelectResult { selected, non_selected } } }
struct Pipe { query: Vec<Box<dyn QueryHydrator<Q>>>, sources: Vec<Box<dyn Source<Q, C>>>, early: Vec<Box<dyn Hydrator<Q, C>>>, scorers: Vec<Box<dyn Scorer<Q, C>>>, selector: Take, late: Vec<Box<dyn Hydrator<Q, C>>>, effects: Arc<Vec<Box<dyn SideEffect<Q, C>>>> }
impl CandidatePipeline<Q, C> for Pipe {
  fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &self.query } fn sources(&self) -> &[Box<dyn Source<Q, C>>] { &self.sources }
  fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.early } fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { &[] }
  fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { &self.scorers } fn selector(&self) -> &dyn Selector<Q, C> { &self.selector }
  fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.late } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { &[] }
  fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { self.effects.clone() } fn result_size(&self) -> usize { 35 } }
/// `pack` of `CacheProof.Example`.
fn pack(cs: &[C]) -> String { cs.iter().map(|c| format!("{} {} {} {} {} {}{} ", c.tweet_id, c.author_id, c.in_reply_to_tweet_id.map_or(0, |x| x + 1), c.carousel_only as u8, c.in_network.map_or(0, |b| b as u8 + 1), c.following_replied_user_ids.len(),
  c.following_replied_user_ids.iter().map(|x| format!(" {x}")).collect::<String>())).collect() }
fn pair_case(i: &mut In) -> String {
  let (roots, zero, faces) = (i.n() as u64, i.n() as u64, i.b()); let people = [i.o().map(|x| x as i64), i.o().map(|x| x as i64)]; let lists: [Vec<i64>; 2] = [i.l(|i| i.n() as i64), i.l(|i| i.n() as i64)];
  let (delay, wait) = (i.n() as u64, i.n() as u64);
  PROD.set(true); MODES.set([0; 5]); tokio::DIES.set(false); STORE.with(|s| s.borrow_mut().clear()); NOW.set(5); let mut out = String::new();
  for k in 0..2 { let first = k == 0;
    let l = |post_id, author_id, re: Option<i64>| LightPost { post_id, author_id, in_reply_to_post_id: re, conversation_id: re, ..Default::default() };
    let remote = Remote { how: 0, posts: vec![l(1, 10, None), l(2, 11, None), l(38, 11, None), l(45, 11, None), l(1001, 20, Some(1)), l(1002, 21, Some(38)), l(1003, 22, Some(45))] };
    let thunder = thunder::ThunderSource { thunder_client: Arc::new(ThunderClient(Some(Channel(remote)))), thunder_capi_client: None };
    let mut q = Q { user_id: 5, ..Default::default() }; q.params = params::Params { switch: faces, min: 1, max: 2, cap: 750, extras: 30, cached: true, ..Default::default() }; q.user_features.follower_count = people[k];
    let redis = Arc::new(redis_client::Redis);
    let p = Pipe { query: vec![Box::new(cache_reader::CachedPostsQueryHydrator { redis_client: redis.clone() }), Box::new(Lists(lists[k].clone()))], sources: vec![Box::new(thunder), Box::new(Rest(roots)), Box::new(cached::CachedPostsSource)],
      early: vec![Box::new(marker::InNetworkCandidateHydrator)], scorers: vec![Box::new(Score(first, zero))], selector: Take(first), late: vec![Box::new(reader::FollowingRepliedUsersHydrator)], effects: Arc::new(vec![Box::new(writer::RedisPostCandidateCacheSideEffect::new(redis))]) };
    let r = tokio::once(p.execute_stages(q)).unwrap(); out += &format!("{} ", r.query.has_cached_posts);
    SENT.with(|s| s.borrow_mut().clear());
    // The answer is there. The write lands `delay` ms later, and the next request asks `wait` ms after that.
    NOW.set(NOW.get() + if first { delay } else { 0 }); for t in tokio::SPAWNED.take() { tokio::once(t).unwrap(); }
    let wrote = SENT.with(|s| s.borrow_mut().drain(..).filter(|x| x.starts_with("SET")).count());
    if first { STORE.with(|s| for (k, (v, _)) in s.borrow().iter() { out += &format!("{k} {}| ", pack(&serde_json::from_slice(&zstd::decode_all(v).unwrap()).unwrap())); }); }
      else { out += &r.selected_candidates.iter().map(|c| format!("{} {:?} {:?}, ", c.tweet_id, c.following_replied_user_ids, c.in_network)).collect::<String>(); }
    out += &format!("{wrote} "); NOW.set(NOW.get() + wait); }
  out }
fn main() { std::panic::set_hook(Box::new(|_| {}));
  for line in std::io::stdin().lines() { let line = line.unwrap(); let mut i = In(line.split(' ').map(|x| x.parse().unwrap()).collect::<Vec<i128>>().into_iter());
    let pair = i.b(); println!("{}", if pair { pair_case(&mut i) } else { body_case(&mut i) }); } }
"""
# Tokio, as far as the two files need it.
TOKIO = r"""
pub mod time { use std::{future::Future, pin::Pin, task::{Context, Poll}};
  pub struct Elapsed; pub struct Timeout<F>(Pin<Box<F>>);
  /// A future that waits does not get ready in this program, so the time is over at once.
  impl<F: Future> Future for Timeout<F> { type Output = Result<F::Output, Elapsed>; fn poll(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Self::Output> { Poll::Ready(match self.get_mut().0.as_mut().poll(cx) { Poll::Ready(x) => Ok(x), _ => Err(Elapsed) }) } }
  pub fn timeout<F: Future>(_: std::time::Duration, f: F) -> Timeout<F> { Timeout(Box::pin(f)) } }
/// Polls both, the first one first.
pub struct Both<A: Future, B: Future>(pub Pin<Box<A>>, pub Pin<Box<B>>, pub Option<A::Output>, pub Option<B::Output>);
impl<A: Future, B: Future> Unpin for Both<A, B> {}
impl<A: Future, B: Future> Future for Both<A, B> { type Output = (A::Output, B::Output); fn poll(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Self::Output> { let me = self.get_mut();
  if me.2.is_none() { if let Poll::Ready(x) = me.0.as_mut().poll(cx) { me.2 = Some(x) } } if me.3.is_none() { if let Poll::Ready(x) = me.1.as_mut().poll(cx) { me.3 = Some(x) } }
  if me.2.is_some() && me.3.is_some() { Poll::Ready((me.2.take().unwrap(), me.3.take().unwrap())) } else { Poll::Pending } } }
#[macro_export] macro_rules! join_ { ($a:expr, $b:expr) => { tokio::Both(Box::pin($a), Box::pin($b), None, None).await }; }
pub use join_ as join; pub use warn_ as debug;
thread_local! { pub static DIES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
pub async fn block<T>(f: impl FnOnce() -> T) -> Result<T, String> { if DIES.get() { Err("JoinError".into()) } else { Ok(f()) } }
"""


def body(text):
    """A file without its imports and tests."""
    return re.sub(r"^use [^;]*;\n", "", ReplyContext.untested(text), flags=re.M | re.S) + "\n"


def program(up, runner, files):
    """X's crate, the six published components and the types of `ReplyContext.RUST` with some more fields."""
    swap, between = ServerPath.swap, ReplyContext.between
    rust = ReplyContext.RUST.replace("@FIELD@", ReplyContext.NAMED[ReplyContext.QUERY][0] + """
pub cached_posts: Vec<PostCandidate>, pub rescore_cached_posts: bool, pub cached_critic_blob: Option<Bytes>, pub topic_ids: Vec<i64>, pub exclude_videos: bool, pub prediction_id: u64, pub request_context: String,""")
    rust = swap(rust.replace("@CELL@", ReplyContext.cell_text(files)), "#[derive(Clone, Default, Debug)] pub struct PostCandidate { ", TYPES + "#[derive(Clone, Default, Debug)] pub struct PostCandidate { pub weighted_score: Option<f64>, pub carousel_only: bool, pub prediction_request_id: Option<u64>, pub ranker_vm_rank: Option<Arc<RankerVmRank>>, pub in_network: Option<bool>, ")
    rust = swap(rust, "add(r.user_id as i128);", "if true { return Ok(Posts { posts: self.posts }) } add(r.user_id as i128);")
    rust = swap(rust, "pub struct Params { ", "pub struct Params { pub cap: usize, pub extras: usize, pub critic: bool, pub rescore: bool, pub cached: bool, pub skip: bool, ")
    rust = swap(rust, "  param!(ThunderMaxResults,", "  param!(MaxPostsToCache, usize, |p| p.cap); param!(VideoCarouselExtraCandidates, usize, |p| p.extras); param!(EnableCachedCritic, bool, |p| p.critic); param!(RescoreCachedPostsAlways, bool, |p| p.rescore);\n"
                "  param!(EnableCachedPosts, bool, |p| p.cached); param!(SkipCachedPostsOnExplicitRefresh, bool, |p| p.skip);\n  param!(ThunderMaxResults,")
    head = rust[:ServerPath.once(rust, "pub trait Source<Q, C> {", "RUST")] + between(rust, "use cell::*;", "fn now<T>")
    head = head.replace("use super::params::*;", "use super::params::*; use tonic::async_trait;")
    out = head + CACHE
    for name, file in (("@THUNDER@", THUNDER), ("@READER@", FACES), ("@WRITER@", WRITER), ("@CACHE_READER@", READER), ("@MARKER@", MARKER), ("@CACHED@", CACHED)):
        out = out.replace(name, body(files[file]))
    return out.replace("@RUNNER@", runner.as_posix()).replace("@UP@", (up / "candidate-pipeline").as_posix() + "/")


def stubs(tmp):
    """The stand-ins of checks/StageRunner.py and `TOKIO`."""
    old = StageRunner.STUBS
    try:
        StageRunner.STUBS = ServerPath.swap(old, "pub mod task { pub use super::JoinSet; }", "pub mod task { pub use super::JoinSet; pub use super::block as spawn_blocking; }") + TOKIO
        return StageRunner.build_stubs(tmp)
    finally:
        StageRunner.STUBS = old


def build(up, base, out, files):
    out.mkdir()
    path = out / "candidate_pipeline.rs"
    path.write_bytes(files[RUNNER].encode())
    (out / "main.rs").write_text(program(up, path, files))
    externs = [x for c in StageRunner.CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]
    RunnerComposition.run(["rustc", "--edition", "2024", "-Awarnings", "-L", base, *externs, "-o", "main", "main.rs"], out)
    return out / "main"


# Programs that are not the release's, for the two requests in the runner.
LINKS = {
    "posts over the limit are lost": (RUNNER, AROUND[RUNNER][0], ""),
    "the marker is computed again": (MARKER, AROUND[MARKER][0], "        true\n"),
    "a cached request writes too": (WRITER, "is_prod() && !query.has_cached_posts", "is_prod()"),
    "an entry lives for ten minutes": (WRITER, "= 180;", "= 600;"),
    "the side effect gets the posts before the late hydrators": (RUNNER, None, None),
    "Thunder runs with cached posts": (THUNDER, "        !query.has_cached_posts\n", "        true\n"),
}
EARLY = [("        let post_selection_hydrated_candidates = self\n", "        let early: Vec<C> = selected_candidates.clone();\n        let post_selection_hydrated_candidates = self\n"),
         ("            selected_candidates: final_candidates.clone(),\n", "            selected_candidates: early,\n")]


def relinked(files, name):
    file, old, new = LINKS[name]
    text = StageRunner.edited(files[file], EARLY if old is None else [(old, new)])
    return {**files, file: text}


# --- Lean ---------------------------------------------------------------------------

DRIVER = "import CacheProof.Write\nopen CacheProof Bridge XFilters\nopen NetworkProof (KeyOf)\n" + ReplyContext.READ + r"""
structure P where
  id : Nat
  author : Nat
  score : Option F64
  only : Bool
  pid : Option Nat
  blob : Option Bytes
  net : Option Bool
  faces : List Nat

def post : R P := do
  let (id, author, kind, x) := (← n, ← n, ← n, ← n)
  let score := match kind with | 0 => none | 1 => some .nan | 2 => some .pinf | 3 => some .ninf | _ => some (.fin x)
  let (only, pid, has) := (← b, ← o, ← b)
  let blob ← l n
  let (net, faces) := (← o, ← l n)
  return ⟨id.toNat, author.toNat, score, only, pid.map (·.toNat), if has then some (blob.map (·.toNat)) else none, net.map (· == 1), faces.map (·.toNat)⟩

structure Switches where
  cached : Bool
  on : Bool
  skip : Bool
  context : Int

def query : R (Asked × Switches) := do
  let (user, topics, flag, noVideos, cached, prediction) := (← n, ← l n, ← b, ← b, ← b, ← n)
  let (cap, extras, critic, rescore, on, skip, context) := (← n, ← n, ← b, ← b, ← b, ← b, ← n)
  return ({ user := user.toNat, topics, flag, noVideos, prediction := prediction.toNat, followed := ← l n, cap := cap.toNat, extras := extras.toNat, critic, rescore }, ⟨cached, on, skip, context⟩)

def view : View P := { author := P.author, score := P.score, only := P.only, prediction := P.pid, blob := P.blob, unscored := fun c => { c with score := none }, mark := fun c b => { c with net := some b } }

def commas (xs : List String) : String := ",".intercalate xs
def opt {α : Type} [ToString α] : Option α → String | some x => toString x | none => "-"
def scoreText : F64 → String | .nan => "NaN" | .pinf => "inf" | .ninf => "-inf" | .fin r => toString r.num
def bit (b : Bool) : Nat := if b then 1 else 0
def text (c : P) : String := s!"{c.id} {c.author} - {opt (c.score.map scoreText)} {bit c.only} {opt c.pid} {opt (c.net.map bit)} {commas (c.faces.map toString)}"
def posts (cs : List P) : String := String.join (cs.map fun c => text c ++ ";")
def raw (s : String) : Bytes := s.toList.map Char.toNat
def parseScore (s : String) : F64 := match s with | "NaN" => .nan | "inf" => .pinf | "-inf" => .ninf | s => .fin s.toInt!
def parse (b : Bytes) : Except String (List P) :=
  let s := String.ofList (b.map Char.ofNat)
  ((s.splitOn ";").filter (· ≠ "")).mapM fun t => match t.splitOn " " with
    | [id, author, _, score, only, pid, net, faces] =>
      let n := fun (s : String) => if s = "-" then none else some s
      .ok ⟨id.toNat!, author.toNat!, (n score).map parseScore, only == "1", (n pid).map String.toNat!, none, (n net).map (· == "1"), ((faces.splitOn ",").filter (· ≠ "")).map String.toNat!⟩
    | _ => .error "json"
def digest (b : Bytes) : String := s!"{b.length}:{b.foldl (fun h x => (h * 31 + x) % 1000003) 7}"
def keyText (k : KeyOf) : String := s!"{k.user}/{commas (k.topics.map toString)}/{k.flag}/{k.noVideos}"
def critic (k : String) : Bool := k.startsWith "critic"

/-- The texts, by the names of the items. -/
abbrev Texts := String → Rs
def published : Texts
  | "ttl" => Src.ttl | "level" => Src.level | "criticKey" => Src.criticKey | "pack" => Src.pack | "unpack" => Src.unpack | "toCache" => Src.toCache | "write" => Src.write
  | "threshold" => Src.threshold | "patience" => Src.patience | "read" => Src.read | "mark" => Src.mark | _ => Src.put

/-- `world`, which is `World.full`, with the texts `t`. -/
def worldOf (t : Texts) (o : Outside P) : World P :=
  let W := { base view o with const := fun
    | "REDIS_TTL_SECONDS" => constant (t "ttl") | "ZSTD_COMPRESSION_LEVEL" => constant (t "level")
    | "MIN_CACHED_POSTS_THRESHOLD" => constant (t "threshold") | "REDIS_GET_TIMEOUT" => constant (t "patience") | _ => none }
  let W := { W with own := fun f vs =>
    let value := fun x => match CacheProof.run W (t x) vs with | .gave v [] => some v | _ => none
    match f with
    | "Self::get_candidates_to_cache" => value "toCache" | "cached_critic_key" => value "criticKey"
    | "pack_cached_critic_entry" => value "pack" | "unpack_cached_critic_entry" => value "unpack" | _ => none }
  { W with task := block W }

def cmd : Cmd → String | .get k => s!"GET {k}" | .set k v t => s!"SET {k} {digest v} {t}" | .del k => s!"DEL {k}"
def sent (cs : List Cmd) : String := s!"[{", ".intercalate (cs.map cmd)}]"
def candsOf : Val P → List P
  | .list vs => vs.filterMap fun | .cand c => some c | _ => none
  | _ => []
def answer : Val P → String
  | .struct _ [] => "false false - "
  | .struct _ [(_, ps), (_, .bool u), (_, .bool r), (_, b)] => s!"{u} {r} {match b with | .some (.bytes b) => digest b | _ => "-"} {posts (candsOf ps)}"
  | _ => "?"

/-- What a `GET` gives in the mode `m` if `there` is stored. -/
def reading (m : Int) (there : Bytes) : CacheProof.Read :=
  match m with | 1 => .failed "redis" | 2 => .silent | 3 => .gave [] | 4 => .gave [1, 2, 3] | 5 => .gave [90, 65] | _ => .gave there

def case (t : Texts) : R String := do
  let prod ← b
  let ((q, sq), (r, sr)) := (← query, ← query)
  let (xs, ys) := (← l post, ← l post)
  let (pack, wPosts, wCritic, rPosts, rCritic) := (← n, ← n, ← n, ← n, ← n)
  let ends (m : Int) : Wrote := if m = 1 then .failed "redis" else if m = 2 then .silent else .done
  let out : Outside P := {
    key := keyText
    rank := fun a b => compare (b.id % 7) (a.id % 7)
    encode := fun cs => if pack = 1 then .error "json" else .ok (raw (posts cs))
    decode := parse
    zip := fun x => if pack = 3 then .error "zstd" else .ok (90 :: x)
    unzip := fun | 90 :: x => .ok x | _ => .error "zstd"
    dies := pack = 2
    writes := fun _ c => ends (match c with | .set k _ _ | .del k | .get k => if critic k then wCritic else wPosts) }
  let W := worldOf t out
  let first := CacheProof.run W (t "write") [self, input q xs ys]
  let (state, cmds) := match first with
    | .gave (.ok .unit) s => ("ok", s) | .gave (.err (.str e)) s => ("error " ++ e, s) | .never s => ("never", s) | .panicked s => ("panic", s) | _ => ("stuck", [])
  let store := fun k => (cmds.reverse.findSome? fun | .set k' v _ => if k = k' then some v else none | _ => none).getD []
  let o2 : Outside P := { out with reads := fun _ k => reading (if critic k then rCritic else rPosts) (store k) }
  let W := worldOf t o2
  let (found, gets) := match CacheProof.run W (t "read") [self, r.val] with
    | .gave (.ok v) s => (answer v, s) | .gave (.err (.str e)) s => ("error " ++ e, s) | .never s => ("never", s) | _ => ("stuck", [])
  let all := xs ++ ys
  let (bs, marked) := match CacheProof.run W (t "mark") [self, r.val, .list (all.map .cand)] with
    | .gave (.ok (.list bs)) _ => (bs.map fun (v : Val P) => match v with | .bool b => toString b | _ => "?", ((left W (t "put") [self, r.val, .list (all.map .cand), .list bs] "candidates").map candsOf).getD [])
    | _ => (["stuck"], [])
  let explicit := sr.context = 0 || sr.context = 1
  return s!"{prod && !sq.cached} {state} {sent cmds} | {sr.on && !(sr.skip && explicit)} {found} {sent gets} | {!sq.cached} [{", ".intercalate bs}] {posts marked}"

def main (args : List String) : IO Unit := do
  let file :: names := args | throw (.userError "arguments")
  let mut runs : List Texts := []
  for a in names do
    if a = "-" then runs := runs ++ [published] else
      let [name, path] := a.splitOn "=" | throw (.userError a)
      let some tree := CacheProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{path} does not parse")
      runs := runs ++ [fun x => if x = name then tree else published x]
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  for t in runs do for l in lines do
    IO.println ((case t).run (((l.splitOn " ").map String.toInt!).drop 1)).1
"""

PAIRS = "import CacheProof.Example\nopen CacheProof CacheProof.Example\n" + ReplyContext.READ + r"""
/-- The two requests of `CacheProof.Story`. The later one finds the entry until 180 seconds after the write. -/
def case : R String := do
  let (roots, zero, faces, followers, later) := (← n, ← n, ← b, ← o, ← o)
  let (follows, unfollows) := (← l n, ← l n)
  let (_, wait) := (← n, ← n)
  let c : Case := { roots := roots.toNat, faces, followers, later, follows, unfollows, score := fun n => some (.fin (if n = zero then 0 else (2000 - n : Int))) }
  let some (used, k, entry) := first c | return "stuck"
  let found := if (ForYou.SideEffects.get (redisAt' entry) "" wait.toNat).isSome then entry else []
  let some (used', posts) := CacheProof.Example.later c found | return "stuck"
  let net : Option Bool → String | some b => s!"Some({b})" | none => "None"
  let shown := posts.map fun (i, us, m) => s!"{i} [{", ".intercalate (us.map toString)}] {net m}, "
  return s!"{used} {k.user}/{",".intercalate (k.topics.map toString)}/{k.flag}/{k.noVideos} {" ".intercalate (entry.map toString)} | {if used then 0 else 1} {used'} {String.join shown}{if used' then 0 else 1} "
where
  /-- One write that landed at 0. -/
  redisAt' (b : Bytes) : ForYou.SideEffects.Log String Nat := [(0, ⟨"", 0, b⟩)]

def main (args : List String) : IO Unit := do
  for l in ((← IO.FS.readFile args.head!).splitOn "\n").filter (· ≠ "") do
    IO.println (case.run (((l.splitOn " ").map String.toInt!).drop 1)).1
"""

FORGED = ReplyContext.FORGED.replace("import ReplyProof.Source", "import CacheProof.Source").replace("ReplyProof.Src.@NAME@", "CacheProof.Src.@NAME@").replace("PathProof.parseItem", "CacheProof.parseItem")


def replay_forged(lib, texts, name, edit):
    """The kernel must accept the claim about the published text, and reject it about an altered one."""
    for text, ok in [(texts[name], True), (ServerPath.swap(texts[name], *EDITS[edit][1:]), False)]:
        module = f"Forged{name}{'' if ok else 'Other'}"
        (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
        RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
        done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
        need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


FORMS = """
fn main() {
    let mut t = std::task::Context::from_waker(std::task::Waker::noop());
    let std::task::Poll::Ready(n) = std::pin::pin!(g(vec![7, 8, 9])).as_mut().poll(&mut t) else { panic!() };
    println!("{} {} {n}", f(Some(2), false), f(Some(2), true));
}
"""
REFUSED = """import CacheProof.Syntax
def main (args : List String) : IO Unit := do
  for a in args do IO.println (CacheProof.parseItem (← IO.FS.readFile a)).isSome
"""


def refused(lib):
    """The two texts of CacheProof/Fragment.lean without a tree mean in Rust what `eval` would not give, and the two next to them parse."""
    texts = dict(re.findall(r'^def (\w+Text) : String := "(.*?)"$', (ROOT / "CacheProof/Fragment.lean").read_text(), re.M | re.S))
    need(list(texts) == ["elseText", "noElseText", "asyncText", "noAsyncText"], f"CacheProof/Fragment.lean holds {list(texts)}")
    for f, g, name in (("elseText", "asyncText", "refused"), ("noElseText", "noAsyncText", "read")):
        (lib / f"{name}.rs").write_text(texts[f] + "\n" + texts[g] + FORMS)
        RunnerComposition.run(["rustc", "--edition", "2024", "-Awarnings", "-o", name, f"{name}.rs"], lib)
        need(RunnerComposition.run([lib / name], lib).split() == ["1", "3", "1"], f"{name}: other values in Rust")
    for name, text in texts.items():
        (lib / f"{name}.txt").write_text(text)
    (lib / "Refused.lean").write_text(REFUSED)
    got = RunnerComposition.run(["lean", "--run", "Refused.lean", *(f"{n}.txt" for n in texts)], lib, LEAN_PATH=str(lib)).split()
    need(got == ["false", "true", "false", "true"], f"the parser gives {got} for {list(texts)}")


# --- Cases --------------------------------------------------------------------------

def requests():
    r = random.Random(20261223)
    flag = lambda p: int(r.random() < p)
    some = lambda k, f: (lambda m: [m] + [x for _ in range(m) for x in f()])(r.randrange(k))
    maybe = lambda p, k: [1, r.randrange(k)] if r.random() < p else [0, 0]
    blob = lambda: [1, *some(4, lambda: [r.randrange(256)])] if r.random() < .5 else [0, 0]
    ident = lambda: r.randrange(2**64) if r.random() < .05 else r.randrange(1, 30)
    author = lambda: r.choice([2**64 - 1, 2**63]) if r.random() < .06 else r.randrange(1, 6)
    score = lambda: r.choice([[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [4, -1]]) if r.random() < .3 else [4, r.randrange(1, 6)]
    post = lambda: [ident(), author(), *score(), flag(.3), *maybe(.6, 3), *blob(), *maybe(.4, 2), *some(3, lambda: [r.randrange(1, 40)])]

    def query(large=False):
        return [r.choice([3, 3, 3, 4]), *r.choice([[0], [0], [1, 7], [2, 7, -8]]), flag(.15), flag(.15), flag(.2), r.randrange(3),
                750 if large else r.choice([0, 1, 2, 3, 750]), 30 if large else r.choice([0, 1, 2, 30]), flag(.5), flag(.3), flag(.8), flag(.5), r.randrange(3),
                *some(4, lambda: [r.choice([-1, -2**63, *range(1, 6)])])]

    out = []
    for i in range(CASES):
        q = query()
        s = query()
        # Mostly two queries with one key.
        if r.random() < .8:
            s = q[:q[1] + 4] + s[s[1] + 4:]
        out.append([0, flag(.9), *q, *s, *some(7, post), *some(7, post), r.choice([0] * 12 + [1, 2, 3]), r.choice([0] * 12 + [1, 2]), r.choice([0] * 8 + [1, 2]), r.choice([0] * 14 + [1, 2, 3, 4, 5]), r.choice([0] * 8 + [1, 2, 3, 4])])
    for i in range(LARGE):
        q = query(True)
        q[q[1] + 6:q[1] + 8] = [r.choice([499, 500, 750, 750, 750]), 30]
        q[q[1] + 8] = flag(.8)
        count, blob = r.choice([497, 499, 499, 500, 500, 501, 502]), r.choice([[1, 5], [2, 5, 6], [0]])
        big = [[k + 1, r.randrange(1, 6), 4, 1000 - k, 0, *([1, 1] if k == 0 else [0, 0]), *([1, *blob] if k == 3 else [0, 0]), *maybe(.3, 2), *some(2, lambda: [r.randrange(1, 40)])] for k in range(count)]
        big += [[900 + k, 1, 4, 5, 1, 0, 0, 0, 0, 0, 0, 0] for k in range(r.randrange(3))]
        cut = r.choice([0, 35, 35, count])
        s = q[:]
        s[s[1] + 9] = flag(.3)
        q[q[1] + 5] = r.choice([1, 1, 2])
        out.insert(10 * i, [0, 1, *q, *s, cut, *(x for p in big[:cut] for x in p), len(big) - cut, *(x for p in big[cut:] for x in p), 0, 0, 0, 0, 0])
    return [" ".join(map(str, x)) for x in out]


# The two requests: root posts, post with a score of 0, switch, followers then and later, followed accounts then and later, delay of the write, time from the write to the second request.
PAIR_CASES = {
    "ids come back": [497, 0, 1, 1, 1000, 0, 0, 1, 10, 1, 11, 7, 1000],
    "the hydrator runs again": [497, 0, 1, 1, 1000, 1, 1000, 1, 10, 1, 11, 7, 1000],
    "499 posts": [496, 0, 1, 1, 1000, 0, 0, 1, 10, 1, 11, 7, 1000],
    "a score of 0": [498, 1, 1, 1, 1000, 1, 999, 1, 10, 1, 11, 7, 1000],
    "the published switch": [497, 0, 0, 1, 1000, 1, 1000, 1, 10, 1, 11, 7, 1000],
    "the last moment": [497, 0, 1, 1, 1000, 0, 0, 1, 10, 1, 11, 60000, 179999],
    "lists ten minutes older than the write": [497, 0, 0, 1, 1000, 1, 1000, 1, 10, 1, 11, 600000, 179999],
    "too late": [497, 0, 1, 1, 1000, 0, 0, 1, 10, 1, 11, 60000, 180000],
    # "the published switch" without the cache, as in `example_level`: one post less, or the same queries with no entry left.
    "499 posts at the published switch": [496, 0, 0, 1, 1000, 1, 1000, 1, 10, 1, 11, 7, 1000],
    "too late at the published switch": [497, 0, 0, 1, 1000, 1, 1000, 1, 10, 1, 11, 7, 180000],
    "nobody followed later": [520, 0, 1, 1, 5000, 1, 3, 2, 10, 11, 0, 0, 0],
}


def reached(cases, out):
    """How often the answers show what the theorems are about."""
    a = [x.split(" | ") for x in out]
    counts = {
        "entries used": sum(x[1].split(" ")[1] == "true" for x in a), "of them rescored": sum(x[1].split(" ")[1:3] == ["true", "true"] for x in a),
        "entries with too few posts": sum(x[1].split(" ")[1] == "false" and ";" in x[1] for x in a),
        "a critic blob read": sum(bool(re.match(r"\w+ true \w+ \d+:", x[1])) for x in a),
        "no answer in 300 ms": sum("timed out after 300ms" in x[1] for x in a), "zstd errors": sum("error zstd" in x[1] for x in a), "JSON errors": sum("error json" in x[1] for x in a),
        "writes that fail": sum("error redis [" in x[0] for x in a), "writes that never end": sum("never [" in x[0] for x in a), "nothing sent": sum(x[0].endswith("[]") for x in a),
        "critic commands": sum("SET critic" in x[0] or "DEL critic" in x[0] for x in a),
    }
    need(all(counts.values()), f"never reached: {counts}")
    return counts


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = ReplyContext.rust_files(up), items_of(MINE)
    need(not (bad := problems(files, have)), "\n".join(bad))
    texts, edited = upstream(files), items_of("CacheProof/Edited.lean")
    need(list(edited) == NINE, f"CacheProof/Edited.lean holds {list(edited)}")
    for name, text in edited.items():
        need(text == ServerPath.swap(texts[EDITS[name][0]], *EDITS[name][1:]), f"CacheProof.Edited.{name} is not upstream with one edit")
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, have)} altered copies are noticed", flush=True)

    RunnerComposition.TOP = "CacheProof.Example"
    os.environ["LEAN_NUM_THREADS"] = "1"
    cases, pairs = requests(), [" ".join(map(str, [1, *x])) for x in PAIR_CASES.values()]
    with TemporaryDirectory(prefix="post-cache-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = pool.submit(stubs, tmp)
        rust = [pool.submit(lambda: build(up, base.result(), tmp / "published", files))]
        RunnerComposition.compile_all(pool, lib)
        rust[0].result()
        (lib / "Driver.lean").write_text(DRIVER)
        (lib / "Pairs.lean").write_text(PAIRS)
        for i, (item, old, new) in enumerate(EDITS.values()):
            (lib / f"text{i}.rs").write_text(ServerPath.swap(texts[item], old, new))
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
            (lib / f"pairs{k}").write_text("\n".join(pairs[k::WORKERS]))
        # The lowest scores first is the slowest order for the sort in Lean, so that edit gets no long lists.
        few = {name: [c for c in cases[:EDIT_CASES] if name != "lowest" or len(c) < 5000] for name in EDITS}
        for i, name in enumerate(EDITS):
            (lib / f"some{i}").write_text("\n".join(few[name]))
        lean = lambda program, *args: RunnerComposition.run(["lean", "--run", f"{program}.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, "Driver", f"cases{k}", "-") for k in range(WORKERS)]
        follow = [pool.submit(lean, "Driver", f"some{i}", f"{item}=text{i}.rs") for i, (item, _, _) in enumerate(EDITS.values())]
        both = [pool.submit(lean, "Pairs", f"pairs{k}") for k in range(WORKERS)]
        forged = [pool.submit(replay_forged, lib, texts, *x) for x in (("toCache", "lowest"), ("read", "carouselToo"))]
        for i, (item, old, new) in enumerate(EDITS.values()):
            file = FILE_OF[item]
            rust.append(pool.submit(build, up, base.result(), tmp / f"edit{i}", {**files, file: files[file].replace(texts[item], ServerPath.swap(texts[item], old, new))}))
        links = [pool.submit(build, up, base.result(), tmp / f"link{i}", relinked(files, name)) for i, name in enumerate(LINKS)]

        ask = lambda exe, lines: RunnerComposition.run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        real, model = ask(rust[0].result(), cases), [None] * len(cases)
        for k, job in enumerate(jobs):
            model[k::WORKERS] = job.result()
        RunnerComposition.agree("published", cases, real, model)
        print(f"ok    {len(cases)} random cases, {LARGE} of them with about 500 posts, give the same commands, results and posts in compiled Rust and in Lean. Reached: "
              + ", ".join(f"{n} {c}" for n, c in reached(cases, real).items()), flush=True)

        shown, before = {}, dict(zip(cases, real))
        for i, name in enumerate(EDITS):
            out = ask(rust[i + 1].result(), few[name])
            shown[name] = sum(before[c] != x for c, x in zip(few[name], out))
            need(shown[name], f"{name}: compiled Rust does not change")
            RunnerComposition.agree(name, few[name], out, follow[i].result())
        print(f"ok    {len(EDITS)} edits of the texts change answers of compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in shown.items()) + f" of up to {EDIT_CASES}", flush=True)

        real, model = ask(rust[0].result(), pairs), [None] * len(pairs)
        for k, job in enumerate(both):
            model[k::WORKERS] = job.result()
        RunnerComposition.agree("two requests", pairs, real, model)
        second = dict(zip(PAIR_CASES, (x.split(" | ")[1] for x in real)))
        need("1 [20] Some(true)" in second["ids come back"] and "1 [20]" in second["the last moment"] and "1 [20]" not in second["too late"] and all("1 [] Some(true)" in second[x] for x in ("the published switch", "lists ten minutes older than the write")), f"other answers: {second}")
        need(second["499 posts at the published switch"] == second["too late at the published switch"] and "1 [] Some(false), 2 [] Some(true), 38 [] Some(true), 45 [] Some(true)" in second["too late at the published switch"], f"other answers without the cache: {second}")
        print(f"ok    {len(pairs)} pairs of requests inside X's execute_stages leave the same entry and give the same second answer as the example of the theorems: " + ", ".join(PAIR_CASES), flush=True)
        shown = {}
        for name, job in zip(LINKS, links):
            shown[name] = sum(a != b for a, b in zip(real, ask(job.result(), pairs)))
            need(shown[name], f"{name}: no pair changes")
        print("ok    programs with another link between the two: " + ", ".join(f"{n} changes {c}" for n, c in shown.items()), flush=True)
        refused(lib)
        print("ok    an `else` after `if let` and an `async` block that changes a variable have no tree, and the same functions without them do. Rust runs all four", flush=True)
        for job in forged:
            job.result()
        print("ok    the kernel accepts that the published texts of `get_candidates_to_cache` and `hydrate` parse to the trees, and rejects a forged proof about altered ones")
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
