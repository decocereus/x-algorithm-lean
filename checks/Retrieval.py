"""Check Retrieval.lean, then compare it with the pinned retrieval code.

usage: python3 -B checks/Retrieval.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. Rust functions are cut out of
the pinned files unmodified and compiled against the small stand-ins in PRELUDE. Two Python
methods run against a tiny list-based stand-in for numpy. Work happens in a private temporary
directory.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import logging
import math
import random
import re
import subprocess
import sys
import textwrap

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
CASES = 1500
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Small limits so that tests reach them. SCAN is below CAP, as upstream, or it would never bind.
CAP, SCAN, NOW, RETENTION = 4, 3, 1000, 100
DIGESTS = {
    "thunder/posts/post_store.rs":
        "83bf150ddfa1bea90e72e33e5f1cb3e2d7ed77ba52381d9ec873dd7809fc7de1",
    "thunder/config.rs":
        "d24a126f534cea073e58acca6dc07a330770779ac8bec72cf66f922c2dc40954",
    "thunder/thunder_service.rs":
        "eafff3afb94d3027712e9888bf075b6f02dc6c9c704c86b13d8c4a51ff465b58",
    "simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala":
        "61b03d60d2c8acb4f2b901490baef3c36fbf3839bb5d2688154d8a570f88b63c",
    "home-mixer/sources/simclusters_source.rs":
        "2f7b90746ed138c5fa0064db047eb58a233bb2e8e2ef8171f27b6fefb4215599",
    "home-mixer/models/engagement_signals.rs":
        "58d988cce45f6b1164887811753e42ad4bfd30df787f1685e8c92afd3c837248",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/sources/thunder_source.rs":
        "44e39821f15bcf5194ea7c92c8a0607426991fcd1ce35d633219a3d37cdcadd9",
    "home-mixer/sources/phoenix_source.rs":
        "07471d2ffc38d2c1fe3e781d405a61fdfe7dea89d92b0cd0937dce3367d18f0c",
    "home-mixer/sources/phoenix_moe_source.rs":
        "d5fdb24abdc912df6837794691a38d8d4a5bc3db2ce0fbbde540ccd317587d35",
    "home-mixer/sources/phoenix_topics_source.rs":
        "7eb75244d95149c96162751fd32a5101f211cb147a61445dfb12aac4deb6b79e",
    "home-mixer/sources/popular_video_source.rs":
        "ae8b32507da09b2b50af8a8186befe9f1db55c7702eb4d9cd83e04c222302d2f",
    "home-mixer/sources/popular_posts_source.rs":
        "c194047540fe8c649258cc799594d026a1edf4f4209c6ec0f38872b317b6a991",
    "home-mixer/sources/tweet_mixer_source.rs":
        "38c143dbf28c9b7d1a3e98c8ac7e692233d484e2535f312f1c0eebe3eec6ac25",
    "home-mixer/sources/cached_posts_source.rs":
        "d50d9b7fc814452497921c9264989d25810aa752ee927e4989a174fcfe200bbe",
    "home-mixer/sources/sid_source.rs":
        "f7f8054e9fdc77c5b96c19692e32a938e9fc52880dd4ed19818b98f0c48c6a0d",
    "home-mixer/util/phoenix_request.rs":
        "7172f5dcb9cc9f1f93638d4ea99930d39ae7743b278ad7c3b36d2f615333dc17",
    "home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs":
        "15c73c305e7bdc39553365be0a6ceda3cdbac2445d0a013c65b633efeaa0d00c",
    "candidate-pipeline/candidate_pipeline.rs":
        "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "candidate-pipeline/hydrator.rs":
        "5eef7ea22d1c1a48a6818213663dca0d459064a1b3104762cb91b5da76331b2f",
    "phoenix/crates/serving/xai-recsys-sid-retrieval/src/index.rs":
        "dc4e2d167f94c5eaf606740e8a27bde5f2755adb0838c4572f17bb2643d9ac6d",
    "phoenix/crates/serving/xai-recsys-sid-retrieval/src/service.rs":
        "9afe3acc8716d647f269aa1360bd82ff2a04cb5614f92cb7a7b2cd877ff10ceb",
    "phoenix/crates/serving/xai-recsys-engine/src/python.rs":
        "425704d0d1fdf399b8af5e28d8386ba63cd3aa7c228f8eb1f8bad0eeb6fe3dac",
    "phoenix/xrex/models/recsys_two_tower_model.py":
        "3c43aa0d7ce8621f0e27074c6152e1d4bd471279a4a85f4e19bc759e854e087a",
    "phoenix/xrex/inference/model_runner.py":
        "ae48a1e1a9c2048542a9da478603e5950a27e5f0a1eaa2dbd9cdb3b4110f61b7",
    "phoenix/xrex/data/retrieval_dataset.py":
        "f6efcd58b102dbfc0065450e24ba289cdc577eaf595c28775140a516e9a3e620",
    "phoenix-rankall/src/processor/record.rs":
        "7b7e502820a1cc408396872ba7fba46e109f6efb38d7b7fa2d5ae713c5c1ddfd",
    "phoenix-rankall/src/store/base.rs":
        "147a061c4d75aa1bcc08adc573f2cd97970d3318cefd8f40e57284b4d0416f7c",
    "phoenix-rankall/src/pipeline/mod.rs":
        "2144a334f4996cc29f27baac03d5b701e9d997fe104fc10bd7e501a117da6074",
    "phoenix-rankall/src/consumer/kafka.rs":
        "a28a61a49a2d3580b33457950757ccc37dbd03317c4f6374204af65ab60193c1",
    "phoenix-rankall/src/store/snowflake.rs":
        "44e6fab2caa541672d03b7bdfdd4bd4e20951d6971839c56ea303a7d9b6622b7",
    "phoenix-rankall-strato/lib/eventProcessing.strato":
        "53a5a9d1402c5565746b71952e984c9989a8d792edb5c42382bfb2da7bd08e4a",
    "phoenix-rankall-strato/columns/favoriteEventProcessor.strato":
        "4cf67da4d2b94e0ad6e93c655cd61212226edd37e4860db14db5594e5f18c0cd",
    "phoenix-rankall-strato/columns/phoenix_rank_all/phoenixRankAllCandidateProcessor.strato":
        "9d60acb15d461f538bc193516bf4277f8c89c025a76ed4e43c382bd42fef32c5",
}

# Text the model transcribes but does not execute, compared with whitespace collapsed.
PINNED_TEXT = {
    "thunder/posts/post_store.rs": [
        'const FUTURE_CLOCK_SKEW_SECS: i64 = 5;',
        'p.created_at > current_time + FUTURE_CLOCK_SKEW_SECS',
        'current_time.saturating_sub(p.created_at) <= (self.retention_seconds as i64)',
    ],
    "thunder/thunder_service.rs": [
        'light_posts.sort_unstable_by_key(|post| Reverse(post.created_at));',
        'light_posts.into_iter().take(max_results).collect()',
        '.filter(|id| seen_user_ids.insert(*id)) .take(MAX_INPUT_LIST_SIZE)',
        '.filter(|id| !BLACKLISTED_USER_IDS.contains(id))',
    ],
    "simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala": [
        'candidateScoresMap.getOrElse(tweetId, 0.0) + score * sourceClusterScore',
        'candidateNormalizationMap.getOrElse(tweetId, 0.0) + score * score',
        'score / sourceEmbedding.l2norm / math.sqrt(candidateNormalizationMap(candidateId))',
        '.filter(_._2 >= config.minScore) .sortBy(-_._2) .take(Math.min(config.maxNumResults, MaxNumResultsUpperBound))',
        'val MaxNumResultsUpperBound = 1000',
        'tweetId >= earliestTweetId && tweetId <= latestTweetId',
    ],
    "home-mixer/sources/simclusters_source.rs": [
        'const MAX_SANN_CANDIDATES: usize = 10_000;',
        'const POST_ANN_MIN_SCORE: f64 = 0.5;',
        '(MAX_SANN_CANDIDATES / signal_ids.len()).max(1)',
        'Some(Err(_)) => stats.shared_error += 1,',
        'candidates.retain(|c| c.author_id != 0);',
    ],
    "home-mixer/models/query.rs": [
        'self.topic_ids.len() > 6',
    ],
    "home-mixer/sources/thunder_source.rs": [
        '!query.has_cached_posts',
    ],
    "home-mixer/sources/phoenix_source.rs": [
        'query.params.get(EnablePhoenixSource) && (!query.is_topic_request() || query.is_bulk_topic_request()) && !query.in_network_only && !query.has_cached_posts',
        'if query.bloom_filter_entries.is_empty() { post_ids.extend(query.impressed_post_ids.iter().copied()); }',
    ],
    "home-mixer/sources/phoenix_moe_source.rs": [
        '&& !sid_source_enabled(query)',
    ],
    "home-mixer/sources/phoenix_topics_source.rs": [
        'query.is_topic_request() && !query.is_bulk_topic_request() && !query.in_network_only && !query.has_cached_posts',
    ],
    "home-mixer/sources/popular_video_source.rs": [
        'query.params.get(EnableVideoCarouselPopularVideoSource) && video_carousel::is_enabled(query) && !query.in_network_only && !query.has_cached_posts',
    ],
    "home-mixer/sources/popular_posts_source.rs": [
        '!query.has_cached_posts && !query.in_network_only && query.params.get(EnablePopularPostsSource)',
    ],
    "home-mixer/sources/tweet_mixer_source.rs": [
        'query.params.get(EnableTweetMixerSource) && !query.in_network_only && !query.has_cached_posts',
    ],
    "home-mixer/sources/cached_posts_source.rs": [
        'query.has_cached_posts',
    ],
    "home-mixer/sources/sid_source.rs": [
        'sid_source_enabled(query) && !query.is_topic_request() && !query.in_network_only && !query.has_cached_posts && has_post_signals(query)',
    ],
    "home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs": [
        'if candidate.author_id == 0 && value.author_id != 0',
        'Some(Ok(None)) | None => { missing_count += 1; values.push(Some(CoreDataCacheValue { author_id: 0,',
    ],
    "candidate-pipeline/candidate_pipeline.rs": [
        'for (hydrator, output) in enabled.iter().zip(outputs) { hydrator.apply_output(query, &mut candidates, output); }',
        '.map(|h| h.fetch_output(query, &candidates, stage));',
    ],
    "candidate-pipeline/hydrator.rs": [
        'if hydrated.len() == expected { return hydrated; }',
        'vec![Err(message); expected]',
    ],
    "phoenix/crates/serving/xai-recsys-sid-retrieval/src/index.rs": [
        'pub const SID_LEVELS: usize = 6;',
    ],
    "phoenix/crates/serving/xai-recsys-sid-retrieval/src/service.rs": [
        'const MAX_RESULTS_CAP: usize = 5_000;',
        'const MAX_PER_SEED_CAP: usize = 2_000;',
        '.clamp(1, SID_LEVELS);',
        '.clamp(min_prefix_depth, SID_LEVELS);',
    ],
    "phoenix/xrex/models/recsys_two_tower_model.py": [
        'combined = type_mask & user_eligible_mask masked_scores = jnp.where(combined, all_scores, jnp.finfo(jnp.bfloat16).min)',
        'width = min(-(-capacity // num_shards), rows_local)',
        'start = (dataset_ranges[d, 0] - shard + num_shards - 1) // num_shards',
    ],
    "phoenix/xrex/inference/model_runner.py": [
        'return launch + (cold,)',
    ],
    "phoenix/xrex/data/retrieval_dataset.py": [
        'return (cls.HOME_COLD.value, cls.HOME_HOT.value, cls.HOME.value)',
    ],
    "phoenix-rankall/src/store/base.rs": [
        'const PREFLOOR_SLACK_SECS: f64 = 6.0 * 3600.0;',
        '(_, incoming) => incoming,',
        'codes.is_empty() || codes.first() == Some(&-1)',
        'main.retain(|pid, _| *pid >= cutoff);',
        'if post_sid.len() == sid_num_levels {',
    ],
    "phoenix-rankall/src/pipeline/mod.rs": [
        '&& dump_completed.swap(false, std::sync::atomic::Ordering::AcqRel)',
    ],
    "phoenix-rankall/src/consumer/kafka.rs": [
        'self.last_batch_metadata = messages.iter().map(Self::extract_metadata).collect();',
        '.commit(&self.last_batch_metadata)',
    ],
    "phoenix-rankall-strato/lib/eventProcessing.strato": [
        'val maxTweetAge = 49.hours.inMillis',
        'val maxEngagements = 1073741824L',
        'val maxTimeSinceFirstUpdate = 48.hours.inMillis',
        'val minTimeSinceLatestUpdate = 1.minute.inMillis',
    ],
    "phoenix-rankall-strato/columns/favoriteEventProcessor.strato": [
        'val floor = Math.floor(log2Count) floor + 1',
        'Math.pow(2, nextPow).toInt',
    ],
    "phoenix-rankall-strato/columns/phoenix_rank_all/phoenixRankAllCandidateProcessor.strato": [
        'val shouldDropPost = shouldDropPostByVF || isAdultPost',
        'if (hasImmersiveVideo && eventSource == Fav && isAdultPost) { buildNsfwVideoIndex(candidate, receiverStats)',
        'if (eventSource == Fav && !isCommunityPost && !isRepost) { buildSearchUnfilteredIndex(candidate, receiverStats) }',
    ],
}


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(args, **kw):
    done = subprocess.run([str(a) for a in args], text=True, capture_output=True, **kw)
    require(done.returncode == 0, f"{args[0]}\n{done.stdout}{done.stderr}")
    return done.stdout


# --- Lean -------------------------------------------------------------------------------------

def check_lean(tmp):
    text = (ROOT / "Retrieval.lean").read_text()
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)
    for word in ("sorry", "admit", "native_decide", "axiom", "unsafe", "partial", "implemented_by"):
        require(not re.search(rf"\b{word}\b", code), f"forbidden word {word}")
    names, scope = [], []
    for line in code.splitlines():
        if m := re.match(r"namespace (\S+)", line):
            scope.append(m[1])
        elif m := re.match(r"end (\S+)", line):
            if scope and scope[-1] == m[1]:
                scope.pop()
        elif m := re.match(r"(?:@\[\w+\] )?theorem (\S+)", line):
            names.append(".".join([*scope, m[1]]))
    require(names and len(set(names)) == len(names), "theorem names")
    audit = tmp / "Audit.lean"
    audit.write_text(text + "\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n")
    out = run(["lean", "-DwarningAsError=true", audit])
    found = re.findall(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    require([n for n, _ in found] == names, "axiom report does not list every theorem")
    used = {a.strip() for _, axioms in found for a in axioms.split(",") if a.strip()}
    require(used <= ALLOWED_AXIOMS, f"axioms {used}")
    print(f"Lean: {len(names)} theorems, axioms {sorted(used)}")


# --- Source excerpts --------------------------------------------------------------------------

def item(source, start):
    """The Rust item beginning at `start`, up to its matching closing brace."""
    require(source.count(start) == 1, f"{start!r} occurs {source.count(start)} times")
    begin = source.index(start)
    depth = 0
    for at in range(source.index("{", begin), len(source)):
        depth += {"{": 1, "}": -1}.get(source[at], 0)
        if depth == 0:
            return source[begin:at + 1] + "\n"
    raise SystemExit(f"FAILED: no end for {start!r}")


def between(source, start, stop):
    begin = source.index(start)
    return source[begin:source.index(stop, begin) + len(stop)]


PRELUDE = r"""
#![allow(dead_code, unused_variables, unused_imports, unused_mut, non_snake_case)]
use std::cell::{Ref, RefCell, RefMut};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::hash::Hash;
use std::ops::{Deref, DerefMut, Index};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};
type FxHashMap<K, V> = HashMap<K, V>;

// Single-threaded stand-in for dashmap::DashMap: only the calls the excerpts make.
struct DashMap<K, V>(RefCell<HashMap<K, V>>);
struct Get<'a, V>(Ref<'a, V>);
struct GetMut<'a, V>(RefMut<'a, V>);
struct Slot<'a, K, V>(&'a DashMap<K, V>, K);
impl<V> Get<'_, V> { fn value(&self) -> &V { &self.0 } }
impl<V> Deref for Get<'_, V> { type Target = V; fn deref(&self) -> &V { &self.0 } }
impl<V> Deref for GetMut<'_, V> { type Target = V; fn deref(&self) -> &V { &self.0 } }
impl<V> DerefMut for GetMut<'_, V> { fn deref_mut(&mut self) -> &mut V { &mut self.0 } }
impl<K: Eq + Hash + Clone, V> DashMap<K, V> {
    fn new() -> Self { DashMap(RefCell::new(HashMap::new())) }
    fn get(&self, k: &K) -> Option<Get<'_, V>> { Ref::filter_map(self.0.borrow(), |m| m.get(k)).ok().map(Get) }
    fn insert(&self, k: K, v: V) -> Option<V> { self.0.borrow_mut().insert(k, v) }
    fn remove(&self, k: &K) -> Option<V> { self.0.borrow_mut().remove(k) }
    fn contains_key(&self, k: &K) -> bool { self.0.borrow().contains_key(k) }
    fn entry(&self, k: K) -> Slot<'_, K, V> { Slot(self, k) }
}
impl<'a, K: Eq + Hash + Clone, V: Default> Slot<'a, K, V> {
    fn or_default(self) -> GetMut<'a, V> {
        GetMut(RefMut::map(self.0.0.borrow_mut(), |m| m.entry(self.1).or_default()))
    }
}
#[derive(Clone, Copy)]
struct LightPost {
    post_id: i64, author_id: i64, created_at: i64, in_reply_to_post_id: Option<i64>,
    in_reply_to_user_id: Option<i64>, source_post_id: Option<i64>, source_user_id: Option<i64>,
    conversation_id: Option<i64>, is_retweet: bool, is_reply: bool, has_video: bool,
}
struct TweetDeleteEvent { post_id: i64, deleted_at: i64 }
struct Metric;
impl Metric { fn inc(&self) {} fn observe(&self, _: f64) {} }
const POST_STORE_REQUESTS: Metric = Metric;
const POST_STORE_POSTS_RETURNED: Metric = Metric;
const POST_STORE_POSTS_RETURNED_RATIO: Metric = Metric;
const DELETE_EVENT_KEY: i64 = 0;
const MAX_POSTING_LIST_SIZE: usize = @CAP@;
const MAX_TINY_POSTS_PER_USER_SCAN: usize = @SCAN@;
fn now_secs() -> i64 { @NOW@ }

#[derive(Clone)]
struct SimClustersANNTweetCandidate { tweet_id: i64, score: i64 }

mod pb {
    pub type ServedType = i64;
    #[derive(Default)] pub struct TweetInfo { pub tweet_id: u64, pub author_id: u64, pub rest: () }
    pub struct ScoredCandidate { pub candidate: Option<TweetInfo>, pub score: f32, pub source_idx: u32, pub dataset_type: u32 }
}
struct RetrievedPost { score: f32, served_type: pb::ServedType }

struct View(Vec<Vec<i64>>);
struct FView(Vec<Vec<f32>>);
impl View { fn ncols(&self) -> usize { self.0[0].len() } unsafe fn as_array_view(&self) -> &View { self } }
impl FView { unsafe fn as_array_view(&self) -> &FView { self } }
impl Index<[usize; 2]> for View { type Output = i64; fn index(&self, i: [usize; 2]) -> &i64 { &self.0[i[0]][i[1]] } }
impl Index<[usize; 2]> for FView { type Output = f32; fn index(&self, i: [usize; 2]) -> &f32 { &self.0[i[0]][i[1]] } }
struct Column(Vec<i64>);
impl Column { unsafe fn get(&self, i: usize) -> i64 { self.0[i] } }
struct RequestItem { top_k: u32 }
"""

DRIVER = r"""
struct Tokens(std::vec::IntoIter<i64>);
impl Tokens {
    fn next(&mut self) -> i64 { self.0.next().unwrap() }
    fn size(&mut self) -> usize { self.next() as usize }
    fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> { let n = self.size(); (0..n).map(|_| f(self)).collect() }
    fn flag(&mut self) -> bool { self.next() != 0 }
    fn opt(&mut self) -> Option<i64> { let v = self.next(); (v != 0).then_some(v) }
}
fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for line in text.lines() {
        let (kind, rest) = line.split_once(' ').unwrap();
        let mut t = Tokens(rest.split(' ').map(|x| x.parse().unwrap()).collect::<Vec<i64>>().into_iter());
        let mut out: Vec<i64> = vec![];
        match kind {
            "sid" => {
                let p = sid::RetrieveParams { min_prefix_depth: t.size(), max_prefix_depth: t.size(), max_per_seed: t.size(), max_results: t.size() };
                let mut skipped = 0;
                let mut posts = vec![];
                for (id, author, codes) in t.list(|t| (t.next(), t.next(), t.list(|t| t.next()))) {
                    match sid::pack_full_key(&codes) {
                        Some(key) => posts.push(sid::IndexedPost { key, post_id: id, author_id: author }),
                        None => skipped += 1,
                    }
                }
                let index = sid::SidIndex::build(posts, 0, skipped);
                let seeds: Vec<_> = t.list(|t| (t.next(), t.list(|t| t.next() as i32))).into_iter()
                    .filter_map(|(id, codes)| sid::seed_key(&codes).map(|k| (id, k))).collect();
                for c in index.retrieve(&seeds, &p).0 { out.extend([c.seed_post_id, c.shared_prefix_depth as i64, c.post_id, c.author_id]); }
            }
            "merge" => {
                let lists = t.list(|t| t.list(|t| SimClustersANNTweetCandidate { tweet_id: t.next(), score: t.next() }));
                for c in interleave_by_post_id(lists) { out.extend([c.tweet_id, c.score]); }
            }
            "signals" => {
                let max = t.size();
                let xs = t.list(|t| EngagementSignal { tweet_id: t.next(), author_id: None, engaged_at_ms: t.next() });
                for s in sort_dedup_truncate(xs, max) { out.extend([s.tweet_id, s.engaged_at_ms]); }
            }
            "store" => {
                let (o, c, viewer) = (t.size(), t.size(), t.next());
                let users = t.list(|t| t.next());
                let excluded: HashSet<i64> = t.list(|t| t.next()).into_iter().collect();
                let store = PostStore {
                    posts: Arc::new(DashMap::new()), original_posts_by_user: Arc::new(DashMap::new()),
                    secondary_posts_by_user: Arc::new(DashMap::new()), video_posts_by_user: Arc::new(DashMap::new()),
                    deleted_posts: Arc::new(DashMap::new()), initialized: Arc::new(AtomicBool::new(t.flag())),
                    retention_seconds: @RETENTION@, request_timeout: Duration::ZERO,
                };
                let n = t.size();
                for _ in 0..n {
                    if t.flag() { store.mark_as_deleted(vec![TweetDeleteEvent { post_id: t.next(), deleted_at: t.next() }]); continue; }
                    store.insert_posts_internal(vec![LightPost {
                        post_id: t.next(), author_id: t.next(), created_at: t.next(), is_reply: t.flag(), is_retweet: t.flag(),
                        has_video: t.flag(), in_reply_to_post_id: t.opt(), in_reply_to_user_id: t.opt(), source_post_id: t.opt(),
                        source_user_id: t.opt(), conversation_id: t.opt(),
                    }]);
                }
                out.extend(store.get_all_posts_by_users(&users, &excluded, Instant::now(), viewer, o, c).iter().map(|p| p.post_id));
                out.push(-1);
                for u in 1..=4 { out.extend(store.video_posts_by_user.get(&u).iter().flat_map(|v| v.iter().map(|p| p.post_id).collect::<Vec<_>>())); out.push(-1); }
            }
            "labels" => {
                let xs = t.list(|t| RetrievedPost { served_type: t.next(), score: t.next() as f32 });
                out.extend(positions_within_served_type(&xs).into_iter().map(|x| x as i64));
            }
            "reply" => {
                let (large_k, top_k) = (t.size(), t.next() as u32);
                let sets = t.list(|t| (t.next() as u32, t.list(|t| (t.next(), t.next()))));
                for c in reply_for_user(large_k, top_k, sets) { out.extend([c.dataset_type as i64, c.candidate.unwrap().tweet_id as i64, c.score as i64]); }
            }
            "counts" => {
                let mut next = || EngagementCounts { retweet_count: t.next(), reply_count: t.next(), fav_count: t.next(), quote_count: t.next(),
                    bookmark_count: t.next(), view_count: t.next(), not_interested_in_count: t.next(), report_count: t.next(), block_count: t.next() };
                let (a, b) = (next(), next());
                let m = a.merge(&b);
                out.extend([m.retweet_count, m.reply_count, m.fav_count, m.quote_count, m.bookmark_count, m.view_count,
                    m.not_interested_in_count, m.report_count, m.block_count]);
            }
            _ => continue,
        }
        println!("{}", out.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "));
    }
}
"""

LEAN_DRIVER = r"""
open ForYou.Retrieval
abbrev P := StateM (List Int)
def tok : P Int := modifyGet fun | [] => (0, []) | x :: xs => (x, xs)
def nat : P Nat := return (← tok).toNat
def flag : P Bool := return (← tok) != 0
def opt : P (Option Nat) := do let x ← nat; return if x = 0 then none else some x
def many {α : Type} (p : P α) : P (List α) := do (List.replicate (← nat) ()).mapM fun _ => p
def ints (xs : List Nat) : List Int := xs.map Int.ofNat

def sidCase : P (List Int) := do
  let lo ← nat; let hi ← nat; let per ← nat; let total ← nat
  let posts ← many (do let i ← nat; let a ← nat; let c ← many tok; return (i, a, c))
  let ix := posts.filterMap fun (i, a, c) => (Sid.packFull c).map fun k => Sid.Entry.mk k i a
  let seeds ← many (do let i ← nat; let c ← many tok; return (i, c))
  let seeds := seeds.filterMap fun (i, c) => (Sid.seedKey c).map fun k => (i, k)
  return (Sid.retrieve ix seeds lo hi per total).flatMap fun h => ints [h.seed, h.depth, h.post.id, h.post.author]

def eventCase : P Thunder.Event := do
  if ← flag then return .delete (← nat) (← tok)
  let id ← nat; let author ← nat; let created ← tok; let isReply ← flag; let isRetweet ← flag; let hasVideo ← flag
  let replyTo ← opt; let replyUser ← opt; let source ← opt; let sourceUser ← opt; let conversation ← opt
  return .insert { id, author, created, isReply, isRetweet, hasVideo, replyTo, replyUser, source, sourceUser, conversation }

def storeCase : P (List Int) := do
  let o ← nat; let c ← nat; let viewer ← nat; let users ← many nat; let excluded ← many nat; let ready ← flag
  let s := (← many eventCase).foldl (Thunder.step @CAP@) { ready }
  let got := Thunder.allPosts s ⟨@NOW@, @RETENTION@, viewer, excluded⟩ @SCAN@ o c users users.length users.length
  return ints (got.map (·.id)) ++ [-1] ++ [1, 2, 3, 4].flatMap fun u => ints ((s.videos u).map (·.id)) ++ [-1]

def labelCase : P (List Int) := do
  let xs ← many (do let t ← nat; let s ← tok; return (t, s))
  let order := topK (fun x => x.2.2) xs.length (xs.zipIdx.map fun (x, i) => (i, x))
  let labelled := TwoTower.countLabels (fun x => x.2.1) order fun _ => 0
  return ints ((List.range xs.length).map fun i => ((labelled.find? fun x => x.1.1 == i).map (·.2)).getD 0)

def replyCase : P (List Int) := do
  let largeK ← nat; let k ← nat
  let sets ← many (do let t ← nat; let rows ← many (do let p ← nat; let s ← tok; return TwoTower.Row.mk p true s); return (t, rows))
  return (TwoTower.reply largeK k sets).flatMap fun x => [(x.1 : Int), x.2.post, x.2.score]

def countCase : P (List Int) := do
  let a ← (List.range 9).mapM fun _ => tok
  let b ← (List.range 9).mapM fun _ => tok
  let v (l : List Int) : RankAll.Counts := fun i => l.getD i 0
  return (List.finRange 9).map (RankAll.merge (v a) (v b))

def handle (kind : String) : P (List Int) := do
  match kind with
  | "sid" => sidCase
  | "merge" => do
    let xs ← many (many (do let i ← nat; let s ← tok; return SimClusters.Cand.mk i s))
    return (queueMerge SimClusters.Cand.id xs []).flatMap fun c => [(c.id : Int), c.score]
  | "signals" => do
    let k ← nat; let xs ← many (do let i ← nat; let t ← tok; return SimClusters.Signal.mk i t)
    return ((SimClusters.recentSignals xs).take k).flatMap fun s => [(s.post : Int), s.at']
  | "store" => storeCase
  | "labels" => labelCase
  | "reply" => replyCase
  | "counts" => countCase
  | "ranges" => do
    match TwoTower.datasetRanges (← many nat) with
    | none => return [-1]
    | some rs => return rs.flatMap fun (v, s, e) => ints [v, s, e]
  | "trim" => do let c ← nat; let k ← nat; return [(TwoTower.trimStart (← many nat) c k : Int)]
  | "power" => do return [(RankAll.nextPower (← nat) : Int)]
  | _ => return []

def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines (args.getD 0 "")) do
    match line.splitOn " " with
    | kind :: rest => IO.println (" ".intercalate (((handle kind).run' (rest.map String.toInt!)).map toString))
    | [] => pure ()
"""


def fill(text):
    for name in ("CAP", "SCAN", "NOW", "RETENTION"):
        text = text.replace(f"@{name}@", str(globals()[name]))
    return text


def rust_program(files):
    store = files["thunder/posts/post_store.rs"]
    engine = files["phoenix/crates/serving/xai-recsys-engine/src/python.rs"]
    signals = files["home-mixer/models/engagement_signals.rs"]
    index = files["phoenix/crates/serving/xai-recsys-sid-retrieval/src/index.rs"]
    record = files["phoenix-rankall/src/processor/record.rs"]
    methods = "".join(item(store, f"fn {name}(") for name in (
        "mark_as_deleted", "insert_posts_internal", "get_all_posts_by_users", "record_timeout", "get_posts_from_map"))
    parts = [
        fill(PRELUDE),
        "mod sid {\n" + index.split("#[cfg(test)]")[0] + "}\n",
        "mod log { macro_rules! error { ($($x:tt)*) => {{ let _ = format!($($x)*); }} } pub(crate) use error; }\n",
        "const POST_STORE_REQUEST_TIMEOUTS: Metric = Metric;\n",
        "#[derive(Clone)]\n" + item(store, "pub struct TinyPost {"), item(store, "impl TinyPost {"),
        "#[derive(Clone, Copy)]\n" + item(store, "pub struct CompactPost {"),
        item(store, "impl From<LightPost> for CompactPost {"), item(store, "impl From<CompactPost> for LightPost {"),
        item(store, "fn push_capped("), item(store, "pub struct PostStore {"),
        "impl PostStore {\n" + methods + "}\n",
        item(files["home-mixer/sources/simclusters_source.rs"], "fn interleave_by_post_id("),
        item(files["home-mixer/util/phoenix_request.rs"], "fn positions_within_served_type("),
        item(signals, "pub struct EngagementSignal {"), item(signals, "pub fn sort_dedup_truncate("),
        item(record, "pub struct EngagementCounts {"), item(record, "impl EngagementCounts {"),
        # The per-user body of `reply`, given rows already in score order.
        "fn reply_for_user(large_k: usize, top_k: u32, sets: Vec<(u32, Vec<(i64, i64)>)>) -> Vec<pb::ScoredCandidate> {\n"
        "    let dataset_types: Vec<u32> = sets.iter().map(|s| s.0).collect();\n"
        "    let table: Vec<(i64, i64)> = sets.iter().flat_map(|s| s.1.clone()).collect();\n"
        "    let post_ids = Column(table.iter().map(|r| r.0).collect());\n"
        "    let author_ids = Column(table.iter().map(|_| 1).collect());\n"
        "    let mut at = 0;\n"
        "    let donated_indices: Vec<View> = sets.iter().map(|s| { let n = s.1.len() as i64; at += n; View(vec![(at - n..at).collect()]) }).collect();\n"
        "    let donated_scores: Vec<FView> = sets.iter().map(|s| FView(vec![s.1.iter().map(|r| r.1 as f32).collect()])).collect();\n"
        "    let item = RequestItem { top_k };\n    let user_idx = 0;\n    "
        + between(engine, "let user_top_k = item.top_k as usize;", "candidates.truncate(user_top_k);")
        + "\n    candidates\n}\n",
        fill(DRIVER),
    ]
    return "\n".join(parts)


# --- Python excerpts --------------------------------------------------------------------------

class Array(list):
    """The few one-dimensional numpy operations the two methods use."""
    size = property(len)

    def __getitem__(self, i):
        got = super().__getitem__(i)
        return Array(got) if isinstance(i, slice) else got

    def reshape(self, _):
        return self

    def __ne__(self, other):
        return Array(a != b for a, b in zip(self, other, strict=True))

    def __le__(self, other):
        return Array(a <= b for a, b in zip(self, other, strict=True))

    def __add__(self, n):
        return Array(a + n for a in self)


class Numpy:
    ndarray = Array
    asarray = staticmethod(Array)
    all = staticmethod(all)
    flatnonzero = staticmethod(lambda xs: Array(i for i, x in enumerate(xs) if x))
    concatenate = staticmethod(lambda parts: Array(x for part in parts for x in part))
    searchsorted = staticmethod(lambda xs, v, side: sum(x < v for x in xs))


class Clock:
    time = staticmethod(lambda: Clock.now)


class Dataset:
    class HOME_COLD:
        value, name = 13, "HOME_COLD"


def python_methods(source):
    """Run the two method bodies as written, without annotations or the rest of the module."""
    wanted = {"_dataset_ranges_from_types", "_trim_ranges_by_post_age"}
    log = logging.getLogger("retrieval-check")
    log.disabled = True
    space = {"np": Numpy, "time": Clock, "logger": log, "RetrievalDataset": Dataset, "TWITTER_EPOCH_MS": 0}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.FunctionDef) and node.name in wanted:
            wanted.discard(node.name)
            node.decorator_list, node.returns = [], None
            for a in node.args.args:
                a.annotation = None
            node.body = [ast.Assign([n.target], n.value, lineno=n.lineno) if isinstance(n, ast.AnnAssign) else n
                         for n in node.body]
            exec(compile(ast.fix_missing_locations(ast.Module([node], [])), "model_runner.py", "exec"), space)
    require(not wanted, f"missing {wanted}")
    return space["_dataset_ranges_from_types"], space["_trim_ranges_by_post_age"]


# --- Random cases -----------------------------------------------------------------------------

def flat(*xs):
    out = []
    for x in xs:
        out += flat(*x) if isinstance(x, (list, tuple)) else [int(x)]
    return out


def counted(xs):
    return [len(xs), *xs]


def post(i, author, created, repost=0, video=0, source=0):
    return [0, i, author, created, 0, repost, video, 0, 0, source, 0, 0]


def store(*events):
    return " ".join(map(str, ["store", *flat(50, 30, 9, counted([7]), 0, 1, counted(events))]))


# The order effects proved in Retrieval.lean, replayed through the Rust store with these limits.
# After the first -1 come the video timelines of users 1 to 4, which stay empty.
WITNESSES = {
    "video overflow hides an original": (
        store(post(1, 7, 901, video=1), *[post(i, 7, 900 + i, repost=1, video=1) for i in (2, 3, 4, 5)]), "5 4 3"),
    "the same posts without the last repost": (
        store(post(1, 7, 901, video=1), *[post(i, 7, 900 + i, repost=1, video=1) for i in (2, 3, 4)]), "1 4 3 2"),
    "redelivery duplicates a repost": (
        store(post(5, 8, 901, video=1), post(6, 7, 902, repost=1, source=5), post(8, 7, 903, video=1),
              post(9, 7, 904, video=1), post(10, 7, 905, video=1), [1, 5, 906], post(11, 7, 906, video=1),
              post(6, 7, 902, repost=1, source=5)), "11 10 9 6 6"),
    "a full first dataset removes the cold list": ("reply 10000 2 2 1 2 21 9 22 8 13 1 31 99", "1 21 9 1 22 8"),
    "a short first dataset repeats a cold post": ("reply 10000 5 2 1 2 12 9 11 5 13 1 11 5", "1 12 9 1 11 5 13 11 5"),
}


def make_cases(rng):
    r = rng.randint
    cases = []

    def add(kind, *xs):
        cases.append(" ".join([kind, *map(str, flat(*xs))]))

    for _ in range(CASES):
        def codes():
            row = [rng.choice([0, 1, 255]) for _ in range(6)]
            if r(0, 7) == 0:
                row[r(0, 5)] = rng.choice([-1, 256])
            return counted(row[:rng.choice([6] * 9 + [4])])
        ids = rng.sample(range(1, 60), 25)
        add("sid", rng.choice([0, 1, 1, 2, 3]), r(0, 7), r(0, 6), r(0, 20), counted([[i, i + 100, codes()] for i in ids]),
            counted([[i, codes()] for i in rng.sample(range(1, 60), r(0, 5))]))
        add("merge", counted([counted([[r(1, 9), r(-5, 5)] for _ in range(r(0, 6))]) for _ in range(r(0, 5))]))
        add("signals", r(0, 8), counted([[r(1, 6), r(0, 4)] for _ in range(r(0, 12))]))
        add("labels", counted([[r(1, 3), r(-3, 3)] for _ in range(r(0, 10))]))
        sets = [[t, counted([[r(0, 6), r(-9, 9)] for _ in range(r(1, 6))])] for t in rng.sample([1, 13, 14, 7], r(1, 4))]
        add("reply", r(0, 7), r(0, 14), counted(sets))
        add("counts", [r(-3, 9) for _ in range(18)])
        events = []
        for _ in range(r(0, 25)):
            if r(0, 9) == 0:
                events.append([1, r(1, 14), r(NOW - 20, NOW)])
                continue
            # A post ID fixes its author, time and kind but redelivery and arrival order are free.
            i = r(1, 14)
            fixed = random.Random(f"{len(cases)}/{i}")
            f = fixed.randint
            kind = fixed.choice(["post", "post", "reply", "repost"])
            events.append([0, i, fixed.choice([1, 1, 1, 2, 3, 4]), NOW - fixed.choice([f(0, 20), f(0, 20), f(98, 103)]), kind == "reply",
                           kind == "repost", f(0, 1), f(1, 14) if kind == "reply" else 0, f(0, 4) if kind == "reply" else 0,
                           f(1, 14) if kind == "repost" else 0, f(0, 5) if kind == "repost" else 0, f(0, 14)])
        add("store", r(0, 3), r(0, 3), r(1, 5), counted(rng.sample([1, 2, 3, 4], r(0, 4))),
            counted(rng.sample(range(1, 15), r(0, 3))), r(0, 3) > 0, counted(events))
    return cases


def main():
    require(len(sys.argv) == 2, __doc__)
    upstream = Path(sys.argv[1]).resolve()
    files = {}
    for name, digest in DIGESTS.items():
        data = (upstream / name).read_bytes()
        require(sha256(data).hexdigest() == digest, f"{name} is not the pinned file")
        files[name] = data.decode()
    print(f"Source: {len(files)} pinned files match")
    for name, texts in PINNED_TEXT.items():
        flatfile = " ".join(files[name].split())
        for text in texts:
            require(" ".join(text.split()) in flatfile, f"{name} lacks {text!r}")
    print(f"Source: {sum(map(len, PINNED_TEXT.values()))} constants and expressions found")

    rng = random.Random(SEED)
    with TemporaryDirectory(prefix="x-retrieval-") as name:
        tmp = Path(name)
        check_lean(tmp)
        cases = [line for line, _ in WITNESSES.values()] + make_cases(rng)
        # Python and floating-point cases carry their expected answers.
        expected = {}
        ranges, trim = python_methods(files["phoenix/xrex/inference/model_runner.py"])
        for _ in range(CASES):
            types = [t for _ in range(rng.randint(0, 5)) for t in [rng.choice([1, 7, 13, 14])] * rng.randint(1, 3)]
            got = ranges(types)
            line = " ".join(map(str, ["ranges", *counted(types)]))
            expected[line] = [-1] if got is None else flat(*[[v, *se] for v, se in got.items()])
            # Times are multiples of 125 ms, which are exact in binary seconds.
            ids = sorted(125 * rng.randint(1, 40) << 22 for _ in range(rng.randint(1, 12)))
            cutoff, large_k = 125 * rng.randint(1, 45), rng.randint(0, 8)
            Clock.now = (cutoff + 1000) / 1000
            holder = type("Runner", (), {"cold_start_max_age_seconds": 1.0, "large_k": large_k})
            start, stop = trim(holder, {13: (0, len(ids))}, ids)[13]
            require(stop == len(ids), "trim moved the end")
            expected[" ".join(map(str, ["trim", cutoff << 22, large_k, *counted(ids)]))] = [start]
        # nextPowerOfTwo in IEEE doubles with this machine's libm, at every power of two and its neighbours.
        for count in sorted({n for e in range(31) for n in (2**e - 1, 2**e, 2**e + 1) if n < 2**30}):
            power = 1.0 if count == 0 else math.floor(math.log(count) / math.log(2)) + 1
            expected[f"power {count}"] = [int(2.0**power)]
        (tmp / "rust.txt").write_text("\n".join(cases) + "\n")
        (tmp / "all.txt").write_text("\n".join([*cases, *expected]) + "\n")
        (tmp / "excerpts.rs").write_text(rust_program(files))
        run(["rustc", "--edition=2024", "-Adead_code", tmp / "excerpts.rs", "-o", tmp / "excerpts"])
        actual = run([tmp / "excerpts", tmp / "rust.txt"]).splitlines()
        for (what, (_, want)), got in zip(WITNESSES.items(), actual):
            require(got.removesuffix(" -1" * 5) == want, f"{what}: source gives {got}")
            print(f"Reproduced in the Rust source: {what} ({want})")
        actual += [" ".join(map(str, v)) for v in expected.values()]
        (tmp / "Driver.lean").write_text((ROOT / "Retrieval.lean").read_text() + fill(LEAN_DRIVER))
        model = run(["lean", "--run", tmp / "Driver.lean", tmp / "all.txt"]).splitlines()
        inputs = [*cases, *expected]
        require(len(actual) == len(model) == len(inputs), f"{len(actual)} {len(model)} {len(inputs)} outputs")
        tally, floats = {}, []
        for line, a, m in zip(inputs, actual, model):
            kind = line.split(" ", 1)[0]
            if a != m and kind == "power":
                floats.append(f"{line.split()[1]}: double {a}, exact {m}")
                continue
            require(a == m, f"{line}\n  source {a}\n  model  {m}")
            n, nonempty = tally.get(kind, (0, 0))
            tally[kind] = (n + 1, nonempty + any(x != "-1" for x in a.split()))
        print("Source and Lean agree:")
        for kind, (n, nonempty) in tally.items():
            print(f"  {kind:8} {n:5} cases, {nonempty} with output")
        print("Double-precision nextPowerOfTwo differs from the exact model at:", *(floats or ["nowhere tested"]), sep="\n  ")


if __name__ == "__main__":
    main()
