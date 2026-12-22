"""Check SideEffects.lean against the pinned Home Mixer source.

usage: python3 -B checks/SideEffects.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. RequestFlow.lean and
Thunder.lean have their own checks. This one covers what SideEffects.lean adds:

1. Every upstream file read here has the pinned digest.
2. SideEffects.lean and its imports compile without warnings and use only the
   standard axioms.
3. Constants, switch defaults, cache-key arguments and the two lists of side effects
   are the ones that the model and the notes name.
4. The pipeline clones the result for its side effects, starts them after the last
   stage and returns without waiting. Every access to a shared cell of the query is
   listed here. No released side effect writes one.
5. X's own cache selection, history writer, history reader, trimming, timestamp list,
   device refresh and frame rule run on random cases and must return what the Lean
   definitions return. The method text is taken from the pinned files and compiled
   against small stand-ins for the query, thrift, proto and client types.

Redis and Manhattan themselves are not run. The stand-in history client is a sorted
map with the source's key and scan limit.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
IMPORTS = ["Entry", "Filters", "Retrieval", "FilterComposition", "Thunder", "RequestFlow"]
SEED = 20261222
CASES = {"cache": 1500, "history": 500, "stamps": 300, "device": 400, "frame": 400}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = r"\b(sorry|axiom|native_decide|implemented_by|extern|csimp|opaque|unsafe|partial)\b"
EFFECTS = "home-mixer/side_effects/"
DIGESTS = {
    "candidate-pipeline/candidate_pipeline.rs":
        "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "home-mixer/ads/drops.rs":
        "09f48a85c828ea175cf0dcc82308b6d168b02bae84e40d1cf68ca599089f15e2",
    "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs":
        "50c53370c419cb30892d6d6f2c079afd0c813bbc6976cf896904da2585a8914e",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/clients/served_history_client.rs":
        "f6e7d201c3f7b83fa77bf8bd18d01481b328574499ea2861b5c774cf5dbe70c7",
    "home-mixer/frames/catalog.rs":
        "9bf38c52c30027d1c379456b8e2bdc2c090749ec2bce2191756392d163d130c0",
    "home-mixer/models/candidate.rs":
        "1bdc70147687dc5a11b91f9cd6a04fda4d75cfbb7e1842f36a396ade43845ed3",
    "home-mixer/models/in_network_reply.rs":
        "816345baa82041cc965291148d412a30caab6cb42114ca151661b959a7e099d1",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/params/config.rs":
        "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/query_hydrators/cached_posts_query_hydrator.rs":
        "11893f8bd5bde8dc3238d22b6671a56552c8b5c67a0de2a5df38fb467469b917",
    "home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs":
        "aac1836046b3b8510be3f9c14b3249a9074206c3b7fe6ac68381f7252b7c1d6b",
    "home-mixer/query_hydrators/served_history_query_hydrator.rs":
        "4e3f1981b20906506efee68321ac1b5256139842a9bf3df838d272391486307e",
    "home-mixer/scored_posts_server.rs":
        "4a1effa9f8733d9874dcf9123d3a577335663027a76e0af53247d476f6be7f56",
    EFFECTS + "frame_dismissal_side_effect.rs":
        "b093503384c7d31d5fadeb83b4a119723d8340b6acb8bee23f9d3e4d498ea7a0",
    EFFECTS + "record_device_account_side_effect.rs":
        "1d8e199790e8de99f37ba9785439f4557ff2f275ea01111ae2e7fc447d46b4ae",
    EFFECTS + "redis_post_candidate_cache_side_effect.rs":
        "c81beba066a49a371f974493450017f7b25f63f1b1c61424eb39495590136dac",
    EFFECTS + "truncate_served_history_side_effect.rs":
        "3b316655e84e481d458fa931d33ca1601bca8f9053649dcb2ee418fcdcfe6c90",
    EFFECTS + "update_past_request_timestamps_side_effect.rs":
        "83363de0d50e0152bf8fbd0fc7cbae0500cd1f0e00fda97e08d1b6397c1b3879",
    EFFECTS + "update_served_history_side_effect.rs":
        "b119603dc8f1678d511a28e4707f4204cffe42f9f5f06431899ee9537543fcc5",
    "home-mixer/sources/thunder_source.rs":
        "44e39821f15bcf5194ea7c92c8a0607426991fcd1ce35d633219a3d37cdcadd9",
}
DEFAULTS = {
    "MaxPostsToCache": "750", "VideoCarouselExtraCandidates": "30", "EnableCachedPosts": "true",
    "SkipCachedPostsOnExplicitRefresh": "false", "RescoreCachedPostsAlways": "false",
    "EnableCachedCritic": "false", "EnableUrtMigrationComponents": "true",
    "EnableServedFilterAllRequests": "true", "ExcludeServedTweetIdsDuration": "10",
    "ExcludeServedTweetIdsNumber": "100", "EnableCrossPlatformServedIds": "false",
    "WhoToFollowFatigueHours": "30", "FeedSurveyFatigueMinutes": "1440",
    "VideoCarouselFatigueMinutes": "60", "EnableVideoCarousel": "false", "ThunderMaxResults": "1200",
}
INNER = ["PhoenixExperiments", "RerankingKafka", "RetrievalCandidatesKafka", "RedisPostCandidateCache",
         "ScoredStats", "ResponseDiversityStats", "SerendipityStats", "AuthorServedMetrics",
         "MutualFollowStats", "Debug", "PhoenixRequestCache", "TeacherScore", "RecordDeviceAccount"]
OUTER = ["ads_injection_logging", "funnel_trace", "served_ad_history", "publish_seen_ids",
         "served_candidates", "client_events", "served_event", "video_carousel_candidates",
         "ResponseStats", "UpdatePastRequestTimestamps", "UpdateServedHistory", "TruncateServedHistory",
         "served_slate_cache", "FrameDismissal"]
# Query fields that can change behind a shared reference, and every first method call on them.
CELLS = ["in_network_replies", "following_pagination_meta", "ad_drops", "video_carousel",
         "video_carousel_ctr_model", "served_post_score_infos"]
ACCESS = {
    ("candidate_hydrators/following_replied_users_hydrator.rs", "in_network_replies", "get"),
    ("filters/ad_adjacent_served_filter.rs", "ad_drops", "extend"),
    ("filters/video_carousel_filter.rs", "video_carousel", "set"),
    ("following_feed_server.rs", "following_pagination_meta", "get"),
    ("query_hydrators/video_carousel_ctr_model_query_hydrator.rs", "video_carousel_ctr_model", "get"),
    ("query_hydrators/video_carousel_ctr_model_query_hydrator.rs", "video_carousel_ctr_model", "set"),
    ("scored_posts_server.rs", "served_post_score_infos", "set"),
    ("scored_posts_server.rs", "video_carousel", "get"),
    ("selectors/blender_selector.rs", "ad_drops", "extend"),
    ("selectors/following_blender_selector.rs", "ad_drops", "extend"),
    ("side_effects/ads_injection_logging_side_effect.rs", "ad_drops", "read"),
    ("side_effects/funnel_trace_side_effect.rs", "ad_drops", "read"),
    ("side_effects/phoenix_request_cache_side_effect.rs", "served_post_score_infos", "get"),
    ("side_effects/video_carousel_candidates_kafka_side_effect.rs", "video_carousel", "get"),
    ("sources/reverse_chron_posts_source.rs", "following_pagination_meta", "set"),
    ("sources/thunder_source.rs", "in_network_replies", "set"),
    ("util/video_carousel.rs", "video_carousel_ctr_model", "get"),
}


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(*args, stdin=None, **env):
    done = subprocess.run([str(a) for a in args], text=True, input=stdin, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env={**os.environ, **env})
    need(done.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{done.stdout[-5000:]}")
    return done.stdout


def flat(text):
    return " ".join(text.split())


def balanced(text, head):
    """The one item that starts with `head`, through its closing brace."""
    need(text.count(head) == 1, f"found {head!r} {text.count(head)} times")
    start = text.index(head)
    depth = 0
    for i in range(text.index("{", start), len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start:i + 1]
    raise SystemExit("FAILED: unbalanced braces")


def shipped(text):
    """Rust text before its test module."""
    return re.split(r"^#\[cfg\(test\)\]\s*\n(?:pub )?mod ", text, flags=re.M)[0]


def ordered(text, parts, where):
    at = 0
    for part in parts:
        found = text.find(part, at)
        need(found >= 0, f"{where}: {part!r} is missing or out of order")
        at = found + len(part)


class Source:
    def __init__(self, root):
        self.root = Path(root).resolve()
        for path, digest in DIGESTS.items():
            file = self.root / path
            need(file.is_file(), f"no {path} under {root}")
            need(sha256(file.read_bytes()).hexdigest() == digest, f"{path} is not the pinned file")

    def text(self, path):
        need(path in DIGESTS, f"{path} is not pinned")
        return shipped((self.root / path).read_text())


# ---------------------------------------------------------------- source text

def check_constants(src, lean):
    params = src.text("home-mixer/params/param.rs")
    for name, default in DEFAULTS.items():
        found = re.search(rf"param!\(\s*{name},\s*\w+,\s*\"[^\"]+\",\s*(\w+)\s*\);", params)
        need(found and found[1] == default, f"default of {name} is not {default}")
    writer = src.text(EFFECTS + "redis_post_candidate_cache_side_effect.rs")
    client = src.text("home-mixer/clients/served_history_client.rs")
    reader = src.text("home-mixer/query_hydrators/cached_posts_query_hydrator.rs")
    device = src.text("home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs")

    def const(text, name):
        value = re.search(rf"const {name}: \w+ = ([^;]+);", text)
        need(value, f"no constant {name}")
        return value[1]
    need("DEVICE_ACCOUNTS_WINDOW_MS: i64 = params::MAX_POST_AGE as i64 * 1000;" in device,
         "the device window changed")
    age = const(src.text("home-mixer/params/config.rs"), "MAX_POST_AGE")
    refresh = const(device, "DEVICE_ACCOUNT_REFRESH_MS")
    need(re.fullmatch(r"[\d* ]+", age) and re.fullmatch(r"[\d* ]+", refresh), "a duration is not a product")
    pinned = [int(const(writer, "REDIS_TTL_SECONDS")) * 1000, int(DEFAULTS["MaxPostsToCache"]),
              int(DEFAULTS["VideoCarouselExtraCandidates"]), int(const(reader, "MIN_CACHED_POSTS_THRESHOLD")),
              int(const(client, "SCAN_LIMIT")), eval(age) * 1000, eval(refresh)]
    need(pinned == lean, f"constants: source {pinned}, Lean {lean}")
    # Both sides of the cache build the key from the same four fields.
    for text, query in ((writer, "input.query"), (reader, "query")):
        call = flat(balanced(text.replace("cached_posts_key(", "cached_posts_key{").replace(
            f"{query}.exclude_videos,\n        );", f"{query}.exclude_videos,\n        }}"),
            "redis_client::cached_posts_key{"))
        need(re.findall(r"(?:\w+\.)*(\w+),", call) == ["user_id", "topic_ids", "in_network_only", "exclude_videos"],
             f"cache key arguments changed: {call}")
    need(".set_ex(cache_key.clone(), compressed_payload, REDIS_TTL_SECONDS)" in flat(writer).replace("client .", "client."),
         "the cache write is not a SET with a TTL")
    need("expire" not in reader and "get_ex" not in reader, "a cache read now touches the TTL")
    for part in ("(i64::MAX - served_time_ms).to_be_bytes()", "(i64::MAX - ts).to_be_bytes()",
                 "history.served_time_ms = Some(i64::MAX - inverted);", "ConsistencyLevel::SoftDcReadMyWrites",
                 "SCAN_LIMIT,"):
        need(part in client, f"served_history_client.rs no longer has {part}")
    skipped = re.findall(r"#\[serde\(skip\)\]\s*pub (\w+):", src.text("home-mixer/models/candidate.rs"))
    need(skipped == ["ranker_vm_rank", "video_embedding", "post_engagement_counts", "post_engagers",
                     "author_engagement_counts", "immersive_post_counts", "immersive_author_engagement_counts"],
         f"fields left out of the cache changed: {skipped}")


def side_effect_list(text):
    found = re.findall(r"let side_effects: Arc<Vec<[^=]*>> =\s*Arc::new\(vec!\[(.*?)\n            \]\);", text, re.S)
    need(len(found) == 1, f"{len(found)} side effect lists")
    entries = re.split(r"\n                (?=Box)", found[0])
    return [re.sub(r"SideEffect$", "", re.match(r"Box::new\((\w+)", e.strip())[1]) for e in entries if e.strip()]


def check_response(src):
    inner = side_effect_list(src.text("home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"))
    outer = side_effect_list(src.text("home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs"))
    need(inner == INNER, f"inner side effects: {inner}")
    need(outer == OUTER, f"outer side effects: {outer}")
    pipeline = src.text("candidate-pipeline/candidate_pipeline.rs")
    stages = flat(balanced(pipeline, "    async fn execute_stages("))
    ordered(stages, [
        "self.hydrate_query(query).await", "self.fetch_candidates(", "self.filter(", "self.score(",
        "self.select(", ".hydrate_post_selection(", "self.filter_post_selection(",
        "final_candidates.split_off( self.result_size_for(&hydrated_query) .min(final_candidates.len()), );",
        "non_selected_candidates.extend(truncated_candidates);",
        "self.finalize(&hydrated_query, &mut final_candidates);",
        "let arc_hydrated_query = Arc::new(hydrated_query);",
        "let input = Arc::new(SideEffectInput { query: arc_hydrated_query.clone(), "
        "selected_candidates: final_candidates.clone(), non_selected_candidates, });",
        "self.run_side_effects(input);",
        "PipelineResult { retrieved_candidates, filtered_candidates, selected_candidates: final_candidates, "
        "query: arc_hydrated_query, } }"], "execute_stages")
    need(stages.count("run_side_effects") == 1, "side effects run more than once")
    effects = flat(balanced(pipeline, "    fn run_side_effects("))
    ordered(effects, ["tokio::spawn(", ".filter(|se| se.enable(input.query.clone()))",
                      ".map(|se| se.run(input.clone(), PipelineStage::SideEffect));",
                      "let _ = join_all(futures).await;"], "run_side_effects")
    need(effects.endswith("}, )); }"), "run_side_effects no longer drops its task handle")
    # Shared cells: which exist, and every use of one outside tests.
    query = src.text("home-mixer/models/query.rs")
    struct = balanced(query, "pub struct ScoredPostsQuery {")
    cells = re.findall(r"pub (\w+):\s*(?:Arc<OnceLock<|Arc<AdDrops>|InNetworkReplies)", struct)
    need(sorted(cells) == sorted(CELLS), f"shared cells of the query: {cells}")
    need(not re.search(r"Mutex|RwLock|\bRefCell|\bCell<|Atomic|OnceCell|LazyLock", struct), "a new kind of shared cell")
    need("pub type InNetworkReplies = OnceLock<" in src.text("home-mixer/models/in_network_reply.rs"),
         "InNetworkReplies is not a write-once cell")
    drops = src.text("home-mixer/ads/drops.rs")
    need("pub struct AdDrops(Mutex<Vec<DroppedAd>>);" in drops and
         re.findall(r"fn (\w+)", balanced(drops, "impl AdDrops {")) == ["extend", "read"], "AdDrops changed")
    need(not re.search(r"OnceLock|Mutex|RwLock|RefCell|\bCell<|Atomic|OnceCell",
                       src.text("home-mixer/models/candidate.rs")), "a candidate has a shared cell")
    files = sorted((src.root / "home-mixer").rglob("*.rs"))
    need(len(files) > 300, "home-mixer is incomplete")
    seen = set()
    methods = "get|set|get_or_init|take|into_inner|get_mut|extend|read|lock|clone|swap|replace"
    for file in files:
        path = str(file.relative_to(src.root / "home-mixer"))
        text = shipped(file.read_text())
        if path.endswith("tests.rs"):
            continue
        for m in re.finditer(rf"\b({'|'.join(CELLS)})\s*\.\s*({methods})\b", text):
            seen.add((path, m[1], m[2]))
        if path.startswith("side_effects/"):
            need(not re.search(r"Arc::(get_mut|make_mut|try_unwrap|into_inner|unwrap_or_clone)|\bunsafe\b|\*mut\b|transmute",
                               text), f"{path} can change what it was given")
            need(not re.search(rf"&(?:mut )?(?:\w+\.)*({'|'.join(CELLS)})\b", text), f"{path} passes on a shared cell")
    need(seen == ACCESS, f"shared cells are used elsewhere: {sorted(seen ^ ACCESS)}")
    need(not any(p.startswith("side_effects/") and m not in ("get", "read") for p, _, m in ACCESS),
         "a side effect writes a shared cell")
    server = flat(src.text("home-mixer/scored_posts_server.rs"))
    ordered(server, ["self.phoenix_candidate_pipeline.execute_traced(query).await;",
                     "let scored_posts = candidates_to_scored_posts( &pipeline_result.query, "
                     "&pipeline_result.selected_candidates, );",
                     "let video_carousel = pipeline_result .query .video_carousel .get()"], "scored_posts_server.rs")
    return len(inner) + len(outer)


# ------------------------------------------------------------------- both sides

STUBS = r"""
#![allow(dead_code, unused, non_camel_case_types, mismatched_lifetime_syntaxes)]
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};
use std::io::BufRead;
use std::sync::Arc;
pub trait Param { type V; fn read(p: &Params) -> Self::V; }
#[derive(Default)] pub struct Params { cap: usize, extras: usize }
impl Params { pub fn get<P: Param>(&self, _: P) -> P::V { P::read(self) } }
pub struct MaxPostsToCache;
impl Param for MaxPostsToCache { type V = usize; fn read(p: &Params) -> usize { p.cap } }
pub struct VideoCarouselExtraCandidates;
impl Param for VideoCarouselExtraCandidates { type V = usize; fn read(p: &Params) -> usize { p.extras } }
pub struct EnableUrtMigrationComponents;
impl Param for EnableUrtMigrationComponents { type V = bool; fn read(_: &Params) -> bool { true } }
fn is_prod() -> bool { true }
#[derive(Default)] pub struct PostCandidate { tweet_id: u64, weighted_score: Option<f64>, carousel_only: bool, key: i64 }
pub struct CarouselScoring;
impl CarouselScoring {
    fn from_query(_: &ScoredPostsQuery) -> Self { Self }
    fn rank(&self, a: &PostCandidate, b: &PostCandidate) -> std::cmp::Ordering { b.key.cmp(&a.key) }
}
#[derive(Default, PartialEq, Clone, Copy)] pub enum RequestType_ { #[default] ForYou, Following, RankedFollowing }
#[derive(PartialEq)] pub enum RequestContext { BackgroundFetch, Other }
impl RequestContext { fn parse(_: &str) -> Self { Self::Other } }
#[derive(Clone, Default)] pub struct NonPollingTimestamps {
    non_polling_timestamps_ms: Vec<i64>, most_recent_home_latest_non_polling_timestamp_ms: Option<i64> }
impl NonPollingTimestamps { fn new(a: Vec<i64>, b: Option<i64>) -> Self {
    Self { non_polling_timestamps_ms: a, most_recent_home_latest_non_polling_timestamp_ms: b } } }
#[derive(Default)] pub struct ScoredPostsQuery {
    params: Params, user_id: u64, request_time_ms: i64, request_id: u64, client_app_id: i32,
    request_type: RequestType_, request_context: String, is_polling: bool, has_cached_posts: bool,
    served_history: Vec<ServedHistory>, non_polling_timestamps: Option<NonPollingTimestamps>,
    device_accounts_read: bool, device_account_seen_ms: Option<i64>, frame_dismissals: Option<HashMap<String, i64>>,
}
pub struct SideEffectInput<Q, C> { query: Arc<Q>, selected_candidates: Vec<C>, non_selected_candidates: Vec<C> }
#[derive(Clone, Copy, PartialEq, Debug)] pub struct EntityIdType(u8);
impl EntityIdType {
    const TWEET: Self = Self(0); const PROMOTED_TWEET: Self = Self(1); const WHO_TO_FOLLOW: Self = Self(2);
    const PROMPT: Self = Self(3); const ANNOTATION: Self = Self(4); const VIDEO_CAROUSEL_MODULE: Self = Self(6);
}
mod frames { pub const FRAME_ENTITY_TYPE: super::EntityIdType = super::EntityIdType(5); }
pub struct OrderedFloat; impl From<f64> for OrderedFloat { fn from(_: f64) -> Self { Self } }
pub struct TweetScoreV1 { score: OrderedFloat, served_type: Option<String>, debug_info: Option<()>,
    prediction_request_id: Option<i64>, topics: Option<()>, tags: Option<()>, predicted_scores: Option<()> }
pub enum TweetScore { TweetScoreV1(TweetScoreV1) }
pub struct ItemIds { tweet_id: Option<i64>, source_tweet_id: Option<i64>, quote_tweet_id: Option<i64>,
    source_author_id: Option<i64>, quote_author_id: Option<i64>, in_reply_to_tweet_id: Option<i64>,
    in_reply_to_author_id: Option<i64>, article_id: Option<i64>, tweet_score: Option<TweetScore>,
    entry_id_to_replace: Option<()>, user_id: Option<i64>, impression_id: Option<String> }
pub struct EntryWithItemIds { entity_type: EntityIdType, sort_index: Option<i64>, size: Option<i16>, item_ids: Option<Vec<ItemIds>> }
pub struct ServedHistory { request_type: (), entries: Arc<Vec<EntryWithItemIds>>, served_id: Option<i64>, served_time_ms: Option<i64> }
#[derive(Default)] pub struct ScoredPost { tweet_id: u64, author_id: u64, retweeted_tweet_id: u64, retweeted_user_id: u64,
    in_reply_to_tweet_id: u64, prediction_request_id: u64, served_type: i32, score: f32, ancestors: Vec<u64> }
#[derive(Default)] pub struct PushToHomePost { tweet_id: u64, author_id: u64, in_reply_to_tweet_id: u64, served_type: i32 }
#[derive(Default)] pub struct AdIndexInfo { post_id: i64, author_id: i64, impression_id: i64 }
pub struct Rec { user_id: i64 }
pub struct WtfResponse { user_recommendations: Vec<Rec> }
pub struct WhoToFollowModule { who_to_follow_response: Option<WtfResponse> }
pub struct Frame { fetch_route: String }
pub struct VideoCarouselModule { videos: Vec<ScoredPost> }
pub enum FeedItemKind { Post(ScoredPost), Ad(AdIndexInfo), WhoToFollow(WhoToFollowModule), Prompt(()),
    PushToHome(PushToHomePost), Frame(Frame), FeedSurvey(()), VideoCarousel(VideoCarouselModule) }
pub struct FeedItem { item: Option<FeedItemKind> }
#[derive(Clone, Copy)] pub enum ServedType { Undefined }
impl ServedType { fn try_from(_: i32) -> Result<Self, ()> { Err(()) } fn as_str_name(&self) -> &'static str { "" } }
fn upper_snake_to_pascal(s: &str) -> String { s.into() }
fn app_id_to_served_history_id(_: i32) -> i32 { 0 }
fn request_type(_: &ScoredPostsQuery) {}
#[derive(Clone, Copy)] pub struct TimelineType;
impl TimelineType { fn for_request(_: RequestType_) -> Self { Self } }
/// A partition of the history store. Keys are the source's inverted times, scanned upward.
#[derive(Default)] pub struct Store { map: RefCell<BTreeMap<[u8; 8], Arc<Vec<EntryWithItemIds>>>> }
SCAN_LIMIT
impl Store {
    fn put(&self, _: u64, _: TimelineType, _: i32, served_time_ms: i64, h: &ServedHistory) -> Result<(), String> {
        self.map.borrow_mut().insert((i64::MAX - served_time_ms).to_be_bytes(), h.entries.clone()); Ok(()) }
    fn delete(&self, _: u64, _: TimelineType, _: i32, times: &[i64]) -> Result<(), String> {
        for &ts in times { self.map.borrow_mut().remove(&(i64::MAX - ts).to_be_bytes()); } Ok(()) }
    fn rows(&self) -> Vec<ServedHistory> {
        self.map.borrow().iter().map(|(k, v)| ServedHistory { request_type: (), entries: v.clone(), served_id: None,
            served_time_ms: Some(i64::MAX - i64::from_be_bytes(*k)) }).collect() }
    fn scan(&self) -> Vec<ServedHistory> { let mut r = self.rows(); r.truncate(SCAN_LIMIT as usize); r }
}
#[derive(Default)] pub struct Stamps { got: RefCell<Vec<i64>> }
impl Stamps { fn put(&self, _: u64, n: &NonPollingTimestamps) -> Result<(), String> {
    *self.got.borrow_mut() = n.non_polling_timestamps_ms.clone(); Ok(()) } }
#[derive(Default)] pub struct Redis { got: RefCell<Option<i64>> }
impl Redis { fn zadd_prune_expire(&self, _: u8, at: i64, _: Vec<u8>, _: i64, _: u64) -> Result<(), String> {
    *self.got.borrow_mut() = Some(at); Ok(()) } }
fn device_accounts_key(_: &ScoredPostsQuery) -> Option<u8> { Some(0) }
#[derive(Clone, Copy)] pub struct Fatigue { dismissal_key: &'static str, served_key: &'static str, window: i64 }
impl Fatigue { fn window_ms(self, _: &ScoredPostsQuery) -> Option<i64> { Some(self.window) } }
pub struct FrameDef { fatigue: Option<Fatigue> }
"""
MAIN = r"""
fn post(id: u64, rt: u64, anc: &str) -> ScoredPost {
    let ancestors = anc.split('/').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
    ScoredPost { tweet_id: id, retweeted_tweet_id: rt, ancestors, ..Default::default() }
}
fn item(text: &str) -> FeedItem {
    let f: Vec<&str> = text.split(':').collect();
    let n = |i: usize| f[i].parse::<u64>().unwrap();
    FeedItem { item: match f[0] {
        "post" => Some(FeedItemKind::Post(post(n(1), n(2), f[3]))),
        "ad" => Some(FeedItemKind::Ad(AdIndexInfo { post_id: n(1) as i64, ..Default::default() })),
        "wtf" => Some(FeedItemKind::WhoToFollow(WhoToFollowModule { who_to_follow_response:
            if n(1) == 0 { None } else { Some(WtfResponse { user_recommendations: (0..n(2) as i64).map(|user_id| Rec { user_id }).collect() }) } })),
        "prompt" => Some(FeedItemKind::Prompt(())),
        "push" => Some(FeedItemKind::PushToHome(PushToHomePost { tweet_id: n(1), ..Default::default() })),
        "frame" => Some(FeedItemKind::Frame(Frame { fetch_route: f[1].into() })),
        "survey" => Some(FeedItemKind::FeedSurvey(())),
        "carousel" => Some(FeedItemKind::VideoCarousel(VideoCarouselModule {
            videos: f[1].split('/').filter(|x| !x.is_empty()).map(|x| post(x.parse().unwrap(), 0, "")).collect() })),
        _ => None } }
}
fn list<T: std::fmt::Display>(xs: impl IntoIterator<Item = T>) -> String {
    xs.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}
fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let n = |i: usize| w[i].parse::<i64>().unwrap();
        let mut q = ScoredPostsQuery::default();
        println!("{}", match w[0] {
            "cache" => {
                q.params = Params { cap: n(1) as usize, extras: n(2) as usize };
                q.has_cached_posts = n(3) != 0;
                let weights = [None, Some(f64::NAN), Some(f64::NEG_INFINITY), Some(-1.0), Some(-0.0), Some(0.5),
                               Some(1.0), Some(2.5), Some(f64::INFINITY)];
                let all: Vec<PostCandidate> = w[6].split(',').enumerate().map(|(i, c)| {
                    let v: Vec<i64> = c.split(':').map(|x| x.parse().unwrap()).collect();
                    PostCandidate { tweet_id: i as u64, weighted_score: weights[v[0] as usize], carousel_only: v[1] != 0, key: v[2] }
                }).collect();
                let all: Vec<PostCandidate> = (0..n(5)).map(|i| PostCandidate { tweet_id: 1000 + i as u64,
                    weighted_score: Some(1.0), ..Default::default() }).chain(all).collect();
                let cut = (n(4) as usize).min(all.len());
                let cached_posts = RedisPostCandidateCacheSideEffect::get_candidates_to_cache(&q, &all[..cut], &all[cut..]);
                CACHE_RULE
                let on = RedisPostCandidateCacheSideEffect.enable(Arc::new(q));
                format!("{} {} {}", on, has_cached_posts, list(cached_posts.iter().map(|c| c.tweet_id)))
            }
            "history" => {
                let (now, minutes, cap) = (n(1), n(2) as u32, n(3) as usize);
                let update = UpdateServedHistorySideEffect { client: Store::default() };
                let mut trim = TruncateServedHistorySideEffect { client: Store::default() };
                let store = update.client;
                let mut update = UpdateServedHistorySideEffect { client: store };
                for op in w[4].split(';') {
                    let (time, rest) = op.split_once('=').unwrap();
                    q = ScoredPostsQuery { request_time_ms: time.parse().unwrap(), ..Default::default() };
                    if rest == "trim" {
                        q.served_history = update.client.scan();
                        std::mem::swap(&mut update.client, &mut trim.client);
                        let q = Arc::new(q);
                        if trim.enable(q.clone()) {
                            trim.side_effect(Arc::new(SideEffectInput { query: q, selected_candidates: vec![], non_selected_candidates: vec![] })).unwrap();
                        }
                        std::mem::swap(&mut update.client, &mut trim.client);
                    } else {
                        let items = rest.split('+').filter(|x| !x.is_empty()).map(item).collect();
                        update.side_effect(Arc::new(SideEffectInput { query: Arc::new(q), selected_candidates: items, non_selected_candidates: vec![] })).unwrap();
                    }
                }
                let read = update.client.scan();
                let ids = recently_served_ids(read.iter(), now, minutes, cap);
                let on: Vec<bool> = (2..7).map(|k| is_module_eligible(&read, EntityIdType(k), minutes as i64 * 60_000, now)).collect();
                let rows = update.client.rows().iter().map(|r| format!("{}:{}", r.served_time_ms.unwrap(), r.entries.iter().map(|e| format!("{}[{}]",
                    e.entity_type.0, list(e.item_ids.iter().flatten().flat_map(|i| [i.tweet_id, i.source_tweet_id]).flatten()))).collect::<String>())).collect::<Vec<_>>().join(";");
                format!("{} {:?} {}", list(ids), on, rows)
            }
            "stamps" => {
                q.request_time_ms = n(1);
                let prior: Vec<i64> = w[2].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
                q.non_polling_timestamps = if n(3) == 0 { None } else { Some(NonPollingTimestamps::new(prior, None)) };
                let s = UpdatePastRequestTimestampsSideEffect { client: Stamps::default() };
                s.side_effect(Arc::new(SideEffectInput { query: Arc::new(q), selected_candidates: vec![], non_selected_candidates: vec![] })).unwrap();
                list(s.client.got.into_inner())
            }
            "device" => {
                q.request_time_ms = n(1);
                q.device_accounts_read = true;
                q.device_account_seen_ms = if n(2) == 0 { None } else { Some(n(3)) };
                let stored = q.device_account_seen_ms;
                let q = Arc::new(q);
                let s = RecordDeviceAccountSideEffect { redis_client: Redis::default() };
                if s.enable(q.clone()) {
                    s.side_effect(Arc::new(SideEffectInput { query: q, selected_candidates: vec![], non_selected_candidates: vec![] })).unwrap();
                }
                s.redis_client.got.into_inner().or(stored).unwrap().to_string()
            }
            "frame" => {
                q.request_time_ms = n(1);
                q.frame_dismissals = match n(2) { 0 => None, 1 => Some(HashMap::new()),
                    _ => Some(HashMap::from([("served".to_string(), n(3))])) };
                fatigued(&FrameDef { fatigue: Some(Fatigue { dismissal_key: "dismissed", served_key: "served", window: 5 }) }, &q).to_string()
            }
            other => panic!("{other}"),
        });
    }
}
"""


def plain(text):
    """The method without `async` and `.await`. The stand-in clients answer at once."""
    return re.sub(r"\s*\.await\b", "", text.replace("async fn", "fn"))


def build_rust(src, out):
    writer = src.text(EFFECTS + "redis_post_candidate_cache_side_effect.rs")
    update = src.text(EFFECTS + "update_served_history_side_effect.rs")
    trim = src.text(EFFECTS + "truncate_served_history_side_effect.rs")
    stamps = src.text(EFFECTS + "update_past_request_timestamps_side_effect.rs")
    device = src.text(EFFECTS + "record_device_account_side_effect.rs")
    cached = src.text("home-mixer/query_hydrators/cached_posts_query_hydrator.rs")
    history = src.text("home-mixer/query_hydrators/served_history_query_hydrator.rs")
    seen = src.text("home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs")
    config = src.text("home-mixer/params/config.rs")

    def const(text, name):
        return re.search(rf"(?:pub(?:\(crate\))? )?const {name}: [^;]+;", text)[0]
    limit = const(src.text("home-mixer/clients/served_history_client.rs"), "SCAN_LIMIT")
    parts = [STUBS.replace("\nSCAN_LIMIT\n", f"\n{limit}\n"),
             "mod params {\n" + const(config, "MAX_POST_AGE").replace("const", "const", 1) + "\n}"]
    parts += [const(cached, "MIN_CACHED_POSTS_THRESHOLD"), const(trim, "MAX_RESPONSES"),
              const(stamps, "MAX_NON_POLLING_TIMES"), const(seen, "DEVICE_ACCOUNTS_WINDOW_MS"),
              const(seen, "DEVICE_ACCOUNT_REFRESH_MS")]
    parts.append("pub struct RedisPostCandidateCacheSideEffect;\nimpl RedisPostCandidateCacheSideEffect {\n"
                 + balanced(writer, "    pub(crate) fn get_candidates_to_cache<'a>(")
                 + balanced(writer, "    fn enable(") + "\n}")
    parts += [balanced(update, f"fn {f}(") for f in (
        "build_entries", "build_post_entries", "nonzero", "build_tweet_entry", "build_ad_entry",
        "build_feed_survey_entry", "build_frame_entry", "build_prompt_entry", "build_push_to_home_entries",
        "build_wtf_entry", "build_video_carousel_entry")]
    body = plain(balanced(update, "    async fn side_effect("))
    need(body.count("            entries,\n") == 1, "ServedHistory is built differently")
    # The stand-in shares entries, so that a scan can copy them.
    body = body.replace("            entries,\n", "            entries: Arc::new(entries),\n")
    parts.append("pub struct UpdateServedHistorySideEffect { client: Store }\nimpl UpdateServedHistorySideEffect {\n"
                 + body + "\n}")
    for name, field, kind, text in (("TruncateServedHistory", "client", "Store", trim),
                                    ("UpdatePastRequestTimestamps", "client", "Stamps", stamps),
                                    ("RecordDeviceAccount", "redis_client", "Redis", device)):
        parts.append(f"pub struct {name}SideEffect {{ {field}: {kind} }}\nimpl {name}SideEffect {{\n"
                     + balanced(text, "    fn enable(") + plain(balanced(text, "    async fn side_effect(")) + "\n}")
    parts.append(balanced(history, "fn recently_served_ids<'a>("))
    parts.append(balanced(history, "pub(crate) fn is_module_eligible("))
    parts.append(balanced(src.text("home-mixer/frames/catalog.rs"), "fn fatigued("))
    rule = re.search(r"let has_cached_posts = cached_posts\b.*?;", cached, re.S)[0]
    text = "\n".join(parts) + MAIN.replace("CACHE_RULE", rule)
    text = text.replace("RequestType::RankedFollowing | RequestType::Following",
                        "RequestType_::RankedFollowing | RequestType_::Following")
    file = out / "effects.rs"
    file.write_text(text)
    run("rustc", "--edition=2024", "-C", "opt-level=1", "-o", out / "effects", file)
    return out / "effects"


PROBE = """import SideEffects
open ForYou ForYou.SideEffects
open RequestFlow (u64)

structure C where
  id : Nat
  weight : Option XFilters.F64
  only : Bool := false
  key : Int := 0

def byKey : Writer C where
  weight := C.weight
  only := C.only
  rank := fun xs => xs.mergeSort fun a b => decide (b.key ≤ a.key)
  rank_perm := fun xs => List.mergeSort_perm xs _

def weights : List (Option XFilters.F64) :=
  [none, some .nan, some .ninf, some (.fin (-1)), some (.fin 0), some (.fin (1 / 2)), some (.fin 1),
   some (.fin (5 / 2)), some .pinf]

def list {α} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)
def nats (s : String) : List Nat := (s.splitOn "/").filterMap String.toNat?

/-- An item, and whether Who to Follow has an account to show. -/
def item (s : String) : Entry.Item × Bool :=
  let f := s.splitOn ":"
  let n i := (f.getD i "").toNat!
  match f.headD "" with
  | "post" => (.post { tweetId := n 1, authorId := 0, retweetedTweetId := n 2, ancestors := nats (f.getD 3 "") }, false)
  | "ad" => (.ad (f.getD 1 ""), false)
  | "wtf" => (.whoToFollow (n 1 != 0), n 2 != 0)
  | "prompt" => (.prompt .cover, false)
  | "push" => (.pushToHome { tweetId := n 1 }, false)
  | "frame" => (.frame { payload := "", route := "", fetchRoute := f.getD 1 "" }, false)
  | "survey" => (.survey, false)
  | "carousel" => (.carousel ((nats (f.getD 1 "")).map fun i => { tweetId := i, authorId := 0 }), false)
  | _ => (.unset, false)

def code : Module → Nat
  | .tweet => 0 | .promoted => 1 | .whoToFollow => 2 | .prompt => 3 | .annotation => 4 | .frame => 5
  | .videoCarousel => 6

def history (h : Hist) (op : String) : Hist :=
  match op.splitOn "=" with
  | [t, "trim"] => let _ := t; delete (surplus (scan h)) h
  | [t, rest] =>
    let items := (rest.splitOn "+").filter (· != "") |>.map item
    -- Every Who to Follow item of one case has the same number of accounts.
    match record (fun s => u64 s.toNat!) (items.any (·.2)) t.toInt! (items.map (·.1)) with
    | some r => put r h
    | none => h
  | _ => h

def answer (line : String) : String :=
  let w := line.splitOn " "
  let s i := w.getD i ""
  let n i := (s i).toInt!
  match s 0 with
  | "cache" =>
    let W := { byKey with cap := (n 1).toNat, extras := (n 2).toNat }
    let given := ((s 6).splitOn ",").mapIdx fun i c =>
      let v := (c.splitOn ":").map String.toInt!
      ({ id := i, weight := weights.getD (v.getD 0 0).toNat none, only := (v.getD 1 0).toNat == 1, key := v.getD 2 0 } : C)
    let pad := (List.range (n 5).toNat).map fun i => ({ id := 1000 + i, weight := some (.fin 1) } : C)
    let kept := toCache W (pad ++ given)
    s!"{n 3 == 0} {decide (RequestFlow.cacheThreshold ≤ kept.countP (!C.only ·))} {list (kept.map C.id)}"
  | "history" =>
    let h := ((s 4).splitOn ";").foldl history []
    let ids := recentIds (n 1) (n 2).toNat (n 3).toNat (scan h)
    let on := [Module.whoToFollow, .prompt, .annotation, .frame, .videoCarousel].map fun m =>
      eligible (scan h) m (n 2 * 60000) (n 1)
    let rows := h.map fun r => s!"{r.time}:{String.join (r.entries.map fun e => s!"{code e.module}[{list e.ids}]")}"
    s!"{list ids} {on} {";".intercalate rows}"
  | "stamps" => list (stamps (n 1) (if n 3 == 0 then [] else ((s 2).splitOn ",").filterMap String.toInt?))
  | "device" => toString (seenAfter (if n 2 == 0 then none else some (n 3)) (n 1))
  | "frame" => toString (frameHidden (if n 2 == 0 then none else if n 2 == 1 then some none else some (some (n 3))) (n 1))
  | _ => "?"

def main (args : List String) : IO Unit := do
  if args == ["facts"] then
    IO.println s!"{ttlMs} {byKey.cap} {byKey.extras} {RequestFlow.cacheThreshold} {(scan (List.replicate 999 ⟨0, []⟩)).length} {windowMs} {refreshMs}"
  else
    for line in (← (← IO.getStdin).readToEnd).splitOn "\\n" do
      if line != "" then IO.println (answer line)
"""


def build_lean(out):
    for module in ["SideEffects"]:
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", (ROOT / f"{module}.lean").read_text(), flags=re.S)
        need(not re.search(FORBIDDEN, text), f"forbidden word in {module}.lean")

    def one(module):
        run("lean", "-R", ROOT, "-DwarningAsError=true", "-o", out / f"{module}.olean", ROOT / f"{module}.lean",
            LEAN_PATH=str(out))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(one, IMPORTS[:3]))
        list(pool.map(one, IMPORTS[3:5]))
    one("RequestFlow")
    one("SideEffects")
    (out / "Probe.lean").write_text(PROBE)
    with ThreadPoolExecutor(2) as pool:
        audit = pool.submit(run, "lean", "--run", ROOT / "Inventory/Audit.lean", "SideEffects", *IMPORTS,
                            LEAN_PATH=str(out))
        facts = pool.submit(run, "lean", "--run", out / "Probe.lean", "facts", LEAN_PATH=str(out))
        audit, facts = json.loads(audit.result()), facts.result()
    need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= ALLOWED_AXIOMS,
         f"axioms: {audit['axioms']} {audit['forbidden']} {audit['swapped']}")
    written = re.findall(r"^theorem (\S+)", (ROOT / "SideEffects.lean").read_text(), re.M)
    need({f"ForYou.SideEffects.{t}" for t in written} <= set(audit["theorems"]), "a theorem is missing")
    return [int(x) for x in facts.split()], len(written)


def random_item(rng, recs):
    kind = rng.choice(["post"] * 8 + ["ad", "wtf", "prompt", "push", "frame", "survey", "carousel", "none"])
    ident = rng.randrange(1, 60)
    if kind == "post":
        ancestors = "/".join(str(rng.randrange(1, 60)) for _ in range(rng.choice([0, 0, 0, 1, 2, 3])))
        return f"post:{ident}:{rng.choice([0, 0, rng.randrange(1, 60)])}:{ancestors}"
    if kind == "wtf":
        return f"wtf:{rng.randrange(2)}:{recs}"
    if kind == "frame":
        return "frame:" + rng.choice(["", "/x"])
    if kind == "carousel":
        return "carousel:" + "/".join(str(rng.randrange(1, 60)) for _ in range(rng.randrange(4)))
    return f"{kind}:{ident}"


def cases():
    rng = random.Random(SEED)
    for i in range(CASES["cache"]):
        size = rng.randrange(1, 40)
        given = ",".join(f"{rng.randrange(9)}:{int(rng.random() < 0.3)}:{rng.randrange(4)}" for _ in range(size))
        pad = rng.choice([485, 490, 499, 500, 501]) if i % 25 == 0 else 0
        cap = rng.choice([499, 500, 750]) if pad else rng.choice([0, 3, 10, 750])
        yield f"cache {cap} {rng.choice([0, 2, 30])} {rng.randrange(2)} {rng.randrange(size + pad + 1)} {pad} {given}"
    for i in range(CASES["history"]):
        ops, recs = [], rng.randrange(3)
        if i % 5 == 0:  # enough responses to trim and to pass the scan limit
            count = rng.choice([49, 50, 51, 99, 100, 101, 130])
            ops += [f"{60000 * k + rng.randrange(3)}=post:{rng.randrange(1, 60)}:0:" for k in range(count)]
            rng.shuffle(ops)
        top = 60000 * max(len(ops), 12)
        for _ in range(rng.randrange(1, 14)):
            time = rng.choice([rng.randrange(top), 60000 * rng.randrange(top // 60000)])
            items = "+".join(random_item(rng, recs) for _ in range(rng.randrange(0, 5)))
            ops.append(f"{time}=trim" if rng.random() < 0.2 else f"{time}={items}")
        now = top - rng.choice([0, 0, 60000, 180000])
        yield f"history {now} {rng.choice([1, 5, 10, 200])} {rng.choice([0, 3, 10, 100])} {';'.join(ops)}"
    for _ in range(CASES["stamps"]):
        prior = ",".join(str(rng.randrange(100)) for _ in range(rng.choice([0, 1, 5, 9, 10, 11, 14])))
        yield f"stamps {rng.randrange(1000)} {prior} {rng.randrange(2)}"
    six = 6 * 60 * 60 * 1000
    for _ in range(CASES["device"]):
        seen = rng.randrange(10**9)
        yield f"device {seen + rng.choice([0, 1, six - 1, six, six + 1, 9 * six])} {rng.randrange(2)} {seen}"
    for _ in range(CASES["frame"]):
        yield f"frame {rng.randrange(6)} {rng.randrange(3)} {rng.randrange(6)}"


def compare(rust, out):
    lines = list(cases())
    text = "\n".join(lines) + "\n"
    with ThreadPoolExecutor(2) as pool:
        theirs = pool.submit(run, rust, stdin=text)
        ours = pool.submit(run, "lean", "--run", out / "Probe.lean", "cases", stdin=text, LEAN_PATH=str(out))
        theirs, ours = theirs.result().splitlines(), ours.result().splitlines()
    need(len(theirs) == len(ours) == len(lines), f"{len(theirs)} and {len(ours)} answers to {len(lines)} cases")
    for line, x, y in zip(lines, theirs, ours):
        need(x == y, f"case {line[:1500]}\n  Rust {x[:1500]}\n  Lean {y[:1500]}")
    # The cases must reach both sides of each rule.
    def count(kind, test):
        return sum(test(line, x) for line, x in zip(lines, theirs) if line.startswith(kind + " "))
    for name, number in {
        "usable cache": count("cache", lambda _, x: x.split(" ")[1] == "true"),
        "full cache below the threshold": count("cache", lambda c, x: c.split()[5] != "0" and x.split(" ")[1] == "false"),
        "trimmed history": count("history", lambda c, x: c.count(";") >= 60 and "=trim" in c),
        "capped IDs": count("history", lambda c, x: c.split()[3] == "10" and x.split(" ")[0].count(",") == 9),
        "held module": count("history", lambda _, x: "false" in x),
        "hidden frame": count("frame", lambda _, x: x == "true"),
        "shown frame": count("frame", lambda _, x: x == "false"),
        "skipped refresh": count("device", lambda c, x: x == c.split()[3] != c.split()[1]),
    }.items():
        need(number >= 5, f"{name} occurs only {number} times")
    return len(lines)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    src = Source(sys.argv[1])
    effects = check_response(src)
    with TemporaryDirectory() as directory:
        out = Path(directory).resolve()
        with ThreadPoolExecutor(1) as pool:
            rust = pool.submit(build_rust, src, out)
            facts, theorems = build_lean(out)
            rust = rust.result()
        check_constants(src, facts)
        total = compare(rust, out)
    print(f"ok  SideEffects.lean: {theorems} theorems, standard axioms only")
    print(f"ok  constants, defaults and wiring of {effects} side effects match {len(DIGESTS)} pinned files")
    print(f"ok  the result is cloned before side effects start, and none of them writes the {len(CELLS)} shared cells")
    print(f"ok  X's Rust and the Lean definitions agree on {total} random cases")


if __name__ == "__main__":
    main()
