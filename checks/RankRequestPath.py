#!/usr/bin/env python3
"""Check RankRequestPath.lean and compare the parsed request with rustc.

    python3 -B checks/RankRequestPath.py UPSTREAM_ROOT [--built DIR]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. `--built DIR` takes compiled modules from DIR if each has the same
source text there and is newer than it and its imports. Without it everything is compiled here.

1. The upstream files are the pinned ones. Each Rust text in RequestPathProof/Source.lean is one whole item of the upstream file named above it. The fields
   of the stand-in posts and queries have the types of upstream. In all Rust of upstream only the ranker's value model names `viewer_following_count`, only
   `vm_ranker_request.rs` makes a request outside of tests, and only three files of the home mixer write the weighted score of a post.
2. RankRequestPath.lean and everything it imports compile without warnings. Its theorems use only Lean's standard axioms, and the kernel accepts the
   owned modules again in a replay. No forbidden construct appears in the owned files.
3. The claims name the public theorems and discharge nothing. A text that `readItem` read without a filter backs no `source` claim.
4. For random switches, queries, posts, local results, topics and labels, with lists of different lengths, the parsed texts give what rustc gives for the upstream
   files: the shape, all fields of the request, its rows and payloads, and the small functions. A switch that is left out has upstream's default.
5. Edits to the Rust go through both. Every edit must change some result, and both must agree on every new one. Each embedded text has an edit.
6. The whole `VMRanker::score` is compiled from upstream, with its cold start, value model and lookups, and run with scripted services. What it looks up, every request
   it sends and the posts it returns are those of the parsed `score` with the parsed request. Runs with one post compare a repost with its original. Edits of `score` go
   through both. The two lookups, `candidate_topics` and `post_labels`, are not parsed: this file says what they do, and the comparison must notice edits of them.

Agreement on samples is evidence about the evaluator on this platform, not a proof. The messages, their encoding, the features of a post, the kind of a served
request, the feature switches, the clock, random draws and the service clients are stand-ins. Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import os
import random
import re
import shutil
import sys
import time

sys.dont_write_bytecode = True
import Scoring as S
import ScoringInputs as I
from ColdStartSelection import CRATES as COLD_CRATES
from Reranking import DIGESTS as RERANK

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261224
WORKERS = 3
OWN = ["RankRequestPath"] + ["RequestPathProof." + p.stem for p in sorted((ROOT / "RequestPathProof").glob("*.lean"))]
need = I.need
HOME = "home-mixer/"
REQUEST, PAYLOAD, LABELS = (HOME + "scorers/" + n for n in ("vm_ranker_request.rs", "vm_ranker_debias_payload.rs", "vm_ranker_engagement_labels.rs"))
POST, QUERY, VIEWER, HOOD, CARD, PARAMS = (HOME + n for n in (
    "models/candidate.rs", "models/query.rs", "models/fs_recipient.rs", "util/under_the_hood.rs", "util/heads_card.rs", "params/param.rs"))
RANKER, COLD, VALUE, GATES, TOPICS = (HOME + n for n in (
    "scorers/vm_ranker.rs", "scorers/author_cold_start.rs", "scorers/value_model.rs", "util/candidates_util.rs", "util/post_annotations.rs"))
RANKER_VALUE = "vm-ranker/scoring/value_model.rs"
VM = [I.VM + n for n in ("lib.rs", "proto.rs", "inputs.rs", "phoenix_scores.rs", "scoring.rs", "weights.rs")]
DIGESTS = {
    REQUEST: S.DIGESTS[REQUEST],
    PARAMS: S.DIGESTS[PARAMS],
    PAYLOAD: "4e5e95fbbfbf23025992e5194e9cb22dd28648f4f8f7da0ddba14c7b3d3f4005",
    LABELS: "3abad425fe2f5af90726b04b14ad97c4defc84d268108df00ea5e4dad2f880fe",
    POST: "1bdc70147687dc5a11b91f9cd6a04fda4d75cfbb7e1842f36a396ade43845ed3",
    QUERY: "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    VIEWER: "688a3c49aa2cd1e8d8ebfd839a077e9ba69c5b981fd73b55d6dd413ab882dc86",
    HOOD: "1102ced70b921ac2306648e5dde68d6c2e8020d3f59f9da44e3f2a015f5fbac8",
    CARD: "ae5f9562e919d42929c259a5f4612b96e118e19b02d4c2f5b238aa9e90ccea38",
    RANKER: RERANK[RANKER],
    COLD: RERANK[COLD],
    VALUE: "02bbed61e421d9a8eeb9c8de6f12c812569e2f23dea3fc46d7d234e00a0c9151",
    GATES: "524ce8c8904d41b6abeff7ecd9d6aa7c64cc1d50dc8307dbb645e3491bdf4a2d",
    RANKER_VALUE: S.DIGESTS[RANKER_VALUE],
    TOPICS: "39b2d087be6c9537fb258c678f5aa12b90d4dbedb1f7e8e281f01db378fff53b",
    **{n: S.DIGESTS[n] for n in VM},
}

# Item, old Rust, new Rust.
EDITS = [
    ("modelId", '"dpp"', '"mmr"'),
    ("fromQuery", '== "multiplicative"', '!= "multiplicative"'),
    ("fromQuery", "            || omit_cached_weighted_score;", "            ;"),
    ("fromQuery", "debias: ranker_reads_heads && ", "debias: "),
    ("build", "topics.get(i)", "topics.get(i + 1)"),
    ("build", "negative_sentiment: local.negative_sentiment", "negative_sentiment: c.negative_sentiment"),
    ("build", "                    video_quality: local.video_quality,\n", ""),
    ("build", "self.debias || self.history_topics || self.post_topics", "self.debias || self.history_topics"),
    ("viewerContext", "now_ms: inputs.now_ms", "now_ms: inputs.client_app_id"),
    ("candidatePayload", "if debias || content_dedup_inputs {", "if debias {"),
    ("candidatePayload", "[&candidate.content_media, &candidate.quoted_content_media]", "[&candidate.quoted_content_media, &candidate.content_media]"),
    ("candidatePayload", "has_media.unwrap_or(false)", "has_media.unwrap_or(true)"),
    ("candidatePayload", "labels.ineligible.share", "labels.ineligible.click"),
    ("ineligibleAny", " || self.click", ""),
    ("labelsAny", "!self.video_quality", "self.video_quality"),
    ("qualityEmpty", " || self.not_high_res", ""),
    ("qualityUnion", "self.not_high_res || other", "self.not_high_res && other"),
    ("reuses", "&& !self.rescore", "|| self.rescore"),
    ("isTopic", "!self.topic_ids", "self.topic_ids"),
    ("topHeads", "query.is_under_the_hood_request || ", ""),
    ("eligible", "query.user_id != 0", "query.user_id == 0"),
    ("shows", "|| query.under", "&& query.under"),
    ("showsExact", "shows(query) && ", ""),
    ("requestCandidate", "|| c.content_media.is_some()", "|| c.quoted_content_media.is_some()"),
    ("requestCandidate", "score: local.score", "score: c.score"),
    ("requestScores", "continuous_values: s.continuous_values.clone()", "continuous_values: Default::default()"),
]
# Edits of `VMRanker::score`, which the evaluator follows.
SCORE_EDITS = [
    ("candidates, &scored, &topics", "candidates, candidates, &topics"),
    ("                    out.negative_sentiment |= labels.negative_sentiment;\n", ""),
    ("out.video_quality.union(labels.video_quality)", "labels.video_quality.union(labels.video_quality)"),
    ("score: Some(local.cold_start.scores[i])", "score: Some(local.weighted[i])"),
    ("cold_start_lift_to_rank: local.cold_start.lift_to_rank(i)", "cold_start_lift_to_rank: None"),
    ("negative_sentiment: candidates[i].negative_sentiment", "negative_sentiment: false"),
    ("if shape.sends_engagement_ineligible() {", "if shape.sends_post_topics() {"),
    ("returned.remove(&c.tweet_id)", "returned.remove(&c.author_id)"),
]
# Edits of the two lookups, which are not parsed. The comparison must notice each.
LOOKUP_EDITS = [
    ("candidate.retweeted_tweet_id.unwrap_or(candidate.tweet_id)", "candidate.tweet_id"),
    ("topics[i] = by_id.get(&source_id(&candidates[i])).cloned();", "topics[i] = by_id.get(&candidates[i].tweet_id).cloned();"),
    ("by_id.get(&source_id(c)).copied()", "by_id.get(&c.tweet_id).copied()"),
    ("labels.with_video_quality_of(*original)", "{ let _ = original; labels }"),
    ("weighted[b].total_cmp(&weighted[a])", "weighted[a].total_cmp(&weighted[b])"),
]
FLAGS = [("mode", "ValueModelMode"), ("debias", "VMRankerSendDebiasInputs"), ("pacing", "VMRankerSendPacingInputs"), ("historyTopics", "VMRankerSendHistoryTopics"),
         ("postTopics", "VMRankerSendPostTopics"), ("dppHistory", "VMRankerSendDppHistory"), ("ineligible", "VMRankerSendEngagementIneligible"),
         ("counts", "VMRankerNegativityDemotionEnabled"), ("dedup", "VMRankerSendContentDedupInputs"), ("hood", "EnableUnderTheHood"), ("frame", "EnableUnderTheHoodFrame"),
         ("card", "EnablePostHeadsCard"), ("ranking", "EnableRanking"), ("setting", "EnableUnderTheHoodSetting"), ("exact", "EnableExactPostHeads")]


# ---------------------------------------------------------------- embedded text

def load(upstream):
    files = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        files[path] = data.decode()
    return files


def items_of(name, count):
    text = (ROOT / name).read_text()
    items = re.findall(r'^-- (\S+\.rs)\n(rust_item|read_item) (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(len(items) == len(re.findall(r"^(?:rust_item|read_item) ", text, re.M)) == count, f"{name} has an item without a path")
    return {name: (reader, path, rust) for path, reader, name, rust in items}


def embedded():
    items = items_of("RequestPathProof/Source.lean", 15)
    need({n for n, i in items.items() if i[0] == "read_item"} == {"build", "labelsAny"}, "another text skips the checks of rust_item")
    row = items_of("LocalValueProof/Source.lean", 9)
    return {**items, **{n: row[n] for n in ("requestCandidate", "requestScores")}}


def check_source(files, items):
    for name, (_, path, rust) in items.items():
        need(files[path].count(rust) == 1, f"{name} is not a unique text of {path}")
        i = files[path].index(rust)
        before, after = files[path][:i], files[path][i + len(rust):]
        need(before.rsplit("\n", 1)[-1].strip() == "" and after.startswith("\n"), f"{name} is not a whole item")
        need(rust.endswith(("}", ";")) and rust.count("{") == rust.count("}"), f"{name} is cut")
        need(before.rstrip().endswith(("}", ";", "{", "]")), f"{name} has an attribute or comment that is not embedded")
    need({e[0] for e in EDITS} == set(items), "an item has no edit")
    # Every parameter that the texts read is in FLAGS, and FLAGS has no other.
    used = {n for i in items.values() for n in re.findall(r"params\s*\.get\((\w+)\)", i[2])}
    need(used == {n for _, n in FLAGS}, "the texts read other parameters")
    # The stand-in records have fields of upstream.
    for struct, path in [("PostCandidate", POST), ("ContentMedia", POST), ("VideoQualityLabels", POST), ("ScoredPostsQuery", QUERY), ("FsRecipientInputs", VIEWER)]:
        real = {n: " ".join(t.split()) for n, t in re.findall(r"^    pub (\w+):\s*(.*?),$", S.body(files[path], f"pub struct {struct} {{", "\n}"), re.M | re.S)}
        ours = dict(re.findall(r"pub (\w+): ([^;]+);", re.search(rf"record {struct} \{{(.*?)\}}", RECORDS, re.S).group(1)))
        for n, t in ours.items():
            full = re.sub(r"[\w]+(?:::\w+)+", lambda m: m.group().rsplit("::", 1)[1], real.get(n, "none"))
            need(full == t, f"{struct}.{n} is {real.get(n)} upstream and {t} here")
    print(f"source: {len(items)} items equal upstream, they read {len(used)} switches, and the stand-in records have upstream's field types", flush=True)


def scan(upstream):
    """Facts about all Rust of upstream, without tests, that the note relies on."""
    code = {p.relative_to(upstream).as_posix(): p.read_text() for p in sorted(upstream.rglob("*.rs"))}
    named = {p for p, x in code.items() if "viewer_following_count" in x}
    need(named == {RANKER_VALUE}, f"viewer_following_count is named in {sorted(named)}")
    code = {p: x.split("#[cfg(test)]", 1)[0] for p, x in code.items() if not re.search(r"(^|[/_])tests?\b|_tests\.rs$", p)}
    def where(pattern, root=""):
        return {p for p, x in code.items() if p.startswith(root) and re.search(pattern, x)}
    made = where(r"(?<!-> )\b(?:pb::)?RankRequest \{|\bRankRequest::default")
    need(made == {REQUEST}, f"a request is made in {sorted(made)}")
    scorer = HOME + "scorers/phoenix_scores_ranking_scorer.rs"
    hydrator = HOME + "query_hydrators/cached_posts_query_hydrator.rs"
    wrote = where(r"\.weighted_score = |\bweighted_score: Some\(", HOME)
    need(wrote == {RANKER, scorer, hydrator}, f"a weighted score is written in {sorted(wrote)}")
    need(code[hydrator].count("post.weighted_score = None;") == 1 == len(re.findall(r"weighted_score = ", code[hydrator])), "the hydrator does not clear the weighted score")
    both = where(r"\bPhoenixScoresRankingScorer\b", HOME + "candidate_pipeline/") & where(r"\bVMRanker\b", HOME + "candidate_pipeline/")
    need(not both, f"both scorers are in {sorted(both)}")
    print(f"scan: in {len(code)} Rust files nobody sets viewer_following_count, one makes a request, and only `VMRanker`, a scorer of another pipeline and the hydrator that clears it write a weighted score", flush=True)


# ---------------------------------------------------------------- Rust

RECORDS = """
record ContentMedia { pub media_ids: Vec<u64>; pub md5_hashes: Vec<String>; pub source_post_ids: Vec<u64>; }
record VideoQualityLabels { pub third_party_watermark: bool; pub static_or_near_static: bool; pub not_high_res: bool; }
record PostCandidate { pub tweet_id: u64; pub author_id: u64; pub retweeted_tweet_id: Option<u64>; pub in_network: Option<bool>; pub in_reply_to_tweet_id: Option<u64>;
  pub is_mutual_follow_author: Option<bool>; pub min_video_duration_ms: Option<i32>; pub phoenix_scores: PhoenixScores; pub weighted_score: Option<f64>;
  pub semantic_ids: Option<Vec<i32>>; pub fav_count: Option<i64>; pub repost_count: Option<i64>; pub quoted_tweet_id: Option<u64>; pub content_media: Option<ContentMedia>;
  pub quoted_content_media: Option<ContentMedia>; pub has_media: Option<bool>; pub view_count: Option<u64>; pub author_followers_count: Option<i32>; pub score: Option<f64>;
  pub cold_start_lift_to_rank: Option<u32>; pub negative_sentiment: bool; pub video_quality: VideoQualityLabels; pub last_scored_at_ms: Option<u64>; }
record ScoredPostsQuery { pub params: Params; pub user_id: u64; pub request_time_ms: i64; pub has_cached_posts: bool; pub rescore_cached_posts: bool; pub topic_ids: Vec<i64>;
  pub is_under_the_hood_request: bool; pub under_the_hood_setting_enabled: bool; pub request_type: RequestType; pub history_topics: Option<HistoryTopics>;
  pub recent_views: Vec<RecentView>; pub fs_recipient_inputs: Option<FsRecipientInputs>; pub served_history: Vec<ServedHistory>; pub in_network_only: bool; pub client_app_id: i32; }
record FsRecipientInputs { pub user_id: u64; pub country_code: String; pub language_code: String; pub client_app_id: i64; pub client_version: Option<String>;
  pub user_roles: Vec<String>; pub datacenter: String; pub has_phone_number: bool; pub resurrection_time_ms: Option<i64>; pub product: String; pub now_ms: i64;
  pub fs_overrides: HashMap<String, String>; }
"""


def record(name, more=""):
    fields = re.search(rf"record {name} \{{(.*?)\}}", RECORDS, re.S).group(1)
    return f"#[derive(Clone, Default)] pub struct {name} {{ {fields.replace(';', ',')} {more} }}"


CRATES = {
"rustc_hash": S.STUBS["rustc_hash"],
"md5": S.STUBS["md5"],
# No author is in an arm of the cold start.
"xai_feature_switches": re.sub(r"  pub fn get<P: Param<T = f64>>.*?\)\) \}\n", "  pub fn get<P: Param>(&self, _: u64, _: P) -> P::T { P::default() }\n", S.STUBS["xai_feature_switches"], flags=re.S),
# `Bytes` of a message is its fields as words. A message with only defaults has none.
"prost": """
pub mod bytes { #[derive(Clone, Default, Debug)] pub struct Bytes(pub Vec<u8>); impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
  impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } } impl From<Vec<u8>> for Bytes { fn from(x: Vec<u8>) -> Self { Self(x) } } }
pub trait Message: Sized { fn encode_to_vec(&self) -> Vec<u8>; fn decode(_: &[u8]) -> Result<Self, ()> { Err(()) } }
""",
# What does not answer at once has timed out. `join!` polls both blocks once, the first one first.
"tokio": """
pub mod time { use std::{future::poll_fn, task::Poll};
  pub async fn timeout<F: std::future::Future>(_: std::time::Duration, f: F) -> Result<F::Output, ()> { let mut f = std::pin::pin!(f);
    poll_fn(|cx| Poll::Ready(match f.as_mut().poll(cx) { Poll::Ready(x) => Ok(x), _ => Err(()) })).await } }
#[macro_export] macro_rules! join { ($a:expr, $b:expr) => {{ use std::future::Future; let (mut a, mut b) = (std::pin::pin!($a), std::pin::pin!($b));
  let (x, y) = std::future::poll_fn(|cx| std::task::Poll::Ready((a.as_mut().poll(cx), b.as_mut().poll(cx)))).await;
  match (x, y) { (std::task::Poll::Ready(x), std::task::Poll::Ready(y)) => (x, y), _ => std::future::pending().await } }} }
""",
"tracing": "#[macro_export] macro_rules! warn { ($($t:tt)*) => {{}} }",
**{n: t for n, t, _ in COLD_CRATES if n in ("script", "rand", "rand_distr", "xai_stats_receiver")},
"xai_candidate_pipeline": """
pub mod component_library {
  pub mod clients { pub trait StratoClient { fn batch_get_unified_post_annotations(&self, ids: &[u64]) -> std::pin::Pin<Box<dyn Future<Output = Vec<Result<Vec<u8>, String>>>>>; } }
  pub mod utils { pub fn duration_since_creation_opt(id: u64) -> Option<std::time::Duration> { let t = script::tick();
    script::with(|s| s.ages.get(&id).map(|&ns| std::time::Duration::from_nanos(ns + t * 977))) } } }
pub mod scorer { pub trait Scorer<Q, C>: Send + Sync { fn enable(&self, q: &Q) -> bool; async fn score(&self, q: &Q, cs: &[C]) -> Vec<Result<C, String>>; fn update(&self, c: &mut C, s: C); } }
""",
"xai_recsys_proto": """
use prost::bytes::Bytes;
#[derive(Clone, Default)] pub struct ClientContext { pub app_id: i64, pub other: u8 }
#[derive(Clone, Default)] pub struct VmRankSpec { pub vm_ranker_host: String, pub eta: f32, pub prior_tau: f32, pub cache_top_k: u32, pub cached_critic_blob: Bytes, pub cached_rank_request: Bytes }
#[derive(Clone, Default)] pub struct PredictNextActionsRequest { pub metadata: String, pub columnar_sequences: Vec<Bytes>, pub client_context: Option<ClientContext>, pub page_decode: Option<u64>,
  pub vm_rank: Option<VmRankSpec>, pub experiment_overrides: std::collections::HashMap<String, String>, pub other: u8 }
#[derive(Clone, Default)] pub struct ContentFeatures { pub has_video: bool, pub max_video_duration_ms: Option<i32>, pub has_photo: bool, pub media_count: i32, pub weighted_text_len: i32,
  pub newline_count: i32, pub has_url: bool }
#[derive(Clone, Copy)] pub enum ProductSurface { HomeTimelineRanking = 0, HomeTimelineRankedFollowing = 1 }
""",
"xai_x_thrift": """
pub mod served_history {
  #[derive(Clone, Copy, PartialEq, Eq, Default)] pub struct EntityIdType(pub i32);
  impl EntityIdType { pub const TWEET: Self = Self(0); pub const VIDEO_CAROUSEL_MODULE: Self = Self(1); }
  #[derive(Clone, Copy, PartialEq, Eq, Default)] pub struct RequestType(pub i32);
  #[derive(Clone, Default)] pub struct ItemIds { pub tweet_id: Option<i64>, pub source_tweet_id: Option<i64> }
  #[derive(Clone, Default)] pub struct Entry { pub entity_type: EntityIdType, pub item_ids: Option<Vec<ItemIds>> }
  #[derive(Clone, Default)] pub struct ServedHistory { pub request_type: RequestType, pub entries: Vec<Entry>, pub served_time_ms: Option<i64> } }
pub mod tweet_safety_label {
  #[derive(Clone, Copy, PartialEq, Eq, Hash)] pub enum SafetyLabelType { PROMOTES_REPLIES, PROMOTES_SHARES, PROMOTES_CLICKS, VIDEO_HAS_THIRD_PARTY_WATERMARK,
    VIDEO_STATIC_OR_NEAR_STATIC, VIDEO_NOT_HIGH_RES, NEGATIVE_SENTIMENT } }
""",
"xai_vm_ranker_proto": """
use std::collections::HashMap;
pub trait Show { fn show(&self) -> String; }
macro_rules! plain { ($($t:ty)*) => { $(impl Show for $t { fn show(&self) -> String { self.to_string() } })* } }
plain!(u64 i64 u32 i32);
impl Show for bool { fn show(&self) -> String { (*self as u8).to_string() } }
impl Show for f64 { fn show(&self) -> String { if self.is_nan() { "nan".into() } else { self.to_bits().to_string() } } }
impl Show for String { fn show(&self) -> String { format!("'{self}") } }
impl<A: Show> Show for Option<A> { fn show(&self) -> String { match self { Some(a) => format!("+ {}", a.show()), None => "-".into() } } }
impl<A: Show> Show for Vec<A> { fn show(&self) -> String { self.iter().fold(self.len().to_string(), |s, a| s + " " + &a.show()) } }
impl Show for prost::bytes::Bytes { fn show(&self) -> String { self.0.iter().map(|&b| b as i32).collect::<Vec<_>>().show() } }
impl Show for HashMap<String, String> { fn show(&self) -> String { self.iter().fold(self.len().to_string(), |s, (k, v)| s + " " + &k.show() + " " + &v.show()) } }
/// Bytes hold words. No bytes are "1", and others are "0" and the words.
pub fn bytes(b: &[u8]) -> String { if b.is_empty() { "1".into() } else { format!("0 {}", std::str::from_utf8(b).unwrap()) } }
macro_rules! message { ($n:ident { $($f:ident: $t:ty),* $(,)? }) => {
  #[derive(Clone, Default)] pub struct $n { $(pub $f: $t),* }
  impl Show for $n { fn show(&self) -> String { [$(self.$f.show()),*].join(" ") } }
  impl prost::Message for $n { fn encode_to_vec(&self) -> Vec<u8> { let s = self.show(); if s == Self::default().show() { vec![] } else { s.into_bytes() } } } } }
message!(PhoenixScores { WIRE });
message!(ViewerContext { user_id: u64, country_code: String, language_code: String, client_app_id: i64, client_version: Option<String>, user_roles: Vec<String>, datacenter: String,
  has_phone_number: bool, resurrection_time_ms: Option<i64>, product: String, now_ms: i64, fs_overrides: HashMap<String, String> });
message!(DppHistoryItem { tweet_id: u64, served_time_ms: i64, carousel: bool, request_type: i32 });
/// Shown as bytes.
#[derive(Clone, Default)] pub struct Bytes(pub Vec<u8>);
impl From<Vec<u8>> for Bytes { fn from(v: Vec<u8>) -> Self { Bytes(v) } }
impl Show for Bytes { fn show(&self) -> String { bytes(&self.0) } }
message!(RankCandidate { tweet_id: u64, author_id: u64, retweeted_tweet_id: u64, score: Option<f64>, in_network: bool, is_retweet: bool, is_reply: bool, is_mutual_follow_author: bool,
  cold_start_lift_to_rank: Option<u32>, min_video_duration_ms: Option<i32>, phoenix_scores: Option<PhoenixScores>, weighted_score: Option<f64>, semantic_ids: Vec<i32>,
  fav_count: Option<i64>, repost_count: Option<i64>, experiment_payload: Bytes });
message!(RankRequest { viewer_id: u64, request_timestamp_ms: u64, candidates: Vec<RankCandidate>, value_model_id: String, compute_value_model: bool, viewer: Option<ViewerContext>,
  topic_request: bool, include_top_heads: bool, include_all_heads: bool, dpp_history: Vec<DppHistoryItem>, request_type: i32, viewer_following_count: u32, experiment_payload: Bytes });
#[derive(Clone, Default, Debug)] pub struct HeadContribution { pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Default, Debug)] pub struct RankedCandidate { pub tweet_id: u64, pub score: f64, pub weighted_score: Option<f64>, pub top_heads: Vec<HeadContribution> }
#[derive(Clone, Default, Debug)] pub struct RankResponse { pub candidates: Vec<RankedCandidate> }
thread_local! { pub static DECODED: std::cell::RefCell<Option<Vec<RankedCandidate>>> = Default::default(); }
impl prost::Message for RankResponse { fn encode_to_vec(&self) -> Vec<u8> { vec![] }
  fn decode(_: &[u8]) -> Result<Self, ()> { DECODED.with(|d| d.borrow().clone()).map(|candidates| Self { candidates }).ok_or(()) } }
#[derive(Clone, Copy, Default)] pub enum ServedRequestType { #[default] Unknown = 0, Initial = 1, Newer = 2, Older = 3 }
impl TryFrom<i32> for ServedRequestType { type Error = (); fn try_from(n: i32) -> Result<Self, ()> { [Self::Unknown, Self::Initial, Self::Newer, Self::Older].get(n as usize).copied().ok_or(()) } }
impl From<ServedRequestType> for i32 { fn from(t: ServedRequestType) -> i32 { t as i32 } }
pub mod experiment { use super::*;
  message!(PostTopics { id: u64 }); message!(HistoryTopics { id: u64 }); message!(RecentView { id: u64 });
  message!(ContentFeatures { has_video: bool, max_video_duration_ms: Option<i32>, has_photo: bool, media_count: i32, weighted_text_len: i32, newline_count: i32, has_url: bool });
  message!(RequestPayload { engine_time_hint_ms: Option<i64>, user_sequence_arrow_ipc: prost::bytes::Bytes, product_surface: i32, client_app_id: i64, history_topics: Option<HistoryTopics>,
    recent_views: Vec<RecentView>, recent_view_topics: Vec<PostTopics> });
  message!(CandidatePayload { content_features: Option<ContentFeatures>, quoted_content_features: Option<ContentFeatures>, has_media: Option<bool>, quoted_tweet_id: u64,
    view_count: Option<u64>, author_followers_count: Option<u64>, topics: Option<PostTopics>, reply_ineligible: bool, share_ineligible: bool, click_ineligible: bool,
    negative_sentiment: bool, video_third_party_watermark: bool, video_static_or_near_static: bool, video_not_high_res: bool, content_media_ids: Vec<u64>,
    content_media_md5s: Vec<String>, content_media_source_post_ids: Vec<u64> }); }
""",
"xai_safety_label_store": """
pub mod types { pub type SafetyLabelMap = std::collections::HashMap<xai_x_thrift::tweet_safety_label::SafetyLabelType, ()>; }
""",
"xai_safety_label_store_client": """
pub struct Batch { pub labels: std::collections::HashMap<u64, xai_safety_label_store::types::SafetyLabelMap> }
pub trait TweetSafetyLabelClient: Send + Sync { fn get_safety_labels(&self, ids: Vec<u64>) -> std::pin::Pin<Box<dyn std::future::Future<Output = Result<Batch, ()>>>>; }
""",
}
MAIN = """
mod params { pub use home_params::*; }
mod models {
  pub mod candidate { #[derive(Clone, Default)] pub struct PhoenixScores { SCORES }
    #[derive(Clone, Copy, Debug)] pub struct SlateContext(pub u64);
    #[derive(Clone)] pub struct RankerVmRank { pub response: xai_vm_ranker_proto::RankResponse }
    #[derive(Copy, Debug, PartialEq)] @VideoQualityLabels@
    @ContentMedia@ @PostCandidate@
    impl VideoQualityLabels { @QUALITY@ } }
  pub mod fs_recipient { use std::collections::HashMap; @FsRecipientInputs@ }
  pub mod query { use xai_feature_switches::Params; use super::fs_recipient::FsRecipientInputs; use xai_vm_ranker_proto::experiment::{HistoryTopics, PostTopics, RecentView};
    use xai_x_thrift::served_history::{ServedHistory, RequestType as Served};
    #[derive(Clone, Default)] pub struct UserFeatures { pub follower_count: Option<i64> }
    #[derive(Clone, Copy, Default, PartialEq)] pub enum RequestType { #[default] ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
    @ScoredPostsQuery@
    impl ScoredPostsQuery { @QUERY@ } }
  /// Any features will do. These depend on the ids.
  pub mod content_features { use super::candidate::PostCandidate; use xai_recsys_proto::ContentFeatures;
    fn made(n: u64) -> ContentFeatures { ContentFeatures { has_video: n % 2 == 0, media_count: n as i32, ..Default::default() } }
    pub fn build(c: &PostCandidate) -> ContentFeatures { made(c.tweet_id) }
    pub fn build_quoted(c: &PostCandidate) -> Option<ContentFeatures> { (c.author_id % 2 == 1).then(|| made(c.author_id)) } }
}
mod util { pub mod candidates_util { use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery}; @GATES@ }
  pub mod xds { pub fn use_xds_for_vm_ranker_cluster(_: &crate::models::query::ScoredPostsQuery, _: &str) -> bool { crate::now(|n| n.gate) } }
  pub mod phoenix_request { pub fn parse_experiment_overrides(_: &str) -> std::collections::HashMap<String, String> { Default::default() } }
  pub mod post_annotations { use std::{collections::HashMap, time::Duration}; use xai_candidate_pipeline::component_library::clients::StratoClient; use xai_vm_ranker_proto::experiment::PostTopics;
    pub struct PostAnnotations(u64); impl PostAnnotations { pub fn post_topics(&self) -> PostTopics { PostTopics { id: self.0 } } }
    pub fn decode_post_annotations(b: &[u8]) -> Result<Option<PostAnnotations>, String> { Ok(Some(PostAnnotations(String::from_utf8(b.to_vec()).unwrap().parse().unwrap()))) }
    @TOPICS@ }
  pub mod egress { use crate::*; use xai_recsys_proto::PredictNextActionsRequest; #[derive(Clone, Default)] pub struct VmRankResult { pub error: String, pub rank_response: prost::bytes::Bytes }
    pub struct Predictions(Option<VmRankResult>); impl Predictions { pub fn vm_rank_result(&self) -> Option<&VmRankResult> { self.0.as_ref() } }
    pub struct PredictionDispatch; impl PredictionDispatch { pub async fn predict(&self, _: &ScoredPostsQuery, _: u8, r: PredictNextActionsRequest) -> Result<Predictions, String> {
      log(format!("predict {}", String::from_utf8(r.vm_rank.unwrap().cached_rank_request.0).unwrap()));
      let r = now(|n| n.phoenix.clone()); answer(r).await.map(|r| Predictions(r.map(|(bad, some)| VmRankResult { error: if bad { "bad".into() } else { String::new() }, rank_response: vec![1; some as usize].into() }))) } } }
  pub mod heads_card { use crate::models::query::{RequestType, ScoredPostsQuery}; use crate::params::*; @CARD@ }
  pub mod under_the_hood { use crate::models::query::ScoredPostsQuery; use super::heads_card; @HOOD@ } }
mod side_effects { pub mod update_served_history_side_effect { use xai_x_thrift::served_history::RequestType;
  pub fn request_type(q: &crate::models::query::ScoredPostsQuery) -> RequestType { q.served } }
  pub mod redis_post_candidate_cache_side_effect { pub const REDIS_TTL_SECONDS: u64 = 180; } }
mod clients { pub mod vm_ranker_client { use crate::*; use xai_vm_ranker_proto::{RankRequest, RankResponse};
  #[derive(Clone, Copy, Debug)] pub enum VMRankerCluster { Only } impl VMRankerCluster { pub fn parse(_: &str) -> Self { Self::Only } pub fn gate_name(&self) -> String { "gate".into() } pub fn host(&self) -> &'static str { "host" } }
  pub trait VMRankerClient: Send + Sync { fn rank(&self, c: VMRankerCluster, r: RankRequest) -> Later<Result<RankResponse, String>>; }
  pub struct Client(pub bool); impl VMRankerClient for Client { fn rank(&self, _: VMRankerCluster, r: RankRequest) -> Later<Result<RankResponse, String>> { let xds = self.0; Box::pin(async move {
    log(format!("rank {} {}", if xds { "xds" } else { "dns" }, r.show())); let reply = now(|n| if xds { n.xds.clone() } else { n.dns.clone() }); answer(reply).await.map(|candidates| RankResponse { candidates }) }) } } } }
mod scorers { pub mod vm_ranker_request; pub mod vm_ranker_debias_payload; pub mod vm_ranker_engagement_labels; pub mod vm_ranker; pub mod author_cold_start; pub mod value_model;
  pub mod page_decode_rerank_scorer { pub fn page_decode_params(_: &crate::ScoredPostsQuery) -> u64 { 0 } }
  pub mod phoenix_scorer { pub fn record_ranker_vm_rank(_: &str) {} pub struct PhoenixScorer; impl PhoenixScorer { pub fn resolve_cluster(_: &crate::ScoredPostsQuery) -> u8 { 0 } } } }
/// The answers of the case, and what has left.
#[derive(Clone, Default)] enum Reply<A> { Gave(A), #[default] Failed, Silent, Panics }
#[derive(Default)] struct Now { log: Vec<String>, gate: bool, topics: Reply<Vec<(u64, u64)>>, labels: Reply<Vec<(u64, PostLabels)>>, xds: Reply<Vec<RankedCandidate>>, dns: Reply<Vec<RankedCandidate>>, phoenix: Reply<Option<(bool, bool)>> }
thread_local! { static NOW: std::cell::RefCell<Now> = Default::default(); }
fn now<A>(f: impl FnOnce(&mut Now) -> A) -> A { NOW.with(|n| f(&mut n.borrow_mut())) }
fn log(s: String) { now(|n| n.log.push(s)) }
async fn answer<A>(r: Reply<A>) -> Result<A, String> { match r { Reply::Gave(x) => Ok(x), Reply::Failed => Err("scripted".into()), Reply::Panics => panic!(), Reply::Silent => std::future::pending().await } }
type Later<A> = std::pin::Pin<Box<dyn Future<Output = A>>>;
/// Topics and labels are kept under ids, as in the services.
struct Services;
impl xai_candidate_pipeline::component_library::clients::StratoClient for Services { fn batch_get_unified_post_annotations(&self, ids: &[u64]) -> Later<Vec<Result<Vec<u8>, String>>> { let ids = ids.to_vec(); Box::pin(async move {
  log(format!("topics {}", ids.show())); let r = now(|n| n.topics.clone()); let kept = answer(r).await.unwrap_or_default();
  ids.iter().map(|i| kept.iter().find(|k| k.0 == *i).map(|k| k.1.to_string().into_bytes()).ok_or("none".into())).collect() }) } }
impl xai_safety_label_store_client::TweetSafetyLabelClient for Services { fn get_safety_labels(&self, ids: Vec<u64>) -> Later<Result<xai_safety_label_store_client::Batch, ()>> { Box::pin(async move {
  use xai_x_thrift::tweet_safety_label::SafetyLabelType::*;
  log(format!("labels {}", ids.show())); let r = now(|n| n.labels.clone()); let kept = answer(r).await.map_err(|_| ())?;
  Ok(xai_safety_label_store_client::Batch { labels: kept.iter().rev().filter(|k| ids.contains(&k.0)).map(|(i, l)| (*i, [(PROMOTES_REPLIES, l.ineligible.reply), (PROMOTES_SHARES, l.ineligible.share), (PROMOTES_CLICKS, l.ineligible.click),
    (NEGATIVE_SENTIMENT, l.negative_sentiment), (VIDEO_HAS_THIRD_PARTY_WATERMARK, l.video_quality.third_party_watermark), (VIDEO_STATIC_OR_NEAR_STATIC, l.video_quality.static_or_near_static),
    (VIDEO_NOT_HIGH_RES, l.video_quality.not_high_res)].into_iter().filter(|x| x.1).map(|x| (x.0, ())).collect())).collect() }) }) } }
use models::{candidate::*, fs_recipient::*, query::*}; use scorers::{vm_ranker_engagement_labels::*, vm_ranker_request::RequestShape};
use xai_vm_ranker_proto::{HeadContribution, RankResponse, RankedCandidate, Show, experiment::*}; use xai_feature_switches::{Param, Params}; use xai_x_thrift::served_history::{Entry, ItemIds, ServedHistory, RequestType as Served};
struct T<'a>(std::str::SplitWhitespace<'a>);
impl T<'_> {
  fn s(&mut self) -> &str { self.0.next().unwrap() }
  fn n<N: std::str::FromStr>(&mut self) -> N where N::Err: std::fmt::Debug { self.s().parse().unwrap() }
  fn b(&mut self) -> bool { self.s() == "1" }
  fn f(&mut self) -> f64 { f64::from_bits(self.n()) }
  fn t(&mut self) -> String { self.s().to_string() }
  fn o<A>(&mut self, g: impl Fn(&mut Self) -> A) -> Option<A> { if self.s() == "+" { Some(g(self)) } else { None } }
  fn v<A>(&mut self, g: impl Fn(&mut Self) -> A) -> Vec<A> { (0..self.n::<usize>()).map(|_| g(self)).collect() } }
fn quality(t: &mut T) -> VideoQualityLabels { VideoQualityLabels { third_party_watermark: t.b(), static_or_near_static: t.b(), not_high_res: t.b() } }
fn media(t: &mut T) -> ContentMedia { ContentMedia { media_ids: t.v(T::n), md5_hashes: t.v(T::t), source_post_ids: t.v(T::n) } }
fn label(t: &mut T) -> PostLabels { PostLabels { ineligible: EngagementIneligible { reply: t.b(), share: t.b(), click: t.b() }, negative_sentiment: t.b(), video_quality: quality(t) } }
fn rows(t: &mut T) -> Vec<RankedCandidate> { t.v(|t| RankedCandidate { tweet_id: t.n(), score: t.f(), weighted_score: t.o(T::f), top_heads: t.v(|t| HeadContribution { head: t.t(), contribution: t.f(), share: t.f() }) }) }
fn reply<A>(t: &mut T, g: impl Fn(&mut T) -> A) -> Reply<A> { match t.n::<u8>() { 0 => Reply::Gave(g(t)), 1 => Reply::Failed, 2 => Reply::Silent, _ => Reply::Panics } }
type Asked = (ScoredPostsQuery, Vec<PostCandidate>, Vec<PostCandidate>, Vec<Option<PostTopics>>, Vec<PostLabels>);
fn asked(t: &mut T) -> Asked {
  let mut table = std::collections::HashMap::new();
  for key in [KEYS] { if let Some(v) = t.o(T::t) { table.insert(key.to_string(), v); } }
  let mut q = ScoredPostsQuery { params: Params(table), user_id: t.n(), request_time_ms: t.n(), has_cached_posts: t.b(), rescore_cached_posts: t.b(), topic_ids: t.v(T::n),
    is_under_the_hood_request: t.b(), under_the_hood_setting_enabled: t.b(),
    request_type: [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][t.n::<usize>()],
    history_topics: t.o(|t| HistoryTopics { id: t.n() }), recent_views: t.v(|t| RecentView { id: t.n() }),
    fs_recipient_inputs: t.o(|t| FsRecipientInputs { user_id: t.n(), country_code: t.t(), language_code: t.t(), client_app_id: t.n(), client_version: t.o(T::t), user_roles: t.v(T::t),
      datacenter: t.t(), has_phone_number: t.b(), resurrection_time_ms: t.o(T::n), product: t.t(), now_ms: t.n(), fs_overrides: t.o(|t| (t.t(), t.t())).into_iter().collect() }),
    ..Default::default() };
  // One earlier response, which holds different posts.
  let (served_time_ms, ids) = (t.n(), t.v(T::n::<i64>));
  q.served_history = vec![ServedHistory { request_type: Served(1), served_time_ms: Some(served_time_ms),
    entries: ids.iter().map(|&i| Entry { item_ids: Some(vec![ItemIds { tweet_id: Some(i), ..Default::default() }]), ..Default::default() }).collect() }];
  q.served = Served(t.n());
  let posts = t.v(|t| PostCandidate { tweet_id: t.n(), author_id: t.n(), retweeted_tweet_id: t.o(T::n), in_network: t.o(T::b), in_reply_to_tweet_id: t.o(T::n),
    is_mutual_follow_author: t.o(T::b), min_video_duration_ms: t.o(T::n), phoenix_scores: PhoenixScores { READ }, weighted_score: t.o(T::f), semantic_ids: t.o(|t| t.v(T::n)),
    fav_count: t.o(T::n), repost_count: t.o(T::n), quoted_tweet_id: t.o(T::n), content_media: t.o(media), quoted_content_media: t.o(media), has_media: t.o(T::b), view_count: t.o(T::n),
    author_followers_count: t.o(T::n), negative_sentiment: t.b(), ..Default::default() });
  let local = t.v(|t| PostCandidate { score: t.o(T::f), cold_start_lift_to_rank: t.o(T::n), negative_sentiment: t.b(), video_quality: quality(t), ..Default::default() });
  let topics = t.v(|t| t.o(|t| PostTopics { id: t.n() }));
  let labels = t.v(label);
  (q, posts, local, topics, labels) }
fn case(line: &str) -> String {
  let mut t = T(line.split_whitespace());
  let (q, posts, local, topics, labels) = asked(&mut t);
  assert!(t.0.next().is_none());
  let shape = RequestShape::from_query(&q);
  let of = |v: VideoQualityLabels| [v.third_party_watermark.show(), v.static_or_near_static.show(), v.not_high_res.show()].join(" ");
  let small: Vec<String> = labels.iter().zip(&local).map(|(l, n)| l.any().show() + " " + &of(l.video_quality.union(n.video_quality))).collect();
  [shape.probe(), q.reuses_cached_scores().show(), util::under_the_hood::includes_top_heads(&q).show(), util::heads_card::shows_exact(&q).show(), small.join(" "),
   shape.build(&q, &posts, &local, &topics, &labels).show()].join(" ").split_whitespace().collect::<Vec<_>>().join(" ") }
/// `VMRanker::score` as a whole: what it asks, what it sends, and what it returns.
fn whole(line: &str) -> String {
  use xai_candidate_pipeline::scorer::Scorer; use std::sync::Arc;
  let mut t = T(line.split_whitespace()); let t = &mut t;
  let (mut q, mut posts, ..) = asked(t);
  for (key, value) in t.v(|t| { t.t(); let key = t.t(); t.t(); (key, t.t()) }) { q.params.0.insert(key, value); }
  q.user_features.follower_count = t.o(T::n); q.cached_critic_blob = t.o(|t| vec![1u8; t.n::<usize>()].into());
  let (xds, phoenix, gate) = (t.b(), t.b(), t.b());
  let (slot, draws) = (t.n(), t.v(T::f)); script::with(|s| *s = script::State { slot, draws, ..Default::default() });
  for p in posts.iter_mut() {
    if let Some(a) = t.o(T::n) { script::with(|s| s.ages.insert(p.tweet_id, a)); }
    p.view_count_on_home = t.o(T::n); p.quoted_video_duration_ms = t.o(T::n); p.video_quality = quality(t);
    p.ranker_vm_rank = t.o(rows).map(|candidates| Arc::new(RankerVmRank { response: RankResponse { candidates } })); }
  let topics = reply(t, |t| t.v(|t| (t.n(), t.n()))); let labels = reply(t, |t| t.v(|t| (t.n(), label(t))));
  let (a, d) = (reply(t, rows), reply(t, rows)); let p = reply(t, |t| t.o(|t| (t.b(), t.b()))); let decoded = t.o(rows);
  assert!(t.0.next().is_none());
  xai_vm_ranker_proto::DECODED.with(|x| *x.borrow_mut() = decoded);
  now(|n| *n = Now { log: vec![], gate, topics, labels, xds: a, dns: d, phoenix: p });
  use clients::vm_ranker_client::Client;
  let ranker = scorers::vm_ranker::VMRanker { client: Arc::new(Client(false)), xds_client: xds.then(|| Arc::new(Client(true)) as _), phoenix_dispatch: phoenix.then_some(util::egress::PredictionDispatch),
    author_cold_start: scorers::author_cold_start::AuthorColdStart { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) }, strato_client: Arc::new(Services), safety_label_client: Arc::new(Services) };
  let how = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut f = std::pin::pin!(ranker.score(&q, &posts)); f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) }));
  let of = |v: VideoQualityLabels| [v.third_party_watermark.show(), v.static_or_near_static.show(), v.not_high_res.show()].join(" ");
  let end = match how { Err(_) => "panic".into(), Ok(std::task::Poll::Pending) => "never".into(), Ok(std::task::Poll::Ready(out)) => { let out: Vec<_> = out.into_iter().map(|c| c.unwrap()).collect();
    format!("ok {} {}", out.len(), out.iter().map(|c| [c.score.show(), c.weighted_score.show(), c.cold_start_lift_to_rank.show(), c.negative_sentiment.show(), of(c.video_quality), c.top_heads.len().to_string()].join(" ")).collect::<Vec<_>>().join(" ")) } };
  let calls = now(|n| n.log.join(" ; "));
  format!("{calls} | {end}").split_whitespace().collect::<Vec<_>>().join(" ") }
fn main() { std::panic::set_hook(Box::new(|_| {})); let mut args = std::env::args().skip(1); let (file, all) = (args.next().unwrap(), args.next().is_some());
  for l in std::fs::read_to_string(file).unwrap().lines() { println!("{}", if all { whole(l) } else { case(l) }); } }
"""
IDENTITY = "extern crate proc_macro; use proc_macro::TokenStream;\n#[proc_macro_attribute] pub fn async_trait(_: TokenStream, x: TokenStream) -> TokenStream { x }\n"
PROBE = """
impl RequestShape { pub(crate) fn probe(&self) -> String { [self.debias, self.pacing, self.history_topics, self.post_topics, self.dpp_history, self.omit_cached_weighted_score,
  self.engagement_ineligible, self.engagement_counts, self.content_dedup_inputs].map(|b| (b as u8).to_string()).join(" ") } }
"""


def scores(files):
    """The fields of `phoenix_scores_proto`, in the order of the message."""
    names = re.findall(r"^\s+(\w+): s\.", S.body(files[REQUEST], "fn phoenix_scores_proto(", "\n}"), re.M)
    need(len(names) == 32, "phoenix_scores_proto has other fields")
    return names


def rustc(folder, libs, name, uses, level=0, binary=False):
    ext = [x for u in uses for x in ("--extern", "tonic" if u == "tonic" else f"{u}={libs}/lib{u}.rlib")]
    kind = ["-o", folder / "run"] if binary else ["--crate-type=rlib", "--crate-name", name, "-o", libs / f"lib{name}.rlib"]
    S.run(["rustc", *I.FLAGS, f"-Copt-level={level}", "-L", libs, *ext, *kind, folder / f"{name}.rs"], folder)


def rust_crates(tmp, files):
    libs = tmp / "libs"
    libs.mkdir()
    wire = ", ".join(f"{n}: " + ("Vec<f64>" if n == "continuous_values" else "Option<f64>") for n in scores(files))
    uses = {"xai_vm_ranker_proto": ["prost"], "xai_safety_label_store": ["xai_x_thrift"], "xai_safety_label_store_client": ["xai_safety_label_store"], "home_params": ["xai_feature_switches"],
            "xai_recsys_proto": ["prost"], "rand": ["script"], "rand_distr": ["rand", "script"], "xai_candidate_pipeline": ["script"]}
    texts = {**{n: t.replace("WIRE", wire) for n, t in CRATES.items()}, "home_params": files[PARAMS]}
    (libs / "tonic.rs").write_text(IDENTITY)
    S.run(["rustc", *I.FLAGS, "--crate-type=proc-macro", "--crate-name", "tonic", "--out-dir", libs, libs / "tonic.rs"], libs)
    for n, t in texts.items():
        (libs / f"{n}.rs").write_text(t)
    for group in ([n for n in texts if n not in uses], ["xai_vm_ranker_proto", "xai_safety_label_store", "home_params", "xai_recsys_proto", "rand", "xai_candidate_pipeline"],
                  ["xai_safety_label_store_client", "rand_distr"]):
        with ThreadPoolExecutor(WORKERS) as pool:
            list(pool.map(lambda n: rustc(libs, libs, n, uses.get(n, [])), group))
    (libs / "model").mkdir()
    for path in VM:
        (libs / "model" / Path(path).name).write_text(files[path])
    shown = [x for n in ("rustc_hash", "md5", "xai_vm_ranker_proto") for x in ("--extern", f"{n}={libs}/lib{n}.rlib")]
    S.run(["rustc", *I.FLAGS, "-Copt-level=3", "-L", libs, *shown, "--crate-type=rlib", "--crate-name", "xai_value_model", "-o", libs / "libxai_value_model.rlib", libs / "model/lib.rs"], libs)
    return libs


def program(tmp, libs, files, name, edit=None):
    src = tmp / name
    (src / "scorers").mkdir(parents=True)

    def text(path):
        if not (edit and edit[0] == path):
            return files[path]
        need(files[path].count(edit[1]) == 1, f"cannot edit {path}")
        return files[path].replace(edit[1], edit[2])
    fn = lambda path, start, end: S.body(text(path), start, end)
    ps = scores(files)
    main = MAIN.replace("SCORES", " ".join(f"pub {n}: " + ("Vec<f64>," if n == "continuous_values" else "Option<f64>,") for n in ps))
    main = main.replace("READ }", ", ".join(f"{n}: " + ("t.v(T::f)" if n == "continuous_values" else "t.o(T::f)") for n in sorted(ps, key="continuous_values".__eq__)) + " }")
    extra = {"ScoredPostsQuery": "pub served: Served, pub columnar_scoring_sequence: Option<prost::bytes::Bytes>, pub recent_view_topics: Vec<PostTopics>, "
             "pub user_features: UserFeatures, pub cached_critic_blob: Option<prost::bytes::Bytes>, pub request_id: u64, pub understood_languages: Option<Vec<String>>,",
             "PostCandidate": "pub quoted_video_duration_ms: Option<i32>, pub view_count_on_home: Option<u64>, pub language_code: Option<String>, pub served_type: Option<i32>, pub slate_context: Option<Box<SlateContext>>, "
             "pub served_slate_context: Option<Box<SlateContext>>, pub top_heads: Vec<(String, f64, f64)>, pub ranker_vm_rank: Option<std::sync::Arc<RankerVmRank>>,"}
    for r in re.findall(r"record (\w+)", RECORDS):
        main = main.replace(f"@{r}@", record(r, extra.get(r, "")))
    main = main.replace("@QUALITY@", fn(POST, "pub fn is_empty(&self) -> bool {\n        !(self.third", "\n    }") + fn(POST, "pub fn union(self", "\n    }"))
    main = main.replace("@QUERY@", fn(QUERY, "pub fn is_topic_request(", "\n    }") + fn(QUERY, "pub fn reuses_cached_scores(", "\n    }"))
    main = main.replace("@CARD@", "".join(fn(CARD, f"pub fn {n}(", "\n}\n") for n in ("eligible", "shows", "shows_exact")))
    main = main.replace("@HOOD@", fn(HOOD, "pub fn includes_top_heads(", "\n}")).replace("KEYS", ", ".join(f"<params::{n} as Param>::KEY" for _, n in FLAGS))
    main = main.replace("@GATES@", "\n".join([S.body(files[GATES], "const MAX_FOLLOWERS_THRESHOLD", ";"), fn(GATES, "pub fn vqv_eligible(", "\n}"), fn(GATES, "pub fn quoted_vqv_eligible(", "\n}")]))
    main = main.replace("@TOPICS@", fn(TOPICS, "pub async fn fetch_post_topics(", "\n}"))
    (src / "main.rs").write_text(main)
    for path in (REQUEST, PAYLOAD, LABELS, RANKER, COLD, VALUE):
        (src / "scorers" / Path(path).name).write_text(text(path) + (PROBE if path == REQUEST else ""))
    rustc(src, libs, "main", [n for n in CRATES] + ["home_params", "xai_value_model", "tonic"], 0, True)
    return src / "run"


# ---------------------------------------------------------------- Lean

RUNNER = r'''import RequestPathProof.Build
open RequestPathProof Bridge
open ForYou.Scoring (Post')
abbrev R := StateM (List String)
def tok : R String := modifyGet fun | [] => ("", []) | t :: ts => (t, ts)
def flag : R Bool := return (← tok) == "1"
def nat : R Nat := return (← tok).toNat!
def int : R Int := return (← tok).toInt!
def num : R Float := return Float.ofBits (← nat).toUInt64
def opt {β : Type} (g : R β) : R (Option β) := do if (← tok) == "+" then return some (← g) else return none
def vec {β : Type} (g : R β) : R (List β) := do
  let mut out := []
  for _ in [0:← nat] do out := (← g) :: out
  return out.reverse
abbrev V := Val Float
partial def show' : V → String
  | .flt x => if x.isNaN then "nan" else toString x.toBits
  | .int _ n => toString n
  | .bool b => if b then "1" else "0"
  | .str s => "'" ++ s
  | .none => "-"
  | .some v => "+ " ++ show' v
  | .list vs => " ".intercalate (toString vs.length :: vs.map show')
  | .map ps => " ".intercalate (toString ps.length :: ps.map fun p => show' p.1 ++ " " ++ show' p.2)
  | .ctor "Bytes" [.bool b, .ctor "Ok" [v]] => if b then "1" else "0 " ++ show' v
  | .tup vs | .ctor _ vs => " ".intercalate (vs.map show')
  | .struct _ fs => " ".intercalate (fs.map fun f => show' f.2)
  | _ => "?"

/-- The parsed items, linked as in the theorems. An edit replaces one of them. -/
abbrev Items := String → Option Rs
abbrev fm : FloatModel Float := Bridge.Machine.f64 Float.pow
section
variable (I : Items) (E : Elsewhere Float)
def tree (n : String) (d : Rs) : Rs := (I n).getD d
abbrev Fn' := List (Arg Float) → Env Float → Res Float V
/-- The same table with some entries replaced. -/
def swap {β : Type} (new old : List (String × β)) : List (String × β) := old.map fun (n, f) => (n, (new.lookup n).getD f)
def reusesE : Fn' := callFn { fm } "ScoredPostsQuery" (tree I "reuses" Src.reuses)
def topicE : Fn' := callFn { fm } "ScoredPostsQuery" (tree I "isTopic" Src.isTopic)
def eligibleE : Fn' := callFn { fm, consts := kinds } "Self" (tree I "eligible" Src.eligible)
def showsE : Fn' := callFn { fm, fns := [("eligible", eligibleE I)] } "Self" (tree I "shows" Src.shows)
def exactE : Fn' := callFn { fm, fns := [("shows", showsE I)] } "Self" (tree I "showsExact" Src.showsExact)
def topE : Fn' := callFn { fm, fns := [("heads_card::shows", showsE I)] } "Self" (tree I "topHeads" Src.topHeads)
def shapeE : Fn' := callFn { shapeCtx fm with fns := [("under_the_hood::includes_top_heads", topE I)], meths := [("reuses_cached_scores", false, reusesE I)] } "RequestShape"
  (tree I "fromQuery" Src.fromQuery)
def anyE : Fn' := callFn { labelsCtx fm with meths := [("any", false, callFn { fm } "EngagementIneligible" (tree I "ineligibleAny" Src.ineligibleAny)),
  ("is_empty", false, callFn { fm } "VideoQualityLabels" (tree I "qualityEmpty" Src.qualityEmpty))] } "PostLabels" (tree I "labelsAny" Src.labelsAny)
def unionE : Fn' := callFn { fm } "VideoQualityLabels" (tree I "qualityUnion" Src.qualityUnion)
def viewerE : Fn' := callFn { fm } "Self" (tree I "viewerContext" Src.viewerContext)
def payloadE : Fn' := callFn (payloadCtx fm E) "Self" (tree I "candidatePayload" Src.candidatePayload)
/-- `Default::default()` of the map, for an edit. -/
def protoE : Fn' := callFn { fm, fns := [("Default::default", fun _ s => .ok (.list []) s)] } "Self" (tree I "requestScores" LocalValueProof.Src.requestScores)
def rowE : Fn' := callFn { rowCtx fm E with fns := swap [("phoenix_scores_proto", protoE I), ("candidate_payload", payloadE I E)] (rowCtx fm E).fns,
                                             meths := (rowCtx fm E).meths.map fun (n, b, f) => (n, b, if n == "any" then anyE I else f) } "RequestShape"
  (tree I "requestCandidate" LocalValueProof.Src.requestCandidate)
def buildE : Fn' := callFn { buildCtx fm E with
    consts := [("DPP_VALUE_MODEL_ID", match I "modelId" with | some (.cons _ (.cons (.str s) _)) => .str s | some (.str s) => .str s | some t => (constV fm t).getD (.str "?") | none => .str "dpp")]
    fns := swap [("viewer_context_proto", viewerE I), ("under_the_hood::includes_top_heads", topE I), ("heads_card::shows_exact", exactE I)] (buildCtx fm E).fns
    meths := (buildCtx fm E).meths.map fun (n, b, f) => (n, b, if n == "candidate" then rowE I E else if n == "is_topic_request" then topicE I else f) } "RequestShape"
  (tree I "build" Src.build)
end
/-- What a line runs: without an edit the functions of the theorems themselves, with one the copies above. -/
structure Run where
  (shape reuses top exact any union : Fn')
  build : Elsewhere Float → Fn'
def original : Run := ⟨shapeFn fm, reusesFn fm, topHeadsFn fm, exactFn fm, labelsAnyFn fm, unionFn fm, buildFn fm⟩
def edited (I : Items) : Run := ⟨shapeE I, reusesE I, topE I, exactE I, anyE I, unionE I, buildE I⟩

structure Case where
  t : List (String × V)
  f : Flags
  a : Ask Float
  seen : List V
  served : Int
  posts : List (List (String × V))
  near : List (List (String × V))
  topics : List (Option V)
  labels : List Labels
def quality : R Quality := return ⟨← flag, ← flag, ← flag⟩
def media : R Media := return { ids := ← vec nat, md5s := ← vec tok, sources := ← vec nat }
def id' (n : String) (v : Nat) : V := .struct n [("id", u64 v)]
def readCase : R Case := do
  let d : Flags := {}
  let f : Flags := { @FLAGS@ }
  let user ← nat; let time ← int; let cached ← flag; let rescore ← flag; let topicIds ← vec int; let hoodRequest ← flag; let hoodSetting ← flag
  let kind := ["ForYou", "RankedFollowing", "Following", "ScoredPosts", "PhoenixScores"][← nat]!
  let historyTopics ← opt (id' "HistoryTopics" <$> nat); let recentViews ← vec (id' "RecentView" <$> nat)
  let viewer ← opt (do
    let v : Viewer Float := { user := ← nat, country := ← tok, language := ← tok, app := ← int, version := ← opt tok, roles := ← vec tok, datacenter := ← tok, phone := ← flag
                              resurrection := ← opt int, product := ← tok, now := ← int, overrides := (← opt (do return (Val.str (← tok), Val.str (← tok)))).toList }
    return v)
  let at' ← int; let ids ← vec nat; let served ← int
  let posts ← vec (do
    let tweet_id ← nat; let author_id ← nat; let retweeted ← opt nat; let in_network ← opt flag; let in_reply_to ← opt nat; let mutual_follow ← opt flag; let min_video_duration_ms ← opt int
    let phoenix_scores : ForYou.Scoring.Scores Float := { @READ@ }
    let extra ← vec num
    let p : Post' Float := { tweet_id, author_id, retweeted, in_network, in_reply_to, mutual_follow, min_video_duration_ms, phoenix_scores, weighted_score := ← opt num }
    let x : Extras Float := { extra, ids := ← opt (vec int), favs := ← opt int, reposts := ← opt int, quoted := ← opt nat, media := ← opt media, quotedMedia := ← opt media,
                              hasMedia := ← opt flag, views := ← opt nat, followers := ← opt int }
    -- The home mixer's own answers are not in the candidate yet. An edit can ask for them.
    return [("tweet_id", u64 p.tweet_id), ("author_id", u64 p.author_id), ("retweeted_tweet_id", optV u64 p.retweeted), ("in_network", optV boolV p.in_network),
      ("in_reply_to_tweet_id", optV u64 p.in_reply_to), ("is_mutual_follow_author", optV boolV p.mutual_follow), ("min_video_duration_ms", optV i32V p.min_video_duration_ms),
      ("phoenix_scores", LocalValueProof.homeScoresV p.phoenix_scores [("continuous_values", .list (x.extra.map .flt))]), ("weighted_score", optV .flt p.weighted_score),
      ("semantic_ids", optV (fun l : List Int => .list (l.map i32V)) x.ids), ("fav_count", optV i64V x.favs), ("repost_count", optV i64V x.reposts),
      ("quoted_tweet_id", optV u64 x.quoted), ("content_media", optV Media.enc x.media), ("quoted_content_media", optV Media.enc x.quotedMedia),
      ("has_media", optV boolV x.hasMedia), ("view_count", optV u64 x.views), ("author_followers_count", optV i32V x.followers), ("score", .none),
      ("negative_sentiment", .bool (← flag))])
  let near ← vec (do return [("score", optV .flt (← opt num)), ("cold_start_lift_to_rank", optV u32V (← opt nat)), ("negative_sentiment", .bool (← flag)), ("video_quality", (← quality).enc)])
  let topics ← vec (opt (id' "PostTopics" <$> nat))
  let labels ← vec (do return ({ marks := ⟨← flag, ← flag, ← flag⟩, negative := ← flag, quality := ← quality } : Labels))
  return { t := [@TABLE@], f, a := { user, time, cached, rescore, topicIds, hoodRequest, hoodSetting, kind := "RequestType::" ++ kind, historyTopics, recentViews, viewer }
           seen := ids.map fun i => .struct "pb::DppHistoryItem" [("tweet_id", u64 i), ("served_time_ms", i64V at'), ("carousel", .bool false), ("request_type", i32V 1)]
           served, posts, near, topics, labels }

/-- The stand-ins of the Rust program. -/
def elsewhere (c : Case) : Elsewhere Float where
  features v := match v with | .struct _ fs => made (assoc "tweet_id" fs) | _ => .str "?"
  quotedFeatures v := match v with
    | .struct _ fs => (match assoc "author_id" fs with | some (.int t n) => if n % 2 = 1 then some (made (some (.int t n))) else none | _ => none)
    | _ => none
  wire := id
  history _ := c.seen
  servedType _ := i32V c.served
  wireType v := match v with | .int t n => if 0 ≤ n ∧ n ≤ 3 then .int t n else i32V 0 | v => v
  payload _ _ _ h p :=
    let topics := if h then c.a.historyTopics else none
    let views := if p then c.a.recentViews else []
    (topics.isNone && views.isEmpty, .struct "RequestPayload" [("engine_time_hint_ms", .none), ("user_sequence_arrow_ipc", .list []), ("product_surface", i32V 0), ("client_app_id", i64V 0),
      ("history_topics", optV id topics), ("recent_views", .list views), ("recent_view_topics", .list [])])
where made (v : Option V) : V := match v with
  | some (.int _ n) => .struct "ContentFeatures" [("has_video", .bool (n % 2 = 0)), ("max_video_duration_ms", .none), ("has_photo", .bool false), ("media_count", i32V n),
      ("weighted_text_len", i32V 0), ("newline_count", i32V 0), ("has_url", .bool false)]
  | _ => .str "?"

def res (a : Res Float V) : V := match a with | .ok v _ => v | _ => .str "no value"
def runCase (r : Run) (c : Case) : String :=
  let a := c.a
  let q : V := .struct "ScoredPostsQuery" [("params", .struct "Params" c.t), ("user_id", u64 a.user), ("request_time_ms", i64V a.time), ("has_cached_posts", .bool a.cached),
    ("rescore_cached_posts", .bool a.rescore), ("topic_ids", .list (a.topicIds.map i64V)), ("is_under_the_hood_request", .bool a.hoodRequest),
    ("under_the_hood_setting_enabled", .bool a.hoodSetting), ("request_type", .ctor a.kind []), ("history_topics", optV id a.historyTopics), ("recent_views", .list a.recentViews),
    ("fs_recipient_inputs", optV Viewer.enc a.viewer)]
  let cand := fun fs => Val.struct "PostCandidate" fs
  let h := res (r.shape [.val q] [])
  let small := (c.labels.zip c.near).flatMap fun (l, n) => [res (r.any [.val l.enc] []), res (r.union [.val l.quality.enc, .val ((assoc "video_quality" n).getD .none)] [])]
  let sent := res (r.build (elsewhere c) [.val h, .val q, .val (.list (c.posts.map cand)), .val (.list (c.near.map cand)), .val (.list (c.topics.map (optV id))),
    .val (.list (c.labels.map Labels.enc))] [])
  " ".intercalate (([h, res (r.reuses [.val q] []), res (r.top [.val q] []), res (r.exact [.val q] [])] ++ small ++ [sent]).map show' |>.filter (· != ""))
def runLine (r : Run) (line : String) : String :=
  let (c, rest) := readCase.run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then runCase r c else s!"leftover input {rest.length}"

def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (.userError "usage")
  let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
  let stdout ← IO.getStdout
  if edits.isEmpty then for l in lines do stdout.putStrLn (runLine original l)
  for e in edits do
    let [name, path] := e.splitOn "=" | throw (.userError "usage")
    let some t := ScoringInputs.readItem (← IO.FS.readFile path) | throw (.userError s!"{name}: the edited text is outside the fragment")
    for l in lines do stdout.putStrLn (runLine (edited fun n => if n == name then some t else none) l)
'''
# `VMRanker::score` as a whole. The two lookups, `candidate_topics` and `post_labels`, are not parsed. `asks` and `answers` say here what they do.
WHOLE = RUNNER[:RUNNER.index("def main (args")].replace("import RequestPathProof.Build", "import RankRequestPath") + r'''
open OutcomeProof (Outside Reply Past Event Built VmReply)
def rows : R (List (OutcomeProof.Row Float)) := vec do
  return { id := ← nat, score := ← num, weighted := ← opt num, heads := ← vec do return (.str (← tok), .flt (← num), .flt (← num)) }
def reply {β : Type} (g : R β) : R (Reply (Option β)) := do match ← nat with | 0 => return .gave (some (← g)) | 1 => return .gave none | 2 => return .silent | _ => return .panics
def label' : R Labels := return { marks := ⟨← flag, ← flag, ← flag⟩, negative := ← flag, quality := ← quality }

def fieldsOf' : V → List (String × V) | .struct _ fs => fs | _ => []
def at' (n : String) (v : V) : V := (assoc n (fieldsOf' v)).getD (.str "?")
def nat? : V → Option Nat | .some (.int _ n) => some n.toNat | _ => none
def nat! : V → Nat | .int _ n => n.toNat | _ => 999999
def int? : V → Option Int | .some (.int _ n) => some n | _ => none
def flt! : V → Float | .flt x => x | .some (.flt x) => x | _ => 0
def list! : V → List V | .list l => l | _ => []
/-- The post that the services keep the topic and the labels of: the original of a repost. -/
def source (c : V) : Nat := (nat? (at' "retweeted_tweet_id" c)).getD (nat! (at' "tweet_id" c))
def pasted (c : V) : List Nat := match at' "content_media" c with | .some m => (list! (at' "source_post_ids" m)).map nat! | _ => []
/-- Places by weighted score, the highest first. Equal ones stay in order. -/
def order (w : List Float) : List Nat := (List.range w.length).mergeSort fun a b => fm.total (w[b]?.getD 0) (w[a]?.getD 0) != .gt
/-- What `candidate_topics` and `post_labels` ask for. -/
def topicIds (cs : List V) (w : List Float) (limit : Nat) : List Nat := ((order w).take limit).map fun i => (cs[i]?.map source).getD 0
def labelIds (cs : List V) (w : List Float) (limit : Nat) : List Nat :=
  (((order w).flatMap fun i => (cs[i]?.map fun c => source c :: pasted c).getD []).foldl (fun l i => if l.contains i then l else l ++ [i]) []).take limit
def topicsOf (kept : List (Nat × Nat)) (cs : List V) (w : List Float) (limit : Nat) : List V :=
  let on := (order w).take limit
  cs.mapIdx fun i c => optV id (if on.contains i then (kept.lookup (source c)).map (id' "PostTopics") else none)
def labelsOf (kept : List (Nat × Labels)) (cs : List V) (w : List Float) (limit : Nat) : List Labels :=
  let ids := labelIds cs w limit
  let find := fun i => if ids.contains i then kept.lookup i else none
  cs.map fun c => (pasted c).foldl (fun l i => match find i with | some o => { l with quality := l.quality.union o.quality } | none => l) ((find (source c)).getD {})

def toCand (fs : List (String × V)) (views : Option Nat) (quoted : Option Int) (q : Quality) (attached : Option (List (OutcomeProof.Row Float))) : OutcomeProof.Cand Float :=
  let c : V := .struct "PostCandidate" fs
  { post := { tweet_id := nat! (at' "tweet_id" c), author_id := nat! (at' "author_id" c), in_reply_to_tweet_id := nat? (at' "in_reply_to_tweet_id" c)
              retweeted_tweet_id := nat? (at' "retweeted_tweet_id" c), author_followers_count := int? (at' "author_followers_count" c), fav_count := int? (at' "fav_count" c)
              view_count_on_home := views
              rest := (fs.filter fun f => !["tweet_id", "author_id", "in_reply_to_tweet_id", "retweeted_tweet_id", "author_followers_count", "fav_count", "weighted_score", "score",
                "negative_sentiment"].contains f.1) ++ [("quoted_video_duration_ms", optV i32V quoted)] }
    weighted := match at' "weighted_score" c with | .some (.flt x) => some x | _ => none
    negative := match at' "negative_sentiment" c with | .bool b => b | _ => false
    quality := q.enc, attached }

def runWhole (tree : Option Rs) : R String := do
  let c ← readCase
  let over ← vec (do
    let name ← tok; let _ ← tok
    match ← tok with
    | "f" => return (name, Val.flt (← num))
    | "b" => return (name, .bool (← flag))
    | "u" => return (name, u32V (← nat))
    | "n" => return (name, u64 (← nat))
    | _ => return (name, .str (← tok)))
  let followers ← opt int; let blob ← opt nat
  let built : Built := ⟨← flag, ← flag⟩; let gate ← flag
  let slot ← nat; let draws := (← vec num).toArray
  let made ← c.posts.mapM fun fs => do
    let age ← opt nat; let views ← opt nat; let quoted ← opt int; let q ← quality; let attached ← opt rows
    let d := toCand fs views quoted q attached
    return (d, age.map fun a => (d.id, a))
  let ages := made.filterMap (·.2); let cs := made.map (·.1)
  let topics ← reply (vec do return (← nat, ← nat)); let labels ← reply (vec do return (← nat, ← label'))
  let no : Except V (List (OutcomeProof.Row Float)) := .error (.str "scripted")
  let ranked := fun (r : Reply (Option (List (OutcomeProof.Row Float)))) => r.map fun x => x.elim no .ok
  let xds := ranked (← reply rows); let dns := ranked (← reply rows)
  let phoenix := (← reply (opt do let bad ← flag; let some ← flag; return ({ error := if bad then "bad" else "", bytes := if some then [.int .u8 1] else [] } : VmReply Float))).map
    fun x => match x with | some r => Except.ok r | none => .error (.str "scripted")
  let decoded ← opt rows
  unless (← get).isEmpty do return "leftover input"
  let limit := fun n => nat! ((assoc n over).getD (.int .u64 200))
  let (tl, ll) := (limit "PostTopicsMaxCandidates", limit "EngagementLabelsMaxCandidates")
  let weights := fun v => (list! v).map flt!
  -- A service that is silent has timed out, and one that fails gives nothing.
  let kept {β} (r : Reply (Option (List β))) : List β := match r with | .gave (some l) => l | _ => []
  let labelled := fun (vs : List V) (w : List Float) => labelsOf (kept labels) (list! (vs.getD 2 .none)) w ll
  let O : Outside Float := {
    cold := { fm := fm, toUsize := fun x => x.toUInt64.toNat, age := fun t k => (ages.reverse.lookup k).map (· + t * 977), slot := fun t lo hi => lo + (slot + t) % (hi - lo)
              betaOk := fun a b => decide (a > 0) && decide (b > 0), beta := fun t a b => draws[t % draws.size]! * (1 + a) - b / 16, rules := fun _ _ => false }
    blank := { post := { tweet_id := 0, author_id := 0 }, quality := ({} : Quality).enc }
    multiplicative := fun _ => false, value := fun _ _ => 0, shape := fun _ => ⟨false, false, false⟩, union := fun a _ => a, build := fun _ _ => .silent
    decode := fun _ => decoded, overridden := fun _ => false
    helper := fun g vs => if g == "encode_to_vec" then vs.headD .none else .str g
    topics := fun vs _ => match topics with
      | .panics => .panics
      | .silent => .gave []
      | _ => .gave (topicsOf (kept topics) (list! (vs.getD 2 .none)) (weights (vs.getD 3 .none)) tl)
    labels := fun vs _ => match labels with
      | .panics => .panics
      | _ => .gave ((labelled vs (weights (vs.getD 3 .none))).map fun l => ⟨l.negative, l.quality.enc⟩)
    recent := fun _ _ => .gave true, gate := fun _ _ => .gave gate, xds := fun _ _ => xds, dns := fun _ _ => dns, phoenix := fun _ _ => phoenix }
  -- The marks belong to the labels that came back, so they follow the scores that `post_labels` was given.
  let marks : List V → List (Event Float) → Nat → Marks := fun _ past i =>
    match past.reverse.find? (·.name == "post_labels") with
    | some e => ((labelled e.args (weights (e.args.getD 3 .none)))[i]?.map (·.marks)).getD {}
    | none => {}
  let q := asking c.f c.a
  let q := { q with blob := blob.map fun n => List.replicate n (.int .u8 1), base := { q.base with
    params := over ++ q.base.params, rest := ("user_features", .struct "UserFeatures" [("follower_count", optV i64V followers)]) :: q.base.rest } }
  let O' := RankRequestPath.filled fm O (elsewhere c) marks
  let score := match tree with | none => OutcomeProof.scoreFn O' | some t => OutcomeProof.callFn (OutcomeProof.base O' (OutcomeProof.linked O')) t
  let ids := fun (l : List Nat) => " ".intercalate (toString l.length :: l.map toString)
  let called : Event Float → Option String := fun e => match e.name, e.args with
    | "candidate_topics", [_, _, .list cs, w] => let l := topicIds cs (weights w) tl; if l.isEmpty then none else some s!"topics {ids l}"
    | "post_labels", [_, _, .list cs, w] => some s!"labels {ids (labelIds cs (weights w) ll)}"
    | "rank", [.ctor _ [.str c], _, r] => some s!"rank {c} {show' r}"
    | "predict", [_, _, _, r] => match at' "vm_rank" r with
      | .some v => some s!"predict {show' (at' "cached_rank_request" v)}"
      | _ => some "predict ?"
    | _, _ => none
  let post := fun (v : V) => " ".intercalate (["score", "weighted_score", "cold_start_lift_to_rank", "negative_sentiment", "video_quality"].map (fun n => show' (at' n v)) ++
    [toString (list! (at' "top_heads" v)).length])
  let (how, h) := match score [built.enc, q.enc, .list (cs.map OutcomeProof.Cand.enc)] {} with
    | .ok (.list vs) h => (" ".intercalate ("ok" :: toString vs.length :: vs.map fun (v : V) => match v with | .ctor _ [v] => post v | _ => "?"), h)
    | .ok _ h => ("?", h) | .panic h => ("panic", h) | .never h => ("never", h) | .stuck w => ("stuck " ++ w, {})
  return s!"{" ; ".intercalate (h.calls.filterMap called)} | {how}"

def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (.userError "usage")
  let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
  let trees ← edits.mapM fun (e : String) => do
    let some t := OutcomeProof.parseItem (← IO.FS.readFile e) | throw (.userError s!"{e}: the edited text is outside the fragment")
    return some t
  for t in if edits.isEmpty then [none] else trees do
    for l in lines do
      let s := ((runWhole t).run ((l.splitOn " ").filter (· != ""))).1
      IO.println (" ".intercalate ((s.splitOn " ").filter (· != "")))
'''
AUDIT = I.AUDIT.replace("import ScoringInputs", "import RankRequestPath").replace("`ScoringInputs)", "`RankRequestPath)").replace("`ScoringInputProof)", "`RequestPathProof)")


def lean_modules():
    texts, todo = {}, ["RankRequestPath"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return texts


def build(lean, env, texts, built):
    """Compile everything that the theorems need, or take it from `built`."""
    if built:
        when = {n: (built / (n.replace(".", "/") + ".olean")) for n in texts}
        when = {n: p.stat().st_mtime if p.is_file() else 0 for n, p in when.items()}
        for name, text in texts.items():
            need(all(when[name] >= when.get(d, 0) for d in re.findall(r"^import (\S+)", text, re.M)), f"{built} has a build of {name} that is older than an import")
            path = built / (name.replace(".", "/") + ".lean")
            olean = path.with_suffix(".olean")
            need(path.is_file() and path.read_text() == text and olean.is_file() and olean.stat().st_mtime >= path.stat().st_mtime, f"{built} has no current build of {name}")
            to = lean / olean.relative_to(built)
            to.parent.mkdir(exist_ok=True)
            shutil.copy2(olean, to)
        (lean / "Audit.lean").write_text(AUDIT)
        found = re.search(r"AXIOMS (\d+)", S.run(["lean", "Audit.lean"], lean, env))
        need(found and int(found.group(1)) > 0, "the axiom audit saw no theorem")
        print(f"proofs: {len(texts)} modules taken from {built}. The {found.group(1)} theorems of the {len(OWN)} owned ones use only the standard axioms", flush=True)
    else:
        I.AUDIT = AUDIT
        I.build_lean(lean, env, texts, WORKERS)


def check_claims(files):
    """The claims name every public theorem and item, and discharge nothing."""
    claims = json.loads((ROOT / "Inventory/claims/RankRequestPath.json").read_text())
    public = {"RankRequestPath." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "RankRequestPath.lean").read_text(), re.M)}
    need({t for c in claims for t in c["theorems"]} == public, "the claims and the public theorems differ")
    need(not any("discharges" in c for c in claims) and {c["level"] for c in claims} <= {"source", "differential", "model"}, "a claim says more than this check shows")
    proved = [c for c in claims if c["level"] == "source"]
    unread = {"build", "candidate", "phoenix_scores_proto", "any", "score"}   # Read without a filter, or in another module.
    need(not any(unread & set(n) for c in proved for n in c["sources"].values()), "a source claim is about a text that was read without a filter")
    need({p for c in claims for p in c["sources"]} <= set(files), "the claims name a file that this check does not pin")
    for path in {p for c in claims for p in c["sources"]}:
        for n in {n for c in claims for n in c["sources"].get(path, [])}:
            need(re.search(rf"\b(?:fn|const) {n}\b", files[path]), f"{path} has no {n}")
    print(f"claims: {len(claims)} claims name all {len(public)} public theorems, {len(proved)} of them at source", flush=True)


def replay(lean, env):
    """leanchecker sends every declaration of the owned modules to the kernel again."""
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda part: S.run(["leanchecker", *part], lean, env), [OWN[0::2], OWN[1::2]]))
    print(f"replay: the kernel accepts the {len(OWN)} owned modules again", flush=True)


# ---------------------------------------------------------------- cases

class Gen:
    def __init__(self, files):
        self.r, self.names, self.short = random.Random(SEED), scores(files), 0
        self.keys = {n: k for n, k in re.findall(r'param!\(\s*(\w+),\s*[\w<>]+,\s*"([^"]+)"', files[PARAMS])}

    def flag(self, p=0.5):
        return str(int(self.r.random() < p))

    def opt(self, x, p=0.5):
        return ["+", *(x if isinstance(x, list) else [str(x)])] if self.r.random() < p else ["-"]

    def vec(self, g, n):
        return [str(n), *(t for _ in range(n) for t in (lambda x: x if isinstance(x, list) else [str(x)])(g()))]

    def num(self):
        return S.bits(self.r.choice([0.0, self.r.uniform(-3, 3), 1.5]))

    def media(self):
        r = self.r
        return self.vec(lambda: r.randrange(50), r.randrange(3)) + self.vec(lambda: "m" + str(r.randrange(9)), r.randrange(3)) + self.vec(lambda: r.randrange(50), r.randrange(2))

    def post(self, few):
        r, p = self.r, 0.15 if few else 0.6
        s = [t for n in self.names if n != "continuous_values" for t in self.opt(self.num(), p)]
        return [str(r.randrange(1, 40)), str(r.randrange(9)), *self.opt(r.randrange(9), 0.4), *self.opt(self.flag()), *self.opt(r.randrange(9), 0.4), *self.opt(self.flag()),
                *self.opt(r.randrange(20000)), *s, *self.vec(self.num, r.randrange(3)), *self.opt(self.num()), *self.opt(self.vec(lambda: r.randrange(-9, 9), r.randrange(3))),
                *self.opt(r.randrange(99)), *self.opt(r.randrange(99)), *self.opt(r.randrange(9), 0.3), *self.opt(self.media(), 0.35), *self.opt(self.media(), 0.35), *self.opt(self.flag()),
                *self.opt(r.randrange(99)), *self.opt(r.choice([-5, 0, 7, 2 ** 31 - 1])), self.flag(0.3)]

    def line(self, size, whole=False):
        """A case for `build`. With `whole` the local list, topics and labels are empty, because `score` makes them."""
        r = self.r
        heads = r.random() < 0.6   # Shown heads need four switches.
        on = lambda n: 0.9 if heads and n in ("EnableUnderTheHood", "EnableUnderTheHoodFrame", "EnablePostHeadsCard", "EnableRanking") else 0.5
        out = self.opt(r.choice(["weighted", "weighted", "multiplicative", "Multiplicative", "other"]), 0.7)
        for _, n in FLAGS[1:]:
            out += self.opt(self.flag(on(n)), 0.95 if on(n) > 0.5 else 0.7)
        viewer = [str(r.randrange(99)), "us", "en", str(r.randrange(99)), *self.opt("10.1"), *self.vec(lambda: "role" + str(r.randrange(3)), r.randrange(3)), "atla", self.flag(),
                  *self.opt(r.randrange(99)), "home", str(r.randrange(10 ** 12)), *self.opt(["key", "value"])]
        out += [str(r.choice([0, 7, 2 ** 63])), str(r.choice([0, -1, 1_790_000_000_000])), self.flag(0.7), self.flag(0.3), *self.vec(lambda: r.randrange(9), r.choice([0, 0, 2])), self.flag(0.2),
                self.flag(), str(r.choice([0, 0, 0, 1, 2, 3, 4])), *self.opt(r.randrange(9)), *self.vec(lambda: r.randrange(9), r.choice([0, 2])), *self.opt(viewer, 0.7)]
        out += [str(r.randrange(10 ** 9)), *self.vec(lambda ids=iter(r.sample(range(99), 9)): next(ids), r.randrange(4)), str(r.choice([0, 1, 2, 3, 9, -1]))]
        other = lambda: r.choice([size, size, size, max(0, size - 1), size + 2, 0])
        few = r.random() < 0.4   # Rows with nothing to pay for.
        p = 0.1 if few else 0.4
        self.posts = [self.post(few) for _ in range(size)]
        out += [str(size), *(t for p in self.posts for t in p)]
        if whole:
            return out + ["0", "0", "0"]
        near = other() if r.random() < 0.6 else size
        self.short += near < size
        out += self.vec(lambda: [*self.opt(self.num(), 0.9), *self.opt(r.randrange(9), 0.3), self.flag(p), self.flag(p), self.flag(p), self.flag(p)], near)
        out += self.vec(lambda: self.opt(r.randrange(9), p), other())
        out += self.vec(lambda: [self.flag(p) for _ in range(7)], other())
        return " ".join(out)

    def quality(self, p=0.3):
        return [self.flag(p) for _ in range(3)]

    def rows(self, ids):
        r = self.r
        them = [i for i in ids if r.random() < 0.8] + [r.randrange(60, 70)]
        r.shuffle(them)
        return self.vec(lambda it=iter(them): [str(next(it)), self.num(), *self.opt(self.num()), *self.vec(lambda: ["head", self.num(), self.num()], r.choice([0, 0, 1]))], len(them))

    def reply(self, good, p=0.8, bad="123"):
        return ["0", *good] if self.r.random() < p else [self.r.choice(bad)]

    def whole(self, size):
        """A case for `VMRanker::score`."""
        r = self.r
        out = self.line(size, True)
        critic, cold = r.random() < 0.4, r.random() < 0.6
        over = {n: ("b", self.flag(p)) for n, p in (("EnableRankerVmRank", 0.9), ("EnableCachedCritic", 0.9)) if critic}
        over["VMRankerEnableFallback"] = ("b", self.flag())
        if critic:
            over["PageDecodeEta"] = ("f", S.bits(r.choice([1.0, 1.0, 1.0, 0.0])))
        for n in ("FavoriteWeight", "ReplyWeight", "DwellWeight"):
            if r.random() < 0.3:
                over[n] = ("f", S.bits(r.choice([0.0, r.uniform(-2, 20)])))
        if cold:
            low = r.randrange(0, 3)
            over |= {"ColdStartSlotMin": ("u", str(low)), "ColdStartSlotMax": ("u", str(low + r.randrange(1, 4))), "EnableColdStartThompsonSampling": ("b", self.flag(0.3))}
        for n in ("PostTopicsMaxCandidates", "EngagementLabelsMaxCandidates"):
            if r.random() < 0.4:
                over[n] = ("n", str(r.randrange(5)))
        items = list(over.items())
        out += [str(len(items)), *(t for n, (k, v) in items for t in (n, self.keys[n], k, v))]
        out += [*self.opt(r.choice([3, 20000])), *self.opt(r.choice([0, 3, 3])), self.flag(), self.flag(0.8), self.flag(0.8), str(r.randrange(50)), *self.vec(lambda: S.bits(r.random()), 3)]
        ids = [int(p[0]) for p in self.posts]
        attached = r.random() < 0.08
        for k in range(size):
            out += [*self.opt(r.randrange(7_190_000_000_000), 0.9), *self.opt(r.randrange(250), 0.8), *self.opt(r.randrange(20000), 0.3), *self.quality(0.15),
                    *(["+", *self.rows(ids)] if attached and k < 2 else ["-"])]
        kept = lambda g: self.vec(lambda it=iter(r.sample(range(50), 30)): [str(next(it)), *g()], 30)
        ranked = lambda p: self.reply(self.rows(ids), p)
        out += [*self.reply(kept(lambda: [str(r.randrange(9))]), 0.85, "2223"), *self.reply(kept(lambda: [self.flag(0.3) for _ in range(7)]), 0.85, "1123"), *ranked(0.5), *ranked(0.75),
                *self.reply(self.opt([self.flag(0.1), self.flag(0.9)], 0.9), 0.85), *(["+", *self.rows(ids)] if r.random() < 0.85 else ["-"])]
        return " ".join(out)

    def single(self, post, original=None, topics={}, labels={}, answer=None, attached=None, silent=()):
        """One post, or none, at the defaults but with topics and without debias inputs."""
        flags = {"VMRankerSendPostTopics": "1", "VMRankerSendDebiasInputs": "0"}
        out = [t for _, n in FLAGS for t in (["+", flags[n]] if n in flags else ["-"])]
        out += "7 1790000000000 0 0 0 0 0 0 - 1 3 - 5 0 1".split()   # Topics need a recent view.
        maybe = lambda x: ["-"] if x is None else ["+", str(x)]
        put = lambda m, g: ["0", str(len(m)), *(t for i, v in m.items() for t in [str(i), *g(v)])]
        rank = lambda m: [str(len(m)), *(t for i, v in m.items() for t in [str(i), S.bits(v), "-", "0"])]
        if post is None:
            out += ["0"]
        else:
            scores = [t for n in self.names if n != "continuous_values" for t in (["+", S.bits(0.5)] if n == "favorite_score" else ["-"])]
            out += ["1", str(post), "3", *maybe(original), "+", "1", "-", "-", "-", *scores, "0", "-", "-", "-", "-", "-", "-", "-", "-", "-", "-", "0"]
        out += "0 0 0 0 - - 0 0 1 0".split() + ["1", S.bits(0.5)]
        if post is not None:
            out += ["-", "-", "-", "0", "0", "0", *(["-"] if attached is None else ["+", *rank(attached)])]
        out += ["2"] if "topics" in silent else put(topics, lambda v: [str(v)])
        out += ["2"] if "labels" in silent else put(labels, lambda v: list(v))
        out += ["1"] + (["1"] if answer is None else ["0", *rank(answer)]) + ["1", "-"]
        return " ".join(out)

    def cases(self):
        return [self.line(n) for n in (0, 1, 1, 2, 3, 3, 5, 8) for _ in range(60)]


def calls(line):
    """What left, by name, and how the run ended."""
    sent, end = line.split("|")
    return [(w[0], w[1:]) for w in (c.split() for c in sent.split(";")) if w], end.split()


def controls(gen):
    """One post, once as an original and once as a repost of it, and runs that send nothing. Each has the line and what must hold."""
    marks, topic = "1101010", 6
    line = {
        "original": gen.single(10, None, {10: topic}, {10: marks}, {10: 2.5}),
        "repost": gen.single(20, 10, {10: topic}, {10: marks}, {20: 2.5}),
        "repost, kept under its own id": gen.single(20, 10, {20: topic}, {20: marks}, {10: 2.5}),
        "repost, nothing kept": gen.single(20, 10, {}, {}, {20: 2.5}),
        "topics silent": gen.single(20, 10, {10: topic}, {10: marks}, {20: 2.5}, silent=["topics"]),
        "labels silent": gen.single(20, 10, {10: topic}, {10: marks}, {20: 2.5}, silent=["labels"]),
        "ranker fails": gen.single(20, 10, {10: topic}, {10: marks}),
        "attached": gen.single(20, 10, {10: topic}, {10: marks}, {20: 1.0}, attached={20: 3.5}),
        "no posts": gen.single(None, answer={}),
    }

    def check(result):
        got = {n: calls(result[x]) for n, x in line.items()}
        sent = lambda n: next(w for g, w in got[n][0] if g == "rank")
        asked = lambda n: [(g, w) for g, w in got[n][0] if g != "rank"]
        score = lambda n: got[n][1][3]
        # Both ask for the original. In the message the repost has its own id, that of the original and the mark, and nothing else differs.
        need(asked("original") == asked("repost") == [("topics", ["1", "10"]), ("labels", ["1", "10"])], "a repost asks for its own id")
        a, b = sent("original"), sent("repost")
        need(len(a) == len(b) and [(k, x, y) for k, (x, y) in enumerate(zip(a, b)) if x != y] == [(4, "10", "20"), (6, "0", "10"), (10, "0", "1")], "a repost sends other rows")
        need(sent("repost, kept under its own id") == sent("repost, nothing kept") != b, "what is kept under the id of the repost arrives")
        # The reply is looked up under the id of the repost.
        need(score("repost") == S.bits(2.5) == score("original") and score("repost, kept under its own id") == score("ranker fails") != S.bits(2.5), "a reply under the other id is used")
        need(len({tuple(sent(n)) for n in ("repost", "topics silent", "labels silent", "repost, nothing kept")}) == 4, "a silent service changes nothing")
        need(sent("ranker fails") == b, "the message depends on the answer")
        need(got["attached"][0] == [] and score("attached") == S.bits(3.5), "something leaves with an attached reply")
        need(got["no posts"][1] == ["ok", "0"] and sent("no posts")[3] == "0", "no request for an empty list")
    return line, check


def compare_whole(tmp, lean, env, files, libs, gen):
    """`VMRanker::score`, compiled from upstream, and the parsed one with the parsed value model and request."""
    score = S.body(files[RANKER], "    async fn score(", "\n    }")
    need(f'r##"{score}"##' in (ROOT / "OutcomeProof/Source.lean").read_text(), "the text of `score` is not that of OutcomeProof")
    singles, check = controls(gen)
    cases = [gen.whole(n) for n in (0, 1, 1, 2, 3, 4, 6, 9) for _ in range(50)] + list(singles.values())
    few = cases[::2] + list(singles.values())
    edits = [(old, new, True) for old, new in SCORE_EDITS] + [(old, new, False) for old, new in LOOKUP_EDITS]
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = list(pool.map(lambda k: program(tmp, libs, files, f"whole{k}", k and (RANKER, *edits[k - 1][:2])), range(len(edits) + 1)))
    (tmp / "whole.txt").write_text("\n".join(cases) + "\n")
    (tmp / "wholefew.txt").write_text("\n".join(few) + "\n")
    (lean / "Whole.lean").write_text(runner(files, WHOLE))
    rust = lambda k, f: S.run([programs[k], tmp / f, "whole"], tmp).splitlines()
    ours = lambda f, *e: S.run(["lean", "--run", "Whole.lean", tmp / f, *e], lean, env).splitlines()
    want = rust(0, "whole.txt")
    result = dict(zip(cases, want))
    half = [result[c] for c in few]

    def one(k):
        if k == 0:
            I.compare(want, ours("whole.txt"), cases, "score")
            return
        old, new, follows = edits[k - 1]
        got = rust(k, "wholefew.txt")
        changed = sum(x != y for x, y in zip(got, half))
        need(changed, f"the edit {old!r} changes nothing")
        if follows:
            need(score.count(old) == 1, f"{old!r} is not in `score` once")
            (lean / f"score{k}.rs").write_text(score.replace(old, new))
            I.compare(got, ours("wholefew.txt", f"score{k}.rs"), few, f"edit {old!r} of score")
        return changed
    with ThreadPoolExecutor(WORKERS) as pool:
        counts = list(pool.map(one, range(len(programs))))[1:]
    check(result)
    seen = {n: 0 for n in ("rank", "predict", "both", "twice", "nothing", "panic", "never", "ok")}
    for x in want[:len(cases) - len(singles)]:
        out, end = calls(x)
        names = [g for g, _ in out]
        messages = {tuple(w[1:] if g == "rank" else w) for g, w in out if g in ("rank", "predict")}
        need(len(messages) <= 1, "one run sends two different requests")
        seen["rank"] += "rank" in names
        seen["predict"] += "predict" in names
        seen["both"] += {"rank", "predict"} <= set(names)
        seen["twice"] += names.count("rank") == 2
        seen["nothing"] += not messages
        seen[end[0]] += 1
        need(end[0] != "never" or messages, "a run waits for something else than the ranker")
    need(all(seen.values()), f"never reached: {seen}")
    n = len(SCORE_EDITS)
    print(f"score: the compiled `VMRanker::score` and the parsed one agree on {len(cases)} runs: what is looked up, every field of every request, and the posts after it. {seen}", flush=True)
    print(f"controls: {len(singles)} runs with one post or none. A repost asks for topic and labels of the original, and is sent and merged under its own id", flush=True)
    print(f"score edits: Lean follows {n}, which change {min(counts[:n])} to {max(counts[:n])} of {len(few)} runs. The comparison notices {len(LOOKUP_EDITS)} edits of the lookups in {counts[n:]} runs", flush=True)


def runner(files, text):
    text = text.replace("@READ@", ", ".join(f"{n} := ← opt num" for n in scores(files) if n != "continuous_values"))
    text = text.replace("@FLAGS@", ", ".join(f"{f} := (← opt {'tok' if f == 'mode' else 'flag'}).getD d.{f}" for f, _ in FLAGS))
    return text.replace("@TABLE@", ", ".join(f'("{n}", .{"str" if f == "mode" else "bool"} f.{f})' for f, n in FLAGS))


def compare_all(tmp, lean, env, files, items, libs, gen):
    cases = gen.cases()
    edits = []
    for name, old, new in EDITS:
        path, text = items[name][1:]
        need(text.count(old) == 1, f"cannot edit {name}: {old!r}")
        edits.append((name, path, text, text.replace(old, new)))
    with ThreadPoolExecutor(WORKERS) as pool:
        programs = list(pool.map(lambda e: program(tmp, libs, files, f"rust{e[0]}", e[1] and e[1][1:]), enumerate([None, *edits])))
    print(f"rust: the upstream files and {len(edits)} edited copies compiled", flush=True)
    (tmp / "cases.txt").write_text("\n".join(cases) + "\n")
    few = cases[::2]
    (tmp / "few.txt").write_text("\n".join(few) + "\n")
    rust = lambda k, f: S.run([programs[k], tmp / f], tmp).splitlines()
    want = rust(0, "cases.txt")
    half = want[::2]
    (lean / "Runner.lean").write_text(runner(files, RUNNER))
    call = ["lean", "--run", "Runner.lean"]

    def one(k):
        if k == 0:
            I.compare(want, S.run([*call, tmp / "cases.txt"], lean, env).splitlines(), cases, "original")
            return len(cases)
        (lean / f"edit{k}.rs").write_text(edits[k - 1][3])
        a = rust(k, "few.txt")
        I.compare(a, S.run([*call, tmp / "few.txt", f"{edits[k - 1][0]}=edit{k}.rs"], lean, env).splitlines(), few, f"edit {EDITS[k - 1]}")
        changed = sum(x != y for x, y in zip(a, half))
        need(changed, f"the edit {EDITS[k - 1]} changes nothing")
        return changed
    with ThreadPoolExecutor(WORKERS) as pool:
        counts = list(pool.map(one, range(len(programs))))
    print(f"rustc: {len(cases)} requests agree in every field. In {gen.short} of them the local list is shorter than the candidates", flush=True)
    print(f"edits: rustc and the evaluator agree on all {len(edits)}. Each changes between {min(counts[1:])} and {max(counts[1:])} of {len(few)} results", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    args.add_argument("upstream", type=Path)
    args.add_argument("--built", type=Path)
    args = args.parse_args()
    start = time.time()
    files, items = load(args.upstream), embedded()
    check_source(files, items)
    scan(args.upstream.resolve())
    check_claims(files)
    texts = lean_modules()
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": str(lean)}
        build(lean, env, texts, args.built and args.built.resolve())
        libs, gen = rust_crates(tmp, files), Gen(files)

        def compare():
            compare_all(tmp, lean, env, files, items, libs, gen)
            compare_whole(tmp, lean, env, files, libs, gen)
        with ThreadPoolExecutor(2) as pool:
            jobs = [pool.submit(compare), pool.submit(replay, lean, env)]
            for j in jobs:
                j.result()
    print(f"done in {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
