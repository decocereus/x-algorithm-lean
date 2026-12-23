#!/usr/bin/env python3
"""Check PredictionAttach.lean and AttachProof/ against an upstream checkout.

    python3 -B checks/PredictionAttach.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte. What they take from the text around them must hold: which functions are
   async, the order of the scorers, the two lines of `CarouselScoring::from_query`, the types and defaults of the switches, that an attached
   ranking is not serialized, and that no scorer or pipeline replaces a default method. Each of a list of altered copies must be noticed. The
   texts of AttachProof/Edited.lean must be upstream with one edit each.
2. Upstream's phoenix_scorer.rs, immersive_video_scorer.rs, vm_ranker.rs, author_cold_start.rs, param.rs and candidate-pipeline/scorer.rs are
   compiled without edits, with stand-ins for the crates and files around them. The pipeline's `score` and the helpers in other files are cut out
   of them. For random requests the program runs the stage with the first two or the first three scorers. The clock, the request builders,
   Phoenix and the ranker may answer, fail, panic or never answer. Lean runs the parsed texts on the same requests. How it ended, the fields of
   the posts, and the outside calls with their arguments and their order must agree.
3. Random lists of posts and reposts go through upstream's two filters of repeated posts, `as_tweet_info`, `RequestShape::candidate` and the ranker's
   `ranked_candidates`. Lean must send and get the same ids. The posts that are left then go through the program of 2 with the rows that came back, and
   with a guessed ranking that has the ids of Phoenix's answer. The published files of Phoenix must have no code that makes an attached ranking.
4. The requests of AttachProof/Examples.lean go through the same program and give the posts of the theorems.
5. The same with edits of the texts. Compiled Rust must change, and Lean must follow it.
6. Small functions with the forms that AttachProof/Eval.lean adds: Lean gives what compiled Rust gives, or is stuck where it is expected to be.
7. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

It does not compile the proofs. VerifyAll.py compiles them and reads their axioms. Needs lean, leanchecker and rustc on PATH, and the Python
standard library. Work happens in a temporary folder. ATTACH_WORKERS is the number of
programs that run at the same time, 4 if it is not set.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from RankerOutcome import INF, NAN, RUSTC, fl, gave, opt, row, seq, stubs
from Reranking import READER
import RankerOutcome
import ReplyContext
import RunnerComposition
import StageRunner

ROOT = Path(__file__).resolve().parent.parent
MINE, IDS, SHARED, EDITED = "AttachProof/Source.lean", "AttachProof/Ids.lean", "OutcomeProof/Source.lean", "AttachProof/Edited.lean"
HOME = "home-mixer/scorers/"
PHOENIX, VIDEO, RANKER, COLD = HOME + "phoenix_scorer.rs", HOME + "immersive_video_scorer.rs", HOME + "vm_ranker.rs", HOME + "author_cold_start.rs"
CAROUSEL, CANDIDATE, QUERY, PARAMS = "home-mixer/util/video_carousel.rs", "home-mixer/models/candidate.rs", "home-mixer/models/query.rs", "home-mixer/params/param.rs"
SCORER, RUNNER, PIPELINE = "candidate-pipeline/scorer.rs", "candidate-pipeline/candidate_pipeline.rs", "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
# Where ids are sent, where they come back, and what is left of the list before.
REQUEST, SCORING, SENT, ENGINE = HOME + "vm_ranker_request.rs", "vm-ranker/scoring/mod.rs", "home-mixer/util/phoenix_request.rs", "phoenix/crates/serving/xai-recsys-engine/src/python.rs"
TWICE, REPOSTS, OTHER = "home-mixer/filters/drop_duplicates_filter.rs", "home-mixer/filters/retweet_deduplication_filter.rs", "home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs"
SEQUENCE, HISTORY, CACHED = "home-mixer/query_hydrators/scoring_sequence_query_hydrator.rs", "home-mixer/clients/user_action_aggregation_client.rs", "home-mixer/query_hydrators/cached_posts_query_hydrator.rs"
# Lean name, upstream file, start of the item. Three are in AttachProof/Ids.lean, and the last six in OutcomeProof/Source.lean.
ITEMS = [
    ("phoenixEnable", PHOENIX, "    fn enable("), ("phoenixScore", PHOENIX, "    async fn score("), ("rankedByRanker", PHOENIX, "fn ranked_by_ranker("),
    ("homeExcursion", PHOENIX, "fn with_home_excursion_heads("), ("continuousValues", PHOENIX, "fn continuous_values("), ("homeFuture", PHOENIX, "fn home_future_time_5m_secs("),
    ("killSwitch", PHOENIX, "pub const PHOENIX_RANKER_KILL_SWITCH_DECIDER"), ("completedColumn", PHOENIX, "const VIDEO_COMPLETED_COLUMN"),
    ("futureIndex", PHOENIX, "const HOME_FUTURE_TIME_5M_INDEX"), ("futureScale", PHOENIX, "const HOME_FUTURE_TIME_5M_SCALE_SECS"),
    ("immersiveEnable", VIDEO, "    fn enable("), ("immersiveScore", VIDEO, "    async fn score("),
    ("carouselEnabled", CAROUSEL, "pub(crate) fn is_enabled("), ("carouselWanted", CAROUSEL, "pub(crate) fn is_wanted("), ("ranksByImmersive", CAROUSEL, "pub(crate) fn ranks_by_immersive_scores("),
    ("needsImmersive", CAROUSEL, "    pub(crate) fn needs_immersive_scores("), ("carouselVideo", CAROUSEL, "pub(crate) fn is_carousel_video("),
    ("originalId", CANDIDATE, "    fn get_original_tweet_id(&self) -> u64 {"), ("pipelineScore", RUNNER, "    async fn score("),
    ("tweetInfo", CANDIDATE, "    fn as_tweet_info(\n        &self,\n        is_followed_by_viewer: bool,\n        author_counts: bool,\n    ) -> xai_recsys_proto::TweetInfo {"),
    ("rankCandidate", REQUEST, "    fn candidate("), ("rankedCandidates", SCORING, "fn ranked_candidates("), ("score", RANKER, "    async fn score("),
    ("phoenixUpdate", PHOENIX, "    fn update("), ("immersiveUpdate", VIDEO, "    fn update("), ("scorerRun", SCORER, "    async fn run("), ("updateAll", SCORER, "    fn update_all("),
    ("reuses", QUERY, "    pub fn reuses_cached_scores("),
]
FILE_OF = {n: f for n, f, _ in ITEMS}
WEIGHTS = """            immersive_vqv_weight: params.get(VideoCarouselImmersiveVqvWeight),
            open_times_immersive_dwell_weight: params
                .get(VideoCarouselOpenTimesImmersiveDwellWeight),
"""
switch = lambda name, ty, key, default: f'param!(\n    {name},\n    {ty},\n    "rust_home_mixer_{key}",\n    {default}\n);'
# Text around the items that the evaluator or a theorem takes as given.
AROUND = {
    PHOENIX: ["#[async_trait]\nimpl Scorer<ScoredPostsQuery, PostCandidate> for PhoenixScorer {", "use tonic::async_trait;", "use xai_candidate_pipeline::scorer::Scorer;",
              "    pub dispatch: PredictionDispatch,", "use std::collections::{BTreeMap, HashMap};", "    pub(crate) fn resolve_cluster(query: &ScoredPostsQuery) -> PhoenixCluster {",
              "fn record_ranker_followed_users(outcome: &str) {", "pub(crate) fn record_ranker_vm_rank(outcome: &str) {", "pub(crate) fn ranker_vm_rank_spec(query: &ScoredPostsQuery) -> VmRankSpec {",
              "use xai_candidate_pipeline::component_library::models::PhoenixScores;", "use xai_candidate_pipeline::component_library::utils::current_timestamp_millis;"],
    VIDEO: ["#[async_trait]\nimpl Scorer<ScoredPostsQuery, PostCandidate> for ImmersiveVideoScorer {", "use tonic::async_trait;", "use xai_candidate_pipeline::scorer::Scorer;",
            "    pub dispatch: PredictionDispatch,", "use crate::util::video_carousel;", "use crate::util::phoenix_request::build_immersive_prediction_request;"],
    CAROUSEL: ["    pub(crate) fn from_query(query: &'a ScoredPostsQuery) -> Self {\n        let params = &query.params;\n", WEIGHTS,
               "    immersive_vqv_weight: f64,\n    open_times_immersive_dwell_weight: f64,\n"],
    CANDIDATE: ["#[derive(Clone, Debug, Default, Serialize, Deserialize)]\npub struct PostCandidate {", "    #[serde(skip)]\n    pub ranker_vm_rank: Option<Arc<RankerVmRank>>,",
                "pub struct RankerVmRank {\n    pub response: xai_vm_ranker_proto::RankResponse,\n    pub critic_cache_blob: prost::bytes::Bytes,\n}", "impl CandidateHelpers for PostCandidate {",
                "    pub phoenix_scores: PhoenixScores,", "    pub prediction_request_id: Option<u64>,", "    pub last_scored_at_ms: Option<u64>,", "    pub served_slate_context: Option<Box<SlateContext>>,",
                "    pub reranker_head_tag: Option<u32>,", "    pub page_decode_slot: Option<u32>,", "    pub page_decode_prob: Option<f64>,", "    pub backbone_scores: Option<Box<PhoenixScores>>,",
                "    pub immersive_scores: Option<PhoenixScores>,", "    pub has_video: Option<bool>,", "    pub media_count: Option<i32>,"],
    QUERY: ["    pub decider: Option<Decider>,", "    pub prediction_id: u64,", "    pub request_time_ms: i64,", "    pub request_type: RequestType,"],
    SCORER: ["use tonic::async_trait;", "    async fn score(&self, query: &Q, candidates: &[C]) -> Vec<Result<C, String>>;", "    fn update(&self, candidate: &mut C, scored: C);"],
    PIPELINE: ["""        let scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>> = vec![
            phoenix_scorer,
            immersive_video_scorer,
            vm_ranker,
            Box::new(PageDecodeRerankScorer),
            Box::new(PageRlExplorationScorer),
        ];""", "        let phoenix_scorer = Box::new(PhoenixScorer {", "        let immersive_video_scorer = Box::new(ImmersiveVideoScorer {", "        let vm_ranker = Box::new(VMRanker {",
               "    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] {\n        &self.scorers\n    }",
               # Both filters of repeated posts run before the scorers.
               "        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![\n            Box::new(DropDuplicatesFilter),\n",
               "            Box::new(OONNsfwSimclustersFilter),\n            Box::new(RetweetDeduplicationFilter),\n            Box::new(IneligibleSubscriptionFilter),\n"],
    # The other pipeline with PhoenixScorer has neither filter and no VMRanker.
    OTHER: ["""        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(CoreDataHydrationFilter),
            Box::new(FairShareRankingFilter),
        ];""", """        let scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(PhoenixScorer {"""],
    # A successful lookup of the history is `Some`, also without actions. The ids are those of the request.
    SEQUENCE: ["    Ok((Some(result.sequence), result.columnar_bytes))", "        query.params.get(EnableScoringSequenceHydration)", "        query.scoring_sequence = hydrated.scoring_sequence;"],
    HISTORY: ["                    let sequence = response.sequences.into_iter().next().unwrap_or_default();\n                    return Ok(AggregatedSequenceResult {\n                        sequence,"],
    CACHED: ["        let rescore = query.params.get(RescoreCachedPostsAlways);", "            rescore_cached_posts: has_cached_posts && rescore,"],
    SENT: ["    let mut tweet_info = c.as_tweet_info(is_followed, author_counts);", "        .map(|c| candidate_to_tweet_info(c, query, &followed_ids, serve_time_ms, author_counts))"],
    REQUEST: ["                self.candidate(c, local, topics.get(i).and_then(Option::as_ref), labels)", "            candidates: proto_candidates,"],
    SCORING: ["            ranked_candidates(&req, served, value_model.as_ref())\n", "    Ok(ranked_candidates(&req, served, value_model.as_ref()))"],
    ENGINE: ["                        .zip(item.candidate_set.candidates.iter())", "                                    tweet_id: candidate.tweet_id,", "                                dist_entry.candidate = Some(candidate.clone());"],
    PARAMS: [switch("PhoenixRankerFollowedUsersSize", "usize", "phoenix_ranker_followed_users_size", "0"), switch("EnablePageDecodeRerank", "bool", "enable_page_decode_rerank", "false"),
             switch("EnableRankerVmRank", "bool", "enable_ranker_vm_rank", "false"), switch("EnableHomeExcursionScores", "bool", "enable_home_excursion_scores", "true"),
             switch("VMRankerContinuousIndices", "Vec<u64>", "vm_ranker_continuous_indices", "vec![]"), 'param!(RerankerHeadTag, i64, "rust_home_mixer_reranker_head_tag", 0);',
             switch("VideoCarouselImmersiveClusterId", "String", "video_carousel_immersive_cluster_id", '"Experiment3Fou"'), switch("EnableVideoCarousel", "bool", "enable_video_carousel", "false"),
             switch("VideoCarouselImmersiveVqvWeight", "f64", "video_carousel_immersive_vqv_weight", "0.0"),
             switch("VideoCarouselOpenTimesImmersiveDwellWeight", "f64", "video_carousel_open_times_immersive_dwell_weight", "0.0"),
             switch("EnableScoringSequenceHydration", "bool", "enable_scoring_sequence_hydration", "true"), switch("RescoreCachedPostsAlways", "bool", "rescore_cached_posts_always", "false")],
}
# Edits that are only in this script: item, old, new. Those of AttachProof/Edited.lean are found by comparing.
EDITS = {
    "killedRuns": ("phoenixEnable", "        !killed", "        killed"),
    "loseRanking": ("phoenixUpdate", "        candidate.ranker_vm_rank = scored.ranker_vm_rank;\n", ""),
    "wrongColumn": ("homeFuture", "HOME_FUTURE_TIME_5M_INDEX)", "VIDEO_COMPLETED_COLUMN)"),
    "albums": ("carouselVideo", "count <= 1", "count > 1"),
    "bothWeights": ("needsImmersive", " || ", " && "),
    "noOriginal": ("originalId", "self.retweeted_tweet_id.unwrap_or(self.tweet_id)", "self.tweet_id"),
    "allScorers": ("pipelineScore", ".filter(|s| s.enable(query))", ""),
    "noHistory": ("immersiveEnable", ".is_some()", ".is_none()"),
}
# Edits of what is sent and what comes back: item, old, new.
ID_EDITS = {
    "ownIdToPhoenix": ("tweetInfo", "tweet_id: self.get_original_tweet_id(),", "tweet_id: self.tweet_id,"),
    "originalIdToRanker": ("rankCandidate", "tweet_id: c.tweet_id,", "tweet_id: c.retweeted_tweet_id.unwrap_or(c.tweet_id),"),
    "authorInRow": ("rankedCandidates", "tweet_id: c.tweet_id,", "tweet_id: c.author_id,"),
}
CASES, EDIT_CASES, POOLS, WORKERS = 1200, 200, 300, int(os.environ.get("ATTACH_WORKERS", 4))
fail, need = RunnerComposition.fail, RunnerComposition.need


# --- Source text ------------------------------------------------------------------

def grab(text, start):
    if "const " in start:
        found = re.findall(rf"^{re.escape(start)}.*;$", text, re.M)
        return found[0] if len(found) == 1 else None
    return RankerOutcome.grab(text, start)


def texts_of():
    """The texts of this folder, and those of OutcomeProof that the same theorems run."""
    shared = ReplyContext.items_of(SHARED)
    return {**ReplyContext.items_of(MINE), **ReplyContext.items_of(IDS), **{n: shared[n] for n, _, _ in ITEMS[-6:]}}


def problems(files, have):
    bad = [] if list(have) == [n for n, _, _ in ITEMS] else [f"{MINE} holds {list(have)}"]
    bad += [f"{n} differs from {f}" for n, f, start in ITEMS if grab(files[f], start) != have.get(n)]
    bad += [f"{f}: {part!r} is not there once" for f, parts in AROUND.items() for part in parts if files[f].count(part) != 1]
    for f in (PHOENIX, VIDEO, RANKER):
        for m in re.finditer(r"^impl Scorer<.*?> for (\w+) \{\n(.*?)^\}", ReplyContext.untested(files[f]), re.M | re.S):
            bad += [f"{f}: {m[1]} has its own {name}" for name in re.findall(r"^    (?:async )?fn (\w+)", m[2], re.M) if name in ("run", "update_all")]
    for m in re.finditer(r"^impl CandidatePipeline<.*?> for (\w+) \{\n(.*?)^\}", files[PIPELINE], re.M | re.S):
        bad += [f"{PIPELINE}: {m[1]} has its own score"] if re.search(r"^    async fn score\b", m[2], re.M) else []
    bad += [f"{f} can be switched off" for f in (TWICE, REPOSTS) if "fn enable" in ReplyContext.untested(files[f])]
    bad += [f"{OTHER} names {n}" for n in ("VMRanker", "DropDuplicatesFilter", "RetweetDeduplicationFilter") if n in files[OTHER]]
    # So the request for the attached ranking is made in Phoenix.
    bad += [f"{PHOENIX} sends a request for the ranker"] if "cached_rank_request" in files[PHOENIX] else []
    return bad


def unpublished(up):
    """What no published file has: another writer of `ranker_vm_rank`, and Phoenix's code for the ranking that it attaches."""
    code = lambda *tops: [p for top in tops for p in sorted((up / top).rglob("*")) if p.suffix in (".rs", ".py")]
    writes = [str(p.relative_to(up)) for p in code("home-mixer", "candidate-pipeline") if re.search(r"\branker_vm_rank(: ranker_vm_rank|\s*=[^=])", p.read_text().replace("let ranker_vm_rank =", ""))]
    need(writes == [PHOENIX], f"`ranker_vm_rank` is written in {writes}")
    names = [str(p.relative_to(up)) for p in code("phoenix") if re.search(r"vm_?rank_?result|rank_?response|vm_?ranker_?host", p.read_text(), re.I)]
    need(not names, f"Phoenix's code for the attached ranking may be in {names}")


def altered(files, have):
    copies = [(f, "\n" + start, "\n" + start.replace("fn ", "fn  ").replace("const ", "const  ")) for _, f, start in ITEMS]
    copies += [(f, part, part[:-2] + "~" + part[-1]) for f, parts in AROUND.items() for part in parts]
    copies += [(FILE_OF[n], have[n], have[n][:len(have[n]) // 2] + "~" + have[n][len(have[n]) // 2 + 1:]) for n, _, _ in ITEMS]
    copies += [(f, head, head + f"    {fn}() {{\n    }}\n") for f, head, fn in (
        (PHOENIX, "impl Scorer<ScoredPostsQuery, PostCandidate> for PhoenixScorer {\n", "fn update_all"), (VIDEO, "impl Scorer<ScoredPostsQuery, PostCandidate> for ImmersiveVideoScorer {\n", "async fn run"),
        (PIPELINE, "impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for PhoenixCandidatePipeline {\n", "async fn score"))]
    for f, old, new in copies:
        need(files[f].count(old) == 1, f"{f}: {old[:60]!r} occurs {files[f].count(old)} times")
        need(problems({**files, f: files[f].replace(old, new)}, have), f"nothing notices {new[:80]!r} in {f}")
    return len(copies)


def edits_of(have):
    """name: (item, whole text), for the edits here and in AttachProof/Edited.lean. Those must be one replacement of a few lines."""
    out = {}
    for name, (item, old, new) in EDITS.items():
        need(have[item].count(old) == 1, f"{name}: {old!r} occurs {have[item].count(old)} times")
        out[name] = (item, have[item].replace(old, new))
    for name, text in ReplyContext.items_of(EDITED).items():
        same = lambda a, b: next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        near = lambda b: len(text) + len(b) - 2 * (k := same(text, b)) - 2 * min(same(text[::-1], b[::-1]), min(len(text), len(b)) - k)
        item = min(have, key=lambda n: near(have[n]))
        need(0 < near(have[item]) < 200, f"AttachProof.Edited.{name} is not upstream with one small edit")
        out[name] = (item, text)
    return out


# --- Rust ---------------------------------------------------------------------------

MAIN = r"""#![allow(warnings)]
extern crate self as prost; extern crate self as rustc_hash; extern crate self as tokio; extern crate self as tonic; extern crate self as tracing;
extern crate self as xai_candidate_pipeline; extern crate self as xai_recsys_proto; extern crate self as xai_safety_label_store_client;
extern crate self as xai_stats_macro; extern crate self as xai_stats_receiver; extern crate self as xai_vm_ranker_proto;
use std::{cell::RefCell, collections::{BTreeMap, HashMap}, future::Future, pin::Pin, sync::Arc};
pub use identity::{async_trait, instrument, receive_stats};
pub type FxHashMap<K, V> = HashMap<K, V>; pub type FxHashSet<K> = std::collections::HashSet<K>;
#[macro_export] macro_rules! warn { ($($t:tt)*) => {{}} }
#[macro_export] macro_rules! join { ($a:expr, $b:expr) => {{ let x = $a.await; let y = $b.await; (x, y) }} }
pub trait Message: Sized { fn decode(b: &[u8]) -> Result<Self, ()> { Err(()) } fn encode_to_vec(&self) -> Vec<u8> { vec![] } }
pub mod bytes { #[derive(Clone, Default, Debug)] pub struct Bytes(pub Vec<u8>); impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
    impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } } impl From<Vec<u8>> for Bytes { fn from(x: Vec<u8>) -> Self { Self(x) } } }
use bytes::Bytes;
pub const SPAN_LEVEL: u8 = 0;
pub mod scorer;
pub mod params;
pub mod pipeline_summary { pub struct ComponentStats; impl ComponentStats {
    pub fn begin(_: crate::candidate_pipeline::PipelineStage, _: &str, _: &str) -> Self { Self } pub fn finish_with_results<T>(self, _: &[T]) {} } }
/// The pipeline's own `score`, with an enum in place of `dyn Scorer`.
pub mod candidate_pipeline { use crate::{models::{candidate::PostCandidate as C, query::ScoredPostsQuery as Q}, scorer::Scorer, scorers::*};
    #[derive(Clone, Copy)] pub enum PipelineStage { Scorer }
    pub trait PipelineQuery: Send + Sync {} impl<T: Send + Sync> PipelineQuery for T {} pub trait PipelineCandidate: Clone + Send + Sync {} impl<T: Clone + Send + Sync> PipelineCandidate for T {}
    struct StageStats; impl StageStats { fn begin(_: PipelineStage) -> Self { Self } fn record_components(&self, _: usize, _: usize) {} fn finish_with_size(self, _: usize) {} }
    pub enum Any { P(phoenix_scorer::PhoenixScorer), I(immersive_video_scorer::ImmersiveVideoScorer), V(vm_ranker::VMRanker) }
    macro_rules! each { ($s:expr, $x:ident => $e:expr) => { match $s { Any::P($x) => $e, Any::I($x) => $e, Any::V($x) => $e } } }
    impl Any { fn enable(&self, q: &Q) -> bool { each!(self, x => x.enable(q)) } async fn run(&self, q: &Q, cs: &[C], s: PipelineStage) -> Vec<Result<C, String>> { each!(self, x => x.run(q, cs, s).await) }
        fn update_all(&self, cs: &mut [C], r: Vec<Result<C, String>>) { each!(self, x => x.update_all(cs, r)) } }
    pub struct Pipeline(pub Vec<Any>); impl Pipeline { fn scorers(&self) -> &[Any] { &self.0 }
        pub async fn stage(&self, q: &Q, cs: Vec<C>) -> Vec<C> { self.score(q, cs).await }
@PIPELINE@
    } }

/// What the case says about the outside, and what has left.
#[derive(Default)] pub struct Now { log: Vec<String>, clock: Reply<Option<u64>>, counts: Reply<bool>, build: Reply<PredictNextActionsRequest>, engagers: Reply<()>, videos: Reply<()>, phoenix: [Reply<()>; 2],
    answers: Vec<PredictNextActions>, decoded: Option<Vec<RankedCandidate>>, dns: Reply<Vec<RankedCandidate>> }
thread_local! { static NOW: RefCell<Now> = RefCell::default(); }
fn now<T>(f: impl FnOnce(&mut Now) -> T) -> T { NOW.with(|n| f(&mut n.borrow_mut())) }
fn log(s: String) { now(|n| n.log.push(s)) }
#[derive(Clone, Default)] pub enum Reply<T> { Gave(T), #[default] Failed, Silent, Panics }
async fn answer<T>(r: Reply<T>) -> Result<T, String> { match r { Reply::Gave(x) => Ok(x), Reply::Failed => Err("scripted".into()), Reply::Panics => panic!(), Reply::Silent => std::future::pending().await } }
/// A function that is not async answers or panics.
fn at_once<T>(r: Reply<T>) -> T { match r { Reply::Gave(x) => x, _ => panic!() } }

pub struct R; impl R { pub fn incr(&self, name: &str, tags: &[(&str, &str)], n: u64) { let tag = tags.first().map_or("", |t| t.1); match name {
    "PhoenixScorer.ranker_followed_users" => log(format!("followed:{tag}")), "VMRanker.ranker_vm_rank" => log(format!("vm:{tag}")), _ => {} } } }
pub fn global_stats_receiver() -> Option<R> { Some(R) }
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct VideoQuality(pub u8); impl VideoQuality { pub fn union(self, o: Self) -> Self { Self(self.0 | o.0) } }
pub mod component_library {
    pub mod clients { pub trait StratoClient {} pub mod phoenix_prediction_client { pub use crate::PredictNextActions;
        #[derive(Clone, Copy, Debug, PartialEq)] pub enum PhoenixCluster { Experiment1Fou, Experiment2Fou, Experiment3Fou, Other }
        impl PhoenixCluster { pub fn parse(s: &str) -> Self { match s { "Experiment1Fou" => Self::Experiment1Fou, "Experiment2Fou" => Self::Experiment2Fou, "Experiment3Fou" => Self::Experiment3Fou, _ => Self::Other } } } } }
    pub mod models { use std::collections::BTreeMap; #[derive(Clone, Default, Debug)] pub struct PhoenixScores { pub video_open_score: Option<f64>, pub completion_score: Option<f64>, pub continuous_values: BTreeMap<i32, f32>,
        pub home_video_continuation_secs: Option<f64>, pub home_profile_visit_secs: Option<f64>, pub home_future_time_5m_secs: Option<f64>, pub other: Option<f64> } }
    pub mod utils { pub fn duration_since_creation_opt(_: u64) -> Option<std::time::Duration> { None }
        pub fn current_timestamp_millis() -> Option<u64> { crate::log("clock".into()); let r = crate::now(|n| n.clock.clone()); crate::at_once(r) } } }
use component_library::{clients::phoenix_prediction_client::PhoenixCluster, models::PhoenixScores};
pub trait TweetSafetyLabelClient: Send + Sync {} struct Nobody; impl component_library::clients::StratoClient for Nobody {} impl TweetSafetyLabelClient for Nobody {}
pub mod experiment { #[derive(Clone, Debug)] pub struct PostTopics(pub u64); }
#[derive(Clone, Default)] pub struct RankRequest(String); impl Message for RankRequest {}
#[derive(Clone, Default, Debug)] pub struct RankResponse { pub candidates: Vec<RankedCandidate> }
impl Message for RankResponse { fn decode(_: &[u8]) -> Result<Self, ()> { now(|n| n.decoded.clone()).map(|candidates| Self { candidates }).ok_or(()) } }
#[derive(Clone, Default, Debug)] pub struct HeadContribution { pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Default, Debug)] pub struct RankedCandidate { pub tweet_id: u64, pub score: f64, pub weighted_score: Option<f64>, pub top_heads: Vec<HeadContribution> }
#[derive(Clone, Default)] pub struct VmRankResult { pub error: String, pub rank_response: Bytes, pub critic_cache_blob: Bytes }
#[derive(Clone, Default)] pub struct ClientContext { pub app_id: i64 }
#[derive(Clone, Default)] pub struct VmRankSpec { pub vm_ranker_host: String, pub eta: f32, pub prior_tau: f32, pub cache_top_k: u32, pub cached_critic_blob: Bytes, pub cached_rank_request: Bytes }
#[derive(Clone, Default)] pub struct CandidateSet { pub candidates: Vec<u64>, pub other: u8 } #[derive(Clone, Default)] pub struct FollowedUsers { pub user_ids: Vec<u64> }
#[derive(Clone, Default)] pub struct UserContext { pub followed_users: Option<FollowedUsers> }
#[derive(Clone, Default)] pub struct PredictNextActionsRequest { pub metadata: String, pub columnar_sequences: Vec<Bytes>, pub client_context: Option<ClientContext>, pub page_decode: Option<u64>, pub vm_rank: Option<VmRankSpec>,
    pub experiment_overrides: HashMap<String, String>, pub candidate_sets: Vec<CandidateSet>, pub user_context: Option<UserContext> }
#[derive(Clone, Copy)] pub enum ContinuousActionName { HomeVideoContinuationSecs = 7, HomeProfileVisitSecs = 9 }
#[derive(Clone, Copy, Debug)] pub enum ProductSurface { HomeTimelineRankedFollowing, HomeTimelineRanking }
#[derive(Clone, Default)] pub struct Pick { pub tweet_id: u64, pub prob: f64 }
#[derive(Clone, Default)] pub struct WireSlate(u64); impl From<WireSlate> for models::candidate::SlateContext { fn from(x: WireSlate) -> Self { Self(x.0 + 100) } }
/// An answer. The first entry for an id counts, and an id without one has the default.
#[derive(Clone, Default)] pub struct PredictNextActions { picks: Vec<Pick>, vm: Option<VmRankResult>, posts: Vec<(u64, PhoenixScores, Option<PhoenixScores>, Option<u64>)>, values: Vec<(u64, u64, f64)>, probs: Vec<(u64, u64, f64)> }
fn at(l: &[(u64, u64, f64)], id: u64, c: usize) -> Option<f64> { l.iter().find(|x| x.0 == id && x.1 == c as u64).map(|x| x.2) }
impl PredictNextActions { fn post(&self, id: &u64) -> Option<&(u64, PhoenixScores, Option<PhoenixScores>, Option<u64>)> { self.posts.iter().find(|x| x.0 == *id) }
    pub fn page_decode_picks(&self) -> &[Pick] { &self.picks } pub fn vm_rank_result(&self) -> Option<&VmRankResult> { self.vm.as_ref() }
    pub fn candidate_scores(&self, id: &u64) -> PhoenixScores { self.post(id).map_or_else(Default::default, |x| x.1.clone()) } pub fn candidate_action_prob(&self, id: &u64, c: usize) -> Option<f64> { at(&self.probs, *id, c) }
    pub fn candidate_continuous_value(&self, id: &u64, c: usize) -> Option<f64> { at(&self.values, *id, c) } pub fn candidate_backbone_scores(&self, id: &u64) -> Option<PhoenixScores> { self.post(id).and_then(|x| x.2.clone()) }
    pub fn candidate_slate_context(&self, id: &u64) -> Option<WireSlate> { self.post(id).and_then(|x| x.3.map(WireSlate)) } }

pub mod clients { pub mod vm_ranker_client { use crate::*;
    #[derive(Clone, Copy, Debug)] pub enum VMRankerCluster { Experiment1, Other }
    impl VMRankerCluster { pub fn parse(s: &str) -> Self { if s == "Experiment1" { Self::Experiment1 } else { Self::Other } } pub fn gate_name(&self) -> String { String::new() } pub fn host(&self) -> &'static str { "" } }
    pub trait VMRankerClient: Send + Sync { fn rank(&self, c: VMRankerCluster, r: RankRequest) -> Pin<Box<dyn Future<Output = Result<RankResponse, String>>>>; }
    pub struct Client; impl VMRankerClient for Client { fn rank(&self, _: VMRankerCluster, r: RankRequest) -> Pin<Box<dyn Future<Output = Result<RankResponse, String>>>> { Box::pin(async move {
        log(format!("rank:{}", r.0)); let reply = now(|n| n.dns.clone()); answer(reply).await.map(|candidates| RankResponse { candidates }) }) } } } }
fn ids<'a>(cs: impl IntoIterator<Item = &'a models::candidate::PostCandidate>) -> String { cs.into_iter().map(|c| c.tweet_id.to_string()).collect::<Vec<_>>().join(",") }
fn nums(l: &[u64]) -> String { l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",") }
pub mod util { use crate::{models::{candidate::*, query::*}, params::*, *}; pub fn short_type_name(x: &'static str) -> &'static str { x }
    pub mod xds { pub fn use_xds_for_vm_ranker_cluster(_: &crate::models::query::ScoredPostsQuery, _: &str) -> bool { false } }
    pub mod video_carousel { use super::*;
        pub(crate) struct CarouselScoring { immersive_vqv_weight: f64, open_times_immersive_dwell_weight: f64 }
        impl CarouselScoring { pub(crate) fn from_query(query: &ScoredPostsQuery) -> Self { let params = &query.params; Self {
@WEIGHTS@
            } }
@NEEDS@
        }
@CAROUSEL@
    }
    pub mod post_engagers { use super::*; pub fn record_sent_post_engagers(cs: &[PostCandidate], set: &Vec<u64>) { log(format!("engagers:{}:{}", ids(cs), nums(set))); let r = now(|n| n.engagers.clone()); at_once(r) } }
    pub mod phoenix_request { use super::*; pub fn parse_experiment_overrides(_: &str) -> HashMap<String, String> { HashMap::new() }
        pub fn author_counts_for(_: &ScoredPostsQuery, c: PhoenixCluster) -> bool { log(format!("counts:{c:?}")); let r = now(|n| n.counts.clone()); at_once(r) }
        pub fn build_prediction_request(_: &ScoredPostsQuery, cs: &[PostCandidate], s: ProductSurface, serve: i64, counts: bool) -> PredictNextActionsRequest {
            log(format!("build:{s:?}:{serve}:{}:{}", counts as u8, ids(cs))); let r = now(|n| n.build.clone()); at_once(r) }
        pub fn build_immersive_prediction_request(_: &ScoredPostsQuery, cs: &[&PostCandidate]) -> PredictNextActionsRequest { let s = ids(cs.iter().copied()); log(format!("videos:{s}")); let r = now(|n| n.videos.clone()); at_once(r);
            PredictNextActionsRequest { metadata: format!("videos:{s}"), ..Default::default() } } }
    pub mod post_annotations { use super::*; pub async fn fetch_post_topics(_: &(dyn component_library::clients::StratoClient + Send + Sync), _: &[u64], _: std::time::Duration) -> Option<HashMap<u64, experiment::PostTopics>> { log("topics".into()); None } }
    pub mod egress { use super::*; pub struct PredictionDispatch; impl PredictionDispatch {
        pub async fn predict(&self, _: &ScoredPostsQuery, c: PhoenixCluster, r: PredictNextActionsRequest) -> Result<PredictNextActions, String> {
            let k = !r.metadata.is_empty() as usize; let followed = r.user_context.map_or("-".into(), |u| u.followed_users.map_or("none".into(), |f| nums(&f.user_ids)));
            log(if k == 1 { format!("predict:{c:?}:{}", r.metadata) } else { format!("predict:{c:?}:{}:{followed}:{}:{}", r.candidate_sets.iter().map(|s| nums(&s.candidates)).collect::<Vec<_>>().join("/"),
                r.page_decode.map_or("-".into(), |x| x.to_string()), if r.vm_rank.is_some() { "+" } else { "-" }) });
            let (reply, x) = now(|n| (n.phoenix[k].clone(), n.answers[k].clone())); answer(reply).await.map(|_| x) } } } }
pub mod side_effects { pub mod redis_post_candidate_cache_side_effect { pub const REDIS_TTL_SECONDS: u64 = 180; } }
pub mod scorers { use crate::{models::{candidate::PostCandidate, query::ScoredPostsQuery}, *};
    pub mod author_cold_start; pub mod vm_ranker; pub mod phoenix_scorer; pub mod immersive_video_scorer;
    pub mod page_decode_rerank_scorer { pub fn page_decode_params(q: &super::ScoredPostsQuery) -> u64 { q.prediction_id + 1 }
        pub fn record_decode_request_sent() { crate::log("decode:sent".into()) } pub fn record_decode_picks_returned(n: usize) { crate::log(format!("decode:{n}")) } }
    pub mod value_model { pub struct Weights { pub multiplicative: bool } pub fn weights_for(_: &super::ScoredPostsQuery) -> Weights { Weights { multiplicative: false } }
        /// It reads the attached blob too, so that Lean has to hand over the whole post.
        pub fn weighted_score(_: &super::ScoredPostsQuery, _: &Weights, c: &super::PostCandidate) -> f64 { c.value + c.ranker_vm_rank.as_ref().map_or(0.0, |r| r.critic_cache_blob.len() as f64) } }
    pub mod vm_ranker_engagement_labels { use crate::*; #[derive(Clone, Copy, Default, Debug)] pub struct PostLabels { pub negative_sentiment: bool, pub video_quality: VideoQuality }
        impl PostLabels { pub fn with_video_quality_of(self, o: Self) -> Self { Self { video_quality: self.video_quality.union(o.video_quality), ..self } } }
        pub async fn fetch_post_labels(_: &dyn TweetSafetyLabelClient, _: Vec<u64>) -> HashMap<u64, PostLabels> { log("labels".into()); HashMap::new() } }
    pub mod vm_ranker_request { use super::*; pub(crate) struct RequestShape; impl RequestShape { pub(crate) fn from_query(_: &ScoredPostsQuery) -> Self { Self }
        pub(crate) fn sends_post_topics(&self) -> bool { false } pub(crate) fn sends_dpp_history(&self) -> bool { false } pub(crate) fn sends_engagement_ineligible(&self) -> bool { false }
        pub(crate) fn build(&self, _: &ScoredPostsQuery, cs: &[PostCandidate], _: &[PostCandidate], _: &[Option<experiment::PostTopics>], _: &[vm_ranker_engagement_labels::PostLabels]) -> RankRequest { RankRequest(ids(cs)) } } } }
pub mod models {
    pub mod candidate { use crate::PhoenixScores; #[derive(Clone, Copy, Debug)] pub struct SlateContext(pub u64); #[derive(Clone, Debug)] pub struct RankerVmRank { pub response: crate::RankResponse, pub critic_cache_blob: crate::Bytes }
        #[derive(Clone, Default, Debug)] pub struct ContentMedia { pub source_post_ids: Vec<u64> }
        #[derive(Clone, Default, Debug)] pub struct PostCandidate { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub author_followers_count: Option<i32>,
            pub view_count_on_home: Option<u64>, pub fav_count: Option<i64>, pub language_code: Option<String>, pub served_type: Option<i32>, pub weighted_score: Option<f64>, pub score: Option<f64>, pub cold_start_lift_to_rank: Option<u32>,
            pub negative_sentiment: bool, pub video_quality: crate::VideoQuality, pub slate_context: Option<Box<SlateContext>>, pub served_slate_context: Option<Box<SlateContext>>, pub top_heads: Vec<(String, f64, f64)>,
            pub ranker_vm_rank: Option<std::sync::Arc<RankerVmRank>>, pub content_media: Option<ContentMedia>, pub value: f64, pub phoenix_scores: PhoenixScores, pub backbone_scores: Option<Box<PhoenixScores>>,
            pub prediction_request_id: Option<u64>, pub last_scored_at_ms: Option<u64>, pub reranker_head_tag: Option<u32>, pub page_decode_slot: Option<u32>, pub page_decode_prob: Option<f64>, pub immersive_scores: Option<PhoenixScores>,
            pub has_video: Option<bool>, pub media_count: Option<i32> }
        pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; } impl CandidateHelpers for PostCandidate {
@ORIGINAL@
        } }
    pub mod query { #[derive(Clone, Default)] pub struct Served { pub served_time_ms: Option<i64> } #[derive(Clone, Default)] pub struct Decider(pub Vec<String>); impl Decider { pub fn enabled(&self, s: &str) -> bool { self.0.iter().any(|x| x == s) } }
        #[derive(Clone, Default)] pub struct Metadata { pub length: u64 } #[derive(Clone, Default)] pub struct Sequence { pub metadata: Option<Metadata> }
        #[derive(Clone, Copy, Default, Debug, PartialEq, Eq)] pub enum RequestType { #[default] ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
        #[derive(Clone, Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub understood_languages: Option<Vec<String>>, pub topic_ids: Vec<i64>, pub in_network_only: bool, pub has_cached_posts: bool,
            pub rescore_cached_posts: bool, pub cached_critic_blob: Option<crate::bytes::Bytes>, pub columnar_scoring_sequence: Option<crate::bytes::Bytes>, pub request_id: u64, pub client_app_id: i32, pub request_time_ms: i64, pub served_history: Vec<Served>,
            pub scoring_sequence: Option<Sequence>, pub immersive_columnar_scoring_sequence: Option<crate::bytes::Bytes>, pub decider: Option<Decider>, pub prediction_id: u64, pub request_type: RequestType, pub is_bottom_request: bool,
            pub video_carousel_hidden: bool, pub video_carousel_eligible: bool }
        impl ScoredPostsQuery {
@QUERY@
        } } }
use models::{candidate::*, query::*}; use xai_feature_switches::Param; use params::*;
@READER@
fn bits(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn o<T>(x: Option<T>, f: impl FnOnce(T) -> String) -> String { x.map_or("-".into(), f) }
fn n<T: ToString>(x: Option<T>) -> String { o(x, |x| x.to_string()) }
fn scores(s: &PhoenixScores) -> String { let v = s.continuous_values.iter().map(|(k, v)| format!("{k}:{}", if v.is_nan() { "nan".into() } else { v.to_bits().to_string() })).collect::<Vec<_>>().join("&");
    format!("{}/{}/{v}/{}/{}/{}/{}", o(s.video_open_score, bits), o(s.completion_score, bits), o(s.home_video_continuation_secs, bits), o(s.home_profile_visit_secs, bits), o(s.home_future_time_5m_secs, bits), o(s.other, bits)) }
fn show(c: &PostCandidate) -> String { [c.tweet_id.to_string(), scores(&c.phoenix_scores), o(c.backbone_scores.as_ref(), |s| scores(s)), n(c.served_slate_context.as_ref().map(|x| x.0)), n(c.prediction_request_id), n(c.last_scored_at_ms), n(c.reranker_head_tag),
    n(c.page_decode_slot), o(c.page_decode_prob, bits), o(c.ranker_vm_rank.as_ref(), |r| format!("{}/{}", r.response.candidates.iter().map(|x| format!("{}:{}:{}", x.tweet_id, bits(x.score), o(x.weighted_score, bits))).collect::<Vec<_>>().join("&"),
        r.critic_cache_blob.0.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("&"))), o(c.immersive_scores.as_ref(), scores), o(c.score, bits), o(c.weighted_score, bits), n(c.cold_start_lift_to_rank), n(c.slate_context.as_ref().map(|x| x.0)), n(c.retweeted_tweet_id)].join("=") }
fn rows(r: &mut Read) -> Vec<RankedCandidate> { r.list(|r| RankedCandidate { tweet_id: r.n(), score: r.f(), weighted_score: r.opt(Read::f), top_heads: r.list(|r| HeadContribution { head: r.s().into(), contribution: r.f(), share: r.f() }) }) }
fn reply<T>(r: &mut Read, f: impl FnOnce(&mut Read) -> T) -> Reply<T> { match r.n() { 0 => Reply::Gave(f(r)), 1 => Reply::Failed, 2 => Reply::Silent, _ => Reply::Panics } }
fn blob(r: &mut Read) -> Bytes { Bytes(r.list(|r| r.n() as u8)) }
fn given(r: &mut Read) -> PhoenixScores { let mut f = || r.opt(Read::f); let (a, b, c, d, e) = (f(), f(), f(), f(), f()); PhoenixScores { video_open_score: a, completion_score: b, home_video_continuation_secs: c, home_profile_visit_secs: d,
    home_future_time_5m_secs: e, continuous_values: r.list(|r| (r.i() as i32, r.f() as f32)).into_iter().collect(), other: r.opt(Read::f) } }
fn predictions(r: &mut Read) -> PredictNextActions { let at = |r: &mut Read| r.list(|r| (r.n(), r.n(), r.f())); PredictNextActions { picks: r.list(|r| Pick { tweet_id: r.n(), prob: r.f() }),
    vm: r.opt(|r| VmRankResult { error: if r.b() { "bad".into() } else { String::new() }, rank_response: blob(r), critic_cache_blob: blob(r) }), posts: r.list(|r| (r.n(), given(r), r.opt(given), r.opt(Read::n))), values: at(r), probs: at(r) } }
fn post(r: &mut Read) -> PostCandidate { PostCandidate { tweet_id: r.n(), author_id: r.n(), retweeted_tweet_id: r.opt(Read::n), in_reply_to_tweet_id: r.opt(Read::n), has_video: r.opt(Read::b), media_count: r.opt(|r| r.i() as i32), weighted_score: r.opt(Read::f),
    score: r.opt(Read::f), value: r.f(), slate_context: r.opt(|r| Box::new(SlateContext(r.n()))), phoenix_scores: given(r), backbone_scores: r.opt(|r| Box::new(given(r))), served_slate_context: r.opt(|r| Box::new(SlateContext(r.n()))),
    prediction_request_id: r.opt(Read::n), last_scored_at_ms: r.opt(Read::n), reranker_head_tag: r.opt(|r| r.n() as u32), page_decode_slot: r.opt(|r| r.n() as u32), page_decode_prob: r.opt(Read::f), immersive_scores: r.opt(given), ..Default::default() } }
fn set<P: Param>(q: &mut ScoredPostsQuery, _: P, v: Option<String>) { if let Some(v) = v { q.params.0.insert(P::KEY.to_string(), v); } }
fn case(r: &mut Read) -> String {
    let ranking = r.b(); let fl = |r: &mut Read| format!("{:?}", r.f()); let b = |r: &mut Read| r.b().to_string(); let s = |r: &mut Read| r.s().to_string();
    let mut q = ScoredPostsQuery { has_cached_posts: r.b(), rescore_cached_posts: r.b(), decider: r.opt(|r| Decider(r.list(|r| r.s().into()))), scoring_sequence: r.b().then(Sequence::default), in_network_only: r.b(), request_time_ms: r.i(), prediction_id: r.n(),
        request_type: [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][r.u()], video_carousel_hidden: r.b(), is_bottom_request: r.b(), video_carousel_eligible: r.b(),
        immersive_columnar_scoring_sequence: r.b().then(Bytes::default), ..Default::default() };
    set(&mut q, PhoenixRankerFollowedUsersSize, r.opt(s)); set(&mut q, EnablePageDecodeRerank, r.opt(b)); set(&mut q, EnableRankerVmRank, r.opt(b)); set(&mut q, EnableHomeExcursionScores, r.opt(b)); set(&mut q, VMRankerContinuousIndices, r.opt(|r| nums(&r.list(Read::n))));
    set(&mut q, RerankerHeadTag, r.opt(s)); set(&mut q, PhoenixInferenceClusterId, r.opt(s)); set(&mut q, VideoCarouselImmersiveClusterId, r.opt(s)); set(&mut q, EnableVideoCarousel, r.opt(b)); set(&mut q, VideoCarouselImmersiveVqvWeight, r.opt(fl));
    set(&mut q, VideoCarouselOpenTimesImmersiveDwellWeight, r.opt(fl)); set(&mut q, EnableRanking, r.opt(b)); set(&mut q, EnableViewerColdStart, Some("false".into()));
    let clock = reply(r, |r| r.opt(Read::n)); let counts = reply(r, |r| r.b()); let build = reply(r, |r| PredictNextActionsRequest { candidate_sets: r.list(|r| CandidateSet { candidates: r.list(Read::n), other: 0 }),
        user_context: r.opt(|r| UserContext { followed_users: r.opt(|r| FollowedUsers { user_ids: r.list(Read::n) }) }), page_decode: r.opt(Read::n), ..Default::default() });
    let engagers = reply(r, |_| ()); let videos = reply(r, |_| ()); let phoenix = [reply(r, |_| ()), reply(r, |_| ())]; let answers = vec![predictions(r), predictions(r)]; let decoded = r.opt(rows); let dns = reply(r, rows); let cs = r.list(post);
    now(|n| *n = Now { log: vec![], clock, counts, build, engagers, videos, phoenix, answers, decoded, dns });
    use candidate_pipeline::*; use util::egress::PredictionDispatch as D;
    let mut all = vec![Any::P(scorers::phoenix_scorer::PhoenixScorer { dispatch: D }), Any::I(scorers::immersive_video_scorer::ImmersiveVideoScorer { dispatch: D })];
    if ranking { all.push(Any::V(scorers::vm_ranker::VMRanker { client: Arc::new(clients::vm_ranker_client::Client), xds_client: None, phoenix_dispatch: None,
        author_cold_start: scorers::author_cold_start::AuthorColdStart { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) }, strato_client: Arc::new(Nobody), safety_label_client: Arc::new(Nobody) })); }
    let pipeline = Pipeline(all);
    // One poll is enough: all that is not ready then never is.
    let how = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut f = std::pin::pin!(pipeline.stage(&q, cs)); let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        match f.as_mut().poll(&mut cx) { std::task::Poll::Ready(x) => Some(x), _ => None } }));
    let out = match how { Ok(Some(x)) => format!("ok {}", x.iter().map(show).collect::<Vec<_>>().join(",")), Ok(None) => "never ".into(), Err(_) => "panic ".into() };
    format!("{out} | {}", now(|n| n.log.join("; "))) }
fn main() { std::panic::set_hook(Box::new(|_| {})); for l in std::io::stdin().lines() { let l = l.unwrap(); println!("{}", case(&mut Read(l.split_whitespace()))); } }
"""


IDS_MAIN = r"""#![allow(warnings)]
extern crate self as rustc_hash; extern crate self as xai_candidate_pipeline; extern crate self as xai_recsys_proto;
use std::{collections::HashMap, sync::Arc};
pub type FxHashMap<K, V> = HashMap<K, V>;
pub mod filter { pub struct FilterResult<C> { pub kept: Vec<C>, pub removed: Vec<C> }
    impl<C> FilterResult<C> { pub fn partition(cs: Vec<C>, keep: impl FnMut(&C) -> bool) -> Self { let (kept, removed) = cs.into_iter().partition(keep); Self { kept, removed } } }
    pub trait Filter<Q, C> { fn filter(&self, q: &Q, cs: Vec<C>) -> FilterResult<C>; } }
pub mod filters { pub mod drop_duplicates_filter; pub mod retweet_deduplication_filter; }
pub const SAFETY_BIT_AUTHOR_NSFW: u32 = 1; pub fn language_code_string_to_enum(_: &str) -> i8 { 0 }
#[derive(Clone, Default)] pub struct EngagementCounts; #[derive(Clone, Default)] pub struct TweetBoolFeatures { has_media: bool, is_retweet: bool, is_quote: bool, is_reply: bool, other: u8 }
#[derive(Clone, Default)] pub struct AuthorInfo { author_id: u64, is_followed_by_user: bool, is_following_user: Option<bool>, followers: Option<u64>, account_age_secs: Option<u64> }
macro_rules! counts { ($($n:ident)*) => {
    #[derive(Clone, Default)] pub struct Counts { $($n: u64),* }
    #[derive(Clone, Default)] pub struct TweetInfo { tweet_id: u64, author_id: u64, retweeting_tweet_id: u64, retweeting_author_id: u64, quoted_tweet_id: u64, quoted_author_id: u64, in_reply_to_tweet_id: u64, is_author_followed_by_user: bool,
        safety_label_mask: u32, min_video_duration_ms: u64, fav_count: u64, retweet_count: u64, quote_count: u64, reply_count: u64, view_count: u64, bookmark_count: u64, author_engagement_counts: Option<EngagementCounts>, $($n: u64,)*
        language_code: i32, tweet_bool_features: Option<TweetBoolFeatures>, author_info: Option<AuthorInfo>, semantic_ids: Vec<i32>, content_features: Option<()>, quoted_content_features: Option<()>, other: u8 } } }
counts!(not_interested_count linger_lt10s_count linger_10_30s_count linger_30_60s_count linger_60_120s_count linger_2_5min_count linger_5min_plus_count video_quality_view_count share_count report_count click_count view_count_on_home);
mod content_features { pub fn build(_: &crate::PostCandidate) {} pub fn build_quoted(_: &crate::PostCandidate) -> Option<()> { None } }
pub mod models { pub mod candidate { pub use crate::PostCandidate; } pub mod query { pub struct ScoredPostsQuery; } }
#[derive(Clone, Default)] pub struct PostCandidate { tweet_id: u64, author_id: u64, retweeted_tweet_id: Option<u64>, retweeted_user_id: Option<u64>, quoted_tweet_id: Option<u64>, quoted_user_id: Option<u64>, in_reply_to_tweet_id: Option<u64>,
    nsfw_author_phoenix: Option<bool>, min_video_duration_ms: Option<i32>, fav_count: Option<i64>, repost_count: Option<i64>, quote_count: Option<i64>, reply_count: Option<i64>, view_count: Option<u64>, bookmark_count: Option<i64>,
    author_engagement_counts: Option<Arc<EngagementCounts>>, post_engagement_counts: Option<Arc<Counts>>, language_code: Option<String>, has_media: Option<bool>, author_follows_viewer: Option<bool>, author_followers_count: Option<i32>,
    semantic_ids: Option<Vec<i32>>, score: Option<f64>, weighted_score: Option<f64>, cold_start_lift_to_rank: Option<u32>, in_network: Option<bool>, is_mutual_follow_author: Option<bool>, phoenix_scores: (), content_media: Option<()>,
    retrieval_sources: Vec<u8> }
impl PostCandidate {
@CANDIDATE@
}
pub struct PostTopics; #[derive(Clone, Copy, Default)] pub struct PostLabels(bool); impl PostLabels { fn any(&self) -> bool { self.0 } }
mod pb { #[derive(Clone, Default)] pub struct RankCandidate { pub tweet_id: u64, pub author_id: u64, pub retweeted_tweet_id: u64, pub score: Option<f64>, pub in_network: bool, pub is_retweet: bool, pub is_reply: bool, pub is_mutual_follow_author: bool,
    pub cold_start_lift_to_rank: Option<u32>, pub min_video_duration_ms: Option<i32>, pub phoenix_scores: Option<()>, pub weighted_score: Option<f64>, pub semantic_ids: Vec<i32>, pub fav_count: Option<i64>, pub repost_count: Option<i64>,
    pub experiment_payload: Vec<u8>, pub other: u8 } }
fn phoenix_scores_proto(_: &()) {} fn candidate_payload(_: &PostCandidate, _: bool, _: bool, _: bool, _: Option<&PostTopics>, _: PostLabels) -> Vec<u8> { vec![1] }
struct RequestShape { debias: bool, pacing: bool, content_dedup_inputs: bool, omit_cached_weighted_score: bool, engagement_counts: bool }
impl RequestShape {
@REQUEST@
}
pub struct RankRequest { candidates: Vec<pb::RankCandidate> } #[derive(Clone, Default)] pub struct HeadContribution(u64);
#[derive(Clone, Default)] pub struct RankedCandidate { tweet_id: u64, score: f64, weighted_score: Option<f64>, top_heads: Vec<HeadContribution> }
pub struct ValueModelOutput { weighted: Vec<f64>, top_heads: Option<Vec<Vec<HeadContribution>>> }
@SCORING@
fn main() { use filter::Filter; for l in std::io::stdin().lines() { let l = l.unwrap(); let mut r = l.split(' ').map(|x| x.parse::<u64>().unwrap()); let mut n = || r.next().unwrap(); let k = n(); let flags = n(); let on = |b: u64| flags >> b & 1 == 1;
    let pool: Vec<_> = (0..k).map(|_| { let (id, author, of) = (n(), n(), n()); let r = (of > 0).then_some(of); PostCandidate { tweet_id: id, author_id: author, retweeted_tweet_id: r, retweeted_user_id: r.map(|x| x + 500), ..Default::default() } }).collect();
    let q = models::query::ScoredPostsQuery; let once = filters::drop_duplicates_filter::DropDuplicatesFilter.filter(&q, pool).kept; let left = filters::retweet_deduplication_filter::RetweetDeduplicationFilter.filter(&q, once).kept;
    let info: Vec<_> = left.iter().map(|c| c.as_tweet_info(on(0), on(1))).collect(); let shape = RequestShape { debias: on(2), pacing: on(3), content_dedup_inputs: on(4), omit_cached_weighted_score: on(5), engagement_counts: on(6) };
    let req = RankRequest { candidates: left.iter().map(|c| shape.candidate(c, c, None, PostLabels(on(7)))).collect() }; let m = left.len(); let vm = on(8).then(|| ValueModelOutput { weighted: vec![1.5; m], top_heads: on(9).then(|| (0..m).map(|i| vec![HeadContribution(i as u64)]).collect()) });
    let rows = ranked_candidates(&req, (0..m).map(|i| i as f64 + 20.0).collect(), vm.as_ref()); let j = |l: Vec<String>| l.join(",");
    println!("{}|{}|{}|{}", j(left.iter().map(|c| format!("{}:{}:{}", c.tweet_id, c.author_id, c.retweeted_tweet_id.unwrap_or(0))).collect()), j(info.iter().map(|t| format!("{}:{}", t.tweet_id, t.retweeting_tweet_id)).collect()),
        j(req.candidates.iter().map(|c| format!("{}:{}", c.tweet_id, c.retweeted_tweet_id)).collect()), j(rows.iter().map(|x| format!("{}:{}:{}:{}", x.tweet_id, x.score, x.weighted_score.map_or("-".into(), |w| w.to_string()), x.top_heads.len())).collect())); } }
"""


def build_ids(out, files):
    """The two filters, what is sent to Phoenix and to the ranker, and the rows of the published ranker, in one program."""
    (out / "filters").mkdir(parents=True)
    for f in (TWICE, REPOSTS):
        (out / "filters" / Path(f).name).write_text(files[f])
    start = {n: s for n, _, s in ITEMS}
    text = IDS_MAIN.replace("@CANDIDATE@", "\n".join(grab(files[CANDIDATE], s) for s in (start["originalId"], "    fn get_original_author_id(&self) -> u64 {", start["tweetInfo"])))
    text = text.replace("@REQUEST@", grab(files[REQUEST], start["rankCandidate"])).replace("@SCORING@", grab(files[SCORING], start["rankedCandidates"]))
    (out / "main.rs").write_text(text)
    RunnerComposition.run([*RUSTC, "main.rs", "-o", "run"], out)
    return out / "run"


def build(lib, out, files):
    (out / "scorers").mkdir(parents=True)
    for name, f in (("scorer", SCORER), ("params", PARAMS), *((f"scorers/{Path(f).stem}", f) for f in (PHOENIX, VIDEO, RANKER, COLD))):
        (out / f"{name}.rs").write_text(files[f])
    cut = {n: grab(files[f], s) for n, f, s in ITEMS}
    query = "\n".join(grab(files[QUERY], s) for s in ("    pub fn is_topic_request(", "    pub fn reuses_cached_scores("))
    text = MAIN
    for mark, part in (("PIPELINE", cut["pipelineScore"]), ("WEIGHTS", WEIGHTS), ("NEEDS", cut["needsImmersive"]), ("CAROUSEL", "\n".join(cut[n] for n in ("carouselEnabled", "carouselWanted", "ranksByImmersive", "carouselVideo"))),
                       ("ORIGINAL", cut["originalId"]), ("QUERY", query), ("READER", READER[:READER.index("fn run<")])):
        text = text.replace(f"@{mark}@", part)
    (out / "main.rs").write_text(text)
    RunnerComposition.run([*RUSTC, "-L", lib, *(x for d in ("script", "rand", "rand_distr", "xai_feature_switches", "identity") for x in ("--extern", d)), "main.rs", "-o", "run"], out)
    return out / "run"


# --- Lean ---------------------------------------------------------------------------

# After the helpers of checks/RankerOutcome.py: reading a request, and showing floats and integers.
DRIVER = r"""
namespace Attach
open AttachProof (Scores Services Texts)
def sorted (l : List (V × V)) : List (V × V) := l.mergeSort fun a b => match a.1, b.1 with | .int _ x, .int _ y => decide (x ≤ y) | _, _ => true
def single : V → String | .ctor "as" [.str "f32", .flt x] => if x.toFloat32.isNaN then "nan" else toString x.toFloat32.toBits.toNat | _ => "?"
def scores (v : V) : String :=
  let g := fun x => o (fieldOf x v)
  let m := match fieldOf "continuous_values" v with | some (.map kvs) => "&".intercalate ((sorted kvs).map fun (k, x) => s!"{num k}:{single x}") | _ => "?"
  s!"{g "video_open_score"}/{g "completion_score"}/{m}/{g "home_video_continuation_secs"}/{g "home_profile_visit_secs"}/{g "home_future_time_5m_secs"}/{g "other"}"
def may (f : V → String) : Option V → String | some .none => "-" | some (.some v) => f v | _ => "?"
def attached (v : V) : String :=
  let row := fun r => s!"{num (field "tweet_id" r)}:{bits (match fieldOf "score" r with | some (.flt x) => x | _ => 0)}:{o (fieldOf "weighted_score" r)}"
  let rows := match fieldOf "candidates" (field "response" v) with | some (.list rs) => "&".intercalate (rs.map row) | _ => "?"
  let blob := match fieldOf "critic_cache_blob" v with | some (.list b) => "&".intercalate (b.map num) | _ => "?"
  s!"{rows}/{blob}"
def shown (v : V) : String :=
  let g := fun x => fieldOf x v
  "=".intercalate [(g "tweet_id").elim "?" num, (g "phoenix_scores").elim "?" scores, may scores (g "backbone_scores"), o (g "served_slate_context"), o (g "prediction_request_id"),
    o (g "last_scored_at_ms"), o (g "reranker_head_tag"), o (g "page_decode_slot"), o (g "page_decode_prob"), may attached (g "ranker_vm_rank"), may scores (g "immersive_scores"),
    o (g "score"), o (g "weighted_score"), o (g "cold_start_lift_to_rank"), o (g "slate_context"), o (g "retweeted_tweet_id")]
def ids (cs : List V) : String := commas (cs.map fun c => num (field "tweet_id" c))
def nums : V → String | .list l => commas (l.map num) | _ => "?"
def called (e : Event Float) : Option String := match e.name, e.args with
  | "current_timestamp_millis", _ => some "clock"
  | "author_counts_for", [_, c] => some s!"counts:{text c}"
  | "build_prediction_request", [_, .list cs, .ctor s [], t, .bool b] => some s!"build:{(s.splitOn "::").getLastD "?"}:{num t}:{bit b}:{ids cs}"
  | "record_sent_post_engagers", [.list cs, set] => some s!"engagers:{ids cs}:{nums set}"
  | "record_ranker_followed_users", [.str s] => some s!"followed:{s}"
  | "record_ranker_vm_rank", [.str s] => some s!"vm:{s}"
  | "record_decode_request_sent", _ => some "decode:sent"
  | "record_decode_picks_returned", [n] => some s!"decode:{num n}"
  | "build_immersive_prediction_request", [_, .list cs] => some s!"videos:{ids cs}"
  | "predict", [_, _, c, .str s] => some s!"predict:{text c}:{s}"
  | "predict", [_, _, c, r] =>
    let sets := match fieldOf "candidate_sets" r with | some (.list l) => "/".intercalate (l.map fun s => nums (field "candidates" s)) | _ => "?"
    let followed := may (fun u => match fieldOf "followed_users" u with | some .none => "none" | some (.some f) => nums (field "user_ids" f) | _ => "?") (fieldOf "user_context" r)
    some s!"predict:{text c}:{sets}:{followed}:{o (fieldOf "page_decode" r)}:{may (fun _ => "+") (fieldOf "vm_rank" r)}"
  | "rank", [_, _, r] => some s!"rank:{text r}"
  | "record_request", _ | "record_fallback", _ | "build", _ | "has_recent_served_response", _ | "record_dpp_history_stale_cached", _ => none
  | g, _ => some s!"?{g}"

def parsed (s : String) : String := if ["Experiment1Fou", "Experiment2Fou", "Experiment3Fou"].contains s then s else "Other"
def given : R (Scores Float) := do
  let a ← opt f; let b ← opt f; let c ← opt f; let d ← opt f; let e ← opt f
  let values ← list do return ((.int .i32 (← i) : V), (.ctor "as" [.str "f32", .flt (← f)] : V))
  -- The map of the request is built as Rust builds it: the last entry of a key counts.
  let values := values.foldl (fun m kv => m.filter (fun x => num x.1 != num kv.1) ++ [kv]) []
  return { videoOpen := a, completion := b, videoSecs := c, profileSecs := d, futureSecs := e, values, rest := [("other", optV .flt (← opt f))] }
def none' : Scores Float := { rest := [("other", .none)] }
def answer : R (AttachProof.Answer Float) := do
  let at' := list do return (← n, ← i, ← f)
  let picks ← list do return (⟨← n, ← f⟩ : AttachProof.Pick Float)
  let vm ← opt do let e ← b; return (⟨if e then "bad" else "", ← bytes, .list (← bytes)⟩ : AttachProof.VmResult Float)
  let posts ← list do return (← n, ← given, ← opt given, ← opt n)
  let values ← at'; let probs ← at'
  let find := fun (l : List (Nat × Int × Float)) id c => (l.find? fun x => x.1 == id && x.2.1 == c).map (·.2.2)
  let post := fun id => posts.find? (·.1 == id)
  return { picks, vm, scores := fun id => (post id).elim none' (·.2.1), prob := find probs, value := find values,
           backbone := fun id => (post id).bind fun x => x.2.2.1.map Scores.enc, slate := fun id => (post id).bind fun x => x.2.2.2.map ColdProof.u64 }
def post : R (AttachProof.Post Float) := do
  let id ← n; let author ← n; let of ← opt n; let to ← opt n; let hasVideo ← opt b; let media ← opt i; let weighted ← opt f; let score ← opt f; let value ← f
  let slate ← opt n; let scores ← given; let backbone ← opt given; let served ← opt n; let request ← opt n; let at_ ← opt n; let tag ← opt i; let slot ← opt n; let prob ← opt f
  return { post := { tweet_id := id, author_id := author, retweeted_tweet_id := of, in_reply_to_tweet_id := to, rest := [("value", .flt value)] }, weighted, score, quality := .int .u8 0,
           slate := slate.map ColdProof.u64, hasVideo, media, immersive := ← opt given,
           marks := { scores, backbone := backbone.map Scores.enc, served := served.map ColdProof.u64, request, at_, tag, slot, prob } }

@PARAMS@
/-- The defaults are written out here. The compiled param.rs has upstream's. -/
def table : R (List (String × V)) := do
  let b' := fun k (d : Bool) => do return (k, (Val.bool ((← opt b).getD d) : V))
  let u := .int .usize ((← opt i).getD 0)
  let decode ← b' "EnablePageDecodeRerank" false; let vm ← b' "EnableRankerVmRank" false; let ex ← b' "EnableHomeExcursionScores" true
  let idx := .list (((← opt (list n)).getD []).map ColdProof.u64); let tag := .int .i64 ((← opt i).getD 0); let phx := (← opt s).getD "Experiment1Fou"
  let imm := (← opt s).getD "Experiment3Fou"; let car ← b' "EnableVideoCarousel" false; let vqv := (← opt f).getD 0; let dwell := (← opt f).getD 0; let on ← b' "EnableRanking" true
  return [("PhoenixRankerFollowedUsersSize", u), decode, vm, ex, ("VMRankerContinuousIndices", idx), ("RerankerHeadTag", tag), ("PhoenixInferenceClusterId", .str phx), ("VideoCarouselImmersiveClusterId", .str imm),
    car, ("VideoCarouselImmersiveVqvWeight", .flt vqv), ("VideoCarouselOpenTimesImmersiveDwellWeight", .flt dwell), on, ("EnableViewerColdStart", .bool false)] ++ params
def kinds := ["RequestType::ForYou", "RequestType::RankedFollowing", "RequestType::Following", "RequestType::ScoredPosts", "RequestType::PhoenixScores"]

def case (t : Texts) (edited : Option Bridge.Rs) : R String := do
  let ranking ← b; let hasCached ← b; let rescore ← b; let decider ← opt (list s); let seen ← b; let inNetwork ← b; let time ← i; let prediction ← n; let kind := kinds.getD (← n) "?"
  let hidden ← b; let bottom ← b; let eligible ← b; let imm ← b; let table ← table
  let unit : R Unit := return ()
  let clock ← reply (opt n) id none; let counts ← reply b id false
  let build ← reply (do let sets ← list (list n); let ctx ← opt (opt (list n)); let pd ← opt n
                        return ({ sets := sets.map fun l => .list (l.map ColdProof.u64), context := ctx.map (·.map (·.map ColdProof.u64)), pageDecode := pd.map ColdProof.u64 } : AttachProof.Request Float)) id { sets := [] }
  let engagers ← reply unit id (); let videos ← reply unit id ()
  let say := fun (x : String) => reply unit (fun _ => (Except.ok (.str x) : Except V V)) (.error (.str "scripted"))
  let home ← say "home"; let second ← say "videos"; let a1 ← answer; let a2 ← answer
  let decoded ← opt rows; let dns ← reply rows .ok (.error (.str "scripted")); let ps ← list post
  let cluster : V := .str <|
    let c := parsed (match assoc "PhoenixInferenceClusterId" table with | some (.str s) => s | _ => "?")
    let has := fun x => (decider.getD []).contains x
    if c == "Experiment1Fou" || c == "Experiment2Fou" then if has "override_qf_use_experiment2_fou" then "Experiment2Fou" else if has "override_qf_use_experiment1_fou" then "Experiment1Fou" else c else c
  let core : Outside Float := {
    cold := { fm := fm, toUsize := fun x => x.toUInt64.toNat, age := fun _ _ => none, slot := fun _ lo _ => lo, betaOk := fun _ _ => true, beta := fun _ a _ => a, rules := fun _ _ => false }
    blank := { post := { tweet_id := 0, author_id := 0 } }, multiplicative := fun _ => false, shape := fun _ => ⟨false, false, false⟩, union := fun a _ => a, decode := fun _ => decoded, overridden := fun _ => false
    value := fun _ c => (match fieldOf "value" c with | some (.flt x) => x | _ => 0) +
      (match (fieldOf "ranker_vm_rank" c).bind fun | .some a => fieldOf "critic_cache_blob" a | _ => none with | some (.list l) => l.length.toFloat | _ => 0)
    helper := fun _ _ => .str "x", topics := fun _ _ => .gave [], labels := fun _ _ => .gave []
    build := fun vs _ => .gave (match vs with | _ :: _ :: .list cs :: _ => .str (ids cs) | _ => .str "?"), recent := fun _ _ => .gave false, gate := fun _ _ => .gave false
    xds := fun _ _ => .panics, dns := fun _ _ => dns, phoenix := fun _ _ => .panics }
  let A : Services Float := {
    core, empty := { tweet_id := 0, author_id := 0, rest := [("value", .flt 0)] }, emptyScores := none', emptyQuality := .int .u8 0
    decided := fun _ n => (decider.getD []).contains n, read := fun | .str "home" => a1 | _ => a2
    column := fun | "ContinuousActionName::HomeVideoContinuationSecs" => 7 | "ContinuousActionName::HomeProfileVisitSecs" => 9 | _ => 0
    slateOf := fun | .int t n => .int t (n + 100) | v => v
    helper := fun g vs => match g, vs with
      | "Self::resolve_cluster", _ => cluster | "PhoenixCluster::parse", [.str s] => .str (parsed s) | "page_decode_params", _ => ColdProof.u64 (prediction + 1) | _, _ => .str "spec"
    clock := fun _ => clock, counts := fun _ _ => counts, build := fun _ _ => build, engagers := fun _ _ => engagers
    buildImmersive := fun vs _ => videos.map fun _ => match vs with | [_, .list cs] => .str s!"videos:{ids cs}" | _ => .str "?"
    predict := fun vs _ => match vs with | [_, _, _, .str _] => second | _ => home }
  let q : AttachProof.Query Float := {
    req := { base := { params := table }, hasCached, rescore }, inNetwork, sequence := if seen then some (.str "actions") else none, immersive := if imm then some (.str "columns") else none
    decider := decider.map fun _ => .str "decider", prediction, time, kind, hidden, bottom, eligible }
  let posts : V := .list (ps.map AttachProof.Post.enc)
  let ranker := match edited with | some text => AttachProof.rankerWith A text | none => AttachProof.ranker A
  let run := if ranking then AttachProof.stagedFn A t [("VMRanker", ranker)] [AttachProof.pipelineV [Built.enc ⟨false, false⟩], q.enc, posts] {}
    else AttachProof.stagedFn A t [] [AttachProof.pipelineV [], q.enc, posts] {}
  let calls := fun (h : Past Float) => s!" | {"; ".intercalate (h.calls.filterMap called)}"
  return match run with
    | .ok (.list vs) h => s!"ok {commas (vs.map shown)}" ++ calls h
    | .ok _ _ => "?" | .panic h => "panic " ++ calls h | .never h => "never " ++ calls h | .stuck w => "stuck " ++ w
end Attach

def main (args : List String) : IO Unit := do
  let file :: names := args | throw (.userError "arguments")
  let mut texts := AttachProof.published
  let mut edited := none
  for a in names do
    let [name, path] := a.splitOn "=" | throw (.userError a)
    let some tree := OutcomeProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{path} does not parse")
    if name == "score" then edited := some tree else texts := texts.swap name tree
  for l in ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "") do IO.println ((Attach.case texts edited).run (l.splitOn " ")).1
"""


# The ids of one pool, as `sentAs` and `answeredFn` give them. The posts are those that the compiled filters left.
IDS_DRIVER = r"""
def main (args : List String) : IO Unit := do
  let [file, a, b, c] := args | throw (.userError "arguments")
  let text := fun (p : String) => do match OutcomeProof.parseItem (← IO.FS.readFile p) with | some t => return t | none => throw (IO.userError s!"{p} does not parse")
  let info ← text a; let candidate ← text b; let rows ← text c
  let no : V := .none
  let core : Outside Float := {
    cold := { fm := fm, toUsize := fun _ => 0, age := fun _ _ => none, slot := fun _ l _ => l, betaOk := fun _ _ => true, beta := fun _ a _ => a, rules := fun _ _ => false }
    blank := { post := { tweet_id := 0, author_id := 0 } }, multiplicative := fun _ => false, shape := fun _ => ⟨false, false, false⟩, union := fun a _ => a, decode := fun _ => none, overridden := fun _ => false, value := fun _ _ => 0
    helper := fun _ _ => no, topics := fun _ _ => .panics, labels := fun _ _ => .panics, build := fun _ _ => .panics, recent := fun _ _ => .panics, gate := fun _ _ => .panics, xds := fun _ _ => .panics, dns := fun _ _ => .panics, phoenix := fun _ _ => .panics }
  let A : AttachProof.Services Float := {
    core, empty := { tweet_id := 0, author_id := 0 }, emptyScores := {}, emptyQuality := no, decided := fun _ _ => false, read := fun _ => { picks := [], vm := none, scores := fun _ => {}, prob := fun _ _ => none, value := fun _ _ => none, backbone := fun _ => none, slate := fun _ => none }
    column := fun _ => 0, slateOf := id, helper := fun _ _ => no, clock := fun _ => .panics, counts := fun _ _ => .panics, build := fun _ _ => .panics, engagers := fun _ _ => .panics, buildImmersive := fun _ _ => .panics, predict := fun _ _ => .panics }
  let say := fun (m : OutcomeProof.M Float V) => match m {} with | .ok v _ => num v | .stuck w => "stuck " ++ w | _ => "?"
  for l in ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "") do
    let [left, flags] := l.splitOn "|" | throw (.userError l)
    let ps ← ((left.splitOn ",").filter (· ≠ "")).mapM fun p => match (p.splitOn ":").map (·.toNat?) with
      | [some i, some a, some o] => return ({ post := { tweet_id := i, author_id := a, retweeted_tweet_id := if o = 0 then none else some o }, marks := { scores := {} } } : AttachProof.Post Float)
      | _ => throw (.userError p)
    let on := fun k => (flags.toNat!) >>> k % 2 == 1
    let pair := fun t x y v p => say (AttachProof.sentAs A t x [(v, AttachProof.Post.enc p)]) ++ ":" ++ say (AttachProof.sentAs A t y [(v, AttachProof.Post.enc p)])
    let asked := AttachProof.rankRequest (ps.map fun p => { id := (say (AttachProof.sentAs A candidate "tweet_id" [("c", p.enc)])).toNat!, rest := [("author_id", ColdProof.u64 p.post.author_id)] })
    let vm : Option (AttachProof.Valued Float) := if on 8 then some { weighted := ps.map fun _ => 1.5, heads := if on 9 then some (ps.map fun _ => .list [.tup []]) else none } else none
    let link := AttachProof.base A [("zip", AttachProof.zipFn), ("unwrap_or_default", AttachProof.orEmptyFn)]
    let got := match AttachProof.callFn link rows [asked, .list (ps.mapIdx fun i _ => .flt (i.toFloat + 20)), optV AttachProof.Valued.enc vm] {} with
      | .ok (.list rs) _ => commas (rs.map fun r => s!"{num (field "tweet_id" r)}:{match fieldOf "score" r with | some (.flt x) => x.toUInt64 | _ => 0}:{match fieldOf "weighted_score" r with | some (.some (.flt x)) => (toString x).take 3 | _ => "-"}:{match fieldOf "top_heads" r with | some (.list l) => l.length | _ => 99}")
      | .stuck w => "stuck " ++ w | _ => "?"
    IO.println s!"{left}|{commas (ps.map (pair info "tweet_id" "retweeting_tweet_id" "self"))}|{commas (ps.map (pair candidate "tweet_id" "retweeted_tweet_id" "c"))}|{got}"
"""


def driver():
    theirs = RankerOutcome.driver()
    params = [x for x in theirs.split("\n") if x.startswith("def params ")]
    need(len(params) == 1 and "/-- The texts, by the names of the items. -/" in theirs, "checks/RankerOutcome.py has another driver")
    return theirs[:theirs.index("/-- The texts, by the names of the items. -/")].replace("import OutcomeProof.Model", "import AttachProof.Texts\nimport AttachProof.Ids") + DRIVER.replace("@PARAMS@", params[0])


FORGED = (ReplyContext.FORGED.replace("import ReplyProof.Source", "import AttachProof.Source").replace("ReplyProof.Src.@NAME@", "AttachProof.Src.@NAME@")
          .replace("PathProof.parseItem", "OutcomeProof.parseItem"))


def replay_forged(lib, name, text, ok):
    """The kernel must accept the claim about the published text, and reject it about an altered one."""
    module = f"Forged{'Same' if ok else 'Other'}"
    (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
    RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
    done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
    need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# Small functions with the forms that AttachProof/Eval.lean adds to the evaluator of OutcomeProof: parameters and result, body, and the arguments.
# Lean must give what compiled Rust gives.
FORMS = {
    "a cast that cuts": ("x: u64) -> u32", "x as u32", [[2 ** 32 + 5], [7]]),
    "a cast of a negative number": ("x: i64) -> u32", "x as u32", [[-1], [2 ** 32]]),
    "a cast to a signed type": ("x: u64) -> i64", "x as i64", [[2 ** 63], [5]]),
    "a map with one key twice": ("xs: Vec<u64>, k: u64) -> Option<u32>", "let m: HashMap<u64, u32> = xs.iter().enumerate().map(|(i, &x)| (x, i as u32)).collect(); m.get(&k).map(|&v| v)", [[[4, 5, 4], 4], [[4, 5], 6]]),
    "`return` in a closure": ("a: u64) -> u64", "let g = |x: u64| { if x == 2 { return 7; } x }; let y = g(a); if y == 7 { return 8; } y", [[2], [3]]),
    "`?` in a closure": ("xs: Vec<u64>) -> Vec<i32>", "xs.iter().filter_map(|&x| { let k = i32::try_from(x).ok()?; Some(k) }).collect()", [[[1, 2 ** 31, 2 ** 31 - 1]]]),
    "a captured name that is bound again": ("a: u64, b: u64) -> u64", "let y = a; let g = |x: u64| y; let y = b; g(b)", [[5, 6]]),
    "a closure whose parameter hides a name": ("a: u64, b: u64) -> u64", "let x = a; let g = |x: u64| x; let y = g(b); x", [[5, 6]]),
    "`return` in a loop": ("xs: Vec<u64>) -> u64", "for x in xs { if x == 2 { return 7; } } 0", [[[1, 2, 3]], [[1]], [[]]]),
    "a name bound in a loop": ("n: u64, xs: Vec<u64>) -> u64", "for x in xs { let n = x; } n", [[9, [3, 4]]]),
    "`then` and `flatten`": ("b: bool, x: Option<u64>) -> Option<u64>", "b.then(|| x).flatten()", [[True, ("Some", 3)], [False, ("Some", 3)], [True, None]]),
    "`is_none_or`": ("x: Option<i32>) -> bool", "x.is_none_or(|n| n <= 1)", [[None], [("Some", 1)], [("Some", 2)]]),
    "`map_or`": ("x: Option<u64>, d: i64) -> i64", "x.map_or(d, |n| n as i64)", [[None, 4], [("Some", 2 ** 64 - 1), 4]]),
    "a guard in a match": ("x: Option<Vec<u64>>) -> u64", "match x { Some(v) if v.is_empty() => 1, Some(_) => 2, None => 3, }", [[None], [("Some", [])], [("Some", [4])]]),
    "`let else`": ("x: Option<u64>) -> u64", "let Some(y) = x else { return 0; }; y", [[None], [("Some", 4)]]),
    "`vec!` with a length": ("x: u64, xs: Vec<u64>) -> Vec<u64>", "vec![x; xs.len()]", [[6, [1, 2]], [6, []]]),
    "`&&` that stops": ("x: Option<u64>, xs: Vec<u64>) -> bool", "x.is_some() && xs[0] > 1", [[None, []], [("Some", 1), [2]]]),
}
# Forms outside the fragment. Compiled Rust gives something, and Lean must be stuck: without a tree, or with one and no meaning.
OUTSIDE = {
    "a closure that is bound twice": ("a: u64) -> u64", "let g = |x: u64| x; let g = |x: u64| 3; g(a)", [5]),
    "a loop over a range": ("n: u64) -> u64", "for x in 0..n { return x; } n", [5]),
    "`while`": ("n: u64) -> u64", "while n > 9 { return 1; } n", [5]),
    "a sum": ("a: u64, b: u64) -> u64", "a + b", [2 ** 63, 5]),
    "a cast of a float to an integer": ("a: u64) -> u64", "1.5 as u64", [5]),
}
FORM_DRIVER = r"""
def debug : V → String
  | .int _ n => toString n | .bool b => toString b | .none => "None" | .some v => s!"Some({debug v})" | .list l => "[" ++ list' l ++ "]" | _ => "?"
where list' : List V → String | [] => "" | [v] => debug v | v :: l => debug v ++ ", " ++ list' l
def world : AttachProof.World Float := { fm := fm, blank := .none, fns := [], pures := fun _ _ => none, ask := fun _ _ => none }
def main (args : List String) : IO Unit := do
  for (k, vs) in ([@CALLS@] : List (Nat × List V)) do
    IO.println (match OutcomeProof.parseItem (← IO.FS.readFile s!"{args.headD ""}{k}") with
      | none => "stuck"
      | some t => match AttachProof.callFn world t vs {} with | .ok v _ => debug v | .panic _ => "panic" | .never _ => "never" | .stuck _ => "stuck")
"""


def forms(tmp, lib):
    """Runs FORMS and OUTSIDE in compiled Rust and in Lean."""
    todo = [(name, sig, body, vs, False) for name, (sig, body, calls) in FORMS.items() for vs in calls] + [(name, sig, body, vs, True) for name, (sig, body, vs) in OUTSIDE.items()]
    rust = lambda v: str(v).lower() if isinstance(v, bool) else "None" if v is None else f"Some({rust(v[1])})" if isinstance(v, tuple) else f"vec![{', '.join(map(rust, v))}]" if isinstance(v, list) else str(v)

    def lean(v, ty):
        inner = ty[ty.find("<") + 1:-1]
        return (f".bool {str(v).lower()}" if isinstance(v, bool) else ".none" if v is None else f".some ({lean(v[1], inner)})" if isinstance(v, tuple) else f".list [{', '.join(lean(x, inner) for x in v)}]" if isinstance(v, list)
                else f".int .{ty} ({v})")
    types = lambda sig: re.findall(r": ([\w<>]+)[,)]", sig[:sig.index(") ->") + 1])
    text = "#![allow(warnings)]\nuse std::collections::HashMap;\nfn main() {\n"
    for k, (_, sig, body, vs, _) in enumerate(todo):
        (lib / f"small{k}").write_text(f"fn f({sig} {{\n    {body}\n}}")
        text += f'    {{ fn f({sig} {{ {body} }} println!("{{:?}}", f({", ".join(map(rust, vs))})); }}\n'
    (tmp / "small.rs").write_text(text + "}\n")
    RunnerComposition.run([*RUSTC, "small.rs", "-o", "small"], tmp)
    prelude = driver().split("\nnamespace Attach\n")[0]
    calls = ", ".join(f"({k}, [{', '.join(lean(v, t) for v, t in zip(vs, types(sig), strict=True))}])" for k, (_, sig, _, vs, _) in enumerate(todo))
    (lib / "Small.lean").write_text(prelude + FORM_DRIVER.replace("@CALLS@", calls))
    a, b = RunnerComposition.run([tmp / "small"], tmp).splitlines(), RunnerComposition.run(["lean", "--run", "Small.lean", "small"], lib, LEAN_PATH=str(lib)).splitlines()
    need(len(a) == len(b) == len(todo), f"small functions: {len(todo)} calls, {len(a)} from Rust and {len(b)} from Lean {b[-1:]}")
    wrong = [f"{name} {vs}: Rust gives {x} and Lean {y}" for (name, _, _, vs, out), x, y in zip(todo, a, b) if y != ("stuck" if out else x)]
    need(not wrong, "\n".join(wrong))
    return len(todo) - len(OUTSIDE)


# --- Cases --------------------------------------------------------------------------

def scores(open_=None, completion=None, video=None, profile=None, future=None, values=(), other=None):
    f = lambda x: opt(None if x is None else fl(x))
    return [*f(open_), *f(completion), *f(video), *f(profile), *f(future), *seq([[k, fl(x)] for k, x in values]), *f(other)]


def post(i, author=1, of=None, to=None, video=None, media=None, weighted=None, score=None, value=7.0, slate=None, marks=(), backbone=None, served=None, request=None, at=None, tag=None, slot=None, prob=None, immersive=None):
    f = lambda x: opt(None if x is None else fl(x))
    return [i, author, *opt(of), *opt(to), *opt(video), *opt(media), *f(weighted), *f(score), fl(value), *opt(slate), *(marks or scores()), *opt(backbone), *opt(served), *opt(request), *opt(at), *opt(tag), *opt(slot), *f(prob), *opt(immersive)]


def answer(posts=(), picks=(), vm=None, values=(), probs=()):
    """posts: id, scores, backbone, slate."""
    return [*seq([[i, fl(p)] for i, p in picks]), *opt(None if vm is None else [vm[0], *seq(vm[1]), *seq(vm[2])]), *seq([[i, *s, *opt(b), *opt(c)] for i, s, b, c in posts]),
            *seq([[i, c, fl(x)] for i, c, x in values]), *seq([[i, c, fl(x)] for i, c, x in probs])]


def request(posts, ranking=0, has=0, rescore=0, decider=(), sequence=1, network=0, time=5, prediction=77, kind=0, hidden=0, bottom=0, eligible=1, columns=1, followed=None, decode=None, vm=None, excursion=None, indices=None,
            tag=None, cluster=None, videos_cluster=None, carousel=None, vqv=None, dwell=None, on=None, clock=(0, 1, 1000), counts=(0, 0), sets=(0, 1, 0, 0, 0), engagers=(0,), build_videos=(0,), phoenix=(0,), immersive=(0,),
            home=None, video=None, decoded=None, dns=(1,)):
    f = lambda x: opt(None if x is None else fl(x))
    row = [ranking, has, rescore, *opt(None if decider is None else seq(list(decider))), sequence, network, time, prediction, kind, hidden, bottom, eligible, columns, *opt(followed), *opt(decode), *opt(vm), *opt(excursion),
           *opt(None if indices is None else seq(list(indices))), *opt(tag), *opt(cluster), *opt(videos_cluster), *opt(carousel), *f(vqv), *f(dwell), *opt(on), *clock, *counts, *sets, *engagers, *build_videos, *phoenix, *immersive,
           *(home or answer()), *(video or answer()), *opt(None if decoded is None else seq(decoded)), *dns, *seq(list(posts))]
    return " ".join(str(int(x) if isinstance(x, bool) else x) for x in row)


def pools():
    """Lists of posts and reposts before the filters: id, author and the original. Ids repeat, and so do originals."""
    r = random.Random(20261225)
    out = [[(1, 1, 0), (9, 2, 1)], [(9, 2, 1), (1, 1, 0)], [(9, 2, 1)], [(9, 2, 1), (8, 3, 1)], [(9, 2, 1), (9, 2, 1)], []]
    out += [[(r.randrange(1, 12), r.randrange(100, 110), r.choice([0, 0, 1, 2, 3, 20, 21])) for _ in range(r.randrange(1, 9))] for _ in range(POOLS - len(out))]
    return [" ".join(map(str, [len(p), r.randrange(1024), *(x for post in p for x in post)])) for p in out]


def handoff(line):
    """The requests with the posts that are left, and with the ids that were sent: a ranking with the rows of the published ranker, attached or from the
    ranker itself, and an attached ranking with a row for each `tweet_id` that Phoenix got. That one is a guess: Phoenix's code is not published."""
    left, info, _, rows = line.split("|")
    posts = [tuple(map(int, p.split(":"))) for p in left.split(",") if p]
    mine = [post(i, a, of or None) for i, a, of in posts]
    own = [row(int(i), float(s)) for i, s, _, _ in (x.split(":") for x in rows.split(",") if x)]
    guess = [row(int(x.split(":")[0]), k + 40.0) for k, x in enumerate(info.split(",")) if x]
    home = answer([(int(x.split(":")[0]), scores(.5), None, None) for x in info.split(",") if x], vm=(0, [1], []))
    ask = lambda **more: request(mine, ranking=1, vm=1, **{"home": home, "dns": (1,), **more})
    originals = {of or i for i, _, of in posts}
    # Every repost whose own id is no original here has its local 7.
    want = [[k + 20.0 for k in range(len(posts))]] * 2 + [[7.0 if i not in originals else 40.0 + [o or j for j, _, o in posts].index(i) for i, _, _ in posts]]
    return posts, [ask(decoded=own), ask(home=answer(), dns=gave(own)), ask(decoded=guess)], want


KILL = "disable_home_mixer_phoenix_ranker"


def requests():
    r = random.Random(20261224)
    p = lambda x: int(r.random() < x)
    maybe = lambda x, f: f() if r.random() < x else None
    number = lambda: r.choice([0.0, -0.0, -1.5, NAN, INF, -INF, 5e-324, 1e300]) if r.random() < .12 else r.randrange(1, 80) / 8
    some = lambda: scores(maybe(.65, number), maybe(.4, number), maybe(.4, number), maybe(.4, number), maybe(.4, number), [(r.randrange(-2, 6), number()) for _ in range(r.choice([0, 0, 1, 3]))], maybe(.7, number))
    small = lambda: r.randrange(9)
    # What a call does. A function that is not async cannot fail or be silent.
    waits = lambda good: [0] if (x := r.random()) < good else [1] if x < good + (1 - good) * .7 else [2] if x < good + (1 - good) * .87 else [3]
    at_once = lambda says: [0, *says] if r.random() < .985 else [3]

    def says(ids):
        """Scores for most of the ids, picks with repeats and strangers, and values in many columns."""
        them = [i for i in ids if r.random() < .8] + [r.randrange(30, 34)]
        r.shuffle(them)
        picks = [(r.choice(ids + [40]), number()) for _ in range(r.choice([0, 1, 2, 4, 8]))]
        vm = maybe(.8, lambda: (p(.12), [1] * r.choice([0, 1, 1, 1, 1, 2]), [r.randrange(256) for _ in range(small())]))
        return answer([(i, some(), maybe(.5, some), maybe(.5, small)) for i in them], picks, vm, [(i, c, number()) for i in ids for c in range(10) if p(.4)], [(i, c, number()) for i in ids for c in (4, 57, 58, 59) if p(.4)])

    out = []
    for _ in range(CASES):
        pool = [r.randrange(1, 14) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 7]))]
        of = [maybe(.35, lambda: r.choice(pool + [20, 21])) for _ in pool]
        ids = sorted({*pool, *(x for x in of if x)}) or [1]
        wants = p(.65)  # requests on which the immersive scorer is likely to run
        video = lambda: maybe(.95, lambda: p(.9)) if wants else maybe(.6, lambda: p(.6))
        posts = [post(i, small(), o, maybe(.12, small), video(), maybe(.7, lambda: r.choice([-1, 0, 1, 1, 1, 2, 4])), maybe(.4, number), maybe(.3, number), number(), maybe(.5, small), *(
            (some(), maybe(.4, some), maybe(.4, small), maybe(.7, small), maybe(.7, small), maybe(.5, small), maybe(.4, small), maybe(.4, number)) if p(.6) else ((), None, None, None, None, None, None, None)), maybe(.25, some))
                 for i, o in zip(pool, of)]
        rows = lambda: [row(i, number(), maybe(.5, number)) for i in ids + [r.choice(ids)] if p(.75)]
        weight = lambda: maybe(.8 if wants else .5, lambda: r.choice([0.0, -0.0, NAN]) if p(.3) else 1.5)
        out.append(request(
            posts, p(.35), p(.2), p(.5), maybe(.8, lambda: [x for x, c in ((KILL, .12), ("override_qf_use_experiment2_fou", .2), ("override_qf_use_experiment1_fou", .2), ("other", .3)) if p(c)]), p(.85), p(.3),
            r.choice([5, -7, 2 ** 40]), r.randrange(1000), 0 if p(.95 if wants else .5) else r.randrange(5), p(.04), p(.04), p(.95), p(.95), maybe(.6, lambda: r.choice([0, 1, 100])), maybe(.6, lambda: p(.6)), maybe(.8, lambda: p(.75)),
            maybe(.6, lambda: p(.5)), maybe(.7, lambda: [r.choice([0, 1, 2, 3, 3, 9, 2 ** 31 - 1, 2 ** 31, 2 ** 32 + 3, 2 ** 64 - 1]) for _ in range(small())]), maybe(.6, lambda: r.choice([0, 3, -1, 2 ** 32, 2 ** 32 + 5, -2 ** 63])),
            maybe(.5, lambda: r.choice(["Experiment1Fou", "Experiment2Fou", "Experiment3Fou", "Unknown"])), maybe(.5, lambda: r.choice(["Experiment1Fou", "Unknown"])), 1 if wants else maybe(.5, lambda: p(.7)), weight(), weight(), maybe(.5, lambda: p(.8)),
            at_once(opt(maybe(.85, lambda: r.choice([1000, 1700000000000, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1])))), at_once([p(.5)]),
            at_once([*seq([seq([small() for _ in range(small())]) for _ in range(r.choice([0, 1, 1, 1, 1, 1, 1, 1, 1, 2]))]), *opt(maybe(.7, lambda: opt(maybe(.7, lambda: seq([small() for _ in range(r.choice([0, 0, 1, 3]))]))))), *opt(maybe(.2, small))]),
            at_once([]), at_once([]), waits(.85), waits(.75), says(ids), says(ids), maybe(.85, rows), gave(rows()) if (d := waits(.8)) == [0] else d))
    return out


S = lambda x: scores(x)
OLD = dict(marks=S(.5), request=5, slot=3)
VIDEOS = dict(posts=[post(1, video=1, media=1, **OLD), post(2, video=1, media=1, **OLD), post(3), post(4, video=1, media=1, immersive=S(.75))], carousel=1, vqv=1.0,
              home=answer([(1, S(.25), None, None), (3, S(.5), None, None), (4, S(.5), None, None)]), video=answer([(i, S(.125), None, None) for i in (1, 2, 4)]))
RANKED = dict(posts=[post(1), post(2)], ranking=1, vm=1, home=answer(vm=(0, [1], [])), decoded=[row(1, 3)], dns=gave([row(1, 4), row(2, 5)]))
LONE = lambda *rows, home=1: request([post(9, of=1)], ranking=1, vm=1, home=answer([(home, S(.5), None, None)], vm=(0, [1], [])), decoded=[row(i, x) for i, x in rows], dns=gave([row(1, 4), row(2, 5)]))
LONE_ASKED = lambda *rows: request([post(9, of=1)], ranking=1, vm=1, home=answer([(1, S(.5), None, None)]), dns=gave([row(i, x) for i, x in rows]))
lone = lambda attached, score: [(9, .5, 77, None, attached, None, score)]
RANKER_ASKED = ("ok", [(1, None, 77, None, 0, None, 4), (2, None, 77, None, 0, None, 5)], "home ranker")
KEPT = [(1, .5, 5, 3, 0, None, None), (2, None, None, None, 0, None, None)]
bare = lambda i, immersive=None: (i, None, None, None, 0, immersive, None)
# The requests of AttachProof/Examples.lean, how they end, what its theorems show of each post, and who is asked: id, `video_open_score`,
# `prediction_request_id`, slot, whether a ranking is attached, the `video_open_score` in `immersive_scores` and `score`.
EXAMPLES = {
    "empty history": (request([post(1, **OLD), post(2)], home=answer([(1, S(.25), None, None)])), "ok", [(1, .25, 77, None, 0, None, None), (2, None, 77, None, 0, None, None)], "home"),
    "rescored, no sequence": (request([post(1, **OLD), post(2)], sequence=0, has=1, rescore=1), "ok", [bare(1), bare(2)], ""),
    "rescored, failure": (request([post(1, **OLD), post(2)], has=1, rescore=1, phoenix=[1]), "ok", KEPT, "home"),
    "lone repost, row of the original": (LONE((1, 3)), "ok", lone(1, 7), "home"),
    "lone repost, own row": (LONE((9, 6)), "ok", lone(1, 6), "home"),
    "lone repost, both rows": (LONE((1, 3), (9, 6)), "ok", lone(1, 6), "home"),
    "lone repost, both rows turned": (LONE((9, 6), (1, 3)), "ok", lone(1, 6), "home"),
    "lone repost, no rows": (LONE(), "ok", lone(1, 7), "home"),
    "lone repost, ranker has the original": (LONE_ASKED((1, 3)), "ok", lone(0, 7), "home ranker"),
    "lone repost, ranker has the repost": (LONE_ASKED((9, 6)), "ok", lone(0, 6), "home ranker"),
    "lone repost, ranker has both": (LONE_ASKED((1, 3), (9, 6)), "ok", lone(0, 6), "home ranker"),
    "lone repost, predictions under its own id": (LONE((9, 6), home=9), "ok", [(9, None, 77, None, 1, None, 6)], "home"),
    "lone post, row of a stranger": (request([post(1)], ranking=1, vm=1, home=answer([(1, S(.5), None, None)], vm=(0, [1], [])), decoded=[row(4, 9)]), "ok", [(1, .5, 77, None, 1, None, 7)], "home"),
    "no sequence": (request([post(1, **OLD), post(2)], sequence=0), "ok", [bare(1), bare(2)], ""),
    "failure": (request([post(1, **OLD), post(2)], phoenix=[1]), "ok", KEPT, "home"),
    "switched off": (request([post(1, **OLD), post(2)], sequence=0, decider=[KILL]), "ok", KEPT, ""),
    "reused scores": (request([post(1, **OLD), post(2)], sequence=0, has=1), "ok", KEPT, ""),
    "reposts": (request([post(1), post(9, of=1), post(2), post(8, of=7)], home=answer([(1, S(.5), None, None), (9, S(.25), None, None), (2, S(.125), None, None)], [(1, .5), (2, .4), (1, .3), (9, .2)])), "ok",
                [(1, .5, 77, 2, 0, None, None), (9, .5, 77, 2, 0, None, None), (2, .125, 77, 1, 0, None, None), (8, None, 77, None, 0, None, None)], "home"),
    "odd numbers": (request([post(1), post(2), post(3)], home=answer([(1, S(0.0), None, None), (2, S(INF), None, None), (3, S(NAN), None, None)])), "ok",
                    [(1, 0.0, 77, None, 0, None, None), (2, INF, 77, None, 0, None, None), (3, NAN, 77, None, 0, None, None)], "home"),
    "no posts": (request([]), "ok", [], "home"),
    "silence": (request([post(1, **OLD), post(2)], phoenix=[2]), "never", [], "home"),
    "no candidate set": (request([post(1, **OLD), post(2)], sets=(0, 0, 0, 0)), "panic", [], ""),
    "videos": (request(**VIDEOS), "ok", [(1, .25, 77, None, 0, .125, None), (2, None, 77, None, 0, None, None), (3, .5, 77, None, 0, None, None), (4, .5, 77, None, 0, .75, None)], "home videos:1"),
    "videos, no sequence": (request(**VIDEOS, sequence=0), "ok", [bare(1), bare(2), bare(3), bare(4, .75)], ""),
    "videos, reused scores": (request(**VIDEOS, has=1), "ok", [(1, .5, 5, 3, 0, .125, None), (2, .5, 5, 3, 0, .125, None), bare(3), bare(4, .75)], "videos:1,2"),
    "videos, second call fails": (request(**VIDEOS, immersive=[1]), "ok", [(1, .25, 77, None, 0, None, None), (2, None, 77, None, 0, None, None), (3, .5, 77, None, 0, None, None), (4, .5, 77, None, 0, .75, None)], "home videos:1"),
    "videos, second call silent": (request(**VIDEOS, immersive=[2]), "never", [], "home videos:1"),
    "attached ranking": (request(**RANKED), "ok", [(1, None, 77, None, 1, None, 3), (2, None, 77, None, 1, None, 7)], "home"),
    "ranked repost": (request(**{**RANKED, "posts": [post(1), post(9, of=1)], "home": answer([(1, S(.5), None, None)], vm=(0, [1], []))}), "ok", [(1, .5, 77, None, 1, None, 3), (9, .5, 77, None, 1, None, 7)], "home"),
    "ranking with an error": (request(**{**RANKED, "home": answer(vm=(1, [1], []))}), *RANKER_ASKED),
    "ranking without bytes": (request(**{**RANKED, "home": answer(vm=(0, [], []))}), *RANKER_ASKED),
    "ranking not decoded": (request(**{**RANKED, "decoded": None}), *RANKER_ASKED),
    "no ranking": (request(**{**RANKED, "home": answer()}), *RANKER_ASKED),
    "ranked, Phoenix fails": (request(**RANKED, phoenix=[1]), "ok", [(1, None, None, None, 0, None, 4), (2, None, None, None, 0, None, 5)], "home ranker"),
}


def split(line):
    """How it ended, the fields of each post, and the calls."""
    left, _, calls = line.partition(" | ")
    how, _, rest = left.partition(" ")
    return how, [c.split("=") for c in rest.split(",") if c], [c for c in calls.split("; ") if c]


def looked(line):
    how, posts, calls = split(line)
    asked = " ".join("home" if not c.split(":")[2].startswith("videos") else ":".join(c.split(":")[2:]) for c in calls if c.startswith("predict:"))
    asked = " ".join(x for x in (asked, "ranker" if any(c.startswith("rank:") for c in calls) else "") if x)
    first = lambda s: None if s == "-" else s.split("/")[0]
    return how, [(int(p[0]), first(p[1]), p[4], p[7], int(p[9] != "-"), first(p[10]), p[11]) for p in posts], asked


def wanted(posts):
    f = lambda x: "-" if x is None else "nan" if x != x else str(fl(x))
    n = lambda x: "-" if x is None else str(x)
    return [(i, f(a), n(b), n(c), d, None if e is None else f(e), f(g)) for i, a, b, c, d, e, g in posts]


def reached(cases, out):
    parts = [split(x) for x in out]
    has = lambda text: sum(any(text in c for c in calls) for _, _, calls in parts)
    first = [c.split(" ") for c in cases]
    changed = lambda k: sum(any(p[k] != "-" for p in posts) for _, posts, _ in parts)
    counts = {"returned": sum(h == "ok" for h, _, _ in parts), "never ended": sum(h == "never" for h, _, _ in parts), "panicked": sum(h == "panic" for h, _, _ in parts), "Phoenix asked": has(":-") + has(":+"),
              "nobody asked": sum(h == "ok" and not c for h, _, c in parts), "only the clock": sum(h == "ok" and c == ["clock"] for h, _, c in parts), "videos asked about": has("videos:"),
              "both answers": sum(h == "ok" and sum(c.startswith("predict") for c in calls) == 2 for h, _, calls in parts), "slots": changed(7), "attached rankings": changed(9), "immersive scores": changed(10),
              "reposts": changed(15), **{f"ranking {w}": has(f"vm:{w}") for w in ("sent", "missing", "error", "received", "decode_error", "used")}, **{f"followed {w}": has(f"followed:{w}") for w in ("empty", "sent", "unknown")},
              "ranker asked": has("rank:"), "NaN": sum("nan" in x for x in out), "three scorers": sum(c[0] == "1" for c in first)}
    need(all(counts.values()), f"never reached: {counts}")
    return counts


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = {n: (up / n).read_bytes().decode() for n in sorted({*FILE_OF.values(), *AROUND, RANKER, COLD, TWICE, REPOSTS})}, texts_of()
    need(not (bad := problems(files, have)), "\n".join(bad))
    unpublished(up)
    edits = edits_of(have)
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, have)} altered copies are noticed. No published file of Phoenix has the code for an attached ranking", flush=True)

    os.environ["LEAN_NUM_THREADS"] = "1"
    cases, examples = requests(), [x[0] for x in EXAMPLES.values()]
    few = cases[:EDIT_CASES] + examples
    with TemporaryDirectory(prefix="prediction-attach-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = pool.submit(stubs, tmp / "lib")
        rust = pool.submit(lambda: build(base.result(), tmp / "published", files))
        # Compiled Rust says first what is left of each pool and which ids come back. The requests with those ids then go the usual way.
        say = lambda exe, lines: RunnerComposition.run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        id_edits = {n: (item, have[item].replace(old, new)) for n, (item, old, new) in ID_EDITS.items()}
        id_programs = {n: pool.submit(build_ids, tmp / f"ids-{n}", {**files, FILE_OF[item]: files[FILE_OF[item]].replace(have[item], text)}) for n, (item, text) in {**id_edits, "published": ("tweetInfo", have["tweetInfo"])}.items()}
        lists = pools()
        flows = {n: say(job.result(), lists) for n, job in id_programs.items()}
        chain = [handoff(x) for x in flows["published"]]
        cases += (more := [c for _, asks, _ in chain for c in asks])
        RunnerComposition.TOP = "AttachProof.Ids"
        RunnerComposition.compile_all(pool, lib)
        texts = "AttachProof/Texts"
        (lib / f"{texts}.lean").write_text((ROOT / f"{texts}.lean").read_text())
        RunnerComposition.run(["lean", "-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true", "-o", f"{texts}.olean", f"{texts}.lean"], lib, LEAN_PATH=str(lib))
        (lib / "Pools.lean").write_text(driver().split("\nnamespace Attach\n")[0] + IDS_DRIVER)
        for name, (item, text) in {**id_edits, **{n: (n, have[n]) for n in ("tweetInfo", "rankCandidate", "rankedCandidates")}}.items():
            (lib / f"{name}.rs").write_text(text)

        def ids_in_lean(name):
            item = id_edits[name][0] if name in id_edits else None
            (lib / f"pools-{name}").write_text("\n".join(f"{x.split('|')[0]}|{line.split(' ')[1]}" for x, line in zip(flows[name], lists)))
            args = [f"{name if n == item else n}.rs" for n in ("tweetInfo", "rankCandidate", "rankedCandidates")]
            return RunnerComposition.run(["lean", "--run", "Pools.lean", f"pools-{name}", *args], lib, LEAN_PATH=str(lib)).splitlines()
        ids_of = {n: pool.submit(ids_in_lean, n) for n in flows}
        (lib / "Driver.lean").write_text(driver())
        (lib / "few").write_text("\n".join(few))
        parts = [cases[k::WORKERS] + (examples if k == 0 else []) for k in range(WORKERS)]
        for k, part in enumerate(parts):
            (lib / f"cases{k}").write_text("\n".join(part))
        for name, (item, text) in {**edits, "same": ("phoenixScore", have["phoenixScore"])}.items():
            (lib / f"{name}.rs").write_text(text)
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}") for k in range(WORKERS)]
        follow = {n: pool.submit(lean, "few", f"{item}={n}.rs") for n, (item, _) in {**edits, "same": ("phoenixScore", "")}.items()}
        swapped = {n: pool.submit(build, base.result(), tmp / f"edit-{n}", {**files, FILE_OF[item]: files[FILE_OF[item]].replace(have[item], text)}) for n, (item, text) in edits.items()}
        forged = [pool.submit(replay_forged, lib, "phoenixScore", text, ok) for text, ok in ((have["phoenixScore"], True), (edits["resetOnError"][1], False))]
        small = pool.submit(forms, tmp, lib)
        for name, got in flows.items():
            RunnerComposition.agree(f"ids, {name}", lists, got, ids_of[name].result())
            need(name == "published" or got != flows["published"], f"{name}: compiled Rust does not change")
        before = [[tuple(map(int, line.split(" ")[k:k + 3])) for k in range(2, len(line.split(" ")), 3)] for line in lists]
        for was, x, (posts, _, _) in zip(before, flows["published"], chain):
            seen, once, first = set(), [], {}
            once = [p for p in was if not (p[0] in seen or seen.add(p[0]))]
            for p in once:
                first.setdefault(p[2] or p[0], p)
            need(posts == list(first.values()), f"the filters leave {posts} of {was}")
            need([int(y.split(":")[0]) for y in x.split("|")[3].split(",") if y] == [p[0] for p in posts], f"other rows than posts: {x}")
        alone = sum(len(posts) == 1 and posts[0][2] > 0 for posts, _, _ in chain)
        print(f"ok    {len(lists)} lists go through both filters of repeated posts, and no two posts with one original are left. {alone} times one repost is all. The ids sent to Phoenix and to the ranker, and those of the published "
              f"ranker's rows, are the same in Lean. {len(ID_EDITS)} edits change them, and Lean follows: " + ", ".join(ID_EDITS), flush=True)

        ask = lambda exe, lines: RunnerComposition.run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        real = [ask(rust.result(), part) for part in parts]
        for k, part in enumerate(parts):
            RunnerComposition.agree("published", part, real[k], jobs[k].result())
        whole = dict(zip([c for part in parts for c in part], [x for part in real for x in part]))
        out = [whole[c] for c in cases]
        print(f"ok    {len(cases)} requests end the same way, with the same posts and calls, in compiled Rust and in Lean. Reached: " + ", ".join(f"{n} {c}" for n, c in reached(cases, out).items()), flush=True)
        fell = 0
        for posts, asks, wants in chain:
            for k, (c, want) in enumerate(zip(asks, wants)):
                got = [p[11] for p in split(whole[c])[1]]
                need(got == [str(fl(x)) for x in want], f"{posts}: ranking {k} gives the scores {got}, not {want}")
                fell += k == 2 and 7.0 in want
        print(f"ok    {len(more)} of these have the posts and ids of the lists. With the rows of the published ranker, attached or not, every post has its own row. With rows for the ids that Phoenix got, {fell} lists have a repost with its local score", flush=True)
        for name, (line, how, posts, asked) in EXAMPLES.items():
            need(looked(whole[line]) == (how, wanted(posts), asked), f"{name}: Rust gives {looked(whole[line])} and the theorem {how} {wanted(posts)} {asked}")
        print(f"ok    {len(EXAMPLES)} requests of AttachProof/Examples.lean give the posts of the theorems in compiled Rust: " + ", ".join(EXAMPLES), flush=True)

        changed = {}
        RunnerComposition.agree("the published text, given as an edit", few, [whole[c] for c in few], follow["same"].result())
        for name in edits:
            got = ask(swapped[name].result(), few)
            changed[name] = sum(whole[c] != x for c, x in zip(few, got))
            need(changed[name], f"{name}: compiled Rust does not change")
            RunnerComposition.agree(name, few, got, follow[name].result())
        print(f"ok    {len(edits)} edits of the texts change answers of compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in changed.items()) + f" of {len(few)}", flush=True)
        print(f"ok    {small.result()} calls of {len(FORMS)} small functions give the same in Rust and in Lean, and Lean is stuck on {len(OUTSIDE)} forms outside the fragment: " + ", ".join(OUTSIDE))
        for job in forged:
            job.result()
        print("ok    the kernel accepts that the published `PhoenixScorer::score` parses to the tree, and rejects a forged proof about an altered one")
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
