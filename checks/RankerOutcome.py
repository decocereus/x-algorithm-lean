#!/usr/bin/env python3
"""Check RankerOutcome.lean and OutcomeProof/ against an upstream checkout.

    python3 -B checks/RankerOutcome.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte. What they take from the text around them must hold: which functions are
   async, that nothing else in vm_ranker.rs implements `Scorer`, that no scorer replaces `run` or `update_all`, and what `RequestShape` and
   `ScoredPostsQuery` do in the parsed helpers. Each of a list of altered copies must be noticed. The texts of OutcomeProof/Edited.lean must be
   upstream with one edit each.
2. Upstream's vm_ranker.rs, author_cold_start.rs, param.rs and candidate-pipeline/scorer.rs are compiled without edits, with stand-ins for the
   crates and files around them. For random requests the program runs `enable`, `Scorer::run` and `update_all`. The ranker, xDS, Phoenix, topics
   and labels may answer, fail, panic or never answer. Lean runs the parsed texts on the same requests. How it ended, all fields of the posts,
   the outside calls with their arguments and their order, and the clock readings and draws must agree.
3. The same for a made-up scorer whose list is too short, too long or has errors.
4. The requests of OutcomeProof/Examples.lean go through the same programs and give the posts of the theorems.
5. The same with edits of the texts. Compiled Rust must change, and Lean must follow it.
6. Texts outside the fragment have no tree, and a forged proof that an altered text parses to the published tree must fail when the kernel
   replays it.

It does not compile the proofs. VerifyAll.py compiles them and reads their axioms. Needs lean, leanchecker and rustc on PATH, and the Python
standard library. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import struct
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ColdStartSelection import CRATES as COLD_CRATES, SWITCHES, between
from Reranking import READER
import ReplyContext
import RunnerComposition
import StageRunner

ROOT = Path(__file__).resolve().parent.parent
MINE, EDITED = "OutcomeProof/Source.lean", "OutcomeProof/Edited.lean"
HOME = "home-mixer/scorers/"
RANKER, REQUEST = HOME + "vm_ranker.rs", HOME + "vm_ranker_request.rs"
SCORER, QUERY, PARAMS, COLD = "candidate-pipeline/scorer.rs", "home-mixer/models/query.rs", "home-mixer/params/param.rs", HOME + "author_cold_start.rs"
OTHERS = {"phoenixUpdate": "phoenix_scorer.rs", "immersiveUpdate": "immersive_video_scorer.rs", "decodeUpdate": "page_decode_rerank_scorer.rs",
          "exploreUpdate": "page_rl_exploration_scorer.rs"}
KNOBS = ["EnableRanking", "EnableRankerVmRank", "EnableCachedCritic", "PageDecodeEta", "PageDecodePriorTau", "VMRankerEnableFallback", "VMRankerClusterId",
         "PhoenixExperimentOverrides", "EnablePageDecodeRerank", "EnablePageRlExploration"]
lower = lambda n: "vm" + n[2:] if n.startswith("VM") else n[0].lower() + n[1:]
# Lean name, upstream file, start of the item
ITEMS = [
    ("score", RANKER, "    async fn score("), ("update", RANKER, "    fn update("), ("enable", RANKER, "    fn enable("), ("rank", RANKER, "    async fn rank("),
    ("critic", RANKER, "    async fn rank_with_cached_critic("), ("localScores", RANKER, "    fn local_scores("), ("slates", RANKER, "fn slate_contexts("),
    ("reuses", QUERY, "    pub fn reuses_cached_scores("), ("sendsTopics", REQUEST, "    pub(crate) fn sends_post_topics("),
    ("sendsHistory", REQUEST, "    pub(crate) fn sends_dpp_history("), ("sendsLabels", REQUEST, "    pub(crate) fn sends_engagement_ineligible("),
    ("scorerRun", SCORER, "    async fn run("), ("updateAll", SCORER, "    fn update_all("),
    *((n, HOME + f, "    fn update(") for n, f in OTHERS.items()), *((lower(n), PARAMS, f"param! {n}") for n in KNOBS)]
FILE_OF = {n: f for n, f, _ in ITEMS}
# Text around the items that the evaluator takes as given.
AROUND = {
    RANKER: ["#[async_trait]\nimpl Scorer<ScoredPostsQuery, PostCandidate> for VMRanker {", "use tonic::async_trait;", "use xai_candidate_pipeline::scorer::Scorer;",
             "    pub client: Arc<dyn VMRankerClient>,", "    pub xds_client: Option<Arc<dyn VMRankerClient>>,", "    pub phoenix_dispatch: Option<PredictionDispatch>,",
             "use rustc_hash::{FxHashMap, FxHashSet};", "struct LocalScores {\n    weighted: Vec<f64>,\n    cold_start: ColdStartOutcome,\n}",
             "    async fn candidate_topics(", "    async fn post_labels(", "fn has_recent_served_response(query: &ScoredPostsQuery) -> bool {",
             "fn record_request(cluster: &VMRankerCluster) {", "fn record_fallback(reason: &str, candidate_count: usize) {", "fn record_dpp_history_stale_cached() {"],
    SCORER: ["use tonic::async_trait;", "    async fn score(&self, query: &Q, candidates: &[C]) -> Vec<Result<C, String>>;", "    fn update(&self, candidate: &mut C, scored: C);"],
    REQUEST: ["    post_topics: bool,", "    dpp_history: bool,", "    engagement_ineligible: bool,", "    pub(crate) fn from_query(query: &ScoredPostsQuery) -> Self {"],
    # The value model is given the request and one post, never a list.
    HOME + "value_model.rs": ["pub(crate) fn weights_for(query: &ScoredPostsQuery) -> ValueModelWeights {",
                              "pub(crate) fn weighted_score(\n    query: &ScoredPostsQuery,\n    weights: &ValueModelWeights,\n    candidate: &PostCandidate,\n) -> f64 {"],
    # These are for notes/RankerOutcome.md only. No theorem uses them: waits on xDS end, an attached reply needs its switch and is not cached, and
    # the first filter drops repeated ids.
    "home-mixer/clients/vm_ranker_client.rs": ["pub const TIMEOUT_MS: u64 = 400;", "const XDS_SEND_TIMEOUT: Duration = Duration::from_millis(TIMEOUT_MS + 1300);",
                                               "match tokio::time::timeout(XDS_SEND_TIMEOUT, client.rank(grpc_request)).await {"],
    "home-mixer/models/candidate.rs": ["    #[serde(skip)]\n    pub ranker_vm_rank: Option<Arc<RankerVmRank>>,"],
    HOME + "phoenix_scorer.rs": ["            .get(EnableRankerVmRank)\n            .then(|| ranked_by_ranker(&predictions))\n            .flatten();"],
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs": ["let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![\n            Box::new(DropDuplicatesFilter),"],
    "home-mixer/filters/drop_duplicates_filter.rs": ["        deduplicate(candidates, |candidate| candidate.tweet_id)"],
}
# Edits that are only in this script: item, old, new. Those of OutcomeProof/Edited.lean are found by comparing.
EDITS = {
    "anyLength": ("scorerRun", "scored.len() == expected_len", "true"),
    "noLift": ("score", "cold_start_lift_to_rank: local.cold_start.lift_to_rank(i),", "cold_start_lift_to_rank: None,"),
    "criticRarely": ("score", "query.params.get(PageDecodeEta) > 0.0", "query.params.get(PageDecodeEta) > 1.0"),
    "keepHeads": ("update", "        candidate.top_heads = scored.top_heads;\n", ""),
}
# Rust that the parser must not read: name, text, and the same function without that form, which it must read. `OutcomeProof.eval` would give a
# wrong value for all but the last two. It keeps a `&mut` place under one name, and keeps what a closure or a guard binds to itself.
REFUSED = {
    "an `else` after `if let`": ("fn f(x: Option<u64>) -> u64 {\n    if let Some(y) = x {\n        1\n    } else {\n        0\n    }\n}", "let Some(y) = x", "x.is_some()"),
    "a closure that changes a variable": ("fn f(xs: Vec<u64>) -> u64 {\n    let mut n = 0;\n    let ys = xs.iter().map(|x| {\n        n += 1;\n        x\n    });\n    n\n}", "        n += 1;\n", ""),
    "a second name for a `&mut` parameter": ("fn f(&self, a: &mut P, b: P) {\n    let c = a;\n    c.score = b.score;\n}", "    let c = a;\n    c.score", "    a.score"),
    "a match that renames a `&mut` parameter": ("fn f(&self, a: &mut P, b: P) {\n    match a {\n        c => {\n            c.score = b.score;\n        }\n    }\n}", "match a {\n        c => {\n            c.score", "match b.score {\n        c => {\n            a.score"),
    "a second name in a loop over `iter_mut`": ("fn f(cs: &mut [P], bs: Vec<P>) {\n    for (a, b) in cs.iter_mut().zip(bs) {\n        let c = a;\n        c.score = b.score;\n    }\n}", "        let c = a;\n        c.score", "        a.score"),
    "`update` inside a closure": ("fn f(&self, a: &mut P, bs: Vec<P>) {\n    let ys = bs.iter().map(|b| {\n        self.update(a, b);\n        b\n    });\n}", "        self.update(a, b);\n", ""),
    "a match guard that binds a name": ("fn f(x: Option<u64>, y: u64) -> u64 {\n    match x {\n        Some(z) if let Some(y) = x => y,\n        _ => 0,\n    }\n}", "let Some(y) = x =>", "z > y =>"),
    "`loop`": ("fn f(x: u64) -> u64 {\n    loop {\n        break x;\n    }\n}", "    loop {\n        break x;\n    }\n", "    x\n"),
    "`unsafe`": ("fn f(x: u64) -> u64 {\n    unsafe { x }\n}", "unsafe { x }", "x"),
}
CASES, EDIT_CASES, WORKERS = 900, 160, 4
fail, need = RunnerComposition.fail, RunnerComposition.need


# --- Source text ------------------------------------------------------------------

def grab(text, start):
    if start.startswith("param! "):
        found = re.findall(rf"^param!\(\s*{start[7:]},.*?\);", text, re.M | re.S)
        return found[0] if len(found) == 1 else None
    i = ("\n" + text).find("\n" + start)
    if i < 0 or ("\n" + text).count("\n" + start) != 1:
        return None
    close = "\n" + " " * (len(start) - len(start.lstrip())) + "}\n"
    return text[i:text.index(close, i) + len(close) - 1]


def problems(files, have):
    bad = [] if list(have) == [n for n, _, _ in ITEMS] else [f"{MINE} holds {list(have)}"]
    bad += [f"{n} differs from {f}" for n, f, start in ITEMS if grab(files[f], start) != have.get(n)]
    bad += [f"{f}: {part!r} is not there once" for f, parts in AROUND.items() for part in parts if files[f].count(part) != 1]
    for f, text in files.items():
        text = ReplyContext.untested(text)
        for m in re.finditer(r"^impl Scorer<.*?> for (\w+) \{\n(.*?)^\}", text, re.M | re.S):
            bad += [f"{f}: {m[1]} has its own {name}" for name in re.findall(r"^    (?:async )?fn (\w+)", m[2], re.M) if name in ("run", "update_all")]
    return bad


def altered(files, have):
    copies = [(f, "\n" + start, "\n" + start.replace("fn ", "fn  ")) for _, f, start in ITEMS if "fn " in start]
    copies += [(f, part, part[:-2] + "~" + part[-1]) for f, parts in AROUND.items() for part in parts]
    copies += [(FILE_OF[n], have[n], have[n][:len(have[n]) // 2] + "~" + have[n][len(have[n]) // 2 + 1:]) for n, _, _ in ITEMS]
    head = "impl Scorer<ScoredPostsQuery, PostCandidate> for PhoenixScorer {\n"
    copies += [(HOME + "phoenix_scorer.rs", head, head + "    fn update_all(&self, c: &mut [PostCandidate], _: Vec<Result<PostCandidate, String>>) {}\n")]
    for f, old, new in copies:
        need(files[f].count(old) == 1, f"{f}: {old[:60]!r} occurs {files[f].count(old)} times")
        need(problems({**files, f: files[f].replace(old, new)}, have), f"nothing notices {new[:80]!r} in {f}")
    return len(copies)


def edits_of(have):
    """name: (item, whole text), for the edits here and in OutcomeProof/Edited.lean. Those must be one replacement of a few lines."""
    out = {}
    for name, (item, old, new) in EDITS.items():
        need(have[item].count(old) == 1, f"{name}: {old!r} occurs {have[item].count(old)} times")
        out[name] = (item, have[item].replace(old, new))
    for name, text in ReplyContext.items_of(EDITED).items():
        same = lambda a, b: next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        near = lambda b: len(text) + len(b) - 2 * (k := same(text, b)) - 2 * min(same(text[::-1], b[::-1]), min(len(text), len(b)) - k)
        item = min(have, key=lambda n: near(have[n]))
        need(0 < near(have[item]) < 200, f"OutcomeProof.Edited.{name} is not upstream with one small edit")
        out[name] = (item, text)
    return out


# --- Rust ---------------------------------------------------------------------------

MAIN = r"""#![allow(warnings)]
extern crate self as prost; extern crate self as rustc_hash; extern crate self as tokio; extern crate self as tonic; extern crate self as tracing;
extern crate self as xai_candidate_pipeline; extern crate self as xai_recsys_proto; extern crate self as xai_safety_label_store_client;
extern crate self as xai_stats_macro; extern crate self as xai_stats_receiver; extern crate self as xai_vm_ranker_proto;
use std::{cell::RefCell, collections::HashMap, future::Future, pin::Pin, sync::Arc};
pub use identity::{async_trait, instrument, receive_stats};
pub type FxHashMap<K, V> = HashMap<K, V>; pub type FxHashSet<K> = std::collections::HashSet<K>;
#[macro_export] macro_rules! warn { ($($t:tt)*) => {{}} }
/// Both blocks are polled once, the first one first. A block that is not ready then never is.
#[macro_export] macro_rules! join { ($a:expr, $b:expr) => {{ let (mut a, mut b) = (std::pin::pin!($a), std::pin::pin!($b));
    let (x, y) = std::future::poll_fn(|cx| std::task::Poll::Ready((a.as_mut().poll(cx), b.as_mut().poll(cx)))).await;
    match (x, y) { (std::task::Poll::Ready(x), std::task::Poll::Ready(y)) => (x, y), _ => std::future::pending().await } }} }
pub trait Message: Sized { fn decode(b: &[u8]) -> Result<Self, ()> { Err(()) } fn encode_to_vec(&self) -> Vec<u8> { vec![] } }
pub mod bytes { #[derive(Clone, Default, Debug)] pub struct Bytes(pub Vec<u8>); impl std::ops::Deref for Bytes { type Target = [u8]; fn deref(&self) -> &[u8] { &self.0 } }
    impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } } impl From<Vec<u8>> for Bytes { fn from(x: Vec<u8>) -> Self { Self(x) } } }
use bytes::Bytes;

pub const SPAN_LEVEL: u8 = 0;
pub mod scorer;
pub mod params;
pub mod candidate_pipeline { #[derive(Clone, Copy)] pub enum PipelineStage { Scorer }
    pub trait PipelineQuery: Send + Sync {} impl<T: Send + Sync> PipelineQuery for T {} pub trait PipelineCandidate: Clone + Send + Sync {} impl<T: Clone + Send + Sync> PipelineCandidate for T {} }
pub mod pipeline_summary { pub struct ComponentStats; impl ComponentStats {
    pub fn begin(_: crate::candidate_pipeline::PipelineStage, _: &str, _: &str) -> Self { Self } pub fn finish_with_results<T>(self, _: &[T]) {} } }

/// What the case says about the outside, and what has left.
#[derive(Default)] pub struct Now { log: Vec<String>, xds: Reply<Vec<RankedCandidate>>, dns: Reply<Vec<RankedCandidate>>, phoenix: Reply<Option<VmRankResult>>, decoded: Option<Vec<RankedCandidate>>,
    topics: Reply<HashMap<u64, u64>>, labels: Reply<HashMap<u64, scorers::vm_ranker_engagement_labels::PostLabels>>, shape: [bool; 3], gate: bool, multiplicative: bool }
thread_local! { static NOW: RefCell<Now> = RefCell::default(); }
fn now<T>(f: impl FnOnce(&mut Now) -> T) -> T { NOW.with(|n| f(&mut n.borrow_mut())) }
fn log(s: String) { now(|n| n.log.push(s)) }
#[derive(Clone, Default)] pub enum Reply<T> { Gave(T), #[default] Failed, Silent, Panics }
async fn answer<T>(r: Reply<T>) -> Result<T, String> { match r { Reply::Gave(x) => Ok(x), Reply::Failed => Err("scripted".into()), Reply::Panics => panic!(), Reply::Silent => std::future::pending().await } }

pub struct R; impl R { pub fn incr(&self, name: &str, tags: &[(&str, &str)], n: u64) { let tag = tags.first().map_or("", |t| t.1); match name {
    "VMRanker.request" => log(format!("request:{tag}")), "VMRanker.dpp_history_stale_cached" => log("stale".into()), "VMRanker.local_score_fallback" => log(format!("fallback:{tag}:{n}")), _ => {} } } }
pub fn global_stats_receiver() -> Option<R> { Some(R) }
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct VideoQuality(pub u8); impl VideoQuality { pub fn union(self, o: Self) -> Self { Self(self.0 | o.0) } }
pub mod component_library { pub mod clients { pub trait StratoClient {} } pub mod utils {
    pub fn duration_since_creation_opt(id: u64) -> Option<std::time::Duration> { let t = script::tick(); script::with(|s| s.ages.get(&id).map(|&ns| std::time::Duration::from_nanos(ns + t * 977))) } } }
pub trait TweetSafetyLabelClient: Send + Sync {} struct Nobody; impl component_library::clients::StratoClient for Nobody {} impl TweetSafetyLabelClient for Nobody {}
pub mod experiment { #[derive(Clone, Debug)] pub struct PostTopics(pub u64); }
#[derive(Clone, Default)] pub struct RankRequest(String); impl Message for RankRequest { fn encode_to_vec(&self) -> Vec<u8> { self.0.clone().into_bytes() } }
#[derive(Clone, Default, Debug)] pub struct RankResponse { pub candidates: Vec<RankedCandidate> }
impl Message for RankResponse { fn decode(_: &[u8]) -> Result<Self, ()> { now(|n| n.decoded.clone()).map(|candidates| Self { candidates }).ok_or(()) } }
#[derive(Clone, Default, Debug)] pub struct HeadContribution { pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Default, Debug)] pub struct RankedCandidate { pub tweet_id: u64, pub score: f64, pub weighted_score: Option<f64>, pub top_heads: Vec<HeadContribution> }
#[derive(Clone, Default)] pub struct VmRankResult { pub error: String, pub rank_response: Bytes }
#[derive(Clone, Default)] pub struct ClientContext { pub app_id: i64, pub other: u8 }
#[derive(Clone, Default)] pub struct VmRankSpec { pub vm_ranker_host: String, pub eta: f32, pub prior_tau: f32, pub cache_top_k: u32, pub cached_critic_blob: Bytes, pub cached_rank_request: Bytes }
#[derive(Clone, Default)] pub struct PredictNextActionsRequest { pub metadata: String, pub columnar_sequences: Vec<Bytes>, pub client_context: Option<ClientContext>, pub page_decode: Option<u64>,
    pub vm_rank: Option<VmRankSpec>, pub experiment_overrides: HashMap<String, String>, pub other: u8 }
pub struct Predictions(Option<VmRankResult>); impl Predictions { pub fn vm_rank_result(&self) -> Option<&VmRankResult> { self.0.as_ref() } }

pub mod clients { pub mod vm_ranker_client { use crate::*;
    #[derive(Clone, Copy, Debug)] pub enum VMRankerCluster { Experiment1, Other }
    impl VMRankerCluster { pub fn parse(s: &str) -> Self { if s == "Experiment1" { Self::Experiment1 } else { Self::Other } } pub fn gate_name(&self) -> String { format!("gate-{self:?}") }
        pub fn host(&self) -> &'static str { match self { Self::Experiment1 => "host-Experiment1", _ => "host-Other" } } }
    pub trait VMRankerClient: Send + Sync { fn rank(&self, c: VMRankerCluster, r: RankRequest) -> Pin<Box<dyn Future<Output = Result<RankResponse, String>>>>; }
    pub struct Client(pub bool);
    impl VMRankerClient for Client { fn rank(&self, c: VMRankerCluster, r: RankRequest) -> Pin<Box<dyn Future<Output = Result<RankResponse, String>>>> { let xds = self.0; Box::pin(async move {
        log(format!("rank:{}:{c:?}:{}", if xds { "xds" } else { "dns" }, r.0)); let reply = now(|n| if xds { n.xds.clone() } else { n.dns.clone() });
        answer(reply).await.map(|candidates| RankResponse { candidates }) }) } } } }
pub mod util { pub fn short_type_name(x: &'static str) -> &'static str { x }
    pub mod xds { pub fn use_xds_for_vm_ranker_cluster(_: &crate::models::query::ScoredPostsQuery, g: &str) -> bool { crate::log(format!("gate:{g}")); crate::now(|n| n.gate) } }
    pub mod phoenix_request { pub fn parse_experiment_overrides(s: &str) -> std::collections::HashMap<String, String> { s.split(',').filter(|x| !x.is_empty()).map(|x| (x.to_string(), String::new())).collect() } }
    pub mod post_annotations { use crate::*; pub async fn fetch_post_topics(_: &(dyn component_library::clients::StratoClient + Send + Sync), _: &[u64], _: std::time::Duration) -> Option<HashMap<u64, experiment::PostTopics>> {
        log("topics".into()); let r = now(|n| n.topics.clone()); answer(r).await.ok().map(|m| m.into_iter().map(|(k, v)| (k, experiment::PostTopics(v))).collect()) } }
    pub mod egress { use crate::*; pub struct PredictionDispatch; impl PredictionDispatch {
        pub async fn predict(&self, _: &models::query::ScoredPostsQuery, c: String, r: PredictNextActionsRequest) -> Result<Predictions, String> {
            let v = r.vm_rank.unwrap(); let text = |b: &Bytes| String::from_utf8(b.0.clone()).unwrap();
            log(format!("predict:{c}:{}:{}:{}:{}:{}:{}:{}:{:?}:{}:{}:{}", r.metadata, r.columnar_sequences.len(), r.client_context.unwrap().app_id, r.page_decode.unwrap(), v.vm_ranker_host, v.eta.to_bits(), v.prior_tau.to_bits(),
                v.cached_critic_blob.0, text(&v.cached_rank_request), r.experiment_overrides.len(), v.cache_top_k));
            let r = now(|n| n.phoenix.clone()); answer(r).await.map(Predictions) } } } }
pub mod side_effects { pub mod redis_post_candidate_cache_side_effect { pub const REDIS_TTL_SECONDS: u64 = 180; } }
pub mod scorers { use crate::{models::{candidate::PostCandidate, query::ScoredPostsQuery}, *};
    pub mod author_cold_start; pub mod vm_ranker;
    pub mod page_decode_rerank_scorer { pub fn page_decode_params(q: &super::ScoredPostsQuery) -> u64 { q.request_id + 1 } }
    pub mod phoenix_scorer { pub fn record_ranker_vm_rank(s: &str) { crate::log(format!("vm:{s}")) } pub struct PhoenixScorer; impl PhoenixScorer { pub fn resolve_cluster(_: &super::ScoredPostsQuery) -> String { "phx".into() } } }
    pub mod value_model { pub struct Weights { pub multiplicative: bool } pub fn weights_for(_: &super::ScoredPostsQuery) -> Weights { Weights { multiplicative: crate::now(|n| n.multiplicative) } }
        pub fn weighted_score(_: &super::ScoredPostsQuery, _: &Weights, c: &super::PostCandidate) -> f64 { c.value } }
    pub mod vm_ranker_engagement_labels { use crate::*; #[derive(Clone, Copy, Default, Debug)] pub struct PostLabels { pub negative_sentiment: bool, pub video_quality: VideoQuality }
        impl PostLabels { pub fn with_video_quality_of(self, o: Self) -> Self { Self { video_quality: self.video_quality.union(o.video_quality), ..self } } }
        pub async fn fetch_post_labels(_: &dyn TweetSafetyLabelClient, _: Vec<u64>) -> HashMap<u64, PostLabels> { log("labels".into()); let r = now(|n| n.labels.clone()); answer(r).await.unwrap_or_default() } }
    pub mod vm_ranker_request { use super::*; pub(crate) struct RequestShape { post_topics: bool, dpp_history: bool, engagement_ineligible: bool }
        impl RequestShape { pub(crate) fn from_query(_: &ScoredPostsQuery) -> Self { let [post_topics, dpp_history, engagement_ineligible] = now(|n| n.shape); Self { post_topics, dpp_history, engagement_ineligible } }
@SENDS@
            pub(crate) fn build(&self, q: &ScoredPostsQuery, cs: &[PostCandidate], out: &[PostCandidate], topics: &[Option<experiment::PostTopics>], labels: &[vm_ranker_engagement_labels::PostLabels]) -> RankRequest {
                let topics: Vec<String> = topics.iter().map(|t| t.as_ref().map_or("-".into(), |t| t.0.to_string())).collect(); let labels: Vec<String> = labels.iter().map(|l| format!("{}{}", l.negative_sentiment as u8, l.video_quality.0)).collect();
                let ids: Vec<String> = cs.iter().map(|c| c.tweet_id.to_string()).collect(); let r = format!("{}/{}/{}/{}/{}", q.request_id, ids.join(","), out.iter().map(show).collect::<Vec<_>>().join(","), topics.join(","), labels.join(","));
                log(format!("build:{r}")); RankRequest(r) } } } }
pub mod models {
    pub mod candidate { #[derive(Clone, Copy, Debug)] pub struct SlateContext(pub u64); #[derive(Clone, Debug)] pub struct RankerVmRank { pub response: crate::RankResponse }
        #[derive(Clone, Default, Debug)] pub struct ContentMedia { pub source_post_ids: Vec<u64> }
        #[derive(Clone, Default, Debug)] pub struct PostCandidate { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub author_followers_count: Option<i32>,
            pub view_count_on_home: Option<u64>, pub fav_count: Option<i64>, pub language_code: Option<String>, pub served_type: Option<i32>, pub weighted_score: Option<f64>, pub score: Option<f64>, pub cold_start_lift_to_rank: Option<u32>,
            pub negative_sentiment: bool, pub video_quality: crate::VideoQuality, pub slate_context: Option<Box<SlateContext>>, pub served_slate_context: Option<Box<SlateContext>>, pub top_heads: Vec<(String, f64, f64)>,
            pub ranker_vm_rank: Option<std::sync::Arc<RankerVmRank>>, pub content_media: Option<ContentMedia>, pub value: f64 } }
    pub mod query { #[derive(Clone, Default)] pub struct Served { pub served_time_ms: Option<i64> }
        #[derive(Clone, Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub understood_languages: Option<Vec<String>>, pub topic_ids: Vec<i64>, pub in_network_only: bool, pub has_cached_posts: bool,
            pub rescore_cached_posts: bool, pub cached_critic_blob: Option<crate::bytes::Bytes>, pub columnar_scoring_sequence: Option<crate::bytes::Bytes>, pub request_id: u64, pub client_app_id: i32, pub request_time_ms: i64, pub served_history: Vec<Served> }
        impl ScoredPostsQuery {
@QUERY@
        } } }
use models::{candidate::*, query::*}; use scorer::Scorer; use xai_feature_switches::Param; use params::*;
@READER@
fn bits(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn o<T>(x: Option<T>, f: impl FnOnce(T) -> String) -> String { x.map_or("-".into(), f) }
fn show(c: &PostCandidate) -> String { format!("{}={}={}={}={}{}={}={}", c.tweet_id, o(c.score, bits), o(c.weighted_score, bits), o(c.cold_start_lift_to_rank, |x| x.to_string()), c.negative_sentiment as u8, c.video_quality.0,
    o(c.slate_context.as_ref(), |x| x.0.to_string()), c.top_heads.iter().map(|h| format!("{}+{}+{}", h.0, bits(h.1), bits(h.2))).collect::<Vec<_>>().join("&")) }
fn rows(r: &mut Read) -> Vec<RankedCandidate> { r.list(|r| RankedCandidate { tweet_id: r.n(), score: r.f(), weighted_score: r.opt(Read::f), top_heads: r.list(|r| HeadContribution { head: r.s().into(), contribution: r.f(), share: r.f() }) }) }
fn reply<T>(r: &mut Read, f: impl FnOnce(&mut Read) -> T) -> Reply<T> { match r.n() { 0 => Reply::Gave(f(r)), 1 => Reply::Failed, 2 => Reply::Silent, _ => Reply::Panics } }
fn blob(r: &mut Read) -> Bytes { Bytes(r.list(|r| r.n() as u8)) }
fn post(r: &mut Read) -> PostCandidate { let (tweet_id, author_id, age) = (r.n(), r.n(), r.opt(Read::n)); if let Some(a) = age { script::with(|s| s.ages.insert(tweet_id, a)); }
    PostCandidate { tweet_id, author_id, author_followers_count: r.opt(|r| r.i() as i32), view_count_on_home: r.opt(Read::n), weighted_score: r.opt(Read::f), score: r.opt(Read::f), value: r.f(), negative_sentiment: r.b(),
        video_quality: VideoQuality(r.n() as u8), slate_context: r.opt(|r| Box::new(SlateContext(r.n()))), served_slate_context: r.opt(|r| Box::new(SlateContext(r.n()))),
        ranker_vm_rank: r.opt(|r| Arc::new(RankerVmRank { response: RankResponse { candidates: rows(r) } })), ..Default::default() } }
fn set<P: Param>(q: &mut ScoredPostsQuery, _: P, v: Option<String>) { if let Some(v) = v { q.params.0.insert(P::KEY.to_string(), v); } }
/// One poll is enough: all that is not ready then never is.
fn stage<S: Scorer<ScoredPostsQuery, PostCandidate>>(s: &S, q: &ScoredPostsQuery, mut cs: Vec<PostCandidate>) -> String {
    let how = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let f = std::pin::pin!(s.run(q, &cs, candidate_pipeline::PipelineStage::Scorer)); let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
        match { let mut f = f; f.as_mut().poll(&mut cx) } { std::task::Poll::Ready(x) => Some(x), _ => None } }));
    match how { Ok(Some(x)) => { s.update_all(&mut cs, x); format!("ok [{}]", cs.iter().map(show).collect::<Vec<_>>().join(",")) } Ok(None) => "never".into(), Err(_) => "panic".into() } }
struct Other(std::sync::Mutex<Vec<Result<PostCandidate, String>>>, scorers::vm_ranker::VMRanker);
impl Scorer<ScoredPostsQuery, PostCandidate> for Other { async fn score(&self, _: &ScoredPostsQuery, _: &[PostCandidate]) -> Vec<Result<PostCandidate, String>> { std::mem::take(&mut *self.0.lock().unwrap()) }
    fn update(&self, c: &mut PostCandidate, s: PostCandidate) { self.1.update(c, s) } }
fn case(r: &mut Read) -> String {
    use clients::vm_ranker_client::Client;
    let made = r.n() == 1; let (xds, phoenix) = (r.b(), r.b()); let fl = |r: &mut Read| format!("{:?}", r.f()); let b = |r: &mut Read| r.b().to_string(); let n = |r: &mut Read| r.n().to_string();
    let mut q = ScoredPostsQuery { has_cached_posts: r.b(), rescore_cached_posts: r.b(), cached_critic_blob: r.opt(blob), columnar_scoring_sequence: r.opt(blob), request_id: r.n(), client_app_id: r.i() as i32, request_time_ms: 1_000_000_000, ..Default::default() };
    let cutoff = q.request_time_ms - 180_000; q.served_history = vec![Served { served_time_ms: None }, Served { served_time_ms: Some(cutoff + r.b() as i64) }];
    set(&mut q, EnableRanking, r.opt(b)); set(&mut q, EnableRankerVmRank, r.opt(b)); set(&mut q, EnableCachedCritic, r.opt(b)); set(&mut q, VMRankerEnableFallback, r.opt(b)); set(&mut q, PageDecodeEta, r.opt(fl)); set(&mut q, PageDecodePriorTau, r.opt(fl));
    set(&mut q, VMRankerClusterId, r.opt(|r| r.s().into())); set(&mut q, PhoenixExperimentOverrides, r.opt(|r| r.s().into()));
    set(&mut q, EnableViewerColdStart, r.opt(b)); set(&mut q, ColdStartSlotMin, r.opt(n)); set(&mut q, ColdStartSlotMax, r.opt(n)); set(&mut q, EnableColdStartThompsonSampling, r.opt(b));
    let (slot, draws) = (r.n(), r.list(Read::f)); script::with(|s| *s = script::State { slot, draws, ..Default::default() });
    let shape = [r.b(), r.b(), r.b()]; let (gate, multiplicative) = (r.b(), r.b()); let (a, d) = (reply(r, rows), reply(r, rows));
    let p = reply(r, |r| r.opt(|r| VmRankResult { error: if r.b() { "bad".into() } else { String::new() }, rank_response: blob(r) })); let decoded = r.opt(rows);
    let topics = reply(r, |r| r.list(|r| (r.n(), r.n())).into_iter().collect()); let labels = reply(r, |r| r.list(|r| (r.n(), scorers::vm_ranker_engagement_labels::PostLabels { negative_sentiment: r.b(), video_quality: VideoQuality(r.n() as u8) })).into_iter().collect());
    let cs = r.list(post); let results = r.list(|r| if r.b() { Ok(post(r)) } else { Err("no".into()) });
    now(|n| *n = Now { log: vec![], xds: a, dns: d, phoenix: p, decoded, topics, labels, shape, gate, multiplicative });
    let ranker = scorers::vm_ranker::VMRanker { client: Arc::new(Client(false)), xds_client: xds.then(|| Arc::new(Client(true)) as _), phoenix_dispatch: phoenix.then_some(util::egress::PredictionDispatch),
        author_cold_start: scorers::author_cold_start::AuthorColdStart { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) }, strato_client: Arc::new(Nobody), safety_label_client: Arc::new(Nobody) };
    let on = ranker.enable(&q); let out = if made { stage(&Other(std::sync::Mutex::new(results), ranker), &q, cs) } else { stage(&ranker, &q, cs) };
    format!("{} {out} | {} | t{}", if on { "on" } else { "off" }, now(|n| n.log.join("; ")), script::with(|s| s.tick)) }
fn main() { std::panic::set_hook(Box::new(|_| {})); for l in std::io::stdin().lines() { let l = l.unwrap(); println!("{}", case(&mut Read(l.split_whitespace()))); } }
"""
IDENTITY = "extern crate proc_macro; use proc_macro::TokenStream;\n" + "".join(
    f"#[proc_macro_attribute] pub fn {n}(_: TokenStream, x: TokenStream) -> TokenStream {{ x }}\n" for n in ("async_trait", "instrument", "receive_stats"))
OWN = {"xai_stats_receiver", "xai_candidate_pipeline"}
RUSTC = ["rustc", "--edition=2024", "-Awarnings"]


def stubs(lib):
    lib.mkdir()
    for name, body, deps in [*(c for c in COLD_CRATES if c[0] not in OWN), ("identity", IDENTITY, [])]:
        (lib / f"{name}.rs").write_text(body)
        kind = "proc-macro" if name == "identity" else "rlib"
        RunnerComposition.run([*RUSTC, f"--crate-type={kind}", "--crate-name", name, "-L", lib, "--out-dir", lib, f"{name}.rs", *(x for d in deps for x in ("--extern", d))], lib)
    return lib


def build(lib, out, files):
    (out / "scorers").mkdir(parents=True)
    for name, f in (("scorer", SCORER), ("params", PARAMS), ("scorers/vm_ranker", RANKER), ("scorers/author_cold_start", COLD)):
        (out / f"{name}.rs").write_text(files[f])
    sends = "\n".join(grab(files[f], s) for n, f, s in ITEMS if n.startswith("sends"))
    query = "\n".join(grab(files[QUERY], s) for s in ("    pub fn is_topic_request(", "    pub fn reuses_cached_scores("))
    (out / "main.rs").write_text(MAIN.replace("@SENDS@", sends).replace("@QUERY@", query).replace("@READER@", READER[:READER.index("fn run<")]))
    RunnerComposition.run([*RUSTC, "-L", lib, *(x for d in ("script", "rand", "rand_distr", "xai_feature_switches", "identity") for x in ("--extern", d)), "main.rs", "-o", "run"], out)
    return out / "run"


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import OutcomeProof.Model
open OutcomeProof
open Bridge (Rs Val FloatModel assoc)
/- The 64-bit model of MachineBridge.lean, which the theorems use, without its imports. -/
namespace Arithmetic
def Scoring.rmax (a b : Float) : Float := if a < b then b else if a == a then a else b
namespace Scoring
@KEY@
end Scoring
@F64@
end Arithmetic
def fm : FloatModel Float := Arithmetic.f64 fun x _ => x

abbrev V := Val Float
abbrev R := StateM (List String)
def s : R String := modifyGet fun l => (l.headD "0", l.tail)
def i : R Int := return (← s).toInt!
def n : R Nat := return (← s).toNat!
def b : R Bool := return (← n) == 1
def f : R Float := return Float.ofBits (← n).toUInt64
def list {α} (g : R α) : R (List α) := do (List.range (← n)).mapM fun _ => g
def opt {α} (g : R α) : R (Option α) := do if ← b then some <$> g else return none

def bits (x : Float) : String := if x.isNaN then "nan" else toString x.toBits.toNat
def commas (xs : List String) : String := ",".intercalate xs
def bit (b : Bool) : String := if b then "1" else "0"
def num : V → String | .int _ n => toString n | .str s => s | _ => "?"
def o : Option V → String
  | some .none => "-" | some (.some (.flt x)) => bits x | some (.some v) => num v | _ => "?"
def head : V → String | .tup [a, .flt x, .flt y] => s!"{num a}+{bits x}+{bits y}" | _ => "?"
/-- A candidate, as the Rust program shows it. -/
def show' (v : V) : String :=
  let g := fun x => fieldOf x v
  let neg := match g "negative_sentiment" with | some (.bool b) => bit b | _ => "?"
  let heads := match g "top_heads" with | some (.list hs) => "&".intercalate (hs.map head) | _ => "?"
  s!"{(g "tweet_id").elim "?" num}={o (g "score")}={o (g "weighted_score")}={o (g "cold_start_lift_to_rank")}={neg}{(g "video_quality").elim "?" num}={o (g "slate_context")}={heads}"

def rows : R (List (Row Float)) := list do
  return { id := ← n, score := ← f, weighted := ← opt f, heads := ← list do return (.str (← s), .flt (← f), .flt (← f)) }
def bytes : R (List V) := list do return .int .u8 (← i)
/-- 0 is an answer, 1 a failure, 2 silence and 3 a panic. -/
def reply {α β} (g : R α) (ok : α → β) (failed : β) : R (Reply β) := do
  match ← n with | 0 => return .gave (ok (← g)) | 1 => return .gave failed | 2 => return .silent | _ => return .panics

def post : R (Cand Float × Option (Nat × Nat)) := do
  let id ← n; let author ← n; let age ← opt n; let followers ← opt i; let views ← opt n
  let w ← opt f; let sc ← opt f; let value ← f; let neg ← b; let quality ← i
  let slate ← opt n; let served ← opt n; let attached ← opt rows
  let v := fun (x : Option Nat) => x.map fun x => (ColdProof.u64 x : V)
  return ({ post := { tweet_id := id, author_id := author, author_followers_count := followers, view_count_on_home := views, rest := [("value", .flt value)] },
            weighted := w, score := sc, negative := neg, quality := .int .u8 quality, slate := v slate, served := v served, attached }, age.map (id, ·))

def cluster : V → String | .str "Experiment1" => "Experiment1" | _ => "Other"
def text : V → String | .str s => s | v => num v
def field (f : String) (v : V) : V := (fieldOf f v).getD (.str "?")
def len : V → Nat | .list l => l.length | _ => 999
def f32 : V → String | .ctor "as" [.str "f32", .flt x] => toString x.toFloat32.toBits.toNat | _ => "?"
def inner : V → V | .some v => v | _ => .str "?"

def called (e : Event Float) : Option String := match e.name, e.args with
  | "record_ranker_vm_rank", [.str s] => some s!"vm:{s}"
  | "record_request", [c] => some s!"request:{text c}"
  | "record_dpp_history_stale_cached", _ => some "stale"
  | "record_fallback", [.str r, k] => some s!"fallback:{r}:{num k}"
  | "candidate_topics", _ => some "topics"
  | "post_labels", _ => some "labels"
  | "build", vs => some s!"build:{digest vs}"
  | "xds::use_xds_for_vm_ranker_cluster", [_, g] => some s!"gate:{text g}"
  | "rank", [.ctor _ [.str c], k, r] => some s!"rank:{c}:{text k}:{text r}"
  | "predict", [_, _, c, r] =>
    let v := inner (field "vm_rank" r)
    let app := match field "app_id" (inner (field "client_context" r)) with | .ctor "as" [.str "i64", a] => num a | _ => "?"
    let blob := match field "cached_critic_blob" v with | .list l => ", ".intercalate (l.map num) | _ => "?"
    some s!"predict:{text c}:{text (field "metadata" r)}:{len (field "columnar_sequences" r)}:{app}:{num (inner (field "page_decode" r))}:{text (field "vm_ranker_host" v)}:{f32 (field "eta" v)}:{f32 (field "prior_tau" v)}:[{blob}]:{text (field "cached_rank_request" v)}:{len (field "experiment_overrides" r)}:0"
  | "has_recent_served_response", _ => none
  | g, _ => some s!"?{g}"
where
  digest : List V → String
    | [_, q, .list cs, .list out, .list topics, .list labels] =>
      let label := fun l => match field "negative_sentiment" l with | .bool b => bit b ++ num (field "video_quality" l) | _ => "?"
      s!"{num (field "request_id" q)}/{commas (cs.map fun c => num (field "tweet_id" c))}/{commas (out.map show')}/{commas (topics.map fun t => o (some t))}/{commas (labels.map label)}"
    | _ => "?"

def help (g : String) (vs : List V) : V := match g, vs with
  | "VMRankerCluster::parse", [c] => .str (cluster c)
  | "gate_name", [c] => .str ("gate-" ++ text c)
  | "host", [c] => .str ("host-" ++ text c)
  | "to_string", [v] => .str (text v)
  | "encode_to_vec", [v] => v
  | "parse_experiment_overrides", [.str s] => .list (((s.splitOn ",").filter (· ≠ "")).map .str)
  | "page_decode_params", [q] => match field "request_id" q with | .int t k => .int t (k + 1) | v => v
  | "PhoenixScorer::resolve_cluster", _ => .str "phx"
  | _, _ => .str g

/-- The texts, by the names of the items. -/
abbrev Texts := String → Rs
def published : Texts
  | "score" => Src.score | "update" => Src.update | "enable" => Src.enable | "rank" => Src.rank | "critic" => Src.critic | "localScores" => Src.localScores
  | "slates" => Src.slates | "scorerRun" => Src.scorerRun | "updateAll" => Src.updateAll | _ => .nil

/-- `stageFn` with other texts. -/
def staged (t : Texts) (O : Outside Float) (score : Option (Fn Float)) (self q stage : V) (cs : List V) : M Float V := do
  let here := [("local_scores", callFn (base O [("apply_with_decisions", lift (ColdProof.coldStartFn O.cold))]) (t "localScores")),
    ("slate_contexts", callFn (base O [("reuses_cached_scores", reusesFn O)]) (t "slates")), ("rank", callFn (base O []) (t "rank")), ("rank_with_cached_critic", callFn (base O []) (t "critic"))]
  let rs ← callFn (base O [("score", score.getD (callFn (base O (here ++ linked O)) (t "score")))]) (t "scorerRun") [self, q, .list cs, stage]
  leaves (base O [("update", leaves (base O []) (t "update") "candidate")]) (t "updateAll") "candidates" [self, .list cs, rs]

def params : List (String × V) := [@PARAMS@].map (ColdProof.defaultV { fm := fm, toUsize := fun _ => 0, age := fun _ _ => none, slot := fun _ l _ => l, betaOk := fun _ _ => true, beta := fun _ a _ => a, rules := fun _ _ => false })
def Q : R (List (String × V)) := do
  let b' := opt (Val.bool <$> b); let f' := opt (Val.flt <$> f); let s' := opt (Val.str <$> s); let u := opt (Val.int .u32 <$> i)
  let given := [("EnableRanking", ← b'), ("EnableRankerVmRank", ← b'), ("EnableCachedCritic", ← b'), ("VMRankerEnableFallback", ← b'), ("PageDecodeEta", ← f'), ("PageDecodePriorTau", ← f'),
    ("VMRankerClusterId", ← s'), ("PhoenixExperimentOverrides", ← s'), ("EnableViewerColdStart", ← b'), ("ColdStartSlotMin", ← u), ("ColdStartSlotMax", ← u), ("EnableColdStartThompsonSampling", ← b')]
  return params.map fun (k, d) => (k, ((assoc k given).join).getD d)

def case (t : Option Texts) : R String := do
  let made := (← n) == 1; let built : Built := ⟨← b, ← b⟩
  let has ← b; let rescore ← b; let blob ← opt bytes; let columnar ← opt bytes; let rid ← n; let app ← i; let recent ← b
  let table ← Q
  let slot ← n; let draws := (← list f).toArray
  let shape : Shape := ⟨← b, ← b, ← b⟩; let gate ← b; let mult ← b
  let no : Except V (List (Row Float)) := .error (.str "scripted")
  let xds ← reply rows .ok no; let dns ← reply rows .ok no
  let phoenix ← reply (opt do let e ← b; return (⟨if e then "bad" else "", ← bytes⟩ : VmReply Float)) .ok (.error (.str "scripted"))
  let decoded ← opt rows
  let topics ← reply (list do return (← n, ← n)) some none
  let labels ← reply (list do return (← n, (⟨← b, .int .u8 (← i)⟩ : Label Float))) id []
  let cs ← list post; let results ← list (do if ← b then return some (← post) else return none)
  -- As with a map that is filled in order, the last entry counts.
  let last {α} (l : List (Nat × α)) (k : Nat) : Option α := (l.reverse.find? (·.1 == k)).map (·.2)
  let ages := (cs ++ results.filterMap id).filterMap (·.2); let cs := cs.map (·.1)
  let O : Outside Float := {
    cold := { fm := fm, toUsize := fun x => x.toUInt64.toNat, age := fun t k => (last ages k).map (· + t * 977), slot := fun t lo hi => lo + (slot + t) % (hi - lo)
              betaOk := fun a b => decide (a > 0) && decide (b > 0), beta := fun t a b => draws[t % draws.size]! * (1 + a) - b / 16, rules := fun _ _ => false }
    blank := { post := { tweet_id := 0, author_id := 0, rest := [("value", .flt 0)] }, quality := .int .u8 0 }
    multiplicative := fun _ => mult, value := fun _ c => match fieldOf "value" c with | some (.flt x) => x | _ => 0
    shape := fun _ => shape, union := fun a b => match a, b with | .int t a, .int _ b => .int t (a.toNat ||| b.toNat : Nat) | a, _ => a
    decode := fun _ => decoded, overridden := fun | [.list l, .str k] => l.any (fun | .str s => s == k | _ => false) | _ => false
    helper := help
    topics := fun _ _ => topics.map fun m => m.elim [] fun m => cs.map fun c => optV (fun k : Nat => (ColdProof.u64 k : V)) (last m c.id)
    labels := fun _ _ => labels.map fun m => cs.map fun c => (last m c.id).getD ⟨false, .int .u8 0⟩
    build := fun vs _ => .gave (.str (called.digest vs)), recent := fun _ _ => .gave recent, gate := fun _ _ => .gave gate
    xds := fun _ _ => xds, dns := fun _ _ => dns, phoenix := fun _ _ => phoenix }
  let q : Req Float := { base := { params := table }, hasCached := has, rescore, blob, columnar := columnar.map .list, requestId := ColdProof.u64 rid, app := .int .i32 app }
  let other : Fn Float := fun _ h => .ok (.list (results.map fun | some c => okV c.1.enc | none => errV (.str "no"))) h
  let run := match t with
    | none => stageFn O (if made then other else scoreFn O) (updateFn O Src.update) built.enc q.enc (.str "Scorer") (cs.map Cand.enc) {}
    | some t => staged t O (if made then some other else none) built.enc q.enc (.str "Scorer") (cs.map Cand.enc) {}
  let calls := fun (h : Past Float) => s!" | {"; ".intercalate (h.calls.filterMap called)} | t{h.tick}"
  let on := match callFn (base O []) Src.enable [built.enc, q.enc] {} with | .ok (.bool true) _ => "on" | .ok (.bool false) _ => "off" | _ => "?"
  return on ++ " " ++ match run with
    | .ok (.list vs) h => s!"ok [{commas (vs.map show')}]" ++ calls h
    | .ok _ _ => "?" | .panic h => "panic" ++ calls h | .never h => "never" ++ calls h | .stuck w => "stuck " ++ w

def main (args : List String) : IO Unit := do
  let file :: names := args | throw (.userError "arguments")
  let mut texts : Option Texts := none
  for a in names do
    let [name, path] := a.splitOn "=" | throw (.userError a)
    let some tree := OutcomeProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{path} does not parse")
    texts := some fun x => if x = name then tree else published x
  for l in ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "") do IO.println ((case texts).run (l.splitOn " ")).1
"""


def driver():
    scoring, machine = (ROOT / "Scoring.lean").read_text(), (ROOT / "MachineBridge.lean").read_text()
    need("def rmax (a b : α) : α := if lt a b then b else if beq a a then a else b" in scoring, "Scoring.rmax has changed")
    names = [f"ColdProof.Src.p{n}" for n in SWITCHES] + [f"OutcomeProof.Src.{lower(n)}" for n in KNOBS]
    return (DRIVER.replace("@KEY@", between(scoring, "def totalKey", "\n\n")).replace("@F64@", between(machine, "def rmin", "\nsection\n")).replace("@PARAMS@", ", ".join(names)))


ASK = """import OutcomeProof.Syntax
def main (args : List String) : IO Unit := do
  for a in args do IO.println (OutcomeProof.parseItem (← IO.FS.readFile a)).isSome
"""
FORGED = (ReplyContext.FORGED.replace("import ReplyProof.Source", "import OutcomeProof.Source").replace("ReplyProof.Src.@NAME@", "OutcomeProof.Src.@NAME@")
          .replace("PathProof.parseItem", "OutcomeProof.parseItem"))


def replay_forged(lib, name, text, ok):
    """The kernel must accept the claim about the published text, and reject it about an altered one."""
    module = f"Forged{'Same' if ok else 'Other'}"
    (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
    RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
    done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
    need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Cases --------------------------------------------------------------------------

fl = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
opt = lambda x: [0] if x is None else [1, *(x if isinstance(x, list) else [x])]
seq = lambda xs: [len(xs), *(y for x in xs for y in (x if isinstance(x, list) else [x]))]
NAN, INF = float("nan"), float("inf")


def row(i, score, weighted=None, heads=()):
    return [i, fl(score), *opt(None if weighted is None else fl(weighted)), *seq([[h, fl(x), fl(y)] for h, x, y in heads])]


def post(i, author=1, age=None, followers=None, views=None, weighted=None, score=None, value=7.0, negative=0, quality=0, slate=None, served=None, attached=None):
    f = lambda x: opt(None if x is None else fl(x))
    return [i, author, *opt(age), *opt(followers), *opt(views), *f(weighted), *f(score), fl(value), int(negative), quality, *opt(slate), *opt(served), *opt(None if attached is None else seq(attached))]


def request(posts, made=0, xds=0, phoenix=0, has=0, rescore=0, blob=None, columnar=None, rid=5, app=3, recent=1, on=None, critic=None, cached=None, fallback=None, eta=None, tau=None, cluster=None,
            overrides=None, cold=None, lo=None, hi=None, thompson=None, slot=0, draws=(0.5,), shape=(0, 0, 0), gate=1, multiplicative=0, xds_says=(1,), dns_says=(1,), phoenix_says=(1,), decoded=None,
            topics=(1,), labels=(1,), results=()):
    f = lambda x: opt(None if x is None else fl(x))
    row = [made, xds, phoenix, has, rescore, *opt(None if blob is None else seq(blob)), *opt(None if columnar is None else seq(columnar)), rid, app, recent, *opt(on), *opt(critic), *opt(cached), *opt(fallback), *f(eta), *f(tau),
           *opt(cluster), *opt(overrides), *opt(cold), *opt(lo), *opt(hi), *opt(thompson), slot, *seq([fl(x) for x in draws]), *shape, gate, multiplicative, *xds_says, *dns_says, *phoenix_says,
           *opt(None if decoded is None else seq(decoded)), *topics, *labels, *seq(list(posts)), *seq([opt(x) for x in results])]
    return " ".join(str(int(x) if isinstance(x, bool) else x) for x in row)


def gave(rows):
    return [0, *seq(rows)]


def requests():
    r = random.Random(20261223)
    p = lambda x: int(r.random() < x)
    maybe = lambda x, f: f() if r.random() < x else None
    number = lambda: r.choice([0.0, -0.0, -1.5, NAN, INF, -INF, 5e-324]) if r.random() < .15 else r.randrange(1, 80) / 8

    def rows(ids):
        """Rows for most of the ids, some of them twice, and for strangers."""
        them = [i for i in ids if r.random() < .8] + [r.choice(ids) for _ in range(r.randrange(3)) if ids] + [r.randrange(50, 60) for _ in range(r.randrange(2))]
        r.shuffle(them)
        return [row(i, number(), maybe(.5, number), [(r.choice(["fav", "reply"]), number(), number()) for _ in range(r.choice([0, 0, 1, 2]))]) for i in them]

    def answer(ids, good=.7):
        x = r.random()
        return gave(rows(ids)) if x < good else [1] if x < good + (1 - good) * .7 else [2] if x < good + (1 - good) * .85 else [3]

    def some(ids, attached=.12):
        served, small = p(.3), r.choice([0, .5, .9])
        return [post(i, i % 3, maybe(.9, lambda: r.randrange(7_190_000_000_000)), maybe(.9, lambda: 100 if p(small) else 60000), maybe(.9, lambda: r.randrange(250)), maybe(.5, number), maybe(.3, number), number(), p(.3),
                     r.randrange(8), maybe(.8, lambda: r.randrange(9)), maybe(.97 if served else .3, lambda: r.randrange(9)), rows(ids) if k == 0 and p(attached) or k and p(.05) else None) for k, i in enumerate(ids)]

    out = []
    for k in range(CASES):
        ids = [r.randrange(1, 12) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 6, 8, 18]))]
        made, wants = int(k % 8 == 7), p(.45)
        results = []
        if made:
            count = max(0, len(ids) + r.choice([0, 0, 0, -1, 1, -2]))
            results = [maybe(.8, lambda: some([r.randrange(1, 12)])[0]) for _ in range(count)]
        flag = lambda yes: maybe(.98 if wants else .5, lambda: p(.96 if wants else yes))
        lo = maybe(.8, lambda: r.randrange(1, 5))
        out.append(request(
            some(ids), made, p(.5), p(.9 if wants else .5), p(.95 if wants else .5), p(.05 if wants else .5), maybe(.93 if wants else .5, lambda: [r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 3]))]), maybe(.6, lambda: [1, 2]),
            r.randrange(1000), r.randrange(-5, 9), p(.5), maybe(.3, lambda: p(.5)), flag(.5), flag(.5), maybe(.6, lambda: p(.6)), maybe(.99 if wants else .5, lambda: r.choice([1.0, .3, 2.5]) if p(.93) else r.choice([0.0, -1.0, NAN])),
            maybe(.4, lambda: r.choice([.5, 0.1, -2.0])), maybe(.4, lambda: r.choice(["Experiment1", "Experiment2"])), maybe(.4, lambda: r.choice(["critic.debias", "a.b", "a.b,critic.debias"])), maybe(.4, lambda: p(.9)), lo,
            None if lo is None else lo + r.randrange(1, 4), maybe(.4, lambda: p(.5)), r.randrange(50), [r.random() for _ in range(r.randrange(1, 6))], (p(.4), p(.5), p(.6)), p(.7), p(.25), answer(ids, .55), answer(ids, .75),
            [0, *opt(maybe(.92, lambda: [p(.12), *seq([1] * r.choice([0, 1, 1, 1, 1, 1]))]))] if p(.85) else [r.choice([1, 1, 1, 2, 3])], maybe(.88, lambda: rows(ids)),
            gave([[i, r.randrange(9)] for i in set(ids) if p(.7)]) if p(.85) else [r.choice([1, 1, 2, 3])], gave([[i, p(.4), r.randrange(8)] for i in set(ids) if p(.7)]) if p(.93) else [r.choice([2, 3])], results))
    return out


OFF = dict(cold=0, on=1, fallback=0, critic=0, cached=0, eta=0.0)
CRITIC = {**OFF, "critic": 1, "cached": 1, "eta": 1.0, "phoenix": 1, "has": 1, "blob": [1], "phoenix_says": [0, 1, 0, 1, 1], "decoded": [row(1, 9)], "dns_says": gave([row(1, 3), row(2, 3)])}
FOURS = [post(1, weighted=4.0), post(2, weighted=5.0)]
# The requests of OutcomeProof/Examples.lean, how they end, and the id, score and weighted score of each post in its theorems.
EXAMPLES = {
    "uneven": (request([post(1), post(2), post(2), post(9)], **OFF, dns_says=gave([row(1, 3), row(2, 5, 6), row(7, 8), row(1, 4)])), "ok", [(1, 4, 7), (2, 5, 6), (2, 7, 7), (9, 7, 7)]),
    "empty": (request([post(1), post(2)], **OFF, dns_says=gave([])), "ok", [(1, 7, 7), (2, 7, 7)]),
    "nobody": (request([], **OFF, dns_says=gave([])), "ok", []),
    "odd numbers": (request([post(1), post(2), post(3), post(4)], **OFF, dns_says=gave([row(1, 0, 0), row(2, -1), row(3, INF), row(4, NAN)])), "ok", [(1, 0, 0), (2, -1, 7), (3, INF, 7), (4, NAN, 7)]),
    "failure": (request([post(1), post(2, weighted=4.0)], **OFF), "ok", [(1, 7, 7), (2, 4, 4)]),
    "xDS fails": (request([post(1)], **OFF, xds=1, dns_says=gave([row(1, 3)])), "ok", [(1, 7, 7)]),
    "second try": (request([post(1)], **{**OFF, "fallback": 1}, xds=1, dns_says=gave([row(1, 3)])), "ok", [(1, 3, 7)]),
    "silence": (request([post(1)], **OFF, dns_says=[2]), "never", []),
    "cached score": (request([post(1, weighted=4.0)], **OFF), "ok", [(1, 4, 4)]),
    "multiplicative": (request([post(1, weighted=4.0)], **OFF, multiplicative=1), "ok", [(1, 7, 7)]),
    "critic": (request(FOURS, **CRITIC), "ok", [(1, 9, 4), (2, 5, 5)]),
    "critic fails": (request(FOURS, **{**CRITIC, "phoenix_says": [1]}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "critic with an error": (request(FOURS, **{**CRITIC, "phoenix_says": [0, 1, 1, 1, 1]}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "critic without bytes": (request(FOURS, **{**CRITIC, "phoenix_says": [0, 1, 0, 0]}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "critic not decoded": (request(FOURS, **{**CRITIC, "decoded": None}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "no critic result": (request(FOURS, **{**CRITIC, "phoenix_says": [0, 0]}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "empty blob": (request(FOURS, **{**CRITIC, "blob": []}), "ok", [(1, 3, 4), (2, 3, 5)]),
    "attached": (request([post(1, attached=[row(1, 3), row(2, 2)]), post(2)], **OFF), "ok", [(1, 3, 7), (2, 2, 7)]),
}


def shown(line):
    """How it ended, and the id, score and weighted score of each post."""
    how, _, rest = line.split(" | ")[0].split(" ", 1)[1].partition(" ")
    return how, [tuple(c.split("=")[:3]) for c in rest.strip("[]").split(",") if c]


def reached(cases, out):
    has = lambda text: sum(text in x for x in out)
    posts = [shown(x)[1] for x in out]
    counts = {"returned": sum(" ok [" in x for x in out), "never ended": has(" never "), "panicked": has(" panic "), "ranker errors": has("fallback:rpc_error"), "missing rows": has("fallback:missing_candidate"),
              "second tries": sum("rank:xds" in x and "rank:dns" in x for x in out), "attached replies": has("vm:used"), "critic used": has("vm:cached_used"),
              **{f"critic {w}": has("vm:cached_" + w) for w in ("rpc_error", "missing", "error", "decode_error", "blob_miss")}, "lifts": sum(any(c.split("=")[3:4] not in ([], ["-"]) for c in x.split(" | ")[0].split(",")) for x in out),
              "repeated ids": sum(len({i for i, *_ in p}) < len(p) for p in posts), "NaN scores": sum(any(s == "nan" for _, s, _ in p) for p in posts), "zero scores": sum(any(s == "0" for _, s, _ in p) for p in posts),
              "stale histories": has("stale"), "topics": has("topics;"), "labels": has("labels;"), "other scorers": sum(c.startswith("1 ") for c in cases)}
    need(all(counts.values()), f"never reached: {counts}")
    return counts


def lost(cases, out):
    """Every request that returned has the ids it came with, in order. The ranker itself leaves no post without both scores."""
    for c, x in zip(cases, out):
        how, posts = shown(x)
        if how == "ok":
            need(c.startswith("1 ") or all("-" not in p for p in posts), f"a post without a score\n  {c}\n  {x}")
    return True


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    names = {p.relative_to(up).as_posix() for p in (up / "home-mixer").rglob("*.rs")} | {SCORER}
    files, have = {n: (up / n).read_bytes().decode() for n in sorted(names)}, ReplyContext.items_of(MINE)
    need(not (bad := problems(files, have)), "\n".join(bad))
    edits = edits_of(have)
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, have)} altered copies are noticed", flush=True)

    os.environ["LEAN_NUM_THREADS"] = "1"
    cases, examples = requests(), [x[0] for x in EXAMPLES.values()]
    few = cases[:EDIT_CASES] + examples
    with TemporaryDirectory(prefix="ranker-outcome-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = pool.submit(stubs, tmp / "lib")
        rust = pool.submit(lambda: build(base.result(), tmp / "published", files))
        RunnerComposition.TOP = "OutcomeProof.Model"
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(driver())
        (lib / "Ask.lean").write_text(ASK)
        (lib / "few").write_text("\n".join(few))
        parts = [cases[k::WORKERS] + (examples if k == 0 else []) for k in range(WORKERS)]
        for k, part in enumerate(parts):
            (lib / f"cases{k}").write_text("\n".join(part))
        for name, (item, text) in {**edits, "same": ("score", have["score"])}.items():
            (lib / f"{name}.rs").write_text(text)
        need(all(text.count(old) == 1 for text, old, _ in REFUSED.values()), "a refused form is not in its text once")
        forms = [*(text for text, _, _ in REFUSED.values()), *(text.replace(old, new) for text, old, new in REFUSED.values())]
        for k, text in enumerate(forms):
            (lib / f"form{k}").write_text(text)
        lean = lambda program, *args: RunnerComposition.run(["lean", "--run", f"{program}.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, "Driver", f"cases{k}") for k in range(WORKERS)]
        follow = {n: pool.submit(lean, "Driver", "few", f"{item}={n}.rs") for n, (item, _) in {**edits, "same": ("score", "")}.items()}
        swapped = {n: pool.submit(build, base.result(), tmp / f"edit-{n}", {**files, FILE_OF[item]: files[FILE_OF[item]].replace(have[item], text)}) for n, (item, text) in edits.items()}
        forged = [pool.submit(replay_forged, lib, "score", text, ok) for text, ok in ((have["score"], True), (edits["emptyOnError"][1], False))]
        refused = pool.submit(lean, "Ask", *(f"form{k}" for k in range(len(forms))))

        ask = lambda exe, lines: RunnerComposition.run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        real = [ask(rust.result(), part) for part in parts]
        for k, part in enumerate(parts):
            RunnerComposition.agree("published", part, real[k], jobs[k].result())
        whole = dict(zip([c for part in parts for c in part], [x for part in real for x in part]))
        out = [whole[c] for c in cases]
        lost(cases, out)
        print(f"ok    {len(cases)} random requests end the same way, with the same posts, calls and draws, in compiled Rust and in Lean. Reached: " + ", ".join(f"{n} {c}" for n, c in reached(cases, out).items()), flush=True)
        for name, (line, how, posts) in EXAMPLES.items():
            want = [(str(i), *("nan" if x != x else str(fl(x)) for x in xs)) for i, *xs in posts]
            need(shown(whole[line]) == (how, want), f"{name}: Rust gives {shown(whole[line])} and the theorem {how} {want}")
        print(f"ok    {len(EXAMPLES)} requests of OutcomeProof/Examples.lean give the posts of the theorems in compiled Rust: " + ", ".join(EXAMPLES), flush=True)

        changed = {}
        RunnerComposition.agree("the published text, given as an edit", few, [whole[c] for c in few], follow["same"].result())
        for name in edits:
            got = ask(swapped[name].result(), few)
            changed[name] = sum(whole[c] != x for c, x in zip(few, got))
            need(changed[name], f"{name}: compiled Rust does not change")
            RunnerComposition.agree(name, few, got, follow[name].result())
        print(f"ok    {len(edits)} edits of the texts change answers of compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in changed.items()) + f" of {len(few)}", flush=True)
        need(refused.result() == ["false"] * len(REFUSED) + ["true"] * len(REFUSED), f"the parser gives {refused.result()} for {list(REFUSED)}, with and without that form")
        print(f"ok    {len(REFUSED)} texts have no tree, and each has one without that form: " + ", ".join(REFUSED))
        for job in forged:
            job.result()
        print("ok    the kernel accepts that the published `score` parses to the tree, and rejects a forged proof about an altered one")
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
