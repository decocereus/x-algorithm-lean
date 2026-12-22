"""Check Reranking.lean and compare it with the pinned Rust. Standard library only.

Usage: python3 -B checks/Reranking.py /path/to/x-algorithm

Compiles the upstream files unmodified against small stand-in crates. The stand-ins
supply types, metrics that do nothing, scripted service replies, and scripted random draws.
Feature-switch defaults come from the upstream parameter files.
"""
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import hashlib
import math
import os
import random
import re
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
DIGESTS = {
    "vm-ranker/dpp.rs": "9697f96869af727d7566f5fb93dc4db8752cb40e178cca4e1f38b7ee3b4aa8ac",
    "vm-ranker/helpers.rs": "a1153671de7972712f3cf8b6efd472fa8ed34b546e03d04e080669e2ec034263",
    "vm-ranker/params.rs": "1938e54e07657731279ddc3c761bd4e0a7be3a47669b36e9337a3b00cd0b2443",
    "vm-ranker/metrics.rs": "38e37d3670a42380df64bf0fc7f7cd8b47950773af416686dd5ab91d633ac5ba",
    "vm-ranker/scoring/mod.rs": "5ebc5f429aacd9dfc5924b4821ea154c30951f833315de1218cad65eb0d15223",
    "vm-ranker/scoring/dpp_model.rs": "c6a3aaec0e1d2207b50680c7e6ebeff83d48bd06c036549949a414d69c288764",
    "vm-ranker/scoring/content_dedup.rs": "1ec886cbc95a24344f7e833614d4613eef58da6e2687de1a466ca78b171bc156",
    "vm-ranker/scoring/negativity_demotion.rs": "091575c30d2aa66cb7e0400f25e96f0c3fca97852d29a5662767d0b493d204cd",
    "vm-ranker/scoring/critic.rs": "cef126b98e05f0e0c771f3645ccec4126854bb38b8659f755994dbd3dfa2fe5e",
    "vm-ranker/scoring/debias.rs": "59ea9bcb3f903a5ad076ce022b614b4340af6e0f76a2ce583b606565359fb117",
    "phoenix/crates/x-product/xai-user-debias/src/lib.rs": "b373e2cc996d6106fdb71b548bc8fd1a74736c73eadc08b56747eccd68328d40",
    "xai-value-model/phoenix_scores.rs": "1476bcf38e079c1390836faad21589e944918691ba85bb465e5aa48e4f40a39c",
    "home-mixer/scorers/author_cold_start.rs": "3fc9d0fcf3c5636a175e8b3ab3196dc869e46808e9da898add0de4038e6f698a",
    "home-mixer/scorers/page_decode_rerank_scorer.rs": "a26bc847b390c4847a1a66a5858ca22c6985f5ea75c8f13d603a1ccb554b131f",
    "home-mixer/scorers/page_rl_exploration_scorer.rs": "08834e003dfc17164ec8418eaa8853bcd2f9aabe8bb07c158fb46d68cb1f6bc8",
    "home-mixer/scorers/vm_ranker.rs": "bbe55d2ef59fa7c6e4f18f2c3870dd7ee45900a57bcbe8e3e6636cc6fdc12359",
    "home-mixer/scorers/vm_ranker_request.rs": "c330dade099864cf3d821f0cf6cc7634688a3b45d485866737a8826f56a0343c",
    "home-mixer/params/param.rs": "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/scorers/immersive_video_scorer.rs": "d4725cb7365bfc9cce3b09ecc8e5f7ab0adbb270028b15aaed84382e030fc2af",
    "home-mixer/scorers/phoenix_scorer.rs": "729b9f45e80590e79db7fd09a7b5ddc3b83a10cb9d148aa55e209799ce56bdeb",
    "home-mixer/scorers/phoenix_scores_ranking_scorer.rs": "b00a8011f7b72611fe2a96a833d7e62809ffb474dd5e8722627bf30178d56039",
    "home-mixer/selectors/top_k_score_selector.rs": "fa94e7289bb2ef56ac6b420dc3f560b914132949e94f5529e14bec4beddfd98a",
    "home-mixer/util/video_carousel.rs": "7fd8d07ddee32548c2a5e91c0ebe8d5287d0542daa26101498eb58f7212633da",
    "home-mixer/params/mod.rs": "67931dbdf90c1636e371c8f1da13e2e454954c88e89135aa287663a9d16a2096",
    "home-mixer/params/config.rs": "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/models/query.rs": "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs": "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "candidate-pipeline/scorer.rs": "73b338f21634d09cc0247a788ffe96d675e1a385921eb6a8dbcb4961ac17e7a6",
    "candidate-pipeline/selector.rs": "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "phoenix/crates/serving/xai-recsys-proto/proto/recsys.proto": "a534e93a7aa6bf4be1fe202d209a711b60a80fd902c00ece349ca912e5f158e9",
    "vm-ranker/args.rs": "d57c5cb43e6c4c8eacf569a1249f83c4f5438e8b33cbd41b0b473722b64fb72e",
}

# ---------------------------------------------------------------- stand-in crates

SCRIPT = """
use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
#[derive(Default)]
pub struct State {
    pub draws: VecDeque<f64>, pub slot: usize, pub betas: Vec<(f64, f64)>,
    pub miss: Vec<f32>, pub miss_at: usize, pub emb: HashMap<u64, Vec<f32>>,
    pub l1: HashMap<u64, i32>, pub ages: HashMap<u64, u64>,
    pub author: HashMap<u64, (bool, bool)>, pub values: Option<Vec<f64>>,
    pub payloads: Vec<Vec<u8>>, pub sequence: u8,
}
thread_local! { pub static STATE: RefCell<State> = RefCell::default(); }
pub fn with<T>(f: impl FnOnce(&mut State) -> T) -> T { STATE.with(|s| f(&mut s.borrow_mut())) }
"""

HALF = """
#[allow(non_camel_case_types)] #[repr(transparent)] #[derive(Clone, Copy, Debug, PartialEq)]
pub struct f16(u16);
impl f16 {
    pub const ZERO: f16 = f16(0);
    pub const ONE: f16 = f16(0x3c00);
    pub fn from_bits(b: u16) -> Self { f16(b) }
    pub fn to_f32(self) -> f32 {
        let s = if self.0 >> 15 == 1 { -1.0f32 } else { 1.0 };
        let (e, m) = ((self.0 >> 10 & 31) as i32, (self.0 & 1023) as f32);
        if e == 0 { s * m * 2f32.powi(-24) } else { s * (1.0 + m / 1024.0) * 2f32.powi(e - 15) }
    }
    // The finite value nearest to x, ties to even.
    pub fn from_f32(x: f32) -> Self {
        let a = x.abs() as f64;
        let e = if a < 2f64.powi(-14) { -14 } else { a.log2().floor() as i32 };
        let q = (a / 2f64.powi(e - 10)).round_ties_even() as u32;
        let bits = if q < 1024 { q } else { ((e + 15) as u32) * 1024 + (q - 1024) };
        f16(bits as u16 | if x.is_sign_negative() { 0x8000 } else { 0 })
    }
}
"""

RAND = """
use std::ops::Range;
pub struct Scripted;
pub fn rng() -> Scripted { Scripted }
pub trait Draw { fn draw() -> Self; }
impl Draw for f64 { fn draw() -> f64 { script::with(|s| s.draws.pop_front().unwrap()) } }
pub trait Ranged: Sized { fn ranged(r: Range<Self>) -> Self; }
impl Ranged for usize {
    fn ranged(r: Range<usize>) -> usize { script::with(|s| r.start + s.slot % (r.end - r.start)) }
}
impl Ranged for f32 {
    fn ranged(_: Range<f32>) -> f32 {
        script::with(|s| { let i = s.miss_at; s.miss_at += 1; s.miss[i % s.miss.len()] })
    }
}
pub trait Rng {
    fn random<T: Draw>(&mut self) -> T { T::draw() }
    fn random_range<T: Ranged>(&mut self, r: Range<T>) -> T { T::ranged(r) }
}
impl Rng for Scripted {}
"""

RAND_DISTR = """
use rand::Rng;
pub trait Distribution<T> { fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> T; }
#[derive(Debug)] pub struct Beta;
impl Beta {
    pub fn new(a: f64, b: f64) -> Result<Beta, ()> {
        script::with(|s| s.betas.push((a, b)));
        if a > 0.0 && b > 0.0 { Ok(Beta) } else { Err(()) }
    }
}
impl Distribution<f64> for Beta {
    fn sample<R: Rng + ?Sized>(&self, _: &mut R) -> f64 { rand::Draw::draw() }
}
"""

SWITCHES = """
use std::collections::HashMap;
pub trait Param { type T: Value; const KEY: &'static str; fn default(&self) -> Self::T; }
pub trait Value { fn read(s: &str) -> Self; }
macro_rules! value { ($($t:ty)*) => { $(impl Value for $t {
    fn read(s: &str) -> Self { s.parse().unwrap() } })* } }
value!(bool f64 i32 i64 u32 u64 usize String);
impl<X: std::str::FromStr> Value for Vec<X> {
    fn read(s: &str) -> Self { s.split(',').filter_map(|x| x.parse().ok()).collect() }
}
#[macro_export] macro_rules! param {
    ($n:ident, String, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, String, $k, $d.to_string()); };
    ($n:ident, $t:ty, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, $t, $k, $d); };
    (@ $n:ident, $t:ty, $k:expr, $d:expr) => {
        #[derive(Clone, Copy)] pub struct $n;
        impl $crate::Param for $n { type T = $t; const KEY: &'static str = $k;
            fn default(&self) -> $t { $d } }
    };
}
#[derive(Clone, Default)] pub struct Params(pub HashMap<String, String>);
impl Params {
    pub fn get<P: Param>(&self, p: P) -> P::T {
        self.0.get(P::KEY).map_or_else(|| p.default(), |s| P::T::read(s))
    }
}
pub struct AuthorRulesEvaluator;
impl AuthorRulesEvaluator {
    pub fn get<P: Param>(&self, id: u64, p: P) -> P::T {
        let (t, c) = script::with(|s| s.author.get(&id).copied().unwrap_or_default());
        if P::KEY.ends_with("author_is_treatment") { P::T::read(&t.to_string()) }
        else if P::KEY.ends_with("author_is_control") { P::T::read(&c.to_string()) }
        else { p.default() }
    }
}
"""

PROTO = """
#[derive(Clone, Default, Debug)] pub struct HeadContribution {
    pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Default, Debug)] pub struct PhoenixScores { pub open_link_score: Option<f64> }
#[derive(Clone, Default, Debug)] pub struct RankCandidate {
    pub tweet_id: u64, pub author_id: u64, pub retweeted_tweet_id: u64, pub in_network: bool,
    pub score: Option<f64>, pub semantic_ids: Vec<i32>, pub fav_count: Option<i64>,
    pub repost_count: Option<i64>, pub phoenix_scores: Option<PhoenixScores>,
    pub experiment_payload: Vec<u8> }
#[derive(Clone, Default, Debug, PartialEq)] pub struct DppHistoryItem {
    pub tweet_id: u64, pub served_time_ms: i64, pub carousel: bool, pub request_type: i32 }
#[derive(Clone, Default, Debug)] pub struct ViewerContext { pub now_ms: i64 }
#[derive(Clone, Default, Debug)] pub struct DppParams {
    pub theta: f64, pub max_selected_rank: u32, pub top_k: u32 }
#[derive(Clone, Default, Debug)] pub struct RankRequest {
    pub viewer_id: u64, pub request_timestamp_ms: u64, pub candidates: Vec<RankCandidate>,
    pub value_model_id: String, pub dpp_params: Option<DppParams>, pub viewer: Option<ViewerContext>,
    pub compute_value_model: bool, pub topic_request: bool, pub seed_tweet_id: u64,
    pub dpp_history: Vec<DppHistoryItem>, pub experiment_payload: Vec<u8> }
#[derive(Clone, Default, Debug)] pub struct RankedCandidate {
    pub tweet_id: u64, pub score: f64, pub weighted_score: Option<f64>,
    pub top_heads: Vec<HeadContribution> }
#[derive(Clone, Copy, Default)] pub struct ServedRequestType(pub i32);
impl ServedRequestType { pub fn try_from(x: i32) -> Result<Self, ()> { Ok(Self(x)) } }
impl From<ServedRequestType> for i32 { fn from(x: ServedRequestType) -> i32 { x.0 } }
pub mod experiment {
    // Payloads are looked up by index. Byte 255 is a payload that fails to decode.
    #[derive(Clone, Default, Debug)] pub struct CandidatePayload {
        pub quoted_tweet_id: u64, pub content_media_source_post_ids: Vec<u64>,
        pub content_media_ids: Vec<u64>, pub content_media_md5s: Vec<String>,
        pub critic_value: Option<f32> }
    #[derive(Clone, Default, Debug)] pub struct RequestPayload {
        pub user_sequence_arrow_ipc: Vec<u8>, pub engine_time_hint_ms: Option<i64>,
        pub product_surface: i32, pub client_app_id: i64 }
    thread_local! { pub static TABLE: std::cell::RefCell<Vec<CandidatePayload>> = Default::default(); }
    impl prost::Message for CandidatePayload {
        fn decode(b: &[u8]) -> Result<Self, ()> {
            if b[0] == 255 { return Err(()); }
            TABLE.with(|t| Ok(t.borrow()[b[0] as usize].clone()))
        }
    }
    impl prost::Message for RequestPayload {
        fn decode(b: &[u8]) -> Result<Self, ()> {
            Ok(RequestPayload { user_sequence_arrow_ipc: b.to_vec(), ..Default::default() })
        }
    }
}
"""

DEBIAS = """
@REAL@
pub const FEATURE_DIM: usize = 1;
#[derive(Clone, Default)] pub struct Prediction { pub user_logits: Vec<f32>, pub global_logits: Vec<f32> }
#[derive(Clone, Default)] pub struct UserDebiasModel {
    pub trained: i64, pub names: Vec<String>, pub prediction: Prediction }
impl UserDebiasModel {
    pub fn trained_at_ms(&self) -> i64 { self.trained }
    pub fn feature_dim(&self) -> usize { FEATURE_DIM }
    pub fn head_names(&self) -> &[String] { &self.names }
    pub fn predict(&self, _: &[f32], _: &()) -> Prediction { self.prediction.clone() }
}
// First payload byte: 1 usable, 2 parse error, 3 no rows, 4 wrong feature count.
#[derive(Default)] pub struct SequenceRows { pub tz: Vec<i32>, kind: u8 }
impl SequenceRows {
    pub fn is_empty(&self) -> bool { self.kind == 3 }
    pub fn retain_until(&mut self, _: i64) {}
}
pub fn parse_sequence(b: &[u8]) -> Result<SequenceRows, ()> {
    if b[0] == 2 { Err(()) } else { Ok(SequenceRows { tz: vec![], kind: b[0] }) }
}
pub fn featurize_sequence(r: &SequenceRows, _: i64) -> Vec<f32> {
    vec![0.0; if r.kind == 4 { 2 } else { 1 }]
}
pub fn request_context(_: i64, _: i32, _: i64, _: i32) {}
"""

CRATES = [
    ("script", SCRIPT, []),
    ("half", HALF, []),
    ("log", "#[macro_export] macro_rules! info { ($($t:tt)*) => {{ let _ = format!($($t)*); }} }\n"
            "#[macro_export] macro_rules! error { ($($t:tt)*) => {{ let _ = format!($($t)*); }} }", []),
    ("rand", RAND, ["script"]),
    ("rand_distr", RAND_DISTR, ["rand", "script"]),
    ("prost", """
pub trait Message: Sized { fn decode(b: &[u8]) -> Result<Self, ()>; fn encode_to_vec(&self) -> Vec<u8> { vec![] } }
pub mod bytes {
    #[derive(Clone, Default, Debug)] pub struct Bytes(Vec<u8>);
    impl Bytes { pub fn is_empty(&self) -> bool { self.0.is_empty() } }
    impl AsRef<[u8]> for Bytes { fn as_ref(&self) -> &[u8] { &self.0 } }
    impl From<Vec<u8>> for Bytes { fn from(x: Vec<u8>) -> Self { Self(x) } }
}""", []),
    ("xai_feature_switches", SWITCHES, ["script"]),
    ("xai_vm_ranker_proto", PROTO, ["prost"]),
    ("xai_stats_receiver", "pub struct R; pub enum HistogramBuckets { Bucket0To50 }\n"
                           "impl R { pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {}\n"
                           "pub fn observe(&self, _: &str, _: &[(&str, &str)], _: f64, _: HistogramBuckets) {} }\n"
                           "pub fn global_stats_receiver() -> Option<R> { None }", []),
    ("xai_candidate_pipeline", """
pub mod component_library { pub mod utils {
    pub fn duration_since_creation_opt(id: u64) -> Option<std::time::Duration> {
        script::with(|s| s.ages.get(&id).map(|&ms| std::time::Duration::from_millis(ms)))
    } } }
pub mod scorer { #[allow(async_fn_in_trait)] pub trait Scorer<Q, C> {
    fn enable(&self, q: &Q) -> bool;
    async fn score(&self, q: &Q, c: &[C]) -> Vec<Result<C, String>>;
    fn update(&self, c: &mut C, scored: C); } }
""", ["script"]),
    ("tokio", "pub mod task { pub async fn spawn_blocking<T>(f: impl FnOnce() -> T) -> Result<T, String> { Ok(f()) } }\n"
              "#[macro_export] macro_rules! join { ($a:expr, $b:expr) => { ($a.await, $b.await) } }", []),
    ("rustc_hash", "pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;\n"
                   "pub type FxHashSet<K> = std::collections::HashSet<K>;", []),
]

SEQ_STUBS = """
pub mod embedding_store {
    use half::f16; use std::sync::Arc;
    // Values set by a test script, or an empty in-process store for the upstream unit tests.
    pub struct Client;
    impl Client { pub fn get(&self, id: u64) -> Option<Arc<Vec<f16>>> {
        script::with(|s| s.emb.get(&id).map(|v| Arc::new(v.iter().map(|&x| f16::from_f32(x)).collect()))) } }
    pub struct EmbeddingStore { pub client: Client, pub dim: usize }
    impl EmbeddingStore {
        pub fn dim(&self) -> usize { self.dim }
        pub fn in_process(dim: usize) -> Self { Self { client: Client, dim } }
    }
}
pub mod sid_client {
    #[derive(Clone)] pub struct SidClient;
    impl SidClient { pub async fn l1_codes(&self, ids: &[u64]) -> std::collections::HashMap<u64, i32> {
        script::with(|s| ids.iter().filter_map(|id| Some((*id, *s.l1.get(id)?))).collect()) } }
}
pub mod ranking_config {
    use xai_feature_switches::{AuthorRulesEvaluator, Params};
    pub struct RankingConfig { pub params: Params, pub rules: AuthorRulesEvaluator }
    impl RankingConfig {
        pub fn author_rules(&self) -> &AuthorRulesEvaluator { &self.rules }
        pub fn resolve(&self, _: &xai_vm_ranker_proto::ViewerContext) -> Params { self.params.clone() }
        pub fn resolve_anonymous(&self) -> Params { self.params.clone() }
    }
}
"""

VALUE_MODEL = """
// Replaces scoring/value_model.rs, which another file of this project covers.
use crate::scoring::DebiasModels;
use xai_feature_switches::{AuthorRulesEvaluator, Params};
use xai_value_model::CandidateScoringInputs;
use xai_vm_ranker_proto::{HeadContribution, RankRequest};
pub struct ValueModelOutput { pub weighted: Vec<f64>, pub scores: Vec<f64>, pub debiased: bool,
    pub top_heads: Option<Vec<Vec<HeadContribution>>> }
pub fn compute(_: &RankRequest, _: Option<&Params>, _: Option<&AuthorRulesEvaluator>, _: bool,
    _: &DebiasModels) -> Option<ValueModelOutput> {
    script::with(|s| s.values.clone()).map(|v| ValueModelOutput {
        weighted: v.clone(), scores: v, debiased: false, top_heads: None })
}
pub fn recenter(req: &RankRequest, p: &Params, m: &DebiasModels, x: &[CandidateScoringInputs])
    -> Option<Vec<CandidateScoringInputs>> { crate::scoring::debias::recenter(req, p, m, x) }
"""

READER = """
struct Read<'a>(std::str::SplitWhitespace<'a>);
impl<'a> Read<'a> {
    fn s(&mut self) -> &'a str { self.0.next().unwrap() }
    fn i(&mut self) -> i64 { self.s().parse().unwrap() }
    fn n(&mut self) -> u64 { self.s().parse().unwrap() }
    fn u(&mut self) -> usize { self.n() as usize }
    fn b(&mut self) -> bool { self.n() == 1 }
    fn f(&mut self) -> f64 { f64::from_bits(self.n()) }
    fn list<T>(&mut self, mut g: impl FnMut(&mut Self) -> T) -> Vec<T> {
        let n = self.u(); (0..n).map(|_| g(self)).collect() }
    fn opt<T>(&mut self, g: impl FnOnce(&mut Self) -> T) -> Option<T> {
        if self.b() { Some(g(self)) } else { None } }
}
fn run<F: std::future::Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    let mut cx = std::task::Context::from_waker(std::task::Waker::noop());
    match f.as_mut().poll(&mut cx) { std::task::Poll::Ready(x) => x, _ => panic!() }
}
fn show(x: Option<f64>) -> String { x.map_or("-".into(), |x| format!("f{}", x.to_bits())) }
fn line(xs: Vec<String>) { println!("{}", if xs.is_empty() { ".".into() } else { xs.join(" ") }); }
fn text(s: &str) -> String { if s == "_" { String::new() } else { s.to_string() } }
"""

VM_MAIN = READER + """
use std::sync::Arc;
use xai_feature_switches::{AuthorRulesEvaluator, Params};
use xai_vm_ranker_proto::*;
use xai_vm_ranker_proto::experiment::{CandidatePayload, TABLE};
use scoring::{DebiasModels, DppContext, RankContext, value_model};

fn set(p: &mut Params, k: &str, v: String) { p.0.insert(format!("rust_home_mixer_vm_ranker_{k}"), v); }

fn rank(r: &mut Read) {
    let base = r.opt(|r| dpp::DppConfig { top_k: r.u(), theta: r.f(), max_selected_rank: r.u(),
        debug_viewer_id: 0, greedy_order: false, window: None });
    let params = r.opt(|r| {
        let mut p = Params::default();
        for k in ["dpp_enabled", "topic_dpp_enabled", "content_dedup_enabled", "content_dedup_use_md5",
                  "dpp_greedy_order"] { let v = r.b(); set(&mut p, k, v.to_string()); }
        for k in ["critic_weight", "dpp_theta", "dpp_window_half_distance", "dpp_window_sid_lambda"] {
            let v = r.f(); set(&mut p, k, format!("{v:?}")); }
        for k in ["critic_pool_top_k", "dpp_max_selected_rank", "dpp_window"] {
            let v = r.n(); set(&mut p, k, v.to_string()); }
        let on = r.b(); set(&mut p, "negativity_demotion_enabled", on.to_string());
        if on {
            for k in ["multiplier", "repost_like_ratio", "open_link_ratio"] {
                let v = r.f(); set(&mut p, &format!("negativity_demotion_{k}"), format!("{v:?}")); }
            for k in ["min_likes", "reference_size"] {
                let v = r.n(); set(&mut p, &format!("negativity_demotion_{k}"), v.to_string()); }
            let v = r.b(); set(&mut p, "negativity_demotion_require_both", v.to_string());
        }
        p
    });
    let dpp_params = r.opt(|r| DppParams { theta: r.f(), max_selected_rank: r.n() as u32, top_k: r.n() as u32 });
    let topic_request = r.b();
    let values = r.opt(|r| r.list(Read::f));
    let seed_tweet_id = r.n();
    let now = r.i();
    let dpp_history = r.list(|r| DppHistoryItem { tweet_id: r.n(), served_time_ms: r.i(), ..Default::default() });
    let miss = r.list(|r| r.f() as f32);
    let emb = r.list(|r| (r.n(), r.list(|r| r.f() as f32))).into_iter().collect();
    let l1 = r.list(|r| (r.n(), r.i() as i32)).into_iter().collect();
    let dim = miss.len();
    script::with(|s| { s.values = values; s.miss = miss; s.miss_at = 0; s.emb = emb; s.l1 = l1; });
    TABLE.with(|t| t.borrow_mut().clear());
    let candidates = r.list(|r| {
        let mut c = RankCandidate { tweet_id: r.n(), retweeted_tweet_id: r.n(), in_network: r.b(),
            score: r.opt(Read::f), semantic_ids: r.opt(Read::i).into_iter().map(|x| x as i32).collect(),
            fav_count: r.opt(Read::i), repost_count: r.opt(Read::i),
            phoenix_scores: Some(PhoenixScores { open_link_score: r.opt(Read::f) }), ..Default::default() };
        match r.n() {
            0 => {}
            1 => c.experiment_payload = vec![255],
            _ => {
                let p = CandidatePayload { quoted_tweet_id: r.n(),
                    content_media_source_post_ids: r.list(Read::n), content_media_ids: r.list(Read::n),
                    content_media_md5s: r.list(|r| text(r.s())), critic_value: r.opt(|r| r.f() as f32) };
                c.experiment_payload = TABLE.with(|t| { t.borrow_mut().push(p); vec![t.borrow().len() as u8 - 1] });
            }
        }
        c
    });
    let ctx = RankContext {
        dpp: base.map(|config| DppContext { store: Arc::new(embedding_store::EmbeddingStore::in_process(dim)),
            config, sid: Some(sid_client::SidClient) }),
        debias: DebiasModels::default(),
        config: params.map(|params| Arc::new(ranking_config::RankingConfig { params, rules: AuthorRulesEvaluator })),
    };
    let req = RankRequest { candidates, value_model_id: "dpp".into(), dpp_params, topic_request, seed_tweet_id,
        dpp_history, request_timestamp_ms: now as u64, ..Default::default() };
    let out = run(scoring::rank(req, ctx)).unwrap();
    line(out.iter().flat_map(|c| [c.tweet_id.to_string(), show(Some(c.score))]).collect());
}

fn debias(r: &mut Read) {
    let mut p = Params::default();
    let v = r.b(); set(&mut p, "user_debias_enabled", v.to_string());
    let v = r.b(); set(&mut p, "user_debias_use_alt_artifact", v.to_string());
    // An absent value leaves the setting out, so upstream supplies its own default.
    for k in ["alpha", "clip_logit", "max_artifact_age_secs"] {
        if let Some(v) = r.opt(Read::f) { set(&mut p, &format!("user_debias_{k}"), format!("{v:?}")); } }
    let plain = |s: &str| text(s).replace('~', " ").replace('^', &char::from(160).to_string());
    for k in ["heads", "head_alpha", "head_clip_logit"] {
        if let Some(v) = r.opt(|r| plain(r.s())) { set(&mut p, &format!("user_debias_{k}"), v); } }
    // Lean has no float parser. Its table is checked against Rust's parser here.
    for (s, v) in r.list(|r| (plain(r.s()), r.opt(Read::f))) {
        let real = s.parse::<f64>().ok();
        assert!(real.map(f64::to_bits) == v.map(f64::to_bits) || real.zip(v).is_some_and(|(a, b)| a.is_nan() && b.is_nan()), "{s:?}"); }
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_millis() as i64;
    let mut model = |r: &mut Read| r.opt(|r| Arc::new(xai_user_debias::UserDebiasModel {
        trained: now - r.i(), names: r.list(|r| r.s().to_string()),
        prediction: xai_user_debias::Prediction { user_logits: r.list(|r| r.f() as f32),
            global_logits: r.list(|r| r.f() as f32) } }));
    let models = DebiasModels { user: model(r), user_alt: model(r), user_changed_at_ms: 0 };
    let kind = r.n() as u8;
    let mut x = xai_value_model::CandidateScoringInputs::default();
    let fields = |s: &mut xai_value_model::PhoenixScores| -> Vec<*mut Option<f64>> { vec![
        &mut s.favorite_score, &mut s.reply_score, &mut s.quote_score, &mut s.retweet_score,
        &mut s.dwell_score, &mut s.not_dwelled_score, &mut s.vqv_score, &mut s.photo_expand_score,
        &mut s.report_score, &mut s.not_interested_score, &mut s.follow_author_score,
        &mut s.block_author_score, &mut s.mute_author_score, &mut s.click_score,
        &mut s.profile_click_score, &mut s.share_score, &mut s.share_via_copy_link_score,
        &mut s.share_via_dm_score, &mut s.open_link_score, &mut s.video_open_score,
        &mut s.post_unexplored_score, &mut s.quoted_click_score, &mut s.quoted_vqv_score] };
    assert_eq!(r.u(), 23);
    for f in fields(&mut x.phoenix_scores) { let v = r.opt(Read::f); unsafe { *f = v; } }
    let req = RankRequest { experiment_payload: if kind == 0 { vec![] } else { vec![kind] }, ..Default::default() };
    let mut out = value_model::recenter(&req, &p, &models, &[x.clone()]).map_or(x, |mut v| v.remove(0));
    line(fields(&mut out.phoenix_scores).into_iter().map(|f| show(unsafe { *f })).collect());
}

fn main() {
    for l in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() {
        let mut r = Read(l.split_whitespace());
        match r.s() { "rank" => rank(&mut r), "debias" => debias(&mut r), _ => {} }
    }
}
"""

HOME_MAIN = READER + """
use rustc_hash_map::FxHashMap;
use models::candidate::PostCandidate;
use models::query::ScoredPostsQuery;
use scorers::{author_cold_start::AuthorColdStart, page_decode_rerank_scorer as decode,
    page_rl_exploration_scorer as explore};
use xai_candidate_pipeline::scorer::Scorer;
use xai_vm_ranker_proto as pb;
use xai_vm_ranker_proto::RankedCandidate;
mod rustc_hash_map { pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
    pub type FxHashSet<K> = std::collections::HashSet<K>; }
use rustc_hash_map::FxHashSet;
use std::cmp::Reverse;
use params::VMRankerDppHistoryMaxItems;

pub mod models {
    pub mod candidate { #[derive(Clone, Default, Debug)] pub struct PostCandidate {
        pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>,
        pub retweeted_tweet_id: Option<u64>, pub author_followers_count: Option<i32>,
        pub view_count_on_home: Option<u64>, pub fav_count: Option<i64>, pub language_code: Option<String>,
        pub served_type: Option<i32>, pub score: Option<f64>, pub weighted_score: Option<f64>,
        pub top_heads: Vec<(String, f64, f64)>, pub page_decode_slot: Option<u32>,
        pub page_rl_exploration_prob: Option<f64> } }
    pub mod query { #[derive(Clone, Default)] pub struct ScoredPostsQuery {
        pub params: xai_feature_switches::Params, pub understood_languages: Option<Vec<String>>,
        pub in_network_only: bool, pub has_cached_posts: bool, pub topic: bool,
        pub served_history: Vec<super::super::ServedHistory> }
        impl ScoredPostsQuery { pub fn is_topic_request(&self) -> bool { self.topic } } }
}
#[derive(Clone, Copy, PartialEq)] pub struct EntityIdType(i32);
impl EntityIdType { pub const TWEET: Self = Self(0); pub const VIDEO_CAROUSEL_MODULE: Self = Self(1); }
impl std::cmp::Eq for EntityIdType {}
#[derive(Clone)] pub struct ItemIds { tweet_id: Option<i64>, source_tweet_id: Option<i64> }
#[derive(Clone)] pub struct Entry { entity_type: EntityIdType, item_ids: Option<Vec<ItemIds>> }
#[derive(Clone)] pub struct ServedHistory { served_time_ms: Option<i64>, entries: Vec<Entry>, request_type: i32 }
fn proto_request_type(x: i32) -> i32 { x }

@HISTORY@

fn merge(candidates: &[PostCandidate], mut scored: Vec<PostCandidate>, response: Resp)
    -> Vec<Result<PostCandidate, String>> {
@MERGE@
}
struct Resp { candidates: Vec<RankedCandidate> }
fn record_fallback(_: &str, _: usize) {}

fn set(q: &mut ScoredPostsQuery, k: &str, v: String) { q.params.0.insert(format!("rust_home_mixer_{k}"), v); }

fn cold(r: &mut Read) {
    let mut q = ScoredPostsQuery { topic: r.b(), ..Default::default() };
    for k in ["enable_viewer_cold_start_boost", "phoenix_moe_codivert_viewer_is_treatment",
              "phoenix_moe_codivert_viewer_is_control", "enable_cold_start_thompson_sampling"] {
        let v = r.b(); set(&mut q, k, v.to_string()); }
    for k in ["cold_start_follower_cap", "cold_start_impression_threshold", "cold_start_max_post_age_secs",
              "cold_start_slot_min", "cold_start_slot_max", "cold_start_ts_top_k"] {
        let v = r.n(); set(&mut q, k, v.to_string()); }
    for k in ["low_impressions_max_boost_position_ratio", "cold_start_beta_alpha0", "cold_start_beta_beta0",
              "cold_start_impression_scale"] { let v = r.f(); set(&mut q, k, format!("{v:?}")); }
    q.understood_languages = r.opt(|r| r.list(|r| text(r.s())));
    let (slot, draws) = (r.u(), r.list(Read::f));
    script::with(|s| { s.slot = slot; s.draws = draws.into(); s.betas.clear(); s.ages.clear(); s.author.clear(); });
    let mut scores = vec![];
    let posts = r.list(|r| {
        let (id, author) = (r.n(), r.n());
        let (t, c) = (r.b(), r.b());
        let p = PostCandidate { tweet_id: id, author_id: author,
            in_reply_to_tweet_id: r.b().then_some(1), retweeted_tweet_id: r.b().then_some(1),
            author_followers_count: r.opt(|r| r.i() as i32), view_count_on_home: r.opt(Read::n),
            fav_count: r.opt(Read::i), language_code: r.opt(|r| r.s().to_string()), ..Default::default() };
        let age = r.opt(Read::n);
        script::with(|s| { s.author.insert(author, (t, c)); if let Some(a) = age { s.ages.insert(id, a); } });
        scores.push(r.f());
        p
    });
    let cs = AuthorColdStart { author_rules: std::sync::Arc::new(xai_feature_switches::AuthorRulesEvaluator) };
    let out = cs.apply_with_decisions(&q, &posts, &scores);
    let mut o: Vec<String> = out.scores.iter().map(|&s| show(Some(s))).collect();
    o.push(out.lift.as_ref().map_or("none".into(), |l| format!("{}:{}", l.index, l.rank)));
    for i in 0..posts.len() { assert_eq!(out.lift_to_rank(i).is_some(), out.lift.as_ref().is_some_and(|l| l.index == i)); }
    script::with(|s| for (a, b) in &s.betas { o.push(show(Some(*a))); o.push(show(Some(*b))); });
    line(o);
}

fn page(r: &mut Read) {
    let mut q = ScoredPostsQuery::default();
    let v = r.b(); set(&mut q, "enable_page_decode_rerank", v.to_string());
    let v = r.b(); set(&mut q, "enable_page_rl_exploration", v.to_string());
    let v = r.n(); set(&mut q, "page_rl_exploration_top_k", v.to_string());
    let v = r.f(); set(&mut q, "page_rl_exploration_temperature", format!("{v:?}"));
    let draws = r.list(Read::f);
    script::with(|s| s.draws = draws.into());
    let mut posts = r.list(|r| PostCandidate { score: r.opt(Read::f),
        page_decode_slot: r.opt(|r| r.n() as u32), ..Default::default() });
    fn go<S: Scorer<ScoredPostsQuery, PostCandidate>>(s: S, q: &ScoredPostsQuery, posts: &mut [PostCandidate]) {
        if !s.enable(q) { return; }
        let scored = run(s.score(q, posts));
        for (p, x) in posts.iter_mut().zip(scored) { s.update(p, x.unwrap()); }
    }
    go(decode::PageDecodeRerankScorer, &q, &mut posts);
    go(explore::PageRlExplorationScorer, &q, &mut posts);
    line(posts.iter().flat_map(|p| [show(p.score), show(p.page_rl_exploration_prob)]).collect());
}

fn merged(r: &mut Read) {
    let locals = r.list(|r| PostCandidate { tweet_id: r.n(), weighted_score: Some(r.f()), score: Some(r.f()),
        ..Default::default() });
    let candidates = r.list(|r| RankedCandidate { tweet_id: r.n(), score: r.f(), weighted_score: r.opt(Read::f),
        ..Default::default() });
    let out = merge(&locals.clone(), locals, Resp { candidates });
    line(out.into_iter().flat_map(|p| { let p = p.unwrap(); [show(p.weighted_score), show(p.score)] }).collect());
}

fn history(r: &mut Read) {
    let mut q = ScoredPostsQuery::default();
    let v = r.n(); set(&mut q, "vm_ranker_dpp_history_max_items", v.to_string());
    q.served_history = r.list(|r| ServedHistory { served_time_ms: r.opt(Read::i), request_type: 0,
        entries: r.list(|r| Entry { entity_type: EntityIdType(r.i() as i32),
            item_ids: r.opt(|r| r.list(|r| ItemIds { tweet_id: r.opt(Read::i), source_tweet_id: r.opt(Read::i) })) }) });
    line(dpp_history(&q).iter().map(|h| format!("{}:{}", h.tweet_id, h.served_time_ms)).collect());
}

fn main() {
    for l in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() {
        let mut r = Read(l.split_whitespace());
        match r.s() { "cold" => cold(&mut r), "page" => page(&mut r), "merge" => merged(&mut r),
            "history" => history(&mut r), _ => {} }
    }
}
"""

# The scorer branches and the final cut. One crate plays every upstream crate that these files
# import, so the whole scoring step runs: Phoenix, immersive video, VMRanker, then selection.
SVC_MAIN = READER + r"""
extern crate self as xai_candidate_pipeline;
extern crate self as xai_recsys_proto;
extern crate self as xai_vm_ranker_proto;
extern crate self as xai_value_model;
extern crate self as xai_home_mixer_proto;
extern crate self as xai_safety_label_store_client;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

pub const SPAN_LEVEL: u8 = 0;
pub mod scorer;
pub mod selector;
pub mod candidate_pipeline {
    #[derive(Clone, Copy)] pub enum PipelineStage { Scorer, Selector }
    impl PipelineStage { pub fn stat_labels(&self, _: &'static str, _: &'static str) -> [(&'static str, &'static str); 0] { [] } }
    pub trait PipelineQuery: Send + Sync {} impl<T: Send + Sync> PipelineQuery for T {}
    pub trait PipelineCandidate: Clone + Send + Sync {} impl<T: Clone + Send + Sync> PipelineCandidate for T {}
}
pub mod pipeline_summary {
    pub struct ComponentStats;
    impl ComponentStats {
        pub fn begin(_: crate::candidate_pipeline::PipelineStage, _: &str, _: &str) -> Self { Self }
        pub fn finish_with_results<T>(self, _: &[T]) {}
        pub fn finish_with_input(self, _: usize) {}
    }
}
pub mod params;
pub mod scorers {
    pub mod author_cold_start; pub mod immersive_video_scorer; pub mod page_decode_rerank_scorer;
    pub mod phoenix_scorer; pub mod phoenix_scores_ranking_scorer; pub mod vm_ranker;
    // The value model is covered by another file of this project. Here a post's value is its
    // favorite prediction, or zero without one.
    pub mod value_model {
        use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
        pub(crate) fn weights_for(q: &ScoredPostsQuery) -> crate::ValueModelWeights {
            crate::ValueModelWeights { multiplicative: q.params.get(crate::params::ValueModelMode) == "multiplicative", ..Default::default() }
        }
        pub(crate) fn weighted_score(_: &ScoredPostsQuery, _: &crate::ValueModelWeights, c: &PostCandidate) -> f64 {
            c.phoenix_scores.favorite_score.unwrap_or(0.0)
        }
    }
    pub mod vm_ranker_engagement_labels {
        #[derive(Clone, Copy, Default)] pub struct PostLabels { pub negative_sentiment: bool, pub video_quality: crate::VideoQuality }
        impl PostLabels { pub fn with_video_quality_of(self, _: Self) -> Self { self } }
        pub async fn fetch_post_labels(_: &dyn crate::TweetSafetyLabelClient, _: Vec<u64>) -> std::collections::HashMap<u64, PostLabels> { Default::default() }
    }
    // Request construction is not compared here. The request carries IDs and local scores.
    pub mod vm_ranker_request {
        use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
        pub(crate) struct RequestShape;
        impl RequestShape {
            pub(crate) fn from_query(_: &ScoredPostsQuery) -> Self { Self }
            pub(crate) fn sends_post_topics(&self) -> bool { false }
            pub(crate) fn sends_dpp_history(&self) -> bool { false }
            pub(crate) fn sends_engagement_ineligible(&self) -> bool { false }
            pub(crate) fn build(&self, _: &ScoredPostsQuery, c: &[PostCandidate], local: &[PostCandidate],
                _: &[Option<crate::experiment::PostTopics>], _: &[super::vm_ranker_engagement_labels::PostLabels]) -> crate::RankRequest {
                crate::RankRequest { rows: c.iter().zip(local).map(|(c, l)| (c.tweet_id, l.score)).collect() }
            }
        }
    }
}
pub mod selectors { pub mod top_k_score_selector; }
pub mod sources { pub mod sid_source {
    pub fn sid_source_enabled(_: &crate::models::query::ScoredPostsQuery) -> bool { false } } }
pub mod side_effects { pub mod redis_post_candidate_cache_side_effect { pub const REDIS_TTL_SECONDS: u64 = 180; } }
pub mod util {
    use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
    pub fn short_type_name(x: &'static str) -> &'static str { x }
    pub mod video_carousel;
    pub mod video_carousel_ctr_model { #[derive(Debug)] pub struct CtrModel;
        impl CtrModel { pub fn score(&self, _: f64, _: Option<&[f32]>) -> f64 { 0.0 } } }
    pub mod xds { pub fn use_xds_for_vm_ranker_cluster(q: &super::ScoredPostsQuery, _: &str) -> bool { q.xds_gate } }
    pub mod post_engagers { pub fn record_sent_post_engagers(_: &[super::PostCandidate], _: &[u64]) {} }
    pub mod post_annotations {
        pub async fn fetch_post_topics(_: &(dyn crate::StratoClient + Send + Sync), _: &[u64], _: std::time::Duration)
            -> Option<std::collections::HashMap<u64, crate::experiment::PostTopics>> { None } }
    pub mod phoenix_request {
        use super::*; use crate::*;
        use crate::models::candidate::CandidateHelpers;
        pub fn parse_experiment_overrides(_: &str) -> HashMap<String, String> { HashMap::new() }
        pub fn author_counts_for(_: &ScoredPostsQuery, _: PhoenixCluster) -> bool { false }
        fn ids<'a>(c: impl Iterator<Item = &'a PostCandidate>) -> PredictNextActionsRequest {
            PredictNextActionsRequest { candidate_sets: vec![CandidateSet { candidates: c.map(|c| c.get_original_tweet_id()).collect() }],
                ..Default::default() } }
        pub fn build_prediction_request(_: &ScoredPostsQuery, c: &[PostCandidate], _: ProductSurface, _: i64, _: bool)
            -> PredictNextActionsRequest { ids(c.iter()) }
        pub fn build_immersive_prediction_request(_: &ScoredPostsQuery, c: &[&PostCandidate]) -> PredictNextActionsRequest {
            ids(c.iter().copied()) }
    }
    pub mod egress {
        use crate::*;
        pub struct PredictionDispatch { pub reply: Option<PredictNextActions>, pub log: Arc<Mutex<Vec<(PhoenixCluster, Vec<u64>, bool)>>> }
        impl PredictionDispatch {
            pub async fn predict(&self, _: &models::query::ScoredPostsQuery, c: PhoenixCluster, r: PredictNextActionsRequest)
                -> Result<PredictNextActions, String> {
                self.log.lock().unwrap().push((c, r.candidate_sets.first().map_or(vec![], |s| s.candidates.clone()), r.vm_rank.is_some()));
                self.reply.clone().ok_or("scripted failure".to_string())
            }
        }
    }
}
pub mod clients { pub mod vm_ranker_client {
    use crate::*;
    #[derive(Clone, Copy, Debug)] pub enum VMRankerCluster { Experiment1 }
    impl VMRankerCluster {
        pub fn parse(_: &str) -> Self { Self::Experiment1 }
        pub fn host(&self) -> &'static str { "" }
        pub fn gate_name(&self) -> String { format!("{self:?}") }
    }
    pub trait VMRankerClient: Send + Sync {
        fn rank(&self, c: VMRankerCluster, r: RankRequest) -> std::pin::Pin<Box<dyn Future<Output = Result<RankResponse, String>>>>; }
} }
pub struct Ranker { reply: Option<RankResponse>, name: u8, calls: Arc<Mutex<Vec<u8>>> }
impl clients::vm_ranker_client::VMRankerClient for Ranker {
    fn rank(&self, _: clients::vm_ranker_client::VMRankerCluster, _: RankRequest)
        -> std::pin::Pin<Box<dyn Future<Output = Result<RankResponse, String>>>> {
        self.calls.lock().unwrap().push(self.name);
        Box::pin(std::future::ready(self.reply.clone().ok_or("scripted failure".to_string())))
    }
}
pub trait StratoClient {} pub trait TweetSafetyLabelClient: Send + Sync {}
struct Nobody; impl StratoClient for Nobody {} impl TweetSafetyLabelClient for Nobody {}

pub mod component_library {
    pub mod egress { pub use crate::util::egress::PredictionDispatch; }
    pub mod clients { pub use crate::StratoClient;
        pub mod phoenix_prediction_client { pub use crate::{PhoenixCluster, PredictNextActions}; } }
    pub mod models { pub use crate::PhoenixScores; }
    pub mod utils {
        pub fn current_timestamp_millis() -> Option<u64> { Some(5) }
        pub fn duration_since_creation_opt(id: u64) -> Option<std::time::Duration> {
            script::with(|s| s.ages.get(&id).map(|&ms| std::time::Duration::from_millis(ms))) } }
}
#[derive(Clone, Copy, Debug, PartialEq)] pub enum PhoenixCluster { Experiment1Fou, Experiment2Fou, Other(u64) }
impl PhoenixCluster { pub fn parse(s: &str) -> Self { match s { "Experiment1Fou" => Self::Experiment1Fou,
    "Experiment2Fou" => Self::Experiment2Fou, _ => Self::Other(s.bytes().filter(u8::is_ascii_digit).fold(0, |a, b| a * 10 + (b - 48) as u64)) } } }
#[derive(Clone, Default, Debug)] pub struct PhoenixScores {
    pub favorite_score: Option<f64>, pub video_open_score: Option<f64>, pub vqv_score: Option<f64>, pub dwell_time: Option<f64>,
    pub not_interested_score: Option<f64>, pub completion_score: Option<f64>, pub home_video_continuation_secs: Option<f64>,
    pub home_profile_visit_secs: Option<f64>, pub home_future_time_5m_secs: Option<f64>, pub continuous_values: BTreeMap<i32, f32> }
#[derive(Clone, Copy, Debug)] pub struct PredictedSlate; #[derive(Clone, Copy, Debug)] pub struct Pick { pub tweet_id: u64, pub prob: f64 }
impl From<PredictedSlate> for models::candidate::SlateContext { fn from(_: PredictedSlate) -> Self { Self } }
#[derive(Clone, Default, Debug)] pub struct VmRankResult { pub error: String, pub rank_response: prost::bytes::Bytes, pub critic_cache_blob: prost::bytes::Bytes }
#[derive(Clone, Default)] pub struct PredictNextActions { rows: HashMap<u64, Row>, picks: Vec<Pick>, vm: Option<VmRankResult> }
#[derive(Clone, Default)] pub struct Row { scores: PhoenixScores, done: Option<f64>, continuous: HashMap<usize, f64> }
impl PredictNextActions {
    fn row(&self, id: &u64) -> Row { self.rows.get(id).cloned().unwrap_or_default() }
    pub fn candidate_scores(&self, id: &u64) -> PhoenixScores { self.row(id).scores }
    pub fn candidate_action_prob(&self, id: &u64, c: usize) -> Option<f64> { if c == 58 { self.row(id).done } else { None } }
    pub fn candidate_continuous_value(&self, id: &u64, c: usize) -> Option<f64> { self.row(id).continuous.get(&c).copied() }
    pub fn candidate_backbone_scores(&self, _: &u64) -> Option<PhoenixScores> { None }
    pub fn candidate_slate_context(&self, _: &u64) -> Option<PredictedSlate> { None }
    pub fn page_decode_picks(&self) -> &[Pick] { &self.picks }
    pub fn vm_rank_result(&self) -> Option<&VmRankResult> { self.vm.as_ref() }
}
#[derive(Clone, Default)] pub struct CandidateSet { pub candidates: Vec<u64> }
#[derive(Clone, Default)] pub struct UserContext { pub followed_users: Option<FollowedUsers> }
#[derive(Clone, Default)] pub struct FollowedUsers { pub user_ids: Vec<u64> }
#[derive(Clone, Default)] pub struct ClientContext { pub app_id: i64 }
#[derive(Clone, Default)] pub struct VmRankSpec { pub vm_ranker_host: String, pub eta: f32, pub prior_tau: f32, pub cache_top_k: u32,
    pub cached_critic_blob: prost::bytes::Bytes, pub cached_rank_request: prost::bytes::Bytes }
#[derive(Clone, Default)] pub struct PredictNextActionsRequest { pub metadata: String, pub columnar_sequences: Vec<prost::bytes::Bytes>,
    pub client_context: Option<ClientContext>, pub page_decode: Option<PageDecodeParams>, pub vm_rank: Option<VmRankSpec>,
    pub experiment_overrides: HashMap<String, String>, pub candidate_sets: Vec<CandidateSet>, pub user_context: Option<UserContext> }
pub enum ProductSurface { HomeTimelineRanking, HomeTimelineRankedFollowing }
@PROTO@
@RECSYS@
#[derive(Clone, Default)] pub struct RankRequest { pub rows: Vec<(u64, Option<f64>)> }
impl prost::Message for RankRequest { fn decode(_: &[u8]) -> Result<Self, ()> { Err(()) } }
#[derive(Clone, Default, Debug)] pub struct RankResponse { pub candidates: Vec<RankedCandidate> }
#[derive(Clone, Default, Debug)] pub struct TopHead { pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Default, Debug)] pub struct RankedCandidate { pub tweet_id: u64, pub score: f64, pub weighted_score: Option<f64>, pub top_heads: Vec<TopHead> }
thread_local! { static REPLIES: std::cell::RefCell<Vec<RankResponse>> = Default::default(); }
impl prost::Message for RankResponse { fn decode(b: &[u8]) -> Result<Self, ()> {
    if b[0] == 255 { Err(()) } else { REPLIES.with(|r| Ok(r.borrow()[b[0] as usize].clone())) } } }
pub mod experiment { #[derive(Clone)] pub struct PostTopics; }
pub const VALUE_MODEL_MULTIPLICATIVE: &str = "multiplicative";
#[derive(Clone, Debug, Default)] pub struct ValueModelWeights { pub multiplicative: bool, pub cont_dwell_time: f64, pub video_continuation: f64 }
impl ValueModelWeights { pub fn set_multiplicative(&mut self, m: &str, _: f64, _: f64, _: f64) { self.multiplicative = m == VALUE_MODEL_MULTIPLICATIVE; } }
#[derive(Clone, Copy, Debug, PartialEq)] pub enum ServedType { ForYouPhoenixRetrievalPopularVideo, ForYouPhoenixRetrievalMoe, Other }
#[derive(Clone, Copy, Default, Debug)] pub struct VideoQuality;
impl VideoQuality { pub fn union(self, _: Self) -> Self { self } }

pub mod models {
    pub mod candidate {
        pub use crate::PhoenixScores;
        #[derive(Clone, Copy, Debug)] pub struct SlateContext;
        #[derive(Clone, Debug)] pub struct RankerVmRank { pub response: crate::RankResponse, pub critic_cache_blob: prost::bytes::Bytes }
        #[derive(Clone, Debug)] pub struct RetrievalSource { pub served_type: crate::ServedType }
        #[derive(Clone, Default, Debug)] pub struct ContentMedia { pub source_post_ids: Vec<u64> }
        #[derive(Clone, Default, Debug)] pub struct PostCandidate {
            pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>,
            pub retweeted_user_id: Option<u64>, pub quoted_tweet_id: Option<u64>, pub phoenix_scores: PhoenixScores,
            pub prediction_request_id: Option<u64>, pub last_scored_at_ms: Option<u64>, pub weighted_score: Option<f64>,
            pub score: Option<f64>, pub cold_start_lift_to_rank: Option<u32>, pub slate_context: Option<Box<SlateContext>>,
            pub top_heads: Vec<(String, f64, f64)>, pub served_slate_context: Option<Box<SlateContext>>,
            pub reranker_head_tag: Option<u32>, pub page_decode_slot: Option<u32>, pub page_decode_prob: Option<f64>,
            pub ranker_vm_rank: Option<std::sync::Arc<RankerVmRank>>, pub backbone_scores: Option<Box<PhoenixScores>>,
            pub immersive_scores: Option<PhoenixScores>, pub video_embedding: Option<Vec<f32>>, pub served_type: Option<i32>,
            pub retrieval_sources: Vec<RetrievalSource>, pub has_video: Option<bool>, pub media_count: Option<i32>,
            pub video_aspect_ratio: Option<f32>, pub video_media_id: Option<u64>, pub video_md5_hashes: Option<Vec<String>>,
            pub video_carousel_extra: bool, pub carousel_only: bool, pub semantic_ids: Option<Vec<i32>>,
            pub content_media: Option<ContentMedia>, pub negative_sentiment: bool, pub video_quality: crate::VideoQuality,
            pub author_followers_count: Option<i32>, pub view_count_on_home: Option<u64>, pub fav_count: Option<i64>,
            pub language_code: Option<String> }
        pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; fn get_original_author_id(&self) -> u64;
            fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]>; }
        impl CandidateHelpers for PostCandidate {
            fn get_original_tweet_id(&self) -> u64 { self.retweeted_tweet_id.unwrap_or(self.tweet_id) }
            fn get_original_author_id(&self) -> u64 { self.retweeted_user_id.unwrap_or(self.author_id) }
            fn semantic_id_prefix(&self, _: usize) -> Option<&[i32]> { None }
        }
    }
    pub mod query {
        #[derive(Clone, Copy, Default, PartialEq, Debug)] pub enum RequestType { ForYou, #[default] RankedFollowing }
        #[derive(Clone, Debug)] pub struct Decider(pub Vec<&'static str>);
        impl Decider { pub fn enabled(&self, k: &str) -> bool { self.0.contains(&k) } }
        #[derive(Clone, Default, Debug)] pub struct Metadata { pub length: u64 }
        #[derive(Clone, Default, Debug)] pub struct Sequence { pub metadata: Option<Metadata> }
        #[derive(Clone, Default, Debug)] pub struct Served { pub served_time_ms: Option<i64> }
        #[derive(Clone, Default)] pub struct ScoredPostsQuery {
            pub params: xai_feature_switches::Params, pub request_type: RequestType, pub has_cached_posts: bool,
            pub rescore_cached_posts: bool, pub decider: Option<Decider>, pub scoring_sequence: Option<Sequence>,
            pub columnar_scoring_sequence: Option<prost::bytes::Bytes>, pub immersive_columnar_scoring_sequence: Option<prost::bytes::Bytes>,
            pub in_network_only: bool, pub request_time_ms: i64, pub request_id: u64, pub prediction_id: u64, pub client_app_id: i32,
            pub cached_critic_blob: Option<prost::bytes::Bytes>, pub served_history: Vec<Served>, pub is_bottom_request: bool,
            pub video_carousel_hidden: bool, pub video_carousel_eligible: bool,
            pub video_carousel_ctr_model: std::sync::OnceLock<std::sync::Arc<crate::util::video_carousel_ctr_model::CtrModel>>,
            pub seen_carousel_video_ids: std::collections::HashSet<u64>, pub understood_languages: Option<Vec<String>>, pub xds_gate: bool }
        impl std::fmt::Debug for ScoredPostsQuery { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { Ok(()) } }
        impl ScoredPostsQuery {
            pub fn is_topic_request(&self) -> bool { false }
            @REUSES@
        }
    }
}

use candidate_pipeline::PipelineStage;
use models::{candidate::*, query::*};
use scorer::Scorer; use selector::Selector;

fn set(q: &mut ScoredPostsQuery, k: &str, v: String) { q.params.0.insert(format!("rust_home_mixer_{k}"), v); }
fn step<S: Scorer<ScoredPostsQuery, PostCandidate>>(s: &S, q: &ScoredPostsQuery, posts: &mut [PostCandidate]) {
    if s.enable(q) { let scored = run(s.run(q, posts, PipelineStage::Scorer)); s.update_all(posts, scored); }
}
fn reply(r: &mut Read) -> RankResponse {
    RankResponse { candidates: r.list(|r| RankedCandidate { tweet_id: r.n(), score: r.f(), weighted_score: r.opt(Read::f), ..Default::default() }) }
}
fn vm_result(r: &mut Read) -> VmRankResult {
    let error = if r.b() { "scripted".to_string() } else { String::new() };
    let blank = r.b();
    let body = r.opt(reply).map_or(255, |x| REPLIES.with(|t| { t.borrow_mut().push(x); t.borrow().len() as u8 - 1 }));
    VmRankResult { error, rank_response: if blank { vec![] } else { vec![body] }.into(), ..Default::default() }
}

fn service(r: &mut Read) {
    assert!(std::mem::size_of::<PostCandidate>() >= 256);
    REPLIES.with(|t| t.borrow_mut().clear());
    let mut q = ScoredPostsQuery::default();
    q.has_cached_posts = r.b(); q.rescore_cached_posts = r.b();
    q.decider = r.opt(|r| { let mut d = vec![];
        for k in ["disable_home_mixer_phoenix_ranker", "override_qf_use_experiment2_fou", "override_qf_use_experiment1_fou"] {
            if r.b() { d.push(k); } } Decider(d) });
    q.scoring_sequence = r.opt(|r| Sequence { metadata: r.opt(|r| Metadata { length: r.n() }) });
    if let Some(v) = r.opt(|r| r.s().to_string()) { set(&mut q, "phoenix_inference_cluster_id", v); }
    if let Some(v) = r.opt(|r| r.s().to_string()) { set(&mut q, "phoenix_ranker_new_user_inference_cluster_id", v); }
    if let Some(v) = r.opt(Read::n) { set(&mut q, "phoenix_ranker_new_user_history_threshold", v.to_string()); }
    if let Some(v) = r.opt(Read::b) { set(&mut q, "enable_home_excursion_scores", v.to_string()); }
    let v = r.b(); set(&mut q, "enable_ranker_vm_rank", v.to_string());
    let v = r.list(|r| r.s().to_string()).join(","); if !v.is_empty() { set(&mut q, "vm_ranker_continuous_indices", v); }
    if r.b() { q.request_type = RequestType::ForYou; }
    if let Some(v) = r.opt(Read::b) { set(&mut q, "enable_video_carousel", v.to_string()); }
    q.video_carousel_hidden = r.b(); q.is_bottom_request = r.b(); q.video_carousel_eligible = r.b();
    if let Some(v) = r.opt(Read::f) { set(&mut q, "video_carousel_immersive_vqv_weight", format!("{v:?}")); }
    if let Some(v) = r.opt(Read::f) { set(&mut q, "video_carousel_open_times_immersive_dwell_weight", format!("{v:?}")); }
    if r.b() { q.immersive_columnar_scoring_sequence = Some(vec![1].into()); }
    if r.b() { set(&mut q, "value_model_mode", "multiplicative".into()); }
    let v = r.b(); set(&mut q, "enable_cached_critic", v.to_string());
    if let Some(v) = r.opt(Read::f) { set(&mut q, "page_decode_eta", format!("{v:?}")); }
    q.cached_critic_blob = r.opt(|r| if r.b() { vec![1] } else { vec![] }.into());
    q.xds_gate = r.b();
    if let Some(v) = r.opt(Read::b) { set(&mut q, "vm_ranker_enable_fallback", v.to_string()); }
    if let Some(v) = r.opt(Read::b) { set(&mut q, "enable_viewer_cold_start_boost", v.to_string()); }
    let draws = r.list(Read::f);
    script::with(|s| { s.slot = 0; s.draws = draws.into(); s.betas.clear(); s.ages.clear(); s.author.clear(); });

    let phoenix = r.opt(|r| PredictNextActions {
        rows: r.list(|r| (r.n(), Row { scores: PhoenixScores { favorite_score: r.opt(Read::f), video_open_score: r.opt(Read::f),
            home_video_continuation_secs: r.opt(Read::f), home_profile_visit_secs: r.opt(Read::f), ..Default::default() },
            done: r.opt(Read::f), continuous: r.list(|r| (r.u(), r.f())).into_iter().collect() })).into_iter().collect(),
        picks: r.list(|r| Pick { tweet_id: r.n(), prob: r.f() }), vm: r.opt(vm_result) });
    let immersive = r.opt(|r| PredictNextActions { rows: r.list(|r| (r.n(), Row { scores: PhoenixScores {
        vqv_score: Some(r.f()), ..Default::default() }, ..Default::default() })).into_iter().collect(), ..Default::default() });
    let critic = r.opt(|r| r.opt(|r| PredictNextActions { vm: r.opt(vm_result), ..Default::default() }));
    let calls = Arc::new(Mutex::new(vec![]));
    let xds = r.opt(|r| r.opt(reply));
    let dns = r.opt(reply);
    let mut posts = r.list(|r| {
        let mut p = PostCandidate { tweet_id: r.n(), retweeted_tweet_id: r.opt(Read::n), has_video: r.opt(Read::b),
            media_count: r.opt(|r| r.i() as i32), in_reply_to_tweet_id: r.opt(Read::n), ..Default::default() };
        p.phoenix_scores.favorite_score = r.opt(Read::f); p.phoenix_scores.video_open_score = r.opt(Read::f);
        p.immersive_scores = r.opt(|r| PhoenixScores { vqv_score: Some(r.f()), ..Default::default() });
        p.weighted_score = r.opt(Read::f);
        p.ranker_vm_rank = r.opt(|r| Arc::new(RankerVmRank { response: reply(r), critic_cache_blob: Default::default() }));
        if r.b() { p.author_followers_count = Some(100); p.view_count_on_home = Some(10); script::with(|s| { s.ages.insert(p.tweet_id, 1000); }); }
        p.carousel_only = r.b();
        p });

    let log = Arc::new(Mutex::new(vec![]));
    let dispatch = |reply: Option<PredictNextActions>| util::egress::PredictionDispatch { reply, log: log.clone() };
    let mut out = vec![];
    let show_calls = |out: &mut Vec<String>| { let l = std::mem::take(&mut *log.lock().unwrap());
        out.push(l.iter().map(|(c, ids, vm)| format!("{c:?}/{}/{vm}", ids.iter().map(u64::to_string).collect::<Vec<_>>().join(","))).collect::<Vec<_>>().join(";") + "|"); };

    step(&scorers::phoenix_scorer::PhoenixScorer { dispatch: dispatch(phoenix) }, &q, &mut posts);
    show_calls(&mut out);
    for p in &posts {
        let s = &p.phoenix_scores;
        out.extend([show(s.favorite_score), show(s.completion_score), show(s.home_video_continuation_secs), show(s.home_profile_visit_secs),
            show(s.home_future_time_5m_secs), s.continuous_values.iter().map(|(k, v)| format!("{k}:{}", (*v as f64).to_bits())).collect::<Vec<_>>().join(",") + "|",
            p.page_decode_slot.map_or("-".into(), |x| x.to_string()), show(p.page_decode_prob), p.ranker_vm_rank.is_some().to_string()]);
    }
    let video = scorers::immersive_video_scorer::ImmersiveVideoScorer { dispatch: dispatch(immersive) };
    for _ in 0..2 {
        step(&video, &q, &mut posts);
        show_calls(&mut out);
        out.extend(posts.iter().map(|p| show(p.immersive_scores.as_ref().and_then(|s| s.vqv_score))));
    }
    let mut own = posts.clone();
    step(&scorers::phoenix_scores_ranking_scorer::PhoenixScoresRankingScorer, &q, &mut own);
    out.extend(own.iter().flat_map(|p| [show(p.weighted_score), show(p.score)]));
    let client = |reply, name| Arc::new(Ranker { reply, name, calls: calls.clone() }) as Arc<dyn clients::vm_ranker_client::VMRankerClient>;
    let ranker = scorers::vm_ranker::VMRanker { client: client(dns, 1), xds_client: xds.map(|x| client(x, 0)),
        phoenix_dispatch: critic.map(dispatch), strato_client: Arc::new(Nobody), safety_label_client: Arc::new(Nobody),
        author_cold_start: scorers::author_cold_start::AuthorColdStart { author_rules: Arc::new(xai_feature_switches::AuthorRulesEvaluator) } };
    step(&ranker, &q, &mut posts);
    out.push(log.lock().unwrap().len().to_string());
    out.push(format!("{:?}", calls.lock().unwrap()).replace(' ', ""));
    out.extend(posts.iter().flat_map(|p| [show(p.weighted_score), show(p.score), p.cold_start_lift_to_rank.map_or("-".into(), |x| x.to_string())]));
    let cut = selectors::top_k_score_selector::TopKScoreSelector.run(&q, posts, PipelineStage::Selector);
    out.push(cut.selected.iter().filter(|p| !p.video_carousel_extra).map(|p| p.tweet_id.to_string()).collect::<Vec<_>>().join(",") + "|");
    line(out);
}

// A scorer that returns exactly what the script says, through the real `run` and `update_all`.
struct Fixed(Vec<Option<u64>>);
impl Scorer<(), u64> for Fixed {
    async fn score(&self, _: &(), _: &[u64]) -> Vec<Result<u64, String>> { self.0.iter().map(|x| x.ok_or("scripted".to_string())).collect() }
    fn update(&self, c: &mut u64, s: u64) { *c = *c * 1000 + s; }
}
fn stage(r: &mut Read) {
    let mut posts = r.list(Read::n);
    let s = Fixed(r.list(|r| r.opt(Read::n)));
    let scored = run(s.run(&(), &posts, PipelineStage::Scorer));
    s.update_all(&mut posts, scored);
    line(posts.iter().map(u64::to_string).collect());
}

fn main() {
    for l in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() {
        let mut r = Read(l.split_whitespace());
        match r.s() { "service" => service(&mut r), "stage" => stage(&mut r), _ => {} }
    }
}
"""

RECSYS = """
#[derive(Clone, Default, Debug)] pub struct PageDecodeParams { @A@ }
#[derive(Clone, Default, Debug)] pub struct RankingScoreWeights { @B@ }
"""

# ---------------------------------------------------------------- Lean side

LEAN_MAIN = r"""
import Reranking
open ForYou.Rerank

abbrev R := StateM (List String)
def tok : R String := do match (← get) with | x :: xs => set xs; pure x | [] => panic! "tokens"
def rn : R Nat := return (← tok).toNat!
def ri : R Int := return (← tok).toInt!
def rb : R Bool := return (← rn) == 1
def rf : R Float := return Float.ofBits (← rn).toUInt64
def rl {β : Type} (g : R β) : R (List β) := do (List.replicate (← rn) ()).mapM fun _ => g
def ro {β : Type} (g : R β) : R (Option β) := do if (← rb) then return some (← g) else return none
def rt : R String := return let s := (← tok); if s == "_" then "" else s
def sf (x : Option Float) : String := x.elim "-" fun x => s!"f{x.toBits.toNat}"
def out (xs : List String) : String := if xs.isEmpty then "." else " ".intercalate xs

def rank : R String := do
  let base ← ro do return ({ topK := ← rn, theta := ← rf, maxRank := ← rn } : Config Float)
  let params ← ro do
    let on ← rb; let topic ← rb; let dd ← rb; let md ← rb; let go ← rb
    let cw ← rf; let theta ← rf; let half ← rf; let lambda ← rf
    let ck ← rn; let mr ← rn; let w ← rn
    let dem ← ro do
      let m ← rf; let r ← rf; let o ← rf
      return ({ multiplier := m, repostLike := r, openLink := o, minLikes := ← rn,
                reference := ← rn, requireBoth := ← rb } : Demotion Float)
    return ({ dppEnabled := on, topicDpp := topic, demotion := dem, dedup := dd, useMd5 := md,
              criticWeight := cw, criticTopK := ck, theta := theta, maxRank := mr, greedyOrder := go,
              window := w, half := half, lambda := lambda } : Params Float)
  let over ← ro do return ({ theta := ← rf, maxRank := ← rn, topK := ← rn } : Overrides Float)
  let topic ← rb
  let values ← ro (rl rf)
  let seed ← rn
  let now ← ri
  let history ← rl do return (⟨← rn, ← ri⟩ : Served)
  let miss ← rl rf
  let emb ← rl do return ((← rn), (← rl rf).toArray)
  let l1 ← rl do return ((← rn), ← ri)
  -- random_unit_embedding on a scripted one-hot or all-zero draw
  let unit := if miss.all (· == 0) then (miss.zipIdx.map fun (_, i) => if i == 0 then 1.0 else 0.0) else miss
  let st : Store Float := {
    resolve := fun id => match lookup id emb with | some e => (e, false) | none => (unit.toArray, true)
    l1 := fun id => lookup id l1 }
  let cands ← rl do
    let c : Cand Float := {
      tweet := ← rn, repostOf := ← rn, inNetwork := ← rb, score := ← ro rf, sid := ← ro ri, favs := ← ro ri, reposts := ← ro ri, openLink := ← ro rf }
    if (← rn) < 2 then return c else
      return { c with quoted := ← rn, sources := ← rl rn, media := ← rl rn, md5s := ← rl rt, critic := ← ro rf }
  let r : Request Float := ⟨cands, seed, history, now⟩
  return out ((ForYou.Rerank.rank st base params over topic r values).flatMap fun (t, s) => [toString t, sf (some s)])

def debias : R String := do
  let enabled ← rb; let useAlt ← rb
  let alpha ← ro rf; let clip ← ro rf; let maxAgeSecs ← ro rf
  let plain := fun (s : String) => (s.replace "~" " ").replace "^" "\u00a0"
  let heads ← ro rt; let ha ← ro rt; let hc ← ro rt
  let table ← rl do return (plain (← rt), ← ro rf)
  let model : R (Option (Artifact Float)) := ro do
    return { ageMs := ← ri, names := ← rl tok, user := ← rl rf, global := ← rl rf }
  let prod ← model; let alt ← model
  let kind ← rn
  let xs ← rl (ro rf)
  let base : DebiasText Float := publishedDebias
  let d : DebiasText Float := {
    enabled := enabled, alpha := alpha.getD base.alpha, clip := clip.getD base.clip, useAlt := useAlt
    maxAgeSecs := maxAgeSecs.getD base.maxAgeSecs, heads := (heads.map plain).getD base.heads
    headAlpha := (ha.map plain).getD base.headAlpha, headClip := (hc.map plain).getD base.headClip }
  let parse := fun s => (table.find? (·.1 == s)).bind (·.2)
  let seq : Except Skip Unit := match kind with
    | 1 => .ok () | 2 => .error .sequenceError | 4 => .error .featureMismatch | _ => .error .noSequence
  let s : Heads Float := fun h => ((fields.idxOf? h).bind (xs[·]?)).join
  return out (fields.map fun h => sf (recenterAll parse d prod alt seq s h))

def cold : R String := do
  let topic ← rb; let enabled ← rb; let vt ← rb; let vc ← rb; let thompson ← rb
  let cap ← rn; let threshold ← rn; let age ← rn; let lo ← rn; let hi ← rn; let topK ← rn
  let ratio ← rf; let alpha0 ← rf; let beta0 ← rf; let scale ← rf
  let langs ← ro (rl rt)
  let slot ← rn; let draws ← rl rf
  let c : Cold Float := {
    enabled := enabled, arm := viewerArm vt vc, followerCap := cap, threshold := threshold,
    maxAgeSecs := age, ratio := ratio, slotMin := lo, slotMax := hi, thompson := thompson, alpha0 := alpha0,
    beta0 := beta0, scale := scale, topK := topK, languages := viewerLanguages langs }
  let rows ← rl do
    let _ ← rn; let _ ← rn; let t ← rb; let ct ← rb
    let p : ColdPost := {
      corpus := authorCorpus t ct, reply := ← rb, repost := ← rb, followers := ← ro ri,
      views := ← ro rn, favs := ← ro ri, language := ← ro tok, ageMs := ← ro rn }
    return (p, ← rf)
  let posts := rows.map (·.1); let scores := rows.map (·.2)
  let (s, l) := coldStart c topic posts scores (fun a b => a + slot % (b - a)) (nth draws)
  let ran := !topic && enabled && (coldTarget c scores fun a _ => a).isSome && thompson && topK != 0 &&
    alpha0 > 0 && beta0 > 0
  let betas := if ran then (coldEligible c posts scores).flatMap fun i =>
    let b := posterior c (posts[i]?.getD {}); [sf (some b.a), sf (some b.b)] else []
  return out (s.map (sf ∘ some) ++ [l.elim "none" fun l => s!"{l.index}:{l.rank}"] ++ betas)

def page : R String := do
  let dec ← rb; let exp ← rb; let k ← rn; let t ← rf; let draws ← rl rf
  let rows ← rl do return ((← ro rf), ← ro rn)
  let slots := rows.map (·.2)
  let a := pageDecode dec (rows.map (·.1)) slots
  let (s, p) := pageExplore exp dec slots a k t (nth draws)
  return out ((s.zip p).flatMap fun (s, p) => [sf s, sf p])

def merged : R String := do
  let locals ← rl do return ((← rn), (⟨← rf, ← rf⟩ : Local Float))
  let rs ← rl do return ({ tweet := ← rn, score := ← rf, weighted := ← ro rf } : Ranked Float)
  return out ((vmScore (some rs) locals).flatMap fun l => [sf (some l.weighted), sf (some l.score)])

def history : R String := do
  let cap ← rn
  let rs ← rl do
    let time ← ro ri
    let es ← rl do
      let ty ← ri
      let ids ← ro (rl do let a ← ro ri; let b ← ro ri; return ((b <|> a).getD (-1) : Int))
      return if ty == 0 || ty == 1 then ids.getD [] else []
    return (⟨time, es.flatten⟩ : Response)
  return out ((dppHistory cap rs).map fun s => s!"{s.tweet}:{s.time}")

def reply : R (List (Ranked Float)) := rl do return { tweet := ← rn, score := ← rf, weighted := ← ro rf }
def vmResult : R (VmReply (List (Ranked Float))) := do return { failed := ← rb, blank := ← rb, decoded := ← ro reply }
def cluster (s : String) : Cluster :=
  if s == "Experiment1Fou" then .exp1Fou else if s == "Experiment2Fou" then .exp2Fou
  else .other (s.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - 48) else n) 0)
def showCluster : Cluster → String
  | .exp1Fou => "Experiment1Fou" | .exp2Fou => "Experiment2Fou" | .other n => s!"Other({n})"
def commas (xs : List String) : String := ",".intercalate xs

structure Post where
  tweet : Nat
  original : Nat
  video : VideoPost Float Float
  heads : Option Float
  cached : Option Float
  ranking : Option (List (Ranked Float))
  fresh : Bool
  reply : Bool
  repost : Bool
  carouselOnly : Bool

def service : R String := do
  let hasCached ← rb; let rescore ← rb
  let decider ← ro do let k ← rb; let e2 ← rb; let e1 ← rb; return (k, e2, e1)
  let sequence ← ro (ro rn)
  let configured := cluster ((← ro tok).getD "Experiment1Fou")
  let newUser := cluster ((← ro tok).getD "Experiment1Fou")
  let threshold := (← ro rn).getD 0
  let excursion := (← ro rb).getD true
  let vmRank ← rb
  let indices ← rl rn
  let forYou ← rb; let switchOn := (← ro rb).getD false
  let hidden ← rb; let bottom ← rb; let eligible ← rb
  let vqvWeight := (← ro rf).getD 0; let dwellWeight := (← ro rf).getD 0
  let hasImmersive ← rb
  let multiplicative ← rb
  let criticOn ← rb; let eta := (← ro rf).getD 0; let blob ← ro rb
  let xdsGate ← rb; let dnsFallback := (← ro rb).getD false; let coldOn := (← ro rb).getD true
  let draws ← rl rf
  let phoenix ← ro do
    let rows ← rl do
      let id ← rn; let heads ← ro rf; let vopen ← ro rf; let watch ← ro rf; let visit ← ro rf; let done ← ro rf
      return (id, heads, vopen, watch, visit, done, ← rl do return ((← rn), ← rf))
    let picks ← rl do return ((← rn), ← rf)
    let ranking ← ro vmResult
    let at_ := fun id => lookup id rows
    let p : Prediction Float (List (Ranked Float)) := {
      heads := fun id => (at_ id).bind (·.1)
      watch := fun id => (at_ id).bind (·.2.2.1)
      visit := fun id => (at_ id).bind (·.2.2.2.1)
      action := fun id c => if c == 58 then (at_ id).bind (·.2.2.2.2.1) else none
      continuous := fun id c => (at_ id).bind fun x => lookup c x.2.2.2.2.2
      picks := picks, ranking := ranking }
    return (p, fun id => (at_ id).bind (·.2.1))
  let immersive ← ro do let rows ← rl do return ((← rn), ← rf)
                        return fun id => lookup id rows
  let critic ← ro (ro (ro vmResult))
  let xds ← ro (ro reply)
  let dns ← ro reply
  let posts ← rl do
    let t ← rn; let rt ← ro rn; let video ← ro rb; let media ← ro ri; let parent ← ro rn
    let heads ← ro rf; let vopen ← ro rf; let imm ← ro rf; let cached ← ro rf; let ranking ← ro reply
    let fresh ← rb; let only ← rb
    return ({
              tweet := t, original := rt.getD t, heads := heads, cached := cached, ranking := ranking, fresh := fresh
              video := { original := rt.getD t, video := video, media := media, reply := parent.isSome, videoOpen := vopen, immersive := imm }
              reply := parent.isSome, repost := rt.isSome, carouselOnly := only } : Post)
  -- Phoenix
  let flags : PhoenixFlags := {
    hasCached := hasCached, rescore := rescore, killed := decider.any (·.1), sequence := sequence.isSome
    excursion := excursion, vmRank := vmRank, indices := indices }
  let on := !(reusesCached flags || flags.killed)
  let chosen := resolveCluster configured newUser threshold (sequence.bind id) (decider.map (·.2))
  let call := if on && sequence.isSome then s!"{showCluster chosen}/{commas (posts.map (toString ·.original))}/{vmRank}|" else "|"
  let before := posts.map fun p => (p.original, ({ heads := p.heads, ranking := p.ranking } : PhoenixFields Float (List (Ranked Float))))
  let fields := (phoenixStep flags (phoenix.map (·.1)) before).map (·.2)
  let first := fields.flatMap fun f => [sf f.heads, sf f.completion, sf f.watch, sf f.visit, sf f.future,
    commas (f.continuous.map fun (k, v) => s!"{k}:{v.toBits.toNat}") ++ "|", f.slot.elim "-" (toString ·.1), sf (f.slot.map (·.2)),
    toString f.ranking.isSome]
  -- immersive video. Its eligibility reads the video-open head that Phoenix just wrote.
  let vopen := fun (p : Post) => if !on then p.video.videoOpen else if sequence.isNone then none else
    match phoenix with | none => p.video.videoOpen | some r => r.2 p.original
  let videos := posts.map fun p => { p.video with videoOpen := vopen p }
  let von := immersiveOn ({
    forYou := forYou, switchOn := switchOn, hidden := hidden, bottom := bottom, eligible := eligible
    vqvWeight := vqvWeight, dwellWeight := dwellWeight, sequence := hasImmersive } : Carousel Float)
  let ask := fun vs => if von && !(askedImmersive vs).isEmpty then
    s!"{showCluster (.other 3)}/{commas ((askedImmersive vs).map toString)}/false|" else "|"
  -- a video that the reply does not know gets an empty record, printed like a missing one
  let once := immersiveStep von (immersive.map fun f id => (f id).getD (0.0 / 0.0)) videos
  let twice := immersiveStep von (immersive.map fun f id => (f id).getD (0.0 / 0.0)) once
  let si := fun (v : VideoPost Float Float) => sf (v.immersive.filter (!·.isNaN))
  -- VMRanker
  let value := fun (f : PhoenixFields Float (List (Ranked Float))) => f.heads.getD 0.0
  let cands := (posts.zip fields).map fun (p, f) => (p.tweet, p.cached, value f)
  let own := cands.flatMap fun (_, c, v) => let r := phoenixRanking c v; [sf (some r.1), sf (some r.2)]
  let path : RankPath (List (Ranked Float)) := {
    inline := fields.head?.bind (·.ranking)
    cache := {
      reuses := reusesCached flags, vmRank := vmRank, critic := criticOn, etaPositive := eta > 0
      dispatch := critic.isSome, blob := blob == some true }
    cached := critic.bind id |>.bind id
    xdsClient := xds.isSome, xdsGate := xdsGate, dnsFallback := dnsFallback, xds := xds.bind id, dns := dns }
  let c : Cold Float := {
    enabled := coldOn, arm := .holdout, followerCap := 50000, threshold := 200, maxAgeSecs := 7200, ratio := 0.97
    slotMin := 15, slotMax := 16, thompson := true, alpha0 := 0.75, beta0 := 49.25, scale := 1, topK := 2, languages := none }
  let cold := posts.map fun p => ({
    reply := p.reply, repost := p.repost, followers := if p.fresh then some 100 else none
    views := if p.fresh then some 10 else none, ageMs := if p.fresh then some 1000 else none } : ColdPost)
  let lift := fun w => coldStart c false cold w (fun a _ => a) (nth draws)
  let final := vmStep multiplicative (fun w => (lift w).1) path cands
  let lifted := (lift (cands.map fun (_, c, v) => localWeighted multiplicative c v)).2
  let k := path.cache
  let askCritic := path.inline.isNone && k.reuses && k.vmRank && k.critic && k.etaPositive && k.dispatch && k.blob
  let remote := path.inline.isNone && (cachedCritic path.cache path.cached).isNone
  let useXds := path.xdsClient && path.xdsGate
  let calls := if !remote then [] else if !useXds then ["1"] else if path.xds.isSome || !dnsFallback then ["0"] else ["0", "1"]
  -- the cut
  let main := (posts.zip final).filter fun (p, _) => !p.carouselOnly
  let kept := (topPicks 50 (main.map fun (_, l) => some l.score)).map fun i => toString ((main.map (·.1.tweet))[i]?.getD 0)
  return out ([call] ++ first ++ [ask videos] ++ once.map si ++ [ask once] ++ twice.map si ++ own ++
    [if askCritic then "1" else "0", s!"[{commas calls}]"] ++
    (final.zipIdx.flatMap fun (l, i) => [sf (some l.weighted), sf (some l.score),
      match lifted with | some x => if x.index == i then toString x.rank else "-" | none => "-"]) ++ [commas kept ++ "|"])

def stage : R String := do
  let posts ← rl rn; let scored ← rl (ro rn)
  return out ((applyScored (fun p s => p * 1000 + s) posts scored).map toString)

def main (args : List String) : IO Unit := do
  for l in (← IO.FS.readFile args.head!).splitOn "\n" do
    let ts := (l.splitOn " ").filter (· ≠ "")
    let go := fun (m : R String) => IO.println (m.run' ts.tail)
    match ts.head? with
    | some "rank" => go rank | some "debias" => go debias | some "cold" => go cold
    | some "page" => go page | some "merge" => go merged | some "history" => go history
    | some "service" => go service | some "stage" => go stage
    | _ => pure ()
"""

# ---------------------------------------------------------------- fixtures


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def opt(x, enc=lambda v: [v]):
    return [0] if x is None else [1, *enc(x)]


def seq(xs, enc=lambda v: [v]):
    return [len(xs), *(t for x in xs for t in enc(x))]


def fl(x):
    return [bits(x)]


def half_vec(rng, dim=4):
    """Entries that f16 stores exactly."""
    if rng.random() < 0.6:
        v = [0.0] * dim
        v[rng.randrange(dim)] = rng.choice([1.0, 1.0, 1.0, -1.0, 0.5])
        return v
    return [rng.randrange(-64, 65) / 64 for _ in range(dim)]


# Around the cap 1 - 1e-6, above one, and below zero
EDGE = [1.0, 2.0, 1 - 1e-6, 1 - 5e-7, 1 - 2e-6, 0.999, 0.65, -0.5]


def rank_case(rng, size=None):
    n = rng.randrange(0, 13) if size is None else size
    ids = [100 + i for i in range(n)]
    if n > 3 and rng.random() < 0.15:
        ids[2] = ids[0]
    level = [rng.randrange(1, 400) / 8 for _ in range(4)]

    flat = rng.random() < 0.05

    # With scores this far below the 1e-6 floor, even the largest theta keeps exp finite.
    tiny = rng.random() < 0.2

    def score():
        k = rng.random()
        if tiny:
            return rng.choice([1e-10, 2e-10, 2.5e-10, 3e-10, 0.0, rng.random() * 3e-10])
        if flat:
            return rng.choice([0.0, 0.0, -0.5])
        return rng.choice(level) if k < 0.3 else 0.0 if k < 0.35 else \
            -rng.random() if k < 0.4 else rng.random() * 50
    base = None if rng.random() < 0.25 else (
        rng.choice([0, 1, 3, 5, 50]), rng.choice(EDGE if tiny else [0.0, 0.3, 0.5, 0.65, 0.95, 1.0]), rng.choice([0, 2, 6, 100]))
    window = rng.choice([0, 0, 1, 2, 5, 100])
    params = None if rng.random() < 0.15 else [
        int(rng.random() < 0.9), rng.randrange(2), int(rng.random() < 0.8), int(rng.random() < 0.8),
        rng.randrange(2), *fl(rng.choice([0.0, 0.0, 0.5, -0.25, 1.5])), *fl(rng.choice(EDGE if tiny else [0.3, 0.65, 0.9, 1.0])),
        *fl(rng.choice([0.0, 1.0, 2.5])), *fl(rng.choice([-1.0, 0.0, 0.5, 1.0, 3.0])),
        rng.choice([0, 3, 200]), rng.choice([0, 4, 150]), window,
        *opt(rng.choice([None, 1]), lambda _: [
            *fl(0.3), *fl(rng.choice([0.07, 0.5])), *fl(rng.choice([0.5, 1.5])),
            rng.choice([0, 50]), rng.choice([0, 3, 35]), rng.randrange(2)])]
    over = rng.choice([None, [*fl(0.0), 0, 0], [*fl(0.8), 5, 2]])
    values = [score() for _ in ids] if rng.random() < 0.7 else None
    if base is None and values and rng.random() < 0.3:
        values[0] = math.inf
    now = 1_000_000_000
    seen = [rng.choice(ids + [900 + j]) if ids else 900 + j for j in range(rng.randrange(6))]
    times = sorted((now - rng.choice([5, 60, 60, 300, 600, 601]) * 1000 for _ in seen), reverse=True)
    if rng.random() < 0.2:
        rng.shuffle(times)
    miss = rng.choice([[1.0, 0.0, 0.0, 0.0], [0.0, 0.0, -1.0, 0.0], [0.0] * 4])
    known = {i for i in {*ids, *seen, 50, 51, 777} if rng.random() < 0.85}

    def cand(i):
        kind = rng.choice([0, 1, 2, 2, 2])
        payload = [kind] if kind < 2 else [
            2, rng.choice([0, 0, 50, 101]), *seq([rng.choice([0, 51, 100, 102]) for _ in range(rng.randrange(3))]),
            *seq([rng.choice([0, 50, 7, 8, 9]) for _ in range(rng.randrange(2))]),
            *seq([rng.choice(["_", "a", "b"]) for _ in range(rng.randrange(2))]),
            *opt(rng.choice([None, 0.5, -1.25, 2.0, 3.5, math.nan]), fl)]
        return [i, rng.choice([0, 0, 0, 50, 51]), rng.randrange(2),
                *opt(score() if rng.random() < 0.9 else None, fl), *opt(rng.choice([None, 1, 2])),
                *opt(rng.choice([None, 0, 1, 40, 50, 100, 1000])), *opt(rng.choice([None, 1, 9, 80])),
                *opt(rng.choice([None, 0.0, 0.01, 0.02, 0.05]), fl), *payload]
    emb = [(i, half_vec(rng)) for i in sorted(known)]
    return ["rank", *opt(base, lambda b: [b[0], *fl(b[1]), b[2]]), *opt(params, list), *opt(over, list),
            rng.randrange(2) if rng.random() < 0.3 else 0, *opt(values, lambda v: seq(v, fl)),
            0 if tiny else rng.choice([0, 0, 777]), now, *seq(list(zip(seen, times)), list), *seq(miss, fl),
            *seq(emb, lambda e: [e[0], *seq(e[1], fl)]), *seq([(i, rng.randrange(1, 3)) for i in seen], list),
            *seq(ids, cand)]


FIELDS = ["fav", "reply", "quote", "retweet", "dwelled", "not_dwelled", "vqv", "photo_expand", "report", "not_interested",
          "follow_author", "block", "mute", "click", "profile_click", "share", "share_copylink", "share_dm", "open_link",
          "video_open", "post_unexplored", "quoted_click", "quoted_vqv"]
HEADS = [*FIELDS, "bookmark", "nope"]
# Override values as text, with what Rust's f64 parser returns. The Rust driver checks this table.
GOOD = {"0": 0.0, "0.25": 0.25, "1.0": 1.0, "2": 2.0, "+1.5": 1.5, ".5": 0.5, "1.": 1.0, "1e-1": 0.1}
ODD = {"-1": -1.0, "inf": math.inf, "-inf": -math.inf, "NaN": math.nan, "1e999": math.inf,
       "": None, "abc": None, "1:2": None, "0x1": None, "1_0": None, "1~2": None, "--1": None}


def debias_case(rng):
    def model(_=None):
        names = rng.sample(HEADS, rng.randrange(1, len(HEADS))) if rng.random() < 0.3 else rng.sample(HEADS, len(HEADS))
        logits = lambda: [math.nan if rng.random() < 0.02 else rng.randrange(-256, 257) / 64 for _ in names]
        return [rng.choice([0, 1000, 1000, 80_000_000, 90_000_000]), *seq(names), *seq(logits(), fl), *seq(logits(), fl)]

    def overrides():
        if rng.random() < 0.35:
            return None
        entries = []
        for _ in range(rng.randrange(4)):
            value = rng.choice(list(ODD) if rng.random() < 0.08 else list(GOOD))
            entries.append(rng.choice(["", "~", "^"]) + rng.choice(HEADS) + rng.choice(["", "~"]) + ":" + rng.choice(["", "~", "^"]) + value)
        if rng.random() < 0.04:
            entries.append(rng.choice(["fav", "fav=1", "bookmark"]))      # no colon
        if rng.random() < 0.1:
            entries.append(rng.choice(["", "~", "^~"]))                   # dropped as empty
        return ",".join(entries) or "_"
    heads = rng.choice([None, None, None, "_", ",~,", "~fav~,,nope,bookmark,vqv", "fav,fav,click", ",".join(FIELDS), "^reply^,Fav"])
    probs = [0.0, 1.0, 1e-7, 5e-8, 1 - 1e-7, 0.5, 0.01, 1e-3, 0.2, 0.97]
    return ["debias", int(rng.random() < 0.95), rng.randrange(2), *opt(rng.choice([None, None, 0.0, 0.5, 1.0]), fl),
            *opt(rng.choice([None, None, 0.0, 1.0, 5.0, -1.0 if rng.random() < 0.2 else 1.0]), fl),
            *opt(rng.choice([None, None, 86400.0, 0.0]), fl), *opt(heads), *opt(overrides()), *opt(overrides()),
            *seq([*GOOD.items(), *ODD.items()], lambda kv: [kv[0] or "_", *opt(kv[1], fl)]),
            *opt(None if rng.random() < 0.05 else 1, model), *opt(rng.choice([None, 1]), model),
            rng.choice([1] * 20 + [0, 2, 3, 4]),
            *seq([None if rng.random() < 0.1 else rng.choice(probs + [rng.random()]) for _ in range(23)], lambda p: opt(p, fl))]


def cold_case(rng):
    n = rng.randrange(0, 22)
    level = [rng.randrange(1, 80) / 8 for _ in range(4)]
    favor = rng.random() < 0.6     # mostly eligible posts
    pick = lambda good, bad: good if rng.random() < (0.97 if favor else 0.6) else rng.choice(bad)
    langs = ["en", "EN", "en-GB", "he", "iw", "fil", "tl", "zxx", "und", "gl", "sp", "zh-cn", "zh"]

    def post(i):
        return [1000 + i, i % 5, (i % 5) in (1, 2), (i % 5) in (2, 3), pick(0, [1]), pick(0, [1]),
                *opt(pick(100, [50000, 50001, None])), *opt(pick(rng.randrange(200), [199, 200, None])),
                *opt(rng.choice([None, -3, 0, 5, 500])), *opt(rng.choice([None, *langs])),
                *opt(pick(rng.randrange(7_200_001), [7_200_000, 7_200_001, None])),
                *fl(rng.choice(level + [0.0, rng.random() * 9, rng.random() * 9, -1.0]))]
    slots = rng.choice([(15, 16), (15, 16), (0, 1), (2, 6), (5, 5), (3, 90)])
    body = ["cold", int(rng.random() < 0.05), int(rng.random() < 0.95), rng.random() < 0.25,
            rng.random() < 0.25, int(rng.random() < 0.8), 50000, 200, 7200, *slots, rng.choice([0, 1, 2, 2, 5, 50]),
            *fl(rng.choice([0.97, 1.0, 0.5])), *fl(rng.choice([0.75, 0.75, 0.0])), *fl(rng.choice([49.25, 49.25, -1.0])),
            *fl(rng.choice([1.0, 0.5])), *opt(rng.choice([None, 1]), lambda _: seq(rng.sample(langs, rng.randrange(5)))),
            rng.randrange(100), *seq([rng.choice([0.5, rng.random()]) for _ in range(n)], fl), *seq(range(n), post)]
    return [int(x) if isinstance(x, bool) else x for x in body]


def page_case(rng):
    n = rng.randrange(0, 12)
    decode = rng.random()
    return ["page", rng.randrange(2), rng.randrange(2), rng.choice([0, 1, 2, 5, 64]),
            *fl(rng.choice([0.0, 0.2, 1.0, 5.0])),
            *seq([rng.choice([0.0, 0.5, rng.random(), 1 - 2**-53]) for _ in range(n)], fl),
            *seq(range(n), lambda _: [
                *opt(None if rng.random() < 0.08 else rng.choice([0.5, 1.0, rng.random() * 3]), fl),
                *opt(rng.randrange(4) if decode < 0.6 and rng.random() < 0.4 else None)])]


def merge_case(rng):
    ids = [rng.randrange(8) for _ in range(rng.randrange(8))]
    num = lambda: fl(rng.random())
    return ["merge", *seq(ids, lambda i: [i, *num(), *num()]),
            *seq([rng.randrange(8) for _ in range(rng.randrange(8))],
                 lambda i: [i, *num(), *opt(rng.choice([None, 1]), lambda _: num())])]


def history_case(rng):
    ident = lambda _: [*opt(rng.choice([None, -4, *range(6)])), *opt(rng.choice([None, None, -4, *range(6)]))]
    entry = lambda _: [rng.randrange(3), *opt(rng.choice([None, 1, 1, 1]), lambda _: seq(range(rng.randrange(4)), ident))]
    return ["history", rng.choice([0, 1, 3, 200]), *seq(range(rng.randrange(5)), lambda _: [
        *opt(rng.choice([None, 10, 20, 20, 30])), *seq(range(rng.randrange(4)), entry)])]


def service_case(rng):
    """One request through Phoenix, immersive video, VMRanker and the cut."""
    n = rng.choice([0, 1, 5, 12, 17, 24, 24, 40, 60, 75])
    ids = [100 + i for i in range(n)]
    if n > 4 and rng.random() < 0.1:
        ids[3] = ids[1]
    yes = lambda p: int(rng.random() < p)
    level = [rng.randrange(1, 60) / 8 for _ in range(5)]
    value = lambda: rng.choice(level) if rng.random() < 0.25 else rng.random() * 8
    ranked = lambda: seq([i for i in ids + [7] if rng.random() < 0.93], lambda i: [
        i, *fl(rng.choice([0.0, 0.0, -0.5]) if rng.random() < 0.3 else value()), *opt(value() if rng.random() < 0.3 else None, fl)])
    result = lambda p: opt(1 if rng.random() < 0.9 else None, lambda _: [
        yes(p), yes(p), *opt(1 if rng.random() < 1 - p else None, lambda _: ranked())])
    originals = {i: i if rng.random() < 0.85 else rng.choice([500, 501, *ids]) for i in ids}
    maybe = lambda p: value() if rng.random() < p else None
    row = lambda i: [i, *opt(maybe(0.95), fl), *opt(maybe(0.8), fl), *opt(maybe(0.5), fl), *opt(maybe(0.5), fl), *opt(maybe(0.5), fl),
                     *seq([c for c in (0, 3, 4, 7, 9, 2**31 - 1, 2**31) if rng.random() < 0.6], lambda c: [c, *fl(value())])]
    known = [i for i in sorted({*ids, 500, 501}) if rng.random() < 0.95]
    cached, rescore = yes(0.45), yes(0.2)
    cached_scores = cached and rng.random() < 0.8
    fresh = rng.choice([0.0, 0.2, 0.9])

    def post(i):
        return [i, *opt(originals[i] if originals[i] != i else None), *opt(rng.choice([None, 0, 1, 1, 1])),
                *opt(rng.choice([None, None, 0, 1, 1, 2])), *opt(3 if rng.random() < 0.1 else None),
                *opt(maybe(0.6), fl), *opt(maybe(0.6), fl), *opt(maybe(0.2), fl),
                *opt(value() if cached_scores or rng.random() < 0.2 else None, fl),
                *opt(1 if i in ids[:1] and rng.random() < 0.15 else None, lambda _: ranked()), yes(fresh), yes(0.05)]
    clusters = ["Experiment1Fou", "Experiment2Fou", "Experiment3Fou", "Experiment12Fou"]
    return ["service", cached, rescore,
            *opt(rng.choice([None, 1, 1]), lambda _: [yes(0.08), yes(0.3), yes(0.4)]),
            *opt(None if rng.random() < 0.08 else 1, lambda _: opt(rng.choice([None, 0, 9, 10, 11, 500]))),
            *opt(rng.choice([None, *clusters])), *opt(rng.choice([None, *clusters])), *opt(rng.choice([None, 0, 10])),
            *opt(rng.choice([None, 0, 1])), yes(0.5), *seq(rng.sample([9, 3, 4, 2**31, 2**31 - 1, 3, 0], rng.randrange(5))),
            yes(0.9), *opt(rng.choice([None, 0, 1, 1, 1, 1])), yes(0.05), yes(0.05), yes(0.95),
            *opt(rng.choice([None, 0.0, 0.5, 0.5]), fl), *opt(rng.choice([None, 0.0, -1.0]), fl), yes(0.9),
            yes(0.2), yes(0.8), *opt(rng.choice([None, 0.0, 0.5, 0.5, 0.5]), fl), *opt(rng.choice([None, 0, 1, 1, 1])),
            yes(0.6), *opt(rng.choice([None, 0, 1])), *opt(rng.choice([None, None, 0, 1])),
            *seq([rng.random() for _ in ids], fl),
            *opt(None if rng.random() < 0.15 else 1, lambda _: [
                *seq(known, row), *seq([rng.choice(ids + [500, 9]) for _ in range(rng.randrange(6))] if ids else [], lambda i: [i, *fl(rng.random())]),
                *result(0.15)]),
            *opt(None if rng.random() < 0.2 else 1, lambda _: seq([i for i in known if rng.random() < 0.9], lambda i: [i, *fl(value())])),
            *opt(None if rng.random() < 0.1 else 1, lambda _: opt(None if rng.random() < 0.15 else 1, lambda _: result(0.15))),
            *opt(None if rng.random() < 0.3 else 1, lambda _: opt(rng.choice([None, 1]), lambda _: ranked())),
            *opt(rng.choice([None, 1, 1]), lambda _: ranked()), *seq(ids, post)]


def stage_case(rng):
    n = rng.randrange(6)
    m = n if rng.random() < 0.7 else rng.randrange(7)
    return ["stage", *seq([rng.randrange(1, 90) for _ in range(n)]), *seq([rng.choice([None, 1, 2, 3]) for _ in range(m)], opt)]



def fixtures():
    rng = random.Random(20261218)
    cases = {"rank": [rank_case(rng) for _ in range(900)] + [rank_case(rng, 45) for _ in range(12)]}
    for kind, make, count in (("debias", debias_case, 900), ("cold", cold_case, 1200), ("page", page_case, 800),
                              ("merge", merge_case, 200), ("history", history_case, 300),
                              ("service", service_case, 1500), ("stage", stage_case, 200)):
        cases[kind] = [make(rng) for _ in range(count)]
    return cases


# ---------------------------------------------------------------- build and compare


def sh(*args, **kw):
    done = subprocess.run([str(a) for a in args], text=True, capture_output=True, **kw)
    if done.returncode:
        raise SystemExit(f"{' '.join(map(str, args[:3]))} failed\n{done.stdout[-6000:]}{done.stderr[-6000:]}")
    return done.stdout


def between(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


def check_lean(tmp):
    source = ROOT / "Reranking.lean"
    text = source.read_text()
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|partial)\b", code):
        raise SystemExit("forbidden construct in Reranking.lean")
    sh("lean", "-DwarningAsError=true", "-o", tmp / "Reranking.olean", source, cwd=ROOT)
    names = re.findall(r"^theorem ([\w.']+)", text, re.M)
    (tmp / "Audit.lean").write_text("import Reranking\n" + "".join(
        f"#print axioms ForYou.Rerank.{n}\n" for n in names))
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    report = sh("lean", tmp / "Audit.lean", env=env)
    used = {a.strip() for g in re.findall(r"axioms:\s*\[([^\]]*)\]", report) for a in g.split(",")}
    if used - {"propext", "Classical.choice", "Quot.sound"} or report.count("'ForYou.Rerank.") != len(names):
        raise SystemExit(report)
    return env, f"Lean: {len(names)} theorems checked, axioms {sorted(used)}"


def build(tmp, src, pool):
    lib = tmp / "lib"
    lib.mkdir()
    edition = ["--edition=2024", "-Awarnings", "-L", lib]
    ext = {}

    def crate(name, body, deps, kind="rlib"):
        path = lib / f"{name}.rs"
        path.write_text(body)
        sh("rustc", *edition, "--crate-type", kind, "--crate-name", name, path, "--out-dir", lib,
           *(x for d in deps for x in ("--extern", f"{d}={ext[d]}")))
        ext[name] = next(p for p in lib.iterdir() if p.stem == f"lib{name}" and p.suffix != ".rs")

    for name, body, deps in CRATES:
        crate(name, body, deps)
    crate("identity", "extern crate proc_macro; use proc_macro::TokenStream;\n"
          + "".join(f"#[proc_macro_attribute] pub fn {n}(_: TokenStream, x: TokenStream) -> TokenStream {{ x }}\n"
                  for n in ("async_trait", "instrument", "receive_stats")), [], "proc-macro")
    crate("tracing", "pub use identity::instrument;\n#[macro_export] macro_rules! warn { ($($t:tt)*) => {{}} }\n"
          "pub mod field { pub struct Empty; }\npub struct Span;\n"
          "impl Span { pub fn current() -> Self { Self } pub fn record(&self, _: &str, _: usize) {} }", ["identity"])
    crate("xai_stats_macro", "pub use identity::receive_stats;", ["identity"])
    crate("tonic", "pub use identity::async_trait;", ["identity"])
    crate("xai_user_debias", DEBIAS.replace("@REAL@", between(
        src["phoenix/crates/x-product/xai-user-debias/src/lib.rs"],
        "pub fn debiased_probability", "pub fn debiased_dwell")), [])
    crate("xai_value_model", src["xai-value-model/phoenix_scores.rs"] +
          "#[derive(Clone, Default)] pub struct CandidateScoringInputs { pub phoenix_scores: PhoenixScores }", [])
    decode = src["home-mixer/scorers/page_decode_rerank_scorer.rs"]
    fields = lambda name, ty: ", ".join(f"pub {f}: {ty(f)}" for f in re.findall(
        r"^        (\w+):", decode.split(f"    {name} {{", 1)[1].split("\n    }\n", 1)[0], re.M))
    kinds = {"pool_n": "u32", "steps": "u32", "temperature": "f32", "reward_head": "Option<u32>",
             "ranking_score_weights": "Option<RankingScoreWeights>"}
    recsys = (RECSYS.replace("@A@", fields("PageDecodeParams", lambda f: kinds.get(f, "Option<f32>")))
              .replace("@B@", fields("RankingScoreWeights", lambda f: "f32")))
    crate("xai_recsys_proto", recsys, [])
    externs = [x for d, p in ext.items() for x in ("--extern", f"{d}={p}")]

    vm = tmp / "vm"
    (vm / "scoring").mkdir(parents=True)
    for name in VM_FILES:
        (vm / name).write_text(src["vm-ranker/" + name])
    (vm / "scoring/value_model.rs").write_text(VALUE_MODEL)
    metrics = re.findall(r"pub static ref (\w+)", src["vm-ranker/metrics.rs"])
    (vm / "metrics.rs").write_text(
        "pub struct M; pub trait N {} impl N for u64 {} impl N for i64 {} impl N for f64 {}\n"
        "impl M { pub fn with_label_values<S: AsRef<str>>(&self, _: &[S]) -> &M { self } pub fn inc(&self) {}\n"
        "pub fn observe(&self, _: f64) {} pub fn inc_by<T: N>(&self, _: T) {} }\n" +
        "".join(f"pub static {m}: M = M;\n" for m in metrics))
    mods = "pub mod dpp; pub mod helpers; pub mod metrics; pub mod params; pub mod scoring;\n"
    (vm / "main.rs").write_text(mods + SEQ_STUBS + VM_MAIN)

    # The upstream unit tests of the three files whose tests need only these stand-ins.
    unit = tmp / "unit"
    (unit / "scoring").mkdir(parents=True)
    for path in ["helpers.rs", "metrics.rs", "params.rs", "dpp.rs", "scoring/dpp_model.rs",
                 "scoring/negativity_demotion.rs"]:
        (unit / path).write_text((vm / path).read_text())
    ctx = between(src["vm-ranker/scoring/mod.rs"], "#[derive(Clone)]\npub struct DppContext", "#[derive(Clone, Default)]")
    (unit / "scoring/mod.rs").write_text(
        "pub mod dpp_model; pub mod negativity_demotion;\nuse std::sync::Arc; use crate::dpp::DppConfig;\n"
        "use crate::embedding_store::EmbeddingStore; use crate::sid_client::SidClient;\n" + ctx)
    (unit / "lib.rs").write_text(mods + SEQ_STUBS)

    home = tmp / "home"
    (home / "scorers").mkdir(parents=True)
    for name in ("author_cold_start", "page_decode_rerank_scorer", "page_rl_exploration_scorer"):
        (home / f"scorers/{name}.rs").write_text(src[f"home-mixer/scorers/{name}.rs"])
    (home / "params.rs").write_text(src["home-mixer/params/param.rs"])
    ranker = src["home-mixer/scorers/vm_ranker.rs"]
    main = HOME_MAIN.replace("@MERGE@", between(
        ranker, "        let mut returned:", "    }\n\n    fn update(")).replace("@HISTORY@", between(
            src["home-mixer/scorers/vm_ranker_request.rs"], "fn dpp_history(", "fn proto_request_type("))
    (home / "main.rs").write_text("pub mod params;\npub mod scorers { pub mod author_cold_start; "
                                  "pub mod page_decode_rerank_scorer; pub mod page_rl_exploration_scorer; }\n" + main)
    svc = tmp / "svc"
    for path in ("scorers", "selectors", "util", "params"):
        (svc / path).mkdir(parents=True)
    for name in ("author_cold_start", "immersive_video_scorer", "page_decode_rerank_scorer", "phoenix_scorer",
                 "phoenix_scores_ranking_scorer", "vm_ranker"):
        (svc / f"scorers/{name}.rs").write_text(src[f"home-mixer/scorers/{name}.rs"])
    for path in ("selectors/top_k_score_selector.rs", "util/video_carousel.rs", "params/mod.rs", "params/config.rs", "params/param.rs"):
        (svc / path).write_text(src["home-mixer/" + path])
    for name in ("scorer.rs", "selector.rs"):
        (svc / name).write_text(src["candidate-pipeline/" + name])
    names = re.findall(r"^  (\w+) = (\d+);", between(
        src["phoenix/crates/serving/xai-recsys-proto/proto/recsys.proto"], "enum ContinuousActionName {", "}"), re.M)
    camel = lambda n: "".join(w.capitalize() for w in n.split("_"))
    (svc / "main.rs").write_text(SVC_MAIN.replace("@RECSYS@", recsys).replace(
        "@PROTO@", "#[repr(u32)] pub enum ContinuousActionName { " + ", ".join(f"{camel(n)} = {v}" for n, v in names) + " }")
        .replace("@REUSES@", between(src["home-mixer/models/query.rs"], "pub fn reuses_cached_scores", "pub fn is_bulk_topic_request")))
    own = {"xai_candidate_pipeline", "xai_recsys_proto", "xai_vm_ranker_proto", "xai_value_model"}
    svc_externs = [x for d, p in ext.items() if d not in own for x in ("--extern", f"{d}={p}")]
    list(pool.map(lambda j: sh("rustc", *edition, j[0], *(svc_externs if j[2] == "svc.bin" else externs), j[1], "-o", tmp / j[2]), [
        ("-O", svc / "main.rs", "svc.bin"),
        ("-O", vm / "main.rs", "vm.bin"), ("--test", unit / "lib.rs", "unit.bin"),
        ("-O", home / "main.rs", "home.bin")]))
    passed = re.search(r"test result: ok\. (\d+) passed; 0 failed", sh(tmp / "unit.bin"))
    print(f"Upstream Rust unit tests: {passed[1]} passed")


VM_FILES = ["dpp.rs", "helpers.rs", "params.rs", "scoring/mod.rs", "scoring/dpp_model.rs",
            "scoring/content_dedup.rs", "scoring/negativity_demotion.rs", "scoring/critic.rs", "scoring/debias.rs"]


def compare(tmp, env, kind, cases):
    path = tmp / f"{kind}.txt"
    path.write_text("\n".join(" ".join(map(str, c)) for c in cases) + "\n")
    binary = {"rank": "vm.bin", "debias": "vm.bin", "service": "svc.bin", "stage": "svc.bin"}.get(kind, "home.bin")
    rust = sh(tmp / binary, path).splitlines()
    lean = sh("lean", "--run", tmp / "Driver.lean", path, env=env).splitlines()
    if not len(rust) == len(lean) == len(cases):
        raise SystemExit(f"{kind}: {len(rust)} Rust and {len(lean)} Lean rows for {len(cases)} cases")
    values = exact = 0
    worst = 0.0
    for i, (a, b) in enumerate(zip(rust, lean)):
        xs, ys = a.split(), b.split()
        bad = len(xs) != len(ys)
        for x, y in zip(xs, ys):
            values += 1
            if x == y:
                exact += 1
            elif x[0] == y[0] == "f" and kind in ("debias", "page"):
                # libm calls may differ in the last bits between platforms
                p, q = (struct.unpack("<d", struct.pack("<Q", int(v[1:])))[0] for v in (x, y))
                worst = max(worst, abs(p - q))
                bad |= not abs(p - q) <= 1e-12
            else:
                bad = True
        if bad:
            raise SystemExit(f"{kind} case {i} differs\n{' '.join(map(str, cases[i]))}\nrust {a}\nlean {b}")
    return f"{kind}: {len(cases)} cases, {values} values, {exact} identical, largest difference {worst:.3g}"


def source_facts(src):
    """Facts that the notes rely on and that no fixture shows."""
    def need(ok, what):
        if not ok:
            raise SystemExit(f"source fact no longer holds: {what}")
    debias = src["vm-ranker/scoring/debias.rs"]
    named = re.findall(r'^    "(\w+)",$', between(debias, "const DEFAULT_HEADS", "];"), re.M)
    known = re.findall(r'"(\w+)" =>', between(debias, "fn head_field", "\n}\n"))
    need(sorted(known) == sorted(FIELDS), "the heads with a field")
    need([h for h in named if h not in known] == ["bookmark"], "bookmark is the only fallback head without a field")
    request = src["home-mixer/scorers/vm_ranker_request.rs"]
    need("bookmark" not in src["xai-value-model/phoenix_scores.rs"], "the ranker's prediction record has no bookmark")
    need("bookmark" not in between(request, "fn phoenix_scores_proto", "\n}\n"), "Home Mixer sends no bookmark prediction")
    args = re.sub(r"\s+", " ", src["vm-ranker/args.rs"])
    for flag in ("dpp_enabled", "config_sync_enabled"):
        need(f"#[arg(long, default_value_t = false)] pub {flag}: bool" in args, f"{flag} is off by default")
    need("pub user_debias_artifact_path: Option<" in args, "there is no default debias artifact")
    pipeline = src["home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"]
    order = ["let filters:", "Box::new(DropDuplicatesFilter)", "Box::new(RetweetDeduplicationFilter)", "let scorers:",
             "phoenix_scorer,", "immersive_video_scorer,", "vm_ranker,", "Box::new(PageDecodeRerankScorer)",
             "Box::new(PageRlExplorationScorer)"]
    at = [pipeline.find(order[0])]
    for x in order[1:]:
        at.append(pipeline.find(x, at[-1] + 1))
    need(-1 not in at and at == sorted(at), "duplicate filters, then the scorers in order")
    print("Source facts: head names, server flags and pipeline order hold")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    upstream = Path(sys.argv[1])
    src = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"unexpected contents: {path}")
        src[path] = data.decode()
    print(f"Source: {len(src)} files match the pinned digests")
    source_facts(src)
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        with ThreadPoolExecutor(4) as pool:
            proofs = pool.submit(check_lean, tmp)
            build(tmp, src, pool)
            env, report = proofs.result()
            print(report)
            (tmp / "Driver.lean").write_text(LEAN_MAIN)
            for line in pool.map(lambda c: compare(tmp, env, *c), fixtures().items()):
                print(line)


if __name__ == "__main__":
    main()
