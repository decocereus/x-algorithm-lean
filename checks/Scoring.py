"""Check Scoring.lean, then compare it with the pinned Rust scorer.

usage: python3 -B checks/Scoring.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The pinned
Rust files are compiled unmodified against small stand-ins for crates that are
external or absent from the release. Everything is built in a private
temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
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
SEED = 20261218
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DIGESTS = {
    "xai-value-model/lib.rs":
        "6057d83884f1f06586f486760ba155533ce729effe90acb30a1c9141b612343e",
    "xai-value-model/proto.rs":
        "d5179fa8505681c8b89566b698b7283e794e76c94d1238b264f065d8a71eb44f",
    "xai-value-model/inputs.rs":
        "22640a6ce87036cb5eabf047cbc36de774f8eaa840734419c7b36fc459e74cda",
    "xai-value-model/phoenix_scores.rs":
        "1476bcf38e079c1390836faad21589e944918691ba85bb465e5aa48e4f40a39c",
    "xai-value-model/scoring.rs":
        "00c77739a46deef8c9c1622025184a4bf21c5c015c6f535ceadeba0c482222f1",
    "xai-value-model/weights.rs":
        "cb6f6f30dae7c91d12abe9b0493da6edb51bb19d48f68a590b187a8f98431a26",
    "vm-ranker/params.rs":
        "1938e54e07657731279ddc3c761bd4e0a7be3a47669b36e9337a3b00cd0b2443",
    "vm-ranker/metrics.rs":
        "38e37d3670a42380df64bf0fc7f7cd8b47950773af416686dd5ab91d633ac5ba",
    "vm-ranker/ranking_config.rs":
        "e2ed8fcf0ea24229644b9077094cf00fa6bef5c431d729074c8d375059b4ce9c",
    "vm-ranker/scoring/mod.rs":
        "5ebc5f429aacd9dfc5924b4821ea154c30951f833315de1218cad65eb0d15223",
    "vm-ranker/scoring/value_model.rs":
        "acc1c80fca0b23b57aae5a3f593e1be93d3efd7c8812d93b96f0e72041d7af0e",
    "vm-ranker/scoring/debias.rs":
        "59ea9bcb3f903a5ad076ce022b614b4340af6e0f76a2ce583b606565359fb117",
    "vm-ranker/scoring/negativity_demotion.rs":
        "091575c30d2aa66cb7e0400f25e96f0c3fca97852d29a5662767d0b493d204cd",
    "vm-ranker/scoring/content_dedup.rs":
        "1ec886cbc95a24344f7e833614d4613eef58da6e2687de1a466ca78b171bc156",
    "vm-ranker/scoring/critic.rs":
        "cef126b98e05f0e0c771f3645ccec4126854bb38b8659f755994dbd3dfa2fe5e",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/util/candidates_util.rs":
        "524ce8c8904d41b6abeff7ecd9d6aa7c64cc1d50dc8307dbb645e3491bdf4a2d",
    "home-mixer/scorers/value_model.rs":
        "02bbed61e421d9a8eeb9c8de6f12c812569e2f23dea3fc46d7d234e00a0c9151",
    "home-mixer/scorers/vm_ranker.rs":
        "bbe55d2ef59fa7c6e4f18f2c3870dd7ee45900a57bcbe8e3e6636cc6fdc12359",
    "home-mixer/scorers/vm_ranker_request.rs":
        "c330dade099864cf3d821f0cf6cc7634688a3b45d485866737a8826f56a0343c",
    "phoenix/crates/x-product/xai-user-debias/src/lib.rs":
        "b373e2cc996d6106fdb71b548bc8fd1a74736c73eadc08b56747eccd68328d40",
}


def run(args, cwd, env=None):
    p = subprocess.run([str(a) for a in args], cwd=cwd, text=True, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise SystemExit(f"{' '.join(map(str, args))}\n{p.stdout[-6000:]}{p.stderr[-6000:]}")
    return p.stdout


def load(upstream):
    files = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"{path} is not the pinned file")
        files[path] = data.decode()
    return files


def body(text, start, end):
    """The source text from `start` through `end`, which must be unique."""
    if text.count(start) != 1:
        raise SystemExit(f"expected one match for {start!r}")
    i = text.index(start)
    return text[i:text.index(end, i) + len(end)]


# ---------------------------------------------------------------- proofs

def check_proofs(tmp, env):
    text = (ROOT / "Scoring.lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b", text, re.M):
        raise SystemExit("Scoring.lean uses a construct this check forbids")
    for name in ("Ranking", "Scoring"):
        (tmp / f"{name}.lean").write_text((ROOT / f"{name}.lean").read_text())
        run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], tmp, env)
    names = re.findall(r"^(?:private )?theorem ([\w.']+)", text, re.M)
    (tmp / "Audit.lean").write_text("import Scoring\n" + "".join(
        f"#print axioms ForYou.Scoring.{n}\n" for n in names))
    out = run(["lean", "Audit.lean"], tmp, env)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
            for a in g.split(",")}
    if used - ALLOWED_AXIOMS or out.count("'ForYou.Scoring.") != len(names) or not names:
        raise SystemExit(out)
    print(f"proofs: {len(names)} theorems, axioms {sorted(used)}")
    return text


# ---------------------------------------------------------------- source facts

def rust_fields(text, name):
    block = body(text, f"pub struct {name} {{", "\n}")
    return re.findall(r"pub (\w+): ([^,\n]+),", block)


def lean_fields(text, name):
    block = text.split(f"structure {name} (α : Type)", 1)[1].split("\n\n", 1)[0]
    return re.findall(r"^  (\w+) : ([^\n]*?)(?: := [^\n]*)?$", block, re.M)


def params(text):
    return {n: (t, k, d) for n, t, k, d in re.findall(
        r'param!\(\s*(\w+),\s*(\w+),\s*"([^"]+)",\s*([^)]*?),?\s*\)', text)}


TYPES = {"f64": "α", "bool": "Bool", "i32": "Int", "u64": "Nat", "Option<f64>": "Option α",
         "Option<bool>": "Option Bool", "Option<i32>": "Option Int", "Option<u32>": "Option Nat",
         "PhoenixScores": "Scores α"}


def check_source(files, lean):
    """Structural facts the Lean text relies on, read from the pinned files."""
    w, s = files["xai-value-model/weights.rs"], files["xai-value-model/scoring.rs"]
    pairs = [("ValueModelWeights", "Weights", w),
             ("PhoenixScores", "Scores", files["xai-value-model/phoenix_scores.rs"]),
             ("CandidateScoringInputs", "Cand", files["xai-value-model/inputs.rs"])]
    for rust, ours, text in pairs:
        want = [(n, TYPES[t]) for n, t in rust_fields(text, rust)]
        if want != lean_fields(lean, ours):
            raise SystemExit(f"field mismatch in {ours}")
    terms = re.findall(r'^\s*\(?"(\w+)",', body(s, "pub fn weighted_terms(", "\n}\n"), re.M)
    terms += re.findall(r'\("(\w+)", ', body(s, "pub fn weighted_terms(", "\n}\n"))
    ours = re.findall(r'\("(\w+)",', lean.split("def weightedTerms")[1].split("\ndef ")[0])
    if len(ours) != 31 or set(terms) != set(ours):
        raise SystemExit("weighted_terms names differ")
    vm, hm = params(files["vm-ranker/params.rs"]), params(files["home-mixer/params/param.rs"])
    hm = {k: (t, d) for t, k, d in hm.values()}
    shared = {k: (t, d) for t, k, d in vm.values() if k in hm}
    if any(hm[k] != v for k, v in shared.items()):
        raise SystemExit("a shared default differs between vm-ranker and home-mixer")
    # Default constants in Lean against params.rs.
    mapping = dict(re.findall(r"(\w+):\s*params\s*\.get\((\w+)\)",
                              files["vm-ranker/scoring/value_model.rs"].split("let mut weights")[1]
                              .split("..Default")[0]))
    block = lean.split("def defaults : Weights Rat where", 1)[1].split("\n\n", 1)[0]
    ours = dict(re.findall(r"^  (\w+) := ([^\n]+)$", block, re.M))
    if set(ours) != {n for n, _ in rust_fields(w, "ValueModelWeights")}:
        raise SystemExit("defaults: field set")
    mode = {"multiplicative": "false", "not_dwelled_power_exponent": "0",
            "not_dwelled_power_offset": "0.01", "engage_bias": "0"}
    for field, value in ours.items():
        want = vm[mapping[field]][2] if field in mapping else mode[field]
        same = value == want if want in ("true", "false") else \
            Fraction(value) == Fraction(want.replace("_", ""))
        if not same:
            raise SystemExit(f"defaults: {field} is {value}, source {want}")
    assert vm["ValueModelMode"][2] == '"weighted"' and vm["WeightPerturbationSigma"][2] == "0.0"
    print(f"source: {len(DIGESTS)} digests, 3 record types, 31 terms, {len(ours)} default "
          f"weights, {len(shared)} shared parameter defaults")
    return vm


# ---------------------------------------------------------------- Rust stand-ins

STUBS = {
"rustc_hash": """
pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;
pub type FxHashSet<K> = std::collections::HashSet<K>;
""",
# RFC 1321. Its output is checked against hashlib through perturbation_sign.
"md5": """
pub struct Digest(pub [u8; 16]);
impl std::ops::Index<usize> for Digest { type Output = u8; fn index(&self, i: usize) -> &u8 { &self.0[i] } }
pub fn compute<T: AsRef<[u8]>>(data: T) -> Digest {
    const R: [u32; 16] = [7,12,17,22,5,9,14,20,4,11,16,23,6,10,15,21];
    let mut m = data.as_ref().to_vec();
    let bits = (m.len() as u64).wrapping_mul(8);
    m.push(0x80);
    while m.len() % 64 != 56 { m.push(0); }
    m.extend(bits.to_le_bytes());
    let mut h: [u32; 4] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476];
    for block in m.chunks(64) {
        let x: Vec<u32> = block.chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
        let [mut a, mut b, mut c, mut d] = h;
        for i in 0..64usize {
            let (f, g) = match i / 16 {
                0 => ((b & c) | (!b & d), i), 1 => ((d & b) | (!d & c), (5 * i + 1) % 16),
                2 => (b ^ c ^ d, (3 * i + 5) % 16), _ => (c ^ (b | !d), (7 * i) % 16) };
            let k = (((i + 1) as f64).sin().abs() * 4294967296.0) as u32;
            let t = a.wrapping_add(f).wrapping_add(k).wrapping_add(x[g]);
            (a, d, c, b) = (d, c, b, b.wrapping_add(t.rotate_left(R[i / 16 * 4 + i % 4])));
        }
        for (s, v) in h.iter_mut().zip([a, b, c, d]) { *s = s.wrapping_add(v); }
    }
    let mut out = [0; 16];
    for (i, v) in h.iter().enumerate() { out[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes()); }
    Digest(out)
}
""",
"log": """
#[macro_export] macro_rules! warn { ($($t:tt)*) => { if false { let _ = format!($($t)*); } } }
#[macro_export] macro_rules! error { ($($t:tt)*) => { if false { let _ = format!($($t)*); } } }
""",
# Always takes the metrics branch, so that code runs too.
"rand": "pub fn random_bool(_: f64) -> bool { true }",
"anyhow": """
#[derive(Debug)] pub struct Error;
impl<E: std::error::Error> From<E> for Error { fn from(_: E) -> Self { Error } }
pub type Result<T> = std::result::Result<T, Error>;
pub trait Context<T> { fn context(self, c: &'static str) -> Result<T>;
  fn with_context<F: FnOnce() -> String>(self, f: F) -> Result<T>; }
impl<T, E> Context<T> for std::result::Result<T, E> {
  fn context(self, _: &'static str) -> Result<T> { self.map_err(|_| Error) }
  fn with_context<F: FnOnce() -> String>(self, _: F) -> Result<T> { self.map_err(|_| Error) } }
""",
"prost": """
#[derive(Debug)] pub struct DecodeError;
pub trait Message: Sized { fn decode(buf: &[u8]) -> Result<Self, DecodeError>; }
""",
"tokio": """
pub mod task {
  pub async fn spawn_blocking<T, F: FnOnce() -> T>(f: F) -> Result<T, String> { Ok(f()) }
}
""",
# A parameter bag. Real rule matching and bucketing are outside this check.
"xai_feature_switches": """
use std::{collections::HashMap, path::Path, sync::Arc, cell::RefCell};
pub trait Value: Sized { fn parse(s: &str) -> Self; }
impl Value for f64 { fn parse(s: &str) -> f64 { f64::from_bits(s.parse().unwrap()) } }
impl Value for bool { fn parse(s: &str) -> bool { s == "1" } }
impl Value for String { fn parse(s: &str) -> String { s.replace('~', "") } }
impl Value for u32 { fn parse(s: &str) -> u32 { s.parse().unwrap() } }
impl Value for u64 { fn parse(s: &str) -> u64 { s.parse().unwrap() } }
impl Value for i64 { fn parse(s: &str) -> i64 { s.parse().unwrap() } }
impl Value for usize { fn parse(s: &str) -> usize { s.parse().unwrap() } }
impl<X> Value for Vec<X> { fn parse(_: &str) -> Vec<X> { unreachable!() } }
impl Value for i32 { fn parse(s: &str) -> i32 { s.parse().unwrap() } }
pub trait Param { type T: Value; const KEY: &'static str; fn default() -> Self::T; }
#[macro_export] macro_rules! param {
  ($n:ident, String, $k:literal, $d:expr $(,)?) => { pub struct $n;
    impl $crate::Param for $n { type T = String; const KEY: &'static str = $k; fn default() -> String { $d.to_string() } } };
  ($n:ident, $t:ty, $k:literal, $d:expr $(,)?) => { pub struct $n;
    impl $crate::Param for $n { type T = $t; const KEY: &'static str = $k; fn default() -> $t { $d } } };
}
#[derive(Clone, Default)] pub struct Params(pub HashMap<String, String>);
impl Params { pub fn get<P: Param>(&self, _: P) -> P::T {
  self.0.get(P::KEY).map_or_else(P::default, |s| P::T::parse(s)) } }
#[derive(Default)] pub struct Results(HashMap<String, String>);
impl Results { pub fn override_fs(&mut self, k: String, v: &str) { self.0.insert(k, v.to_string()); } }
impl From<Results> for Params { fn from(r: Results) -> Params { Params(r.0) } }
thread_local! { pub static BONUS: RefCell<HashMap<u64, f64>> = Default::default(); }
#[derive(Default)] pub struct FeatureSwitches;
impl FeatureSwitches {
  pub fn builder() -> Builder { Builder }
  pub fn load_string(_: &str) -> std::io::Result<Self> { Ok(Self) }
  pub fn match_recipient(&self, _: &SimpleRecipient) -> Results { Results::default() }
}
pub struct Builder;
impl Builder {
  pub fn load_file(self, _: &Path) -> std::io::Result<Self> { Ok(self) }
  pub fn abdecider_path(self, _: &Path) -> Self { self }
  pub fn fs_overrides(self, _: Vec<(String, String)>) -> Self { self }
  pub fn kafka_impressor_enabled(self, _: bool) -> Self { self }
  pub fn datacenter(self, _: &str) -> Self { self }
  pub async fn build(self) -> std::io::Result<Arc<FeatureSwitches>> { Ok(Arc::new(FeatureSwitches)) }
}
pub struct AuthorRulesEvaluator;
impl AuthorRulesEvaluator {
  pub fn new(_: Arc<FeatureSwitches>) -> Self { Self }
  pub fn get<P: Param<T = f64>>(&self, author: u64, _: P) -> f64 {
    BONUS.with(|b| b.borrow().get(&author).copied().unwrap_or_else(P::default)) }
}
#[derive(Default)] pub struct SimpleRecipient { pub ints: HashMap<String, Option<i64>> }
#[derive(Default)] pub struct RecipientBuilder(SimpleRecipient);
impl RecipientBuilder {
  pub fn new() -> Self { Self::default() }
  pub fn user_id(self, _: u64) -> Self { self }
  pub fn country(self, _: &str) -> Self { self }
  pub fn language(self, _: &str) -> Self { self }
  pub fn client_app_id(self, _: i64) -> Self { self }
  pub fn client_version_opt(self, _: Option<&str>) -> Self { self }
  pub fn user_roles(self, _: impl Iterator<Item = String>) -> Self { self }
  pub fn custom_string(self, _: &str, _: &str) -> Self { self }
  pub fn custom_bool(self, _: &str, _: bool) -> Self { self }
  pub fn custom_i64(mut self, k: &str, v: i64) -> Self { self.0.ints.insert(k.into(), Some(v)); self }
  pub fn custom_opt_i64(mut self, k: &str, v: Option<i64>) -> Self { self.0.ints.insert(k.into(), v); self }
  pub fn build(self) -> SimpleRecipient { self.0 }
}
""",
# The release has no proto definition for this crate. Types follow its uses.
"xai_vm_ranker_proto": """
use std::collections::HashMap;
#[derive(Clone, Debug, Default)] pub struct PhoenixScores { SCORES pub continuous_values: HashMap<String, f64> }
#[derive(Clone, Default)] pub struct RankCandidate { pub tweet_id: u64, pub author_id: u64,
  pub retweeted_tweet_id: u64, pub score: Option<f64>, pub in_network: bool, pub is_reply: bool,
  pub is_retweet: bool, pub is_mutual_follow_author: bool, pub cold_start_lift_to_rank: Option<u32>,
  pub min_video_duration_ms: Option<i32>, pub phoenix_scores: Option<PhoenixScores>,
  pub weighted_score: Option<f64>, pub fav_count: Option<i64>, pub repost_count: Option<i64>,
  pub semantic_ids: Vec<i32>, pub experiment_payload: Vec<u8> }
#[derive(Clone, Default)] pub struct ViewerContext { pub user_id: u64, pub country_code: String,
  pub language_code: String, pub client_app_id: i64, pub client_version: Option<String>,
  pub user_roles: Vec<String>, pub datacenter: String, pub has_phone_number: bool,
  pub resurrection_time_ms: Option<i64>, pub product: String, pub now_ms: i64,
  pub fs_overrides: HashMap<String, String> }
#[derive(Clone, Default)] pub struct DppParams { pub theta: f64, pub max_selected_rank: u32, pub top_k: u32 }
#[derive(Clone)] pub struct DppHistoryItem { pub tweet_id: u64 }
#[derive(Clone, Default)] pub struct RankRequest { pub viewer_id: u64, pub candidates: Vec<RankCandidate>,
  pub value_model_id: String, pub compute_value_model: bool, pub viewer: Option<ViewerContext>,
  pub viewer_following_count: u32, pub topic_request: bool, pub include_top_heads: bool,
  pub include_all_heads: bool, pub dpp_params: Option<DppParams>, pub experiment_payload: Vec<u8> }
#[derive(Clone, Debug, Default)] pub struct HeadContribution { pub head: String, pub contribution: f64, pub share: f64 }
#[derive(Clone, Debug, Default)] pub struct RankedCandidate { pub tweet_id: u64, pub score: f64,
  pub weighted_score: Option<f64>, pub top_heads: Vec<HeadContribution> }
pub mod experiment {
  // Payload bytes are space-separated tokens here. "bad" fails to decode.
  #[derive(Default)] pub struct CandidatePayload { pub reply_ineligible: bool, pub share_ineligible: bool,
    pub click_ineligible: bool, pub quoted_tweet_id: u64, pub content_media_source_post_ids: Vec<u64>,
    pub content_media_ids: Vec<u64>, pub content_media_md5s: Vec<String>, pub critic_value: Option<f32> }
  impl prost::Message for CandidatePayload { fn decode(b: &[u8]) -> Result<Self, prost::DecodeError> {
    let s = std::str::from_utf8(b).unwrap();
    if s == "bad" { return Err(prost::DecodeError); }
    let mut t = s.split(' ');
    let mut n = || t.next().unwrap().to_string();
    let mut p = Self { reply_ineligible: n() == "1", share_ineligible: n() == "1",
      click_ineligible: n() == "1", quoted_tweet_id: n().parse().unwrap(), ..Default::default() };
    for _ in 0..n().parse::<usize>().unwrap() { p.content_media_source_post_ids.push(n().parse().unwrap()); }
    for _ in 0..n().parse::<usize>().unwrap() { p.content_media_ids.push(n().parse().unwrap()); }
    for _ in 0..n().parse::<usize>().unwrap() { p.content_media_md5s.push(n().replace('~', "")); }
    let c = n();
    p.critic_value = (c != "-").then(|| f64::from_bits(c.parse().unwrap()) as f32);
    Ok(p) } }
  #[derive(Default)] pub struct RequestPayload { pub user_sequence_arrow_ipc: Vec<u8>,
    pub engine_time_hint_ms: Option<i64>, pub product_surface: i32, pub client_app_id: i64 }
  impl prost::Message for RequestPayload { fn decode(b: &[u8]) -> Result<Self, prost::DecodeError> {
    Ok(Self { user_sequence_arrow_ipc: b.to_vec(), ..Default::default() }) } }
}
""",
# debiased_probability is the pinned function. The learned model is a stand-in.
"xai_user_debias": """
DEBIASED
pub struct Prediction { pub user_logits: Vec<f32>, pub global_logits: Vec<f32> }
pub struct UserDebiasModel { pub names: Vec<String>, pub user: Vec<f32>, pub global: Vec<f32> }
impl UserDebiasModel {
  pub fn head_names(&self) -> &[String] { &self.names }
  pub fn feature_dim(&self) -> usize { 1 }
  pub fn trained_at_ms(&self) -> i64 { 0 }
  pub fn predict(&self, _: &[f32], _: &()) -> Prediction {
    Prediction { user_logits: self.user.clone(), global_logits: self.global.clone() } }
}
pub struct Rows { pub tz: Vec<i32> }
impl Rows { pub fn is_empty(&self) -> bool { false } pub fn retain_until(&mut self, _: i64) {} }
pub fn parse_sequence(_: &[u8]) -> Result<Rows, ()> { Ok(Rows { tz: vec![0] }) }
pub fn featurize_sequence(_: &Rows, _: i64) -> Vec<f32> { vec![0.0] }
pub fn request_context(_: i64, _: i32, _: i64, _: i32) {}
""",
}

VM_LIB = """
pub mod params; pub mod ranking_config; pub mod metrics; pub mod scoring;
pub mod dpp { #[derive(Clone, Copy)] pub struct DppConfig { pub top_k: usize, pub theta: f64,
    pub max_selected_rank: usize, pub greedy_order: bool, pub window: Option<SlidingWindow> }
  #[derive(Clone, Copy)] pub struct SlidingWindow { pub size: usize, pub half_distance: f64, pub sid_lambda: f64 } }
pub mod embedding_store { pub struct EmbeddingStore; }
pub mod sid_client { #[derive(Clone)] pub struct SidClient;
  impl SidClient { pub async fn l1_codes(&self, _: &[u64]) -> std::collections::HashMap<u64, i32> { Default::default() } } }
"""
DPP_STUB = """
use xai_vm_ranker_proto::*; use std::collections::HashMap;
#[derive(Default)] pub struct EmbeddingMemo;
pub fn window_history(_: &RankRequest, _: usize) -> impl Iterator<Item = &DppHistoryItem> { [].iter() }
pub fn rank_with_memo(_: &RankRequest, _: &[Option<f64>], _: &super::DppContext,
  _: &HashMap<u64, i32>, _: &mut EmbeddingMemo) -> Vec<f64> { unreachable!("DPP is not part of this check") }
"""
METRICS_STUB = """
pub struct M;
impl M { pub fn with_label_values(&self, _: &[&str]) -> M { M } pub fn inc(&self) {}
  pub fn inc_by<T>(&self, _: T) {} pub fn observe(&self, _: f64) {} }
"""
HOME_LIB = """
#[path = "params/param.rs"] pub mod params;
pub mod models {
  pub mod query { #[derive(Default)] pub struct UserFeatures { pub follower_count: Option<i64> }
    #[derive(Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub user_features: UserFeatures } }
  pub mod candidate {
    #[derive(Clone, Default)] pub struct PhoenixScores { SCORES pub continuous_values: std::collections::HashMap<String, f64> }
    #[derive(Clone, Default)] pub struct PostCandidate { pub tweet_id: u64, pub author_id: u64,
      pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub in_network: Option<bool>,
      pub is_mutual_follow_author: Option<bool>, pub min_video_duration_ms: Option<i32>,
      pub quoted_video_duration_ms: Option<i32>, pub weighted_score: Option<f64>, pub score: Option<f64>,
      pub cold_start_lift_to_rank: Option<u32>, pub phoenix_scores: PhoenixScores,
      pub semantic_ids: Option<Vec<i32>>, pub top_heads: Vec<(String, f64, f64)> } } }
pub mod util { pub mod candidates_util {
  use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
  GATES } }
pub mod scorers { #[path = "@@VALUE@@"] pub mod value_model;
pub mod fallback {
  use super::value_model; use crate::models::{candidate::{PhoenixScores, PostCandidate}, query::ScoredPostsQuery};
  use rustc_hash::FxHashMap; use xai_vm_ranker_proto as pb; use xai_vm_ranker_proto::RankedCandidate;
  pub fn weighted(query: &ScoredPostsQuery, candidates: &[PostCandidate]) -> Vec<f64> {
    LOCAL
    weighted }
  pub fn direct(query: &ScoredPostsQuery, c: &PostCandidate) -> f64 {
    value_model::weighted_score(query, &value_model::weights_for(query), c) }
  pub struct Response { pub candidates: Vec<RankedCandidate> }
  fn record_fallback(_: &str, _: usize) {}
  pub fn merge(response: Response, candidates: &[PostCandidate], mut scored: Vec<PostCandidate>) -> Vec<PostCandidate> {
    MERGE
    scored }
  PROTO
  pub struct Shape { pub omit_cached_weighted_score: bool }
  impl Shape { pub fn candidate(&self, c: &PostCandidate, local: &PostCandidate) -> pb::RankCandidate {
    CANDIDATE
    out } } } }
"""

MAIN = """
use std::{collections::HashMap, future::Future, pin::pin, sync::Arc, task::{Context, Poll, Waker}};
use xai_value_model as vm; use xai_vm_ranker_proto as pb;
use vm_ranker::{ranking_config, scoring};
use home_mixer::{models::{candidate::PostCandidate, query::{ScoredPostsQuery, UserFeatures}}, scorers::fallback};
struct T<'a>(std::str::SplitAsciiWhitespace<'a>);
impl<'a> T<'a> {
  fn s(&mut self) -> &'a str { self.0.next().unwrap() }
  fn f(&mut self) -> f64 { f64::from_bits(self.s().parse().unwrap()) }
  fn b(&mut self) -> bool { self.s() == "1" }
  fn n<X: std::str::FromStr>(&mut self) -> X { self.s().parse().ok().unwrap() }
  fn o<X>(&mut self, g: impl Fn(&mut Self) -> X) -> Option<X> { if self.s() == "+" { Some(g(self)) } else { None } }
  fn v<X>(&mut self, g: impl Fn(&mut Self) -> X) -> Vec<X> { let k: usize = self.n(); (0..k).map(|_| g(self)).collect() }
}
fn wait<F: Future>(f: F) -> F::Output { let mut f = pin!(f);
  match f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(x) => x, _ => unreachable!() } }
fn w(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn wo(x: Option<f64>) -> String { x.map_or("-".into(), w) }
fn ws(xs: &[f64]) -> String { xs.iter().map(|&x| w(x)).collect::<Vec<_>>().join(" ") }
fn heads(t: &mut T) -> pb::PhoenixScores { pb::PhoenixScores { SCORES_READ ..Default::default() } }
fn hm_heads(t: &mut T) -> home_mixer::models::candidate::PhoenixScores {
  home_mixer::models::candidate::PhoenixScores { SCORES_READ ..Default::default() } }
fn weights(t: &mut T) -> vm::ValueModelWeights { vm::ValueModelWeights { WEIGHTS_READ } }
fn cand(t: &mut T) -> vm::CandidateScoringInputs { vm::CandidateScoringInputs { CAND_READ } }
fn factors(t: &mut T) -> Option<vm::ClassFactors> { let (e, d) = (t.f(), t.f()); vm::ClassFactors::new(e, d) }
fn overrides(t: &mut T) -> HashMap<String, String> { KEYS.iter().map(|k| (k.to_string(), t.s().to_string())).collect() }
fn post(t: &mut T) -> PostCandidate { PostCandidate { tweet_id: t.n(), author_id: t.n(), in_network: t.o(T::b),
  in_reply_to_tweet_id: t.o(T::n), retweeted_tweet_id: t.o(T::n), is_mutual_follow_author: t.o(T::b),
  min_video_duration_ms: t.o(T::n), quoted_video_duration_ms: t.o(T::n), weighted_score: t.o(T::f),
  phoenix_scores: hm_heads(t), ..Default::default() } }
fn show(tops: &[pb::HeadContribution]) -> String {
  tops.iter().map(|h| format!(" {} {} {}", h.head, w(h.contribution), w(h.share))).collect() }
fn pool(t: &mut T) -> String {
  let wt = weights(t);
  let ctx = vm::QueryScoringContext { effective_oon_weight: t.f(), oon_factors: t.o(factors).flatten(), in_network_factors: t.o(factors).flatten() };
  let mut cs = t.v(cand);
  if t.b() { vm::set_future_time_5m_centered_secs(&mut cs); }
  if t.b() { vm::set_user_video_continuation(&mut cs); }
  let r = vm::compute_value_scores(&wt, &ctx, &cs);
  let mut out = vec![ws(&r.weighted), ws(&r.scores)];
  for c in &cs {
    out.push(ws(&vm::weighted_terms(&wt, c).map(|x| x.1)));
    let raw = vm::compute_weighted_score(&wt, c);
    out.push(ws(&[raw, vm::fuse_heads(&wt, c), vm::offset_score(raw, &wt), vm::unoffset_score(raw, &wt),
      vm::unoffset_score(vm::offset_score(raw, &wt), &wt)]));
  }
  out.push(ws(&[wt.negative_sum(), wt.offset_negative_sum(), wt.offset_total_sum()]));
  let mut m: Vec<_> = wt.applied_weights_map().into_iter().collect();
  m.sort_by(|a, b| a.0.cmp(&b.0));
  out.push(m.iter().map(|(k, v)| format!("{k}={}", w(*v))).collect::<Vec<_>>().join(" "));
  out.join(" ; ")
}
fn request(t: &mut T) -> String {
  let config = t.b().then(|| Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap()));
  let fs = overrides(t); let _signs = t.v(T::f);
  let salted = fs;
  let viewer_id: u64 = t.n(); let now_ms: i64 = t.n(); let resurrection_time_ms = t.o(T::n);
  let following: u32 = t.n(); let topic = t.b(); let (top, all, compute) = (t.b(), t.b(), t.b());
  let bonus: HashMap<u64, f64> = t.v(|t| (t.n(), t.f())).into_iter().collect();
  xai_feature_switches::BONUS.with(|b| *b.borrow_mut() = bonus);
  let model = t.o(|t| { let rows = t.v(|t| (t.s().to_string(), t.f() as f32, t.f() as f32, t.f(), t.f()));
    xai_user_debias::UserDebiasModel { names: rows.iter().map(|r| r.0.clone()).collect(),
      user: rows.iter().map(|r| r.1).collect(), global: rows.iter().map(|r| r.2).collect() } });
  let candidates = t.v(|t| pb::RankCandidate { tweet_id: t.n(), author_id: t.n(), retweeted_tweet_id: t.n(),
    score: t.o(T::f), in_network: t.b(), is_reply: t.b(), is_retweet: t.b(), is_mutual_follow_author: t.b(),
    cold_start_lift_to_rank: t.o(T::n), min_video_duration_ms: t.o(T::n), phoenix_scores: t.o(heads),
    weighted_score: t.o(T::f), fav_count: t.o(T::n), repost_count: t.o(T::n),
    experiment_payload: match t.s() { "-" => vec![], "bad" => b"bad".to_vec(),
      _ => { let k: usize = t.n(); (0..k).map(|_| t.s()).collect::<Vec<_>>().join(" ").into_bytes() } },
    ..Default::default() });
  let req = pb::RankRequest { viewer_id, candidates, value_model_id: "dpp".into(), compute_value_model: compute,
    viewer: Some(pb::ViewerContext { user_id: viewer_id, now_ms, resurrection_time_ms, fs_overrides: salted, ..Default::default() }),
    viewer_following_count: following, topic_request: topic, include_top_heads: top, include_all_heads: all,
    dpp_params: None, experiment_payload: b"sequence".to_vec() };
  let debias = scoring::DebiasModels { user: model.map(Arc::new), ..Default::default() };
  let params = config.as_ref().map(|c| c.resolve(req.viewer.as_ref().unwrap()));
  let on = req.compute_value_model || params.as_ref().is_some_and(|p| p.get(vm_ranker::params::ComputeValueModel));
  let debiased = scoring::value_model::compute(&req, params.as_ref(), config.as_ref().map(|c| c.author_rules()), on, &debias)
    .map_or("-".to_string(), |o| (o.debiased as u8).to_string());
  let ctx = scoring::RankContext { dpp: None, debias, config };
  let rows = wait(scoring::rank(req, ctx)).unwrap();
  let mut out = vec![debiased];
  for r in &rows { out.push(format!("{} {} {}{}", r.tweet_id, w(r.score), wo(r.weighted_score), show(&r.top_heads))); }
  out.join(" ; ")
}
fn viewer(t: &mut T) -> String {
  let v = pb::ViewerContext { user_id: t.n(), now_ms: t.n(), resurrection_time_ms: t.o(T::n), ..Default::default() };
  let r = ranking_config::recipient(&v).ints;
  ["account_age_days", "account_creation_date", "account_age_minutes", "user_resurrected_date",
   "days_since_resurrection", "minutes_since_resurrection"]
    .map(|k| r[k].map_or("-".into(), |x| x.to_string())).join(" ")
}
fn local(t: &mut T) -> String {
  let params = xai_feature_switches::Params(overrides(t));
  let follower_count = t.o(T::n);
  let omit = params.get(home_mixer::params::ValueModelMode) == "multiplicative";
  let query = ScoredPostsQuery { params, user_features: UserFeatures { follower_count } };
  let posts = t.v(post);
  let lifts: Vec<Option<u32>> = posts.iter().map(|_| t.o(T::n)).collect();
  let response = t.o(|t| t.v(|t| pb::RankedCandidate { tweet_id: t.n(), score: t.f(), weighted_score: t.o(T::f), ..Default::default() }));
  let weighted = fallback::weighted(&query, &posts);
  let scored: Vec<PostCandidate> = weighted.iter().zip(&lifts).map(|(&x, &l)| PostCandidate {
    weighted_score: Some(x), score: Some(x), cold_start_lift_to_rank: l, ..Default::default() }).collect();
  let shape = fallback::Shape { omit_cached_weighted_score: omit };
  // The request is scored by the shared crate directly, which exercises every field it carries.
  let sent: Vec<pb::RankCandidate> = posts.iter().zip(&scored).map(|(c, l)| shape.candidate(c, l)).collect();
  let w10 = vm::ValueModelWeights { favorite: 1.0, post_unexplored: 1.0, vqv: 1.0, reply: 1.0,
    bidirectional_follow_reply_weight_boost: 1.0, min_video_duration_ms: 10000, enable_author_diversity: true,
    author_diversity_decay: 0.5, oon_rescore_in_network_replies_retweets: true, ..Default::default() };
  let inputs: Vec<_> = sent.iter().map(|c| vm::CandidateScoringInputs::from_rank_candidate(c, 10000)).collect();
  let ctx = vm::QueryScoringContext { effective_oon_weight: 0.75, ..Default::default() };
  let remote = vm::compute_value_scores(&w10, &ctx, &inputs);
  let done = match response { None => scored, Some(candidates) => fallback::merge(fallback::Response { candidates }, &posts, scored) };
  let direct: Vec<f64> = posts.iter().map(|c| fallback::direct(&query, c)).collect();
  let mut out = vec![ws(&weighted), ws(&direct), ws(&remote.weighted), ws(&remote.scores)];
  for d in &done { out.push(format!("{} {}", wo(d.score), wo(d.weighted_score))); }
  out.join(" ; ")
}
fn main() {
  for line in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() {
    let mut t = T(line.split_ascii_whitespace());
    let out = match t.s() { "pool" => pool(&mut t), "request" => request(&mut t),
      "viewer" => viewer(&mut t), "local" => local(&mut t), _ => unreachable!() };
    assert!(t.0.next().is_none());
    println!("{out}");
  }
}
"""

READ = {"f64": "t.f()", "bool": "t.b()", "i32": "t.n()", "u64": "t.n()", "Option<f64>": "t.o(T::f)",
        "Option<bool>": "t.o(T::b)", "Option<i32>": "t.o(T::n)", "Option<u32>": "t.o(T::n)"}


def build_rust(tmp, files, keys):
    ws = rust_fields(files["xai-value-model/weights.rs"], "ValueModelWeights")
    ps = rust_fields(files["xai-value-model/phoenix_scores.rs"], "PhoenixScores")
    cs = rust_fields(files["xai-value-model/inputs.rs"], "CandidateScoringInputs")
    decl = " ".join(f"pub {n}: {t}," for n, t in ps)
    debias = body(files["phoenix/crates/x-product/xai-user-debias/src/lib.rs"],
                  "pub fn debiased_probability(", "\n}")
    flags = ["--edition=2024", "-O", "--cap-lints=allow", "-L", ".", "--crate-type=rlib"]

    def crate(name, root, uses):
        externs = [x for u in uses for x in ("--extern", f"{u}=lib{u}.rlib")]
        run(["rustc", *flags, "--crate-name", name, root, "-o", f"lib{name}.rlib", *externs], tmp)

    order = ["rustc_hash", "md5", "log", "rand", "anyhow", "prost", "tokio",
             "xai_feature_switches", "xai_vm_ranker_proto", "xai_user_debias"]
    for name in order:
        (tmp / f"{name}.rs").write_text(
            STUBS[name].replace("SCORES", decl).replace("DEBIASED", debias))
        crate(name, f"{name}.rs", ["prost"] if name == "xai_vm_ranker_proto" else [])
    src = tmp / "src"
    for path, text in files.items():
        out = src / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)
    crate("xai_value_model", "src/xai-value-model/lib.rs", ["rustc_hash", "md5", "xai_vm_ranker_proto"])
    # X's own unit tests for the crate, unmodified.
    run(["rustc", "--edition=2024", "--test", "--cap-lints=allow", "-L", ".", "src/xai-value-model/lib.rs",
         "-o", "unit", *[x for u in ("rustc_hash", "md5", "xai_vm_ranker_proto")
                         for x in ("--extern", f"{u}=lib{u}.rlib")]], tmp)
    unit = re.search(r"test result: ok\. (\d+) passed; 0 failed", run(["./unit"], tmp))
    vm = src / "vm-ranker"
    names = re.findall(r"pub static ref (\w+):", files["vm-ranker/metrics.rs"])
    (vm / "metrics.rs").write_text(METRICS_STUB + "".join(f"pub static {n}: M = M;\n" for n in names))
    (vm / "scoring/dpp_model.rs").write_text(DPP_STUB)
    (vm / "lib.rs").write_text(VM_LIB)
    crate("vm_ranker", "src/vm-ranker/lib.rs", order + ["xai_value_model"])
    ranker, req = files["home-mixer/scorers/vm_ranker.rs"], files["home-mixer/scorers/vm_ranker_request.rs"]
    gates = files["home-mixer/util/candidates_util.rs"]
    home = HOME_LIB.replace("SCORES", decl).replace("@@VALUE@@", str(src / "home-mixer/scorers/value_model.rs"))
    home = home.replace("GATES", "\n".join([body(gates, "const MAX_FOLLOWERS_THRESHOLD", ";"),
        body(gates, "pub fn vqv_eligible(", "\n}"), body(gates, "pub fn quoted_vqv_eligible(", "\n}")]))
    home = home.replace("LOCAL", body(ranker, "let weights = value_model::weights_for(query);", ".collect();"))
    home = home.replace("MERGE", body(ranker, "let mut returned: FxHashMap", 'record_fallback("missing_candidate", missing);\n        }'))
    home = home.replace("PROTO", body(req, "fn phoenix_scores_proto(", "\n}"))
    home = home.replace("CANDIDATE", body(req, "let mut out = pb::RankCandidate {", "};"))
    (src / "home-mixer/lib.rs").write_text(home)
    crate("home_mixer", "src/home-mixer/lib.rs",
          ["rustc_hash", "xai_feature_switches", "xai_value_model", "xai_vm_ranker_proto"])
    read = lambda fs: ", ".join(f"{n}: {READ[t]}" for n, t in fs)
    cand = "phoenix_scores: (&heads(t)).into(), " + read(cs[1:])
    main = MAIN.replace("SCORES_READ", read(ps) + ",").replace("WEIGHTS_READ", read(ws))
    main = main.replace("CAND_READ", cand).replace("KEYS", "[" + ", ".join(f'"{k}"' for k in keys) + "]")
    (tmp / "main.rs").write_text(main)
    used = ["xai_value_model", "vm_ranker", "home_mixer", "xai_vm_ranker_proto", "xai_feature_switches", "xai_user_debias"]
    run(["rustc", "--edition=2024", "-O", "--cap-lints=allow", "-L", ".", "main.rs", "-o", "score",
         *[x for u in used for x in ("--extern", f"{u}=lib{u}.rlib")]], tmp)
    print(f"rust: pinned files compiled, {unit.group(1)} upstream unit tests passed")
    return ws, ps, cs


# ---------------------------------------------------------------- Lean driver

LEAN_MAIN = """import Scoring
open ForYou.Scoring
abbrev R := StateM (List String)
def tok : R String := modifyGet fun | [] => ("", []) | t :: ts => (t, ts)
def flag : R Bool := return (← tok) == "1"
def nat : R Nat := return (← tok).toNat!
def int : R Int := return (← tok).toInt!
def text : R String := return (← tok).replace "~" ""
def opt {β : Type} (g : R β) : R (Option β) := do if (← tok) == "+" then return some (← g) else return none
def vec {β : Type} (g : R β) : R (List β) := do
  let mut out := []
  for _ in [0:← nat] do out := (← g) :: out
  return out.reverse

/-- One reading of the definitions: a type, its libm, and how values travel. -/
structure Mode (α : Type) where
  lib : Libm α
  read : Nat → α
  write : α → String

def exactOfBits (b : Nat) : Rat :=
  let e : Nat := (b / 2^52) % 2048
  let f : Nat := b % 2^52
  let m : Rat := if e == 0 then (f : Rat) * (2:Rat)^(-1074 : Int) else ((2^52 + f : Nat) : Rat) * (2:Rat)^((e:Int) - 1075)
  if b ≥ 2^63 then -m else m
def ieee : Mode Float := ⟨floatLibm, fun b => Float.ofBits b.toUInt64, fun x => if x.isNaN then "nan" else toString x.toBits⟩
-- Integer exponents only. The cases sent here use no others, and no exp, ln or sqrt.
def exact : Mode Rat :=
  ⟨⟨fun b e => b ^ e.num, fun _ => 1, fun _ => 0, fun _ => 0⟩, exactOfBits, fun x => s!"{x.num}/{x.den}"⟩

section
variable {α : Type} [Arith α] (m : Mode α)
def num : R α := return m.read (← nat)
def nums (xs : List α) : String := " ".intercalate (xs.map m.write)
def numo (x : Option α) : String := x.elim "-" m.write
def heads : R (Scores α) := do return { SCORES_READ }
def weights : R (Weights α) := do return { WEIGHTS_READ }
def cand : R (Cand α) := do return { phoenix_scores := ← heads m, CAND_READ }
def factors : R (Option (Factors α)) := do return Factors.new (← num m) (← num m)

def runPool : R String := do
  let w ← weights m
  let ctx : Ctx α := { effective_oon_weight := ← num m, oon_factors := (← opt (factors m)).join, in_network_factors := (← opt (factors m)).join }
  let cs ← vec (cand m)
  let cs := if ← flag then setFutureCentered cs else cs
  let cs := if ← flag then setUserVideoContinuation cs else cs
  let r := valueScores m.lib w ctx cs
  let rows := cs.map fun c =>
    let raw := weightedScore w c
    nums m ((weightedTerms w c).map (·.2)) ++ " ; " ++ nums m [raw, fuseHeads m.lib w c, offsetScore raw w,
      unoffsetScore raw w, unoffsetScore (offsetScore raw w) w]
  let applied := (appliedWeights w).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.map fun (k, v) => k ++ "=" ++ m.write v
  return " ; ".intercalate ([nums m r.weighted, nums m r.scores] ++ rows ++
    [nums m [negativeSum w, offsetNegativeSum w, offsetTotalSum w], " ".intercalate applied])

def heads31 : List String := HEAD_NAMES

def payload : R (Option (Payload α)) := do
  let k ← tok
  if k == "-" || k == "bad" then return none
  let _ ← tok
  return some { reply_ineligible := ← flag, share_ineligible := ← flag, click_ineligible := ← flag,
    quoted_tweet_id := ← nat, source_post_ids := ← vec nat, media_ids := ← vec nat, md5s := ← vec text,
    critic := ← (do let t ← tok; return if t == "-" then none else some (m.read t.toNat!)) }

def runRequest : R String := do
  let configured ← flag
  let w0 : Weights α := WEIGHTS_FROM_KEYS
  let p : VmParams α := { weights := w0, PARAMS_READ }
  let _ ← text  -- perturbation salt, already folded into the signs
  let signs := heads31.zip (← vec (num m))
  let sign := fun h => (signs.lookup h).getD zero
  let viewer ← nat; let now ← int; let _ ← opt int; let following ← nat
  let topic ← flag; let top ← flag; let all ← flag; let compute ← flag
  let bonus ← vec (do return (← nat, ← num m))
  let bias ← opt (vec (do return ({ head := ← tok, user := ← num m, global := ← num m, alpha := ← num m, clip := ← num m } : HeadBias α)))
  let cs ← vec (do return ({ tweet_id := ← nat, author_id := ← nat, retweeted_tweet_id := ← nat, score := ← opt (num m),
    in_network := ← flag, is_reply := ← flag, is_retweet := ← flag, is_mutual_follow_author := ← flag,
    cold_start_lift_to_rank := ← opt nat, min_video_duration_ms := ← opt int, phoenix_scores := ← opt (heads m),
    weighted_score := ← opt (num m), fav_count := ← opt int, repost_count := ← opt int, payload := ← payload m } : RankCand α))
  let req : Request α := { viewer_id := viewer, now_ms := now, following, topic, candidates := cs, include_top_heads := top, include_all_heads := all, compute }
  let rules := fun a => (bonus.lookup a).getD zero
  let (vm, served) := rankPlain m.lib (if configured then some p else none) sign (some rules) bias req
  let rows := (cs.zip served).zipIdx.map fun ((c, s), i) =>
    let tops := ((vm.bind (·.top_heads)).bind (·[i]?)).getD []
    s!"{c.tweet_id} {m.write s} {numo m (vm.bind (·.weighted[i]?))}" ++
      String.join (tops.map fun (h, x, y) => s!" {h} {m.write x} {m.write y}")
  return " ; ".intercalate ((vm.elim "-" fun v => if v.debiased then "1" else "0") :: rows)

def runLocal : R String := do
  let w0 : Weights α := WEIGHTS_FROM_KEYS
  let p : VmParams α := { weights := w0, PARAMS_READ }
  let _ ← text
  let w := localWeights p.weights p.mode p.exponent p.power_offset p.bias
  let big := (← opt int).any (· ≥ 10000)
  let posts ← vec (do return ({ tweet_id := ← nat, author_id := ← nat, in_network := ← opt flag, in_reply_to := ← opt nat,
    retweeted := ← opt nat, mutual_follow := ← opt flag, min_video_duration_ms := ← opt int, quoted_video_duration_ms := ← opt int,
    weighted_score := ← opt (num m), phoenix_scores := ← heads m } : Post' α))
  let mut lifts := []
  for _ in posts do lifts := lifts ++ [← opt nat]
  let response ← opt (vec (do return (⟨← nat, ← num m, ← opt (num m)⟩ : Served α)))
  let weighted := posts.map (localWeighted m.lib w big)
  let sent := List.zipWith (fun (c, l) s => toRank (p.mode == "multiplicative") s l c) (posts.zip lifts) weighted
  let w10 : Weights α := WEIGHTS_ZERO
  let w10 := { w10 with favorite := one, post_unexplored := one, vqv := one, reply := one, bidirectional_follow_reply_weight_boost := one,
    min_video_duration_ms := 10000, enable_author_diversity := true, author_diversity_decay := Arith.lit 5 1, oon_rescore_in_network_replies_retweets := true }
  let remote := valueScores m.lib w10 { effective_oon_weight := Arith.lit 75 2 } (sent.map (candInput w10 false))
  let done := finish response (List.zipWith (fun c x => (⟨c.tweet_id, x, some x⟩ : Served α)) posts weighted)
  return " ; ".intercalate ([nums m weighted, nums m (posts.map fun c => fuseHeads m.lib w (localInput w big c)),
    nums m remote.weighted, nums m remote.scores] ++ done.map fun d => s!"{m.write d.score} {numo m d.weighted_score}")
end

def runViewer : R String := do
  let id ← nat; let now ← int; let r := recipient id now (← opt int)
  let o := fun x : Option Int => x.elim "-" toString
  return " ".intercalate [toString r.account_age_days, toString r.account_creation_date, o r.account_age_minutes,
    o r.user_resurrected_date, o r.days_since_resurrection, o r.minutes_since_resurrection]

def runLine {α : Type} [Arith α] (m : Mode α) (line : String) : String :=
  let go : R String := do
    match ← tok with
    | "pool" => runPool m
    | "request" => runRequest m
    | "local" => runLocal m
    | _ => runViewer
  let (out, rest) := go.run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

def main (args : List String) : IO Unit := do
  let lines := (← IO.FS.readFile args[1]!).splitOn "\\n" |>.filter (· != "")
  for line in lines do
    IO.println (if args[0]! == "ieee" then runLine ieee line else runLine exact line)
"""

LREAD = {"f64": "← num m", "bool": "← flag", "i32": "← int", "u64": "← nat", "Option<f64>": "← opt (num m)",
         "Option<bool>": "← opt flag", "Option<i32>": "← opt int", "Option<u32>": "← opt nat"}
# Parameters after the weights, in wire order: Lean field, Rust parameter.
EXTRA = [("mode", "ValueModelMode"), ("exponent", "NotDwelledPowerExponent"),
         ("power_offset", "NotDwelledPowerOffset"), ("bias", "MultiplicativeVmEngageBias"),
         ("sigma", "WeightPerturbationSigma"),
         ("ctx.topic_oon", "TopicOonWeightFactor"), ("ctx.new_user_age_secs", "NewUserAgeThresholdSecs"),
         ("ctx.new_user_oon", "NewUserOonWeightFactor"), ("ctx.oon", "OonWeightFactor"),
         ("ctx.oon_engagement", "OonEngagementWeightFactor"), ("ctx.oon_dwell", "OonDwellTimeWeightFactor"),
         ("ctx.in_engagement", "InNetworkEngagementWeightFactor"), ("ctx.in_dwell", "InNetworkDwellTimeWeightFactor"),
         ("exclude_ineligible", "ExcludeIneligibleEngagementHeads"), ("compute", "ComputeValueModel"),
         ("demotion_enabled", "NegativityDemotionEnabled"), ("demotion_multiplier", "NegativityDemotionMultiplier"),
         ("demotion_repost_ratio", "NegativityDemotionRepostLikeRatio"), ("demotion_min_likes", "NegativityDemotionMinLikes"),
         ("demotion_open_link_ratio", "NegativityDemotionOpenLinkRatio"), ("demotion_reference", "NegativityDemotionReferenceSize"),
         ("demotion_both", "NegativityDemotionRequireBoth"), ("dedup_enabled", "ContentDedupEnabled"),
         ("dedup_md5", "ContentDedupUseMd5"), ("critic_weight", "CriticWeight"), ("critic_top_k", "CriticPoolTopK")]
TAIL = ["WeightPerturbationSalt", "UserDebiasEnabled", "UserDebiasAlpha", "UserDebiasClipLogit",
        "UserDebiasHeads", "UserDebiasHeadAlpha", "UserDebiasHeadClipLogit", "UserDebiasMaxArtifactAgeSecs"]


def wire_params(files, vm):
    """Weight fields read from params, in the order the pinned weights_from_params lists them."""
    text = files["vm-ranker/scoring/value_model.rs"].split("let mut weights")[1].split("..Default")[0]
    mapping = re.findall(r"(\w+):\s*params\s*\.get\((\w+)\)", text)
    return mapping, [vm[p][1] for _, p in mapping] + [vm[p][1] for _, p in EXTRA] + [vm[p][1] for p in TAIL]


def lean_driver(ws, ps, cs, mapping, vm, files):
    read = lambda fs: ", ".join(f"{n} := {LREAD[t]}" for n, t in fs)
    kinds = {"f64": "← num m", "bool": "← flag", "i32": "← int", "u32": "← nat", "u64": "← nat", "String": "← text"}
    types = dict(ws)
    fixed = {n: "false" if t == "bool" else "zero" for n, t in ws}
    zero = "{ " + ", ".join(f"{n} := {'0' if t == 'i32' else 'false' if t == 'bool' else 'zero'}" for n, t in ws) + " }"
    keyed = "{ " + ", ".join([f"{f} := {LREAD[types[f]]}" for f, _ in mapping] +
                             [f"{n} := {fixed[n]}" for n, _ in ws if n not in dict(mapping)]) + " }"
    extra, ctx = [], []
    for field, p in EXTRA:
        code = kinds[vm[p][0]] if not field == "demotion_min_likes" else "← int"
        (ctx if field.startswith("ctx.") else extra).append((field.replace("ctx.", ""), code))
    i = [f for f, _ in EXTRA].index("ctx.topic_oon")
    fields = [f"{n} := {c}" for n, c in extra]
    fields.insert(i, "ctx := { " + ", ".join(f"{n} := {c}" for n, c in ctx) + " }")
    heads = re.findall(r'^\s*\("(\w+)", &mut', files["xai-value-model/weights.rs"], re.M)
    text = LEAN_MAIN.replace("SCORES_READ", read(ps)).replace("WEIGHTS_READ", read(ws))
    text = text.replace("CAND_READ", read(cs[1:])).replace("WEIGHTS_FROM_KEYS", keyed)
    text = text.replace("WEIGHTS_ZERO", zero).replace("PARAMS_READ", ", ".join(fields))
    # The debias parameters are resolved by the case generator.
    text = text.replace('  let _ ← text  -- perturbation salt, already folded into the signs\n',
                        "  for _ in [0:8] do let _ ← tok\n").replace("  let _ ← text\n", "  for _ in [0:8] do let _ ← tok\n")
    text = re.sub(r",\n +", ", ", text)  # a record literal must keep its fields on one line
    return text.replace("HEAD_NAMES", "[" + ", ".join(f'"{h}"' for h in heads) + "]"), heads


# ---------------------------------------------------------------- cases

def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def flt(token):
    return struct.unpack("<d", struct.pack("<Q", int(token)))[0]


def f32(x):
    return struct.unpack("<f", struct.pack("<f", x))[0]


class Gen:
    def __init__(self, rng, ws, ps, vm, mapping, heads):
        self.r, self.ws, self.ps, self.vm, self.mapping, self.heads = rng, ws, ps, vm, mapping, heads
        self.defaults = {f: vm[p][2] for f, p in mapping}

    def opt(self, x, p=0.75):
        return ["+", str(x)] if self.r.random() < p else ["-"]

    def head(self, name):
        r = self.r
        if name in ("dwell_time", "click_dwell_time") or name.endswith("_secs"):
            return r.choice([0.0, r.uniform(0, 120), r.expovariate(0.1)])
        return r.choice([0.0, 1.0, r.random(), 10 ** r.uniform(-9, 0)])

    def scores(self, p=0.75, special=False):
        out = []
        for name, _ in self.ps:
            x = self.head(name)
            if special and self.r.random() < 0.2:
                x = self.r.choice([math.nan, math.inf, -math.inf, -0.0, -0.3, 5e-324, 1.5])
            out += self.opt(bits(x), p)
        return out

    def default(self, field):
        d = self.defaults.get(field)
        if d is None:
            return "0" if field == "multiplicative" else bits(0.0)
        return {"true": "1", "false": "0"}.get(d) or (
            d.replace("_", "") if dict(self.ws)[field] == "i32" else bits(float(d)))

    def weight(self, field, kind, wild):
        r = self.r
        if not wild or r.random() < 0.4:
            return self.default(field)
        if kind == "bool":
            return str(r.randrange(2))
        if kind == "i32":
            return str(r.choice([0, 10000, 30000, -5, 2**31 - 1]))
        negative = field in ("not_interested", "block_author", "mute_author", "report", "not_dwelled")
        x = r.choice([0.0, r.uniform(0, 30), 10 ** r.uniform(-5, 2)])
        return bits(-x if negative != (r.random() < 0.05) else x)

    def pool(self, exact, special):
        """Direct calls into xai-value-model, with every field free."""
        r, wild = self.r, r_wild(self.r)
        w = {n: self.weight(n, t, wild) for n, t in self.ws}
        zero_sum = r.random() < 0.05
        if zero_sum:
            for n, t in self.ws:
                if t == "f64":
                    w[n] = bits(0.0)
            w["cont_dwell_time"], w["future_time_5m"] = bits(0.25), bits(1.0)
        w["multiplicative"] = str(int(r.random() < 0.4))
        powers = [0.0, 1.0, 2.0, -1.0, -2.0] + ([] if exact else [-0.5, 0.37, -1.7])
        w["not_dwelled_power_exponent"] = bits(r.choice(powers))
        w["not_dwelled_power_offset"] = bits(r.choice([0.0, 0.01, 0.11, 0.5]))
        w["engage_bias"] = bits(r.choice([0.0, 0.0, 0.1, -0.2]))
        w["author_diversity_decay"] = bits(r.choice([0.5, 0.5, 0.9, 0.0, 1.0, -0.5, 1.5]))
        w["author_diversity_floor"] = bits(r.choice([0.25, 0.25, 0.0, 1.0, 1.2]))
        w["multiplier_pre_offset"] = str(int(r.random() < 0.3))
        if special:  # NaN has no place in partial_cmp order, so nothing is sorted here
            w["enable_author_diversity"] = "0"
        out = ["pool", *(w[n] for n, _ in self.ws), bits(r.choice([0.75, 1.0, 1e-5, 0.0, 1.3]))]
        for _ in range(2):
            out += ["+", bits(r.choice([0.0, 0.6, 1.2, -1.0])), bits(r.choice([0.0, 0.9, 0.7, 2.0]))] \
                if r.random() < 0.4 else ["-"]
        n = r.choice([0, 1, 2, 3, 6, 9])
        out.append(str(n))
        ties = r.random() < 0.3
        for _ in range(n):
            bad = special and r.random() < 0.6
            out += self.scores(r.choice([0.1, 0.75, 1.0]), bad)
            out += [str(r.randrange(3)), *self.opt(r.randrange(2)), str(r.randrange(2)), str(int(r.random() < 0.2)),
                    str(r.randrange(2)), str(r.randrange(2)), str(r.randrange(2)), *self.opt(r.choice([0, 9999, 30001, 60000]))]
            out += ["-"] if special else self.opt(r.randrange(12), 0.15)
            out += self.opt(bits(r.choice([0.5, 0.0005, 1.0]) if ties else r.uniform(-0.01, 3)), 0.8 if ties else 0.2)
            out += [bits(r.choice([0.0, 0.0, 0.0, 0.05, -0.4]))]
            out += [*self.opt(bits(r.uniform(0, 60)), 0.5), *self.opt(bits(r.uniform(-90, 90)), 0.5)]
        return out + [str(r.randrange(2)), str(r.randrange(2))]

    def params(self, exact):
        r, wild = self.r, r_wild(self.r)
        types = dict(self.ws)
        out = [self.weight(f, types[f], wild) for f, _ in self.mapping]
        i = {f: k for k, (f, _) in enumerate(self.mapping)}
        out[i["multiplier_pre_offset"]] = str(int(r.random() < 0.2))
        out[i["user_video_continuation"]] = bits(r.choice([0.0, 0.002]))
        mode = r.choice(["weighted", "weighted", "multiplicative", "Multiplicative", "~"])
        sigma = 0.0 if exact else r.choice([0.0, 0.0, 0.1, -1.0])
        special = 0.0 if exact else math.nan
        extra = {
            "mode": mode, "exponent": bits(r.choice([0.0, -1.0, 2.0, special] + ([] if exact else [-0.5]))),
            "power_offset": bits(r.choice([0.0, 0.11, special, -3.0])),
            "bias": bits(r.choice([0.0, 0.1, -0.1, 0.0 if exact else math.inf])), "sigma": bits(sigma),
            "ctx.topic_oon": bits(0.5), "ctx.new_user_age_secs": str(r.choice([0, 0, 86400 * 30])),
            "ctx.new_user_oon": bits(1e-5), "ctx.oon": bits(r.choice([0.75, 0.75, 0.0, -0.5])),
            "ctx.oon_engagement": bits(r.choice([-1.0, -1.0, 0.6, 1.2, special])),
            "ctx.oon_dwell": bits(r.choice([-1.0, -1.0, 0.9, 0.0])),
            "ctx.in_engagement": bits(r.choice([-1.0, -1.0, 1.2])), "ctx.in_dwell": bits(r.choice([-1.0, -1.0, 0.7])),
            "exclude_ineligible": str(int(r.random() < 0.8)), "compute": str(int(r.random() < 0.8)),
            "demotion_enabled": str(int(r.random() < 0.6)), "demotion_multiplier": bits(r.choice([0.3, 0.3, 1.0, 2.0])),
            "demotion_repost_ratio": bits(0.07), "demotion_min_likes": str(r.choice([0, 50])),
            "demotion_open_link_ratio": bits(1.5), "demotion_reference": str(r.choice([0, 2, 5, 35])),
            "demotion_both": str(int(r.random() < 0.3)), "dedup_enabled": str(int(r.random() < 0.8)),
            "dedup_md5": str(r.randrange(2)),
            "critic_weight": bits(0.0 if exact else r.choice([0.0, 0.5, -0.5, 40.0, math.nan])),
            "critic_top_k": str(r.choice([0, 1, 4, 200, 200]))}
        self.salt = r.choice(["~", "a", "week-7"])
        self.sigma, self.mode = sigma, mode
        return out + [extra[f] for f, _ in EXTRA]

    def request(self, exact):
        r = self.r
        head = self.params(exact)
        fields = ["fav", "reply", "retweet", "quote", "click", "share", "share_copylink", "share_dm", "dwelled",
                  "not_dwelled", "vqv", "photo_expand", "report", "not_interested", "follow_author", "block", "mute",
                  "profile_click", "open_link", "video_open", "post_unexplored", "quoted_click", "quoted_vqv", "bookmark"]
        chosen = r.sample(fields, r.randrange(1, 9))
        alpha, clip = r.choice([1.0, 0.5, 0.0, 1.7]), r.choice([1.0, 2.0, 0.0])
        own = {h: r.choice([0.25, 1.0]) for h in chosen if r.random() < 0.2}
        clips = {h: r.choice([0.5, 3.0]) for h in chosen if r.random() < 0.2}
        on, loaded, invalid = r.random() < 0.8, r.random() < 0.8 and not exact, r.random() < 0.08
        head += [self.salt, str(int(on)), bits(alpha), bits(-1.0 if invalid else clip), ",".join(chosen),
                 ",".join(f"{h}:{v}" for h, v in own.items()) or "~",
                 ",".join(f"{h}:{v}" for h, v in clips.items()) or "~", bits(0.0)]
        viewer = r.choice([7, 362387865599999, 362387865600000, 1700000000000000000 + r.randrange(10**15)])
        created = (viewer >> 22) + 1288834974657
        now = created + r.choice([-5, 0, 86400_000 * 3, 86400_000 * 30, 86400_000 * 900])
        signs = [1.0 if hashlib.md5(f"{self.salt.replace('~', '')}:{viewer}:{h}".encode()).digest()[0] & 1 else -1.0
                 for h in self.heads]
        head += [str(len(signs)), *map(bits, signs), str(viewer), str(now), *self.opt(now - 10**9),
                 str(r.choice([0, 4, 5, 900])), str(int(r.random() < 0.1)), str(int(r.random() < 0.4)),
                 str(int(r.random() < 0.3)), str(int(r.random() < 0.8))]
        bonus = [(a, r.choice([0.0, 0.05, -0.4, 0.0 if exact else math.nan])) for a in range(3) if r.random() < 0.3]
        head += [str(len(bonus)), *(t for a, b in bonus for t in (str(a), bits(b)))]
        rust, lean = list(head), list(head)
        # The model stand-in knows every field name except the unsupported one.
        logits = {h: (f32(r.uniform(-5, 2)), f32(r.uniform(-5, 2))) for h in fields}
        rows = [(h, *logits[h], own.get(h, alpha), clips.get(h, clip)) for h in chosen]
        wire = lambda rs: [str(len(rs)), *(t for h, *v in rs for t in (h, *map(bits, v)))]
        rust += ["+", *wire([(h, *logits[h], 0.0, 0.0) for h in fields])] if loaded else ["-"]
        active = on and loaded and not invalid
        lean += ["+", *wire(rows)] if active else ["-"]
        n = r.choice([0, 1, 2, 4, 7, 10])
        cached = r.choice([0.0, 0.0, 0.5, 1.0])
        tail = [str(n)]
        for i in range(n):
            tail += [str(100 + i), str(r.randrange(3)), str(r.choice([0, 0, 0, 500, 501, 100])),
                     *self.opt(bits(r.choice([1.0, r.uniform(-0.01, 2)])), 0.85), str(r.randrange(2)), str(int(r.random() < 0.2)),
                     str(int(r.random() < 0.2)), str(r.randrange(2)), *self.opt(r.randrange(12), 0.15), *self.opt(r.choice([9000, 45000]))]
            tail += ["+", *self.scores(r.choice([0.4, 0.9]))] if r.random() < 0.9 else ["-"]
            tail += [*self.opt(bits(r.uniform(-0.01, 2)), cached), *self.opt(r.choice([0, 49, 50, 1000])), *self.opt(r.choice([0, 3, 4, 90]))]
            kind = r.random()
            if kind < 0.25:
                tail += ["-"]
            elif kind < 0.3:
                tail += ["bad"]
            else:
                ids = lambda pool: (lambda xs: [str(len(xs)), *map(str, xs)])(r.choices(pool, k=r.choice([0, 0, 1, 2])))
                critic = bits(f32(r.choice([math.nan if not exact else 0.0, r.uniform(-3, 3), 1.0])))
                p = [*(str(int(r.random() < 0.25)) for _ in range(3)), str(r.choice([0, 0, 500, 101])), *ids([0, 500, 700, 102]),
                     *ids([0, 31, 32, 33]), *ids(["~", "aa", "bb"]), critic if r.random() < 0.8 else "-"]
                tail += ["=", str(len(p)), *p]
        return rust + tail, lean + tail

    def local(self, exact):
        r = self.r
        out = ["local", *self.params(exact), "~", "0", bits(0.0), bits(0.0), "~", "~", "~", bits(0.0),
               *self.opt(r.choice([9999, 10000, 5]))]
        n = r.choice([1, 2, 4, 6])
        out.append(str(n))
        ids = [r.choice([200 + i, 200]) if r.random() < 0.1 else 200 + i for i in range(n)]
        for i in ids:
            out += [str(i), str(r.randrange(3)), *self.opt(r.randrange(2)), *self.opt(9, 0.2), *self.opt(8, 0.2),
                    *self.opt(r.randrange(2)), *self.opt(r.choice([9000, 45000])), *self.opt(r.choice([9000, 45000])),
                    *self.opt(bits(r.uniform(-0.01, 2)), 0.3), *self.scores(0.8)]
        for _ in range(n):
            out += self.opt(r.randrange(4), 0.2)
        if r.random() < 0.8:
            back = [i for i in ids if r.random() < 0.8] + r.choice([[], [999], [200]])
            out += ["+", str(len(back))]
            for i in back:
                out += [str(i), bits(r.uniform(0, 2)), *self.opt(bits(r.uniform(0, 2)))]
        else:
            out += ["-"]
        return out

    def viewer(self):
        r = self.r
        user = r.choice([0, 362387865599999, 362387865600000, 2**64 - 1, r.randrange(2**64)])
        created = (user >> 22) + 1288834974657
        now = r.choice([0, created - 1, created, created + 86399999, created + 86400000, created + r.randrange(10**12)])
        return ["viewer", str(user), str(now), *self.opt(r.choice([-1, 0, now + 90000000, max(0, now - 90000000)]))]


def r_wild(r):
    return r.random() < 0.7


def nearly(got, want):
    """Largest |float - exact| over two output lines, scaled by max(1, |exact|)."""
    worst = 0.0
    a, b = got.split(), want.split()
    assert len(a) == len(b), (got, want)
    for x, y in zip(a, b):
        name, x = x.rsplit("=", 1) if "=" in x else ("", x)
        name2, y = y.rsplit("=", 1) if "=" in y else ("", y)
        assert name == name2
        if "/" not in y:
            assert x == y, (x, y)
            continue
        exact = Fraction(y)
        worst = max(worst, float(abs(Fraction(flt(x)) - exact) / max(1, abs(exact))))
    return worst


def compare(tmp, env, gen):
    groups = []
    groups.append(("xai-value-model pools", [(c, c) for c in (gen.pool(False, False) for _ in range(1500))], False))
    groups.append(("pools with NaN, infinities, signed zero", [(c, c) for c in (gen.pool(False, True) for _ in range(700))], False))
    groups.append(("vm-ranker rank() requests", [(["request", c, *a], ["request", c, *b]) for a, b, c in (
        (*gen.request(False), "0" if gen.r.random() < 0.05 else "1") for _ in range(1500))], False))
    groups.append(("home-mixer local scores and merges", [(c, c) for c in (gen.local(False) for _ in range(600))], False))
    groups.append(("viewer contexts", [(c, c) for c in (gen.viewer() for _ in range(400))], False))
    groups.append(("exact pools", [(c, c) for c in (gen.pool(True, False) for _ in range(250))], True))
    groups.append(("exact local scores and merges", [(c, c) for c in (gen.local(True) for _ in range(120))], True))
    # Groups share no files, so they run side by side and report in order.
    with ThreadPoolExecutor(max_workers=min(len(groups), max(2, (os.cpu_count() or 2) // 2))) as pool:
        jobs = [pool.submit(compare_group, tmp, env, i, *g) for i, g in enumerate(groups)]
        for job in jobs:
            print(job.result())


def compare_group(tmp, env, number, label, cases, exact):
    rust_in, lean_in = tmp / f"rust{number}.txt", tmp / f"lean{number}.txt"
    rust_in.write_text("\n".join(" ".join(a) for a, _ in cases) + "\n")
    lean_in.write_text("\n".join(" ".join(b) for _, b in cases) + "\n")
    rust = run(["./score", rust_in], tmp).splitlines()
    lean = run(["lean", "--run", "Drive.lean", "exact" if exact else "ieee", lean_in], tmp, env).splitlines()
    if not len(rust) == len(lean) == len(cases):
        raise SystemExit(f"{label}: {len(rust)} Rust rows, {len(lean)} Lean rows, {len(cases)} cases")
    if exact:
        worst = max(nearly(a, b) for a, b in zip(rust, lean))
        if worst > 1e-9:
            raise SystemExit(f"{label}: scaled error {worst}")
        return f"compare: {label}: {len(cases)} cases, max error {worst:.2g} relative to max(1, |exact|)"
    # Rust leaves the sign of max(-0.0, 0.0) unspecified, so -0.0 and 0.0 are identified.
    same_zero = lambda row: re.sub(r"\b9223372036854775808\b", "0", row)
    for i, (a, b) in enumerate(zip(rust, lean)):
        if same_zero(a) != same_zero(b):
            raise SystemExit(f"{label}: case {i}\n  rust {a}\n  lean {b}")
    values = sum(len(re.findall(r"\b\d{5,}\b|nan", row)) for row in rust)
    return f"compare: {label}: {len(cases)} cases, {values} numbers, all bits equal up to the sign of zero"


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    files = load(Path(sys.argv[1]).resolve())
    with TemporaryDirectory(prefix="scoring-check-") as directory:
        tmp = Path(directory)
        env = {**os.environ, "LEAN_PATH": str(tmp)}
        lean = check_proofs(tmp, env)
        vm = check_source(files, lean)
        mapping, keys = wire_params(files, vm)
        ws, ps, cs = build_rust(tmp, files, keys)
        text, heads = lean_driver(ws, ps, cs, mapping, vm, files)
        assert len(heads) == 31
        (tmp / "Drive.lean").write_text(text)
        compare(tmp, env, Gen(random.Random(SEED), ws, ps, vm, mapping, heads))
    print("ok")


if __name__ == "__main__":
    main()
