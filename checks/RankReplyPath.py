#!/usr/bin/env python3
"""Check RankReplyPath.lean and run the parsed Rust against rustc.

    python3 -B checks/RankReplyPath.py UPSTREAM_ROOT [COMPILED]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. The stand-in crates come from checks/Scoring.py,
and the driver of the value model from checks/ScoringInputs.py. COMPILED is a folder with compiled modules of this repository.
With it only the modules of this proof are compiled here, and those that they import are taken from there. Without it all are compiled.

1. The upstream files are the pinned ones. Each Rust text in ReplyPathProof/Source.lean is one whole item of the upstream file
   named above it, and the only function of its name there. DPP and config sync are off by default, and without them the server
   starts without them. The excerpt in ReplyPathProof/Closing.lean is the end of the DPP model, and no `return` or `?` comes before it.
2. RankReplyPath.lean and its modules compile without warnings, one after the other, and pass the kernel again in leanchecker.
   The theorems use only Lean's standard axioms. No forbidden construct appears in the owned files.
3. For random requests, tables, servers and DPP answers, the parsed texts give what the upstream files give when rustc compiles
   them: `resolve_params`, `dpp_enabled`, `ranked_candidates` with lists of any length, all of `rank`, all of the gRPC method
   around it, and the closing expression of the DPP model. `value_model::compute` is the parsed one of ScoringInputs.lean.
   Not compared, but recorded from rustc and given to the evaluator: what debias prepares, what the bodies of the three later
   stages do, and the sort for the log if a score is NaN. A stage must be asked for exactly the scores that were recorded.
   Without a NaN the runner sorts the rows itself, and must get the recorded order.
4. Among them are made-up requests with NaN scores. On some of them the sort for the log lines panics in this harness. That says
   something about `sort_by` of the rustc used here, and nothing about whether a NaN reaches the real service.
5. Edits to the Rust go through both. Every edit must change some result, and both must agree on every new one.

Agreement on samples is evidence about the evaluator on this platform, not a proof. The messages, payload bytes, feature
switches, the DPP model, semantic ids, tokio, tonic, the debias store, logs and metrics are stand-ins. Everything is built in a
private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import math
import os
import random
import re
import sys
import time

import Scoring as S
import ScoringInputs as I

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261224
OWN = ["RankReplyPath"] + ["ReplyPathProof." + p.stem for p in sorted((ROOT / "ReplyPathProof").glob("*.lean"))]
need, VM = I.need, I.VM
MOD, SERVICE, DPP, DPP_MODEL = "vm-ranker/scoring/mod.rs", "vm-ranker/ranker_service.rs", "vm-ranker/dpp.rs", "vm-ranker/scoring/dpp_model.rs"
DEMOTE, DEDUP, CRITIC = (f"vm-ranker/scoring/{n}.rs" for n in ("negativity_demotion", "content_dedup", "critic"))
MORE = {SERVICE: "f878e784b25889b3d355f3205a355ba04f88870f66869aef86f1008a9795f824", DPP: "9697f96869af727d7566f5fb93dc4db8752cb40e178cca4e1f38b7ee3b4aa8ac",
        "vm-ranker/args.rs": "d57c5cb43e6c4c8eacf569a1249f83c4f5438e8b33cbd41b0b473722b64fb72e",
        "vm-ranker/main.rs": "d150837d8a74e6ff7d52911c56f05e5a20d3419dc161a29955e419332aa9ac39",
        DPP_MODEL: "c6a3aaec0e1d2207b50680c7e6ebeff83d48bd06c036549949a414d69c288764"}

# Item, then pairs of old and new Rust.
EDITS = [
    ("rank", "req.compute_value_model || params", "req.compute_value_model && params"),
    ("rank", "s.unwrap_or(0.0)", "s.unwrap_or(1.0)"),
    ("rank", "dpp.config.theta = p.get(DppTheta)", "dpp.config.theta = p.get(DppWindowHalfDistance)"),
    ("rank", "window.sid_lambda > 0.0", "window.sid_lambda >= 0.0"),
    ("rank", "Ok(ranked_candidates(&req, served, value_model.as_ref()))", "Ok(ranked_candidates(&req, served, None))"),
    ("rank", "    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);\n    critic::apply(&req, params.as_ref(), &mut served_pre_dpp);\n    let served =",
     "    critic::apply(&req, params.as_ref(), &mut served_pre_dpp);\n    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);\n    let served ="),
    ("dppEnabled", "is_none_or", "is_some_and"),
    ("dppEnabled", "!req.topic_request", "req.topic_request"),
    ("dppOverrides", "overrides.theta != 0.0", "overrides.theta >= 0.0"),
    ("dppOverrides", "overrides.top_k != 0", "overrides.top_k == 0"),
    ("resolveParams", "None => config.resolve_anonymous()", "None => return None"),
    ("rankedCandidates", "vm.weighted[i]", "vm.scores[i]"),
    ("rankedCandidates", "tweet_id: c.tweet_id", "tweet_id: c.author_id"),
    ("demotionParams", "params.get(NegativityDemotionEnabled)", "params.get(NegativityDemotionRequireBoth)"),
    ("demotionApply", "demote(req, &config, scores);", "demote(req, &config, scores);\n        demote(req, &config, scores);"),
    ("dedupApply", "if !params.get(ContentDedupEnabled)", "if params.get(ContentDedupEnabled)"),
    ("criticApply", "weight == 0.0", "weight == 0.5"),
    ("dppClosing", ".unwrap_or(0.0)", ".unwrap_or(1.0)"),
    ("dppClosing", "&c.tweet_id", "&c.author_id"),
    ("handler", "Status::internal(e)", "Status::resource_exhausted(e)"),
    ("handler", "let mut top: Vec<&RankedCandidate> = result.iter().collect();", "let mut top = result;", "RankResponse { candidates: result }", "RankResponse { candidates: top }"),
    # The same exchange as above, on the path with DPP.
    ("rank", "            content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);\n            critic::apply(&req, params.as_ref(), &mut served_pre_dpp);\n            let mut memo",
     "            critic::apply(&req, params.as_ref(), &mut served_pre_dpp);\n            content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);\n            let mut memo"),
]
# One accessor, `&self.author_rules`, has no other field to return.
UNEDITED = {"authorRules"}


# ---------------------------------------------------------------- embedded text

def load(upstream):
    files = S.load(upstream)
    for path, digest in MORE.items():
        data = (upstream / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        files[path] = data.decode()
    return files


def embedded():
    text = (ROOT / "ReplyPathProof/Source.lean").read_text()
    items = re.findall(r'^-- (\S+\.rs)\nreply_item (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(len(items) == len(re.findall(r"^reply_item ", text, re.M)) == 11, "Source.lean has an item without a path")
    return {name: (path, rust) for path, name, rust in items}


def closing(files):
    """The excerpt of Closing.lean, whose body must be the end of `rank_with_memo`."""
    found = re.findall(r'^reply_item Src.dppClosing r##"(.*?)"##$', (ROOT / "ReplyPathProof/Closing.lean").read_text(), re.M | re.S)
    need(len(found) == 1, "Closing.lean has another form")
    sign, _, body = found[0].partition("\n")
    need(sign == "fn closing(req: &RankRequest, served: HashMap<u64, f64>) -> Vec<f64> {", "the signature of the excerpt differs")
    text = S.body(files[DPP_MODEL], "pub fn rank_with_memo(", "\n}\n")
    need(text.endswith("\n\n" + body + "\n") and re.search(r"[;}]$", text[:-len(body) - 1].rstrip()), "the excerpt is not the closing expression")
    need(text.count("    let served: HashMap<u64, f64> =") == 1 and not re.search(r"\breturn\b|\?", re.sub(r'"[^"]*"', "", text)), "rank_with_memo can end in another way")
    return found[0]


def check_source(files, items):
    for name, (path, rust) in items.items():
        need(files[path].count(rust) == 1, f"{name} is not a unique text of {path}")
        i = files[path].index(rust)
        before, after = files[path][:i], files[path][i + len(rust):]
        need(before.rsplit("\n", 1)[-1].strip() == "" and after.startswith("\n"), f"{name} is not a whole item")
        need(rust.endswith("}") and rust.count("{") == rust.count("}"), f"{name} is cut")
        need(before.rstrip().endswith(("}", ";", "{", "]")), f"{name} has an attribute or comment that is not embedded")
        need(not before.rstrip().endswith("]") or name == "handler", f"{name} has an attribute")
        fn = re.search(r"fn (\w+)\(", rust).group(1)
        need(len(re.findall(rf"\bfn {fn}\(", files[path].split("#[cfg(test)]")[0])) == 1, f"{fn} is not unique in {path}")
    need({e[0] for e in EDITS} == (set(items) | {"dppClosing"}) - UNEDITED, "an item has no edit")
    # The names that the evaluator links: modules and parameters.
    need(all(re.search(rf"^(pub )?mod {m};", files[MOD], re.M) for m in ("content_dedup", "critic", "dpp_model", "negativity_demotion", "value_model")), "a module is missing")
    need("use dpp_model::EmbeddingMemo;" in files[MOD] and "use crate::params::*;" in files[MOD], "the imports of mod.rs differ")
    used = {n for _, t in items.values() for n in re.findall(r"\.get\(([A-Z]\w+)\)", t)}
    declared = dict(re.findall(r"param!\(\s*(\w+),\s*(\w+),", files["vm-ranker/params.rs"]))
    model = (ROOT / "ReplyPathProof/Model.lean").read_text()
    need(used <= set(declared) and all(f'"{n}"' in model for n in used) and len(used) == 20, "a parameter is not declared or not linked")
    # What the server has without its flags.
    args, main = files["vm-ranker/args.rs"], files["vm-ranker/main.rs"]
    need(all(f"#[arg(long, default_value_t = false)]\n    pub {n}: bool," in args for n in ("dpp_enabled", "config_sync_enabled")), "DPP or config sync is on by default")
    for start in ("let (dpp, preload_future) = if args.dpp_enabled {", "let ranking_config = if args.config_sync_enabled {"):
        need(re.search(r"\} else \{\n(        info!\([^\n]*\);\n)?        (None|\(None, None\))\n    \};$", S.body(main, start, "\n    };")), f"the server differs: {start}")
    closing(files)
    print(f"source: {len(items)} items and one excerpt equal upstream, {len(used)} parameters are declared. DPP and config sync are off by default", flush=True)


# ---------------------------------------------------------------- Rust

METRICS = """
#[derive(Clone)] pub struct M;
impl M { pub fn with_label_values(&self, _: &[&str]) -> M { M } pub fn inc(&self) {} pub fn dec(&self) {}
  pub fn inc_by<T>(&self, _: T) {} pub fn observe(&self, _: f64) {} }
pub struct Timer(M);
impl Timer { pub fn new(m: M) -> Self { Self(m) } }
impl Drop for Timer { fn drop(&mut self) { self.0.observe(0.0) } }
"""
LIB = """
pub mod params; pub mod ranking_config; pub mod metrics; pub mod scoring; pub mod service;
pub mod dpp { @DPP@ }
pub mod embedding_store { pub struct EmbeddingStore; }
pub mod sid_client { #[derive(Clone)] pub struct SidClient;
  impl SidClient { pub async fn l1_codes(&self, ids: &[u64]) -> std::collections::HashMap<u64, i32> { ids.iter().map(|&i| (i, (i % 5) as i32 - 1)).collect() } } }
pub mod user_debias_store { use std::sync::Arc; use xai_user_debias::UserDebiasModel;
  pub struct UserDebiasStore { pub now: Option<Arc<UserDebiasModel>>, pub at: u64 }
  impl UserDebiasStore { pub fn model(&self) -> Option<Arc<UserDebiasModel>> { self.now.clone() } pub fn changed_at_ms(&self) -> u64 { self.at } } }
"""
# DPP returns what it was given, so that it can be seen in the rows: its settings, the codes and the scores, over and over.
DPP_STAND_IN = """
use xai_vm_ranker_proto::*; use std::{collections::HashMap, cell::RefCell};
#[derive(Default)] pub struct EmbeddingMemo;
#[derive(Clone, Default)] pub struct Given { pub history: Vec<u64>, pub len: usize, pub panics: bool }
thread_local! { pub static GIVEN: RefCell<Given> = Default::default(); }
pub fn window_history(_: &RankRequest, n: usize) -> impl Iterator<Item = &DppHistoryItem> {
  let ids = GIVEN.with(|g| g.borrow().history.clone());
  let all: &'static [DppHistoryItem] = Box::leak(ids.into_iter().map(|tweet_id| DppHistoryItem { tweet_id }).collect::<Vec<_>>().into_boxed_slice());
  all.iter().take(n) }
pub fn rank_with_memo(_: &RankRequest, scores: &[Option<f64>], dpp: &super::DppContext, codes: &HashMap<u64, i32>, _: &mut EmbeddingMemo) -> Vec<f64> {
  let g = GIVEN.with(|g| g.borrow().clone());
  if g.panics { panic!("DPP") }
  let c = &dpp.config; let w = c.window.unwrap_or(crate::dpp::SlidingWindow { size: 0, half_distance: -1.0, sid_lambda: -1.0 });
  let mut all = vec![c.theta, c.max_selected_rank as f64, c.top_k as f64, c.debug_viewer_id as f64, c.greedy_order as u8 as f64, c.window.is_some() as u8 as f64,
    w.size as f64, w.half_distance, w.sid_lambda, codes.len() as f64, codes.values().sum::<i32>() as f64];
  all.extend(scores.iter().map(|s| s.unwrap_or(-7.0)));
  all.into_iter().cycle().take(g.len).collect() }
pub @CLOSING@
"""
TOKIO = """
pub mod task { use std::{cell::Cell, panic::{catch_unwind, AssertUnwindSafe}};
  thread_local! { pub static DROPPED: Cell<bool> = Cell::new(false); }
  pub async fn spawn_blocking<T, F: FnOnce() -> T>(f: F) -> Result<T, String> {
    if DROPPED.get() { return Err("cancelled".into()) }
    catch_unwind(AssertUnwindSafe(f)).map_err(|_| "panicked".into()) } }
pub mod sync { pub struct Semaphore(pub usize); pub struct Permit; pub struct NoPermit;
  impl Semaphore { pub fn try_acquire(&self) -> Result<Permit, NoPermit> { if self.0 > 0 { Ok(Permit) } else { Err(NoPermit) } } } }
"""
SERVICE_RS = """
use log::{debug, info, warn}; use rand::Rng; use std::sync::Arc; use tokio::sync::Semaphore; use tonic::{Request, Response, Status};
use xai_vm_ranker_proto::{RankRequest, RankedCandidate};
use crate::metrics::{Timer, IN_FLIGHT_REQUESTS, REJECTED_REQUESTS, SCORE_CANDIDATES_IN, SCORE_DURATION, SCORE_ERRORS, SCORE_REQUESTS};
use crate::{ranking_config::RankingConfig, scoring::{DebiasModels, DppContext, RankContext}, user_debias_store::UserDebiasStore};
pub mod tonic {
  pub struct Request<T>(pub T); impl<T> Request<T> { pub fn into_inner(self) -> T { self.0 } }
  pub struct Response<T>(pub T); impl<T> Response<T> { pub fn new(t: T) -> Self { Self(t) } }
  pub struct Status(pub &'static str);
  impl Status { pub fn internal(_: impl Into<String>) -> Self { Self("internal") } pub fn resource_exhausted(_: impl Into<String>) -> Self { Self("exhausted") } } }
pub struct RankResponse { pub candidates: Vec<RankedCandidate> }
pub struct VMRankerServiceImpl { pub request_semaphore: Arc<Semaphore>, pub dpp: Option<DppContext>, pub user_debias: Option<Arc<UserDebiasStore>>,
  pub user_debias_alt: Option<Arc<UserDebiasStore>>, pub config: Option<Arc<RankingConfig>> }
impl VMRankerServiceImpl {
    pub @HANDLER@
}
/// The sort of the method, alone: which row comes where.
pub fn log_sort(result: &[RankedCandidate]) -> Vec<usize> {
    let at = |p: &RankedCandidate| (p as *const RankedCandidate as usize - result.as_ptr() as usize) / std::mem::size_of::<RankedCandidate>();
    @SORT@
    top.into_iter().map(at).collect() }
"""
PROBES = """
pub fn probe_params(req: &RankRequest, config: Option<&RankingConfig>) -> Option<Params> { resolve_params(req, config) }
pub fn probe_enabled(req: &RankRequest, params: Option<&Params>) -> bool { dpp_enabled(req, params) }
pub fn probe_rows(req: &RankRequest, s: Vec<f64>, vm: Option<&ValueModelOutput>) -> Vec<RankedCandidate> { ranked_candidates(req, s, vm) }
/// What the bodies of the stages do after their switches: on the scores as they come, and on those of the other stages.
pub fn probe_stages(req: &RankRequest, params: Option<&Params>, s: Vec<Option<f64>>) -> Vec<Vec<(Vec<Option<f64>>, Vec<Option<f64>>)>> {
  let Some(p) = params else { return vec![vec![]; 3] };
  let run = |k: usize, s: &Vec<Option<f64>>| { let mut t = s.clone();
    match k { 0 => negativity_demotion::probe(req, p, &mut t), 1 => content_dedup::probe(req, p, &mut t), _ => critic::probe(req, p, &mut t) } t };
  let mut seen: Vec<Vec<(Vec<Option<f64>>, Vec<Option<f64>>)>> = vec![vec![]; 3]; let mut todo = vec![s.clone()];
  for _ in 0..3 { let mut next = vec![];
    for s in todo { for k in 0..3 { let t = run(k, &s); seen[k].push((s.clone(), t.clone())); next.push(t); } }
    todo = next; }
  // An edit demotes twice.
  let mut s = s;
  for k in [0, 0, 1, 2] { let t = run(k, &s); seen[k].push((s, t.clone())); s = t; }
  seen }
"""
CASE = """
use vm_ranker::{dpp::DppConfig, embedding_store::EmbeddingStore, params as ps, sid_client::SidClient, user_debias_store::UserDebiasStore,
  scoring::{dpp_model::{Given, GIVEN}, DebiasModels, DppContext, RankContext}, service::{self, tonic, VMRankerServiceImpl}};
impl Show for pb::RankedCandidate { fn show(&self) -> String { [self.tweet_id.show(), self.score.show(), self.weighted_score.show(), self.top_heads.show()].join(" ") } }
fn finish<X>(f: impl std::future::Future<Output = X>) -> X {
  match std::pin::pin!(f).poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { std::task::Poll::Ready(x) => x, _ => panic!("waits") } }
fn guard(f: impl FnOnce() -> String) -> String { catch_unwind(AssertUnwindSafe(f)).unwrap_or("panic".into()) }
fn case(t: &mut T) -> String {
  let table = params(t); let other = params(t);
  xai_feature_switches::ANON.with(|a| *a.borrow_mut() = other.0.clone());
  let mut req = request(t);
  req.value_model_id = match t.s() { "~" => "".into(), s => s.into() }; req.compute_value_model = t.b();
  req.dpp_params = t.o(|t| pb::DppParams { theta: t.f(), max_selected_rank: t.n(), top_k: t.n() });
  for c in req.candidates.iter_mut() {
    c.tweet_id = t.n(); c.retweeted_tweet_id = t.n(); c.fav_count = t.o(T::n); c.repost_count = t.o(T::n); let media: u64 = t.n(); let critic = t.s();
    if c.experiment_payload.len() > 5 { let flags = String::from_utf8(c.experiment_payload[..5].to_vec()).unwrap();
      c.experiment_payload = format!("{flags} 0 0 {} 0 {critic}", if media == 0 { "0".into() } else { format!("1 {media}") }).into_bytes(); } }
  if let Some(v) = req.viewer.as_mut() { v.fs_overrides = table.0.clone(); }
  let bonus: HashMap<u64, f64> = t.v(|t| (t.n(), t.f())).into_iter().collect();
  xai_feature_switches::BONUS.with(|x| *x.borrow_mut() = bonus);
  let config = t.b().then(|| Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap()));
  let sid = t.b();
  let dpp = t.o(|t| DppContext { store: Arc::new(EmbeddingStore), sid: sid.then_some(SidClient),
    config: DppConfig { top_k: t.n(), theta: t.f(), max_selected_rank: t.n(), debug_viewer_id: t.n(), greedy_order: t.b(), window: None } });
  let given = Given { history: t.v(T::n), len: t.n(), panics: t.b() }; GIVEN.with(|g| *g.borrow_mut() = given);
  tokio::task::DROPPED.set(t.b());
  let permits = t.n();
  let user = t.o(|t| { let rows = t.v(|t| (t.s().to_string(), t.f() as f32, t.f() as f32));
    Arc::new(xai_user_debias::UserDebiasModel { names: rows.iter().map(|r| r.0.clone()).collect(), user: rows.iter().map(|r| r.1).collect(), global: rows.iter().map(|r| r.2).collect() }) });
  let alone = t.v(T::f);
  let made = t.o(|t| m::ValueModelOutput { weighted: t.v(T::f), scores: t.v(T::f), debiased: false,
    top_heads: t.o(|t| t.v(|t| t.v(|t| pb::HeadContribution { head: t.s().into(), contribution: t.f(), share: t.f() }))) });
  let debias = DebiasModels { user: user.clone(), user_alt: None, user_changed_at_ms: 5 };
  let p = scoring::probe_params(&req, config.as_deref());
  let shown = p.as_ref().map(|p| [SWITCHES].join(" "));
  let on = scoring::probe_enabled(&req, p.as_ref());
  let rows = guard(|| scoring::probe_rows(&req, alone.clone(), made.as_ref()).show());
  let whole = guard(|| match finish(scoring::rank(req.clone(), RankContext { dpp: dpp.clone(), debias: debias.clone(), config: config.clone() })) { Ok(r) => r.show(), Err(_) => "err".into() });
  let server = VMRankerServiceImpl { request_semaphore: Arc::new(tokio::sync::Semaphore(permits)), dpp: dpp.clone(), config: config.clone(), user_debias_alt: None,
    user_debias: user.as_ref().map(|u| Arc::new(UserDebiasStore { now: Some(u.clone()), at: 5 })) };
  let answer = guard(|| match finish(server.rank(tonic::Request(req.clone()))) { Ok(r) => r.0.candidates.show(), Err(e) => e.0.into() });
  // The end of the DPP model, with every second score of the list for `ranked_candidates` in the map.
  let served: HashMap<u64, f64> = req.candidates.iter().zip(&alone).step_by(2).map(|(c, s)| (c.tweet_id, *s)).collect();
  let closed = scoring::dpp_model::closing(&req, served).show();
  // For the evaluator: what debias prepares, the stages, and the sort.
  let re = p.as_ref().and_then(|p| m::probe::recentered(&req, p, config.as_deref().map(|c| c.author_rules()), &debias));
  let wants = req.compute_value_model || p.as_ref().is_some_and(|p| p.get(ps::ComputeValueModel));
  // An edit may leave out the value model, or ask for one.
  let models = [wants, !wants].map(|w| m::compute(&req, p.as_ref(), config.as_deref().map(|c| c.author_rules()), w, &debias));
  let stages: Vec<String> = models.iter().map(|vm| { let s = scoring::probe_served(&req, vm.as_ref());
    scoring::probe_stages(&req, p.as_ref(), s).iter().map(|k| k.iter().map(|(a, b)| format!("{} {}", a.show(), b.show())).fold(k.len().to_string(), |x, y| x + " " + &y)).collect::<Vec<_>>().join(" ") }).collect();
  let sorted = catch_unwind(AssertUnwindSafe(|| finish(scoring::rank(req.clone(), RankContext { dpp, debias: debias.clone(), config })).ok())).ok().flatten()
    .map(|r| guard(|| service::log_sort(&r).into_iter().map(|i| i as u64).collect::<Vec<_>>().show()));
  let path = [if models[0].is_some() { "model" } else { "copy" }, if models[0].as_ref().is_some_and(|v| v.top_heads.is_some()) { "heads" } else { "" }].join(" ");
  format!("{} | {} | {} | {} | {} | {}\\t{} {} {}\\t{}", shown.show(), on.show(), rows, whole, answer, closed, re.show(), stages.join(" "), sorted.unwrap_or("0".into()), path)
}
impl Show for String { fn show(&self) -> String { self.clone() } }
"""
SWITCHES = ["ComputeValueModel", "DppEnabled", "TopicDppEnabled", "DppTheta", "DppMaxSelectedRank", "DppGreedyOrder", "DppWindow", "DppWindowHalfDistance", "DppWindowSidLambda",
            "NegativityDemotionEnabled", "NegativityDemotionMultiplier", "NegativityDemotionRepostLikeRatio", "NegativityDemotionMinLikes", "NegativityDemotionOpenLinkRatio",
            "NegativityDemotionReferenceSize", "NegativityDemotionRequireBoth", "ContentDedupEnabled", "ContentDedupUseMd5", "CriticWeight", "CriticPoolTopK"]


def patched(text, *pairs):
    for old, new in pairs:
        need(text.count(old) == 1, f"cannot find {old!r}")
        text = text.replace(old, new)
    return text


def stubs():
    """The stand-ins of checks/Scoring.py, with what this check needs more."""
    out = dict(S.STUBS)
    out["tokio"] = TOKIO
    out["rand"] += "\npub struct R; pub fn rng() -> R { R } pub trait Rng { fn random_ratio(&mut self, _: u32, _: u32) -> bool { true } } impl Rng for R {}\n"
    out["log"] += "".join('#[macro_export] macro_rules! %s { ($($t:tt)*) => { if false { let _ = format!($($t)*); } } }\n' % n for n in ("info", "debug"))
    out["xai_feature_switches"] = patched(out["xai_feature_switches"],
        ("(&self, _: &SimpleRecipient) -> Results { Results::default() }", "(&self, r: &SimpleRecipient) -> Results { if r.ints.is_empty() { Results(ANON.with(|a| a.borrow().clone())) } else { Results::default() } }"),
        ("thread_local! {", "thread_local! { pub static ANON: RefCell<HashMap<String, String>> = Default::default(); }\nthread_local! {"))
    return out


def base_program(tmp, files):
    """The stand-ins and the crate of the value model, which no edit touches."""
    S.STUBS = stubs()
    libs = I.rust_stubs(tmp, files)
    for path, text in files.items():
        if path.startswith(VM):
            (tmp / "base" / path).parent.mkdir(parents=True, exist_ok=True)
            (tmp / "base" / path).write_text(text)
    I.rust_crate(libs, libs, "xai_value_model", tmp / "base" / VM / "lib.rs", ["rustc_hash", "md5", "xai_vm_ranker_proto"], 1)
    return libs


def probes(items):
    """The bodies of two stages without their switches, and `demote` with its settings, under the name `probe`."""
    sig = "pub(crate) fn apply(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) {\n    let Some(params) = params else {\n        return;\n    };\n"
    new = "\npub(crate) fn probe(req: &RankRequest, params: &Params, scores: &mut [Option<f64>]) {\n"
    demote = """
pub(crate) fn probe(req: &RankRequest, params: &Params, scores: &mut [Option<f64>]) { demote(req, &Config {
  multiplier: params.get(NegativityDemotionMultiplier), repost_like_ratio: params.get(NegativityDemotionRepostLikeRatio), min_likes: i64::from(params.get(NegativityDemotionMinLikes)),
  open_link_ratio: params.get(NegativityDemotionOpenLinkRatio), reference_size: params.get(NegativityDemotionReferenceSize) as usize, require_both: params.get(NegativityDemotionRequireBoth) }, scores) }
"""
    return {DEMOTE: demote, DEDUP: patched(items["dedupApply"][1], (sig, new), ("    if !params.get(ContentDedupEnabled) {\n        return;\n    }\n", "")),
            CRITIC: patched(items["criticApply"][1], (sig, new), ("    if !weight.is_finite() || weight == 0.0 || pool_top_k == 0 || scores.is_empty() {\n        return;\n    }\n", ""))}


def program(tmp, libs, files, items, name, edit=None):
    src, vm = tmp / name, tmp / name / "vm-ranker"
    (vm / "scoring").mkdir(parents=True)
    texts = dict(files)
    if edit and edit[0] != DPP_MODEL:  # That file is a stand-in here, except for its closing expression.
        path, old, new = edit
        texts[path] = patched(texts[path], (old, new))
    handler = edit[2] if edit and edit[0] == SERVICE else items["handler"][1]
    extra = {**probes(items), MOD: I.SERVED + PROBES, I.VALUE_MODEL: I.PROBE}
    for path, text in texts.items():
        if path.startswith("vm-ranker/") and path not in MORE:
            (src / path).write_text(text + extra.get(path, ""))
    names = re.findall(r"pub static ref (\w+):", files["vm-ranker/metrics.rs"])
    (vm / "metrics.rs").write_text(METRICS + "".join(f"pub static {n}: M = M;\n" for n in names))
    end = edit[2] if edit and edit[0] == DPP_MODEL else closing(files)
    (vm / "scoring/dpp_model.rs").write_text(DPP_STAND_IN.replace("@CLOSING@", end))
    (vm / "lib.rs").write_text(LIB.replace("@DPP@", S.body(files[DPP], "#[derive(Clone, Copy)]\npub struct DppConfig {", "\n}\n") + S.body(files[DPP], "#[derive(Clone, Copy, Default)]\npub struct SlidingWindow {", "\n}\n")))
    sort = S.body(items["handler"][1], "let mut top: Vec<&RankedCandidate>", "});")
    (vm / "service.rs").write_text(SERVICE_RS.replace("@HANDLER@", handler).replace("@SORT@", sort))
    ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
    cs = S.rust_fields(files[VM + "inputs.rs"], "CandidateScoringInputs")
    read = lambda fs: ", ".join(f"{n}: {S.READ[t]}" for n, t in fs)
    show = lambda fs: ", ".join(f"self.{n}.show()" for n, _ in fs)
    head, tail = I.MAIN.split("fn case(t: &mut T)")[0], I.MAIN[I.MAIN.index("fn main() {"):]
    main = (head + CASE + tail).replace("SWITCHES", ", ".join(f"p.get(ps::{n}).show()" for n in SWITCHES))
    (src / "main.rs").write_text(main.replace("SCORES_READ", read(ps) + ",").replace("CAND_READ", read(cs[1:])).replace("SCORES_SHOW", show(ps)).replace("CAND_SHOW", show(cs)))
    I.rust_crate(src, libs, "vm_ranker", vm / "lib.rs", I.STUBS + ["xai_value_model"], 0)
    I.rust_crate(src, libs, "run", src / "main.rs", ["xai_value_model", "vm_ranker", "xai_vm_ranker_proto", "xai_feature_switches", "xai_user_debias", "tokio"], 0)
    return src / "run"


# ---------------------------------------------------------------- Lean

# After the first half of the runner of checks/ScoringInputs.py: the readers, and the parsed `compute`.
RUNNER = r'''
open ReplyPathProof in
section
variable (J : Items) (fm : FloatModel Float) (O : Outside Float)
/-- The parsed functions. An edit replaces one of them. -/
def enabledR := ReplyPathProof.callFn { fm, consts := names } "Self" (tree J "dppEnabled" ReplyPathProof.Src.dppEnabled)
def overridesR := ReplyPathProof.callFn { fm } "Self" (tree J "dppOverrides" ReplyPathProof.Src.dppOverrides)
def resolveR := ReplyPathProof.callFn (resolveCtx fm O) "Self" (tree J "resolveParams" ReplyPathProof.Src.resolveParams)
def rowsR := ReplyPathProof.callFn { fm, dflt := some (.list []) } "Self" (tree J "rankedCandidates" ReplyPathProof.Src.rankedCandidates)
def demotionR := ReplyPathProof.callFn { fm, consts := names, fns := [("Config::from_params", ReplyPathProof.callFn (settingsCtx fm) "Config"
  (tree J "demotionParams" ReplyPathProof.Src.demotionParams)), ("demote", onScores 2 O.demote)] } "Self" (tree J "demotionApply" ReplyPathProof.Src.demotionApply)
def dedupR := ReplyPathProof.callFn { fm, consts := names, fns := [("rest", onScores 2 O.dedup)] } "Self" (cutAt 3 "rest" (tree J "dedupApply" ReplyPathProof.Src.dedupApply))
def criticR := ReplyPathProof.callFn { fm, consts := names, fns := [("rest", onScores 2 O.critic)] } "Self" (cutAt 4 "rest" (tree J "criticApply" ReplyPathProof.Src.criticApply))
def edited : List (String × Fn Float) := [("resolve_params", resolveR J fm O), ("dpp_enabled", enabledR J fm), ("apply_dpp_overrides", overridesR J fm),
  ("ranked_candidates", rowsR J fm), ("negativity_demotion::apply", demotionR J fm O), ("content_dedup::apply", dedupR J fm O), ("critic::apply", criticR J fm O)]
def rankR := let G := rankCtx fm O
  ReplyPathProof.callFn { G with fns := G.fns.map fun f => (f.1, (edited J fm O |>.lookup f.1).getD f.2) } "Self" (tree J "rank" ReplyPathProof.Src.rank)
def closingR := ReplyPathProof.callFn { fm } "Self" (tree J "dppClosing" ReplyPathProof.Src.dppClosing)
def handlerR (A : Around Float) := ReplyPathProof.callFn (handlerCtx fm A (rankR J fm O)) "VMRankerServiceImpl" (tree J "handler" ReplyPathProof.Src.handler)
end
-- Without an edit these are the functions of the theorems.
example (fm : FloatModel Float) : enabledR none' fm = ReplyPathProof.enabledFn fm := rfl
example (fm : FloatModel Float) (O) : resolveR none' fm O = ReplyPathProof.resolveFn fm O := rfl
example (fm : FloatModel Float) : rowsR none' fm = ReplyPathProof.rowsFn fm := rfl
example (fm : FloatModel Float) : closingR none' fm = ReplyPathProof.closingFn fm := rfl
theorem rank_same (fm : FloatModel Float) (O) : rankR none' fm O = ReplyPathProof.rankFn fm O := rfl
example (fm : FloatModel Float) (O A) : handlerR none' fm O A = ReplyPathProof.handlerFn fm A (ReplyPathProof.rankFn fm O) := rfl

/-- The published parameters with some values replaced. `w` is a `u32`. -/
def table : R (List (String × Val Float)) := do
  let over ← vec (do
    let name ← tok; let _ ← tok
    match ← tok with
    | "f" => return (name, Val.flt (← num))
    | "b" => return (name, .bool (← flag))
    | "n" => return (name, u64 (← nat))
    | "w" => return (name, u32V (← nat))
    | _ => return (name, .str (← tok)))
  return (publishedTable (f64 Float.pow)).map fun (n, v) => (n, (over.lookup n).getD v)

/-- A function that is known on some lists only. -/
def known (what : String) (l : List (List (Option Float) × List (Option Float))) (x : List (Option Float)) : Ans (List (Option Float)) :=
  match l.find? fun p => show' (ReplyPathProof.slotsV p.1) == show' (ReplyPathProof.slotsV x) with
  | some p => .ok p.2
  | none => .stuck (what ++ " with other scores")
def number (n : Nat) : Float := Float.ofNat n
def bit (b : Bool) : Float := if b then 1 else 0
/-- The stand-in for DPP. -/
def diversify (len : Nat) (panics : Bool) (c : ReplyPathProof.DppCfg Float) (codes : List (Val Float × Val Float)) (s : List (Option Float)) : Ans (List Float) :=
  if panics then .panic else
  let w := c.window.getD ⟨0, -1, -1⟩
  let sum := codes.foldl (fun n p => match p.2 with | .int _ k => n + k | _ => n) (0 : Int)
  let all := [c.theta, number c.max_rank, number c.top_k, number c.debug, bit c.greedy, bit c.window.isSome, number w.size, w.half, w.lambda, number codes.length, Float.ofInt sum] ++
    s.map (·.getD (-7))
  .ok ((List.range len).map fun i => all[i % all.length]!)

/-- The sort for the log. Without a NaN the scores have an order, and the rows are sorted here: highest score first, equal ones as they were. The order
recorded from rustc must be this one. With a NaN the recorded result is used, which may be a panic. -/
def logSort (recorded : Option (List Nat)) (vs : List (Val Float)) : Ans (List (Val Float)) :=
  let scores := vs.map fun v => match v with | .struct _ fs => (match Bridge.assoc "score" fs with | some (.flt x) => some x | _ => none) | _ => none
  if scores.any (·.isNone) then .stuck "a row without a score" else
  let at_ := scores.map (·.getD 0)
  if at_.any (·.isNaN) then match recorded with
    | some l => match l.mapM (vs[·]?) with | some us => .ok us | none => .stuck "sort"
    | none => .panic
  else
    let own := (at_.zipIdx.mergeSort fun a b => !(a.1 < b.1)).map (·.2)
    if recorded == some own then match own.mapM (vs[·]?) with | some us => .ok us | none => .stuck "sort"
    else .stuck "the recorded sort is another one"

def reply (a : Ans (Val Float × List (Option (Val Float)))) : String := match a with
  | .ok (.ctor "Ok" [.ctor "Response" [.struct _ [(_, v)]]], _) => show' v
  | .ok (.ctor "Ok" [v], _) => show' v
  | .ok (.ctor "Err" [.ctor "Status::internal" _], _) => "internal"
  | .ok (.ctor "Err" [.ctor "Status::resource_exhausted" _], _) => "exhausted"
  | .ok (.ctor "Err" _, _) => "err"
  | .ok _ => "another value"
  | .panic => "panic"
  | .stuck w => "stuck: " ++ w

def whole (J : Items) : R String := do
  let t ← table; let anonymous ← table; let r ← request
  let model_id := match ← tok with | "~" => "" | s => s
  let asked ← flag
  let dpp ← opt (do return ({ theta := ← num, max_rank := ← nat, top_k := ← nat } : ReplyPathProof.Overrides Float))
  let mut posts := []
  for c in r.candidates do
    let id ← nat; let _ ← nat; let _ ← opt int; let _ ← opt int; let _ ← nat; let _ ← tok
    posts := (c.1, { c.2 with tweet_id := id }) :: posts
  let r := { r with candidates := posts.reverse }
  let bonus ← vec (do return (← nat, ← num))
  let config ← flag; let sid ← flag
  let cfg ← opt (do return ({ top_k := ← nat, theta := ← num, max_rank := ← nat, debug := ← nat, greedy := ← flag, window := none } : ReplyPathProof.DppCfg Float))
  let history ← vec nat; let len ← nat; let panics ← flag; let dropped ← flag; let permits ← nat
  let user ← opt (vec (do let _ ← tok; let _ ← tok; tok))
  let alone ← vec num
  let made ← opt (do return ({ weighted := ← vec num, scores := ← vec num, debiased := false, top_heads := ← opt (vec (vec (do return (← tok, ← num, ← num)))) } : VmOut Float))
  -- From rustc: what debias prepares, the stages for both answers of the value model, and the sort.
  let debias ← opt (vec cand)
  let pairs := vec (do return (← vec (opt num), ← vec (opt num)))
  let a1 ← pairs; let b1 ← pairs; let c1 ← pairs; let a2 ← pairs; let b2 ← pairs; let c2 ← pairs
  let sort ← do match ← tok with
    | "panic" => pure none
    | n => do
      let mut l := []
      for _ in [0:n.toNat!] do l := (← nat) :: l
      pure (some l.reverse)
  let G := f64 Float.pow
  let used := match config, r.viewer with | false, _ => none | true, some _ => some t | true, none => some anonymous
  let H := host (fun _ => .panic) (fun a => (bonus.lookup a).getD 0) debias
  let w := match used.map fun p => H.weights [paramsV p, u64 r.viewer_id] with | some (.ok (w, _)) => w | _ => .none
  let H := { H with heads := headsOf (weightsOf w) }
  let O : ReplyPathProof.Outside Float := {
    compute := ReplyPathProof.linkCompute G H, resolve := fun _ => t, anonymous, demote := known "demotion" (a1 ++ a2), dedup := known "dedup" (b1 ++ b2), critic := known "critic" (c1 ++ c2),
    diversify := diversify len panics, history := fun n => history.take n, codes := fun ids => ids.map fun i => (u64 i, i32V ((i % 5 : Nat) - 1 : Int)), dropped }
  let v : ReplyPathProof.Server Float := ⟨cfg, sid, config⟩
  let q : ReplyPathProof.Call Float := { core := r, model_id, compute := asked, dpp }
  let A : ReplyPathProof.Around Float := {
    permit := permits > 0, coin := true, user := user.map fun _ => some (.ctor "UserDebiasModel" []), user_alt := none, changed_at := 5,
    sorts := fun _ => logSort sort }
  -- The end of the DPP model. A later post with the same id replaces the score of an earlier one.
  let given := ((r.candidates.zip alone).zipIdx.filter (·.2 % 2 = 0)).map fun p => (p.1.1.2.tweet_id, p.1.2)
  let p := resolveR J G O [q.enc, if config then .some ReplyPathProof.configV else .none]
  let (p, shown) := match p with
    | .ok (.some (.struct n fs), _) => (Val.some (.struct n fs), "+ " ++ " ".intercalate (SWITCHES.map fun n => match Bridge.assoc n fs with | some v => show' v | none => "no " ++ n))
    | .ok (v, _) => (v, show' v)
    | a => (.none, reply a)
  return " | ".intercalate [shown, reply' (enabledR J G [q.enc, p]), reply' (rowsR J G [q.enc, .list (alone.map .flt), ReplyPathProof.modelV made]),
    reply (rankR J G O [q.enc, v.enc (ReplyPathProof.debiasV A)]), reply (handlerR J G O A [ReplyPathProof.serviceV v A, .ctor "Request" [q.enc]]),
    reply' (closingR J G [q.enc, .map (ReplyPathProof.scoreMap given.reverse)])]
where reply' (a : Ans (Val Float × List (Option (Val Float)))) : String := res a

def runLine (J : Items) (line : String) : String :=
  let (out, rest) := (whole J).run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

/-- Files of cases, each with the text of one item in a file if it is edited: `cases` or `cases=item=text`. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  for a in args do
    let (file, J) ← match a.splitOn "=" with
      | [file] => pure (file, (none' : Items))
      | [file, name, path] => do
        let some t := ReplyPathProof.parseItem (← IO.FS.readFile path) | throw (.userError s!"{name}: the edited text is outside the fragment")
        pure (file, fun n => if n == name then some t else none)
      | _ => throw (.userError "usage")
    for l in (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "") do stdout.putStrLn (runLine J l)
    stdout.putStrLn "end"
'''


def runner(files):
    text = I.runner(files)
    i = text.index("/-! The conditions of `published_value`")
    switches = "def SWITCHES : List String := [" + ", ".join(f'"{n}"' for n in SWITCHES) + "]\n"
    return patched(text[:i], ("import ScoringInputs\n", "import RankReplyPath\n")) + switches + RUNNER


AUDIT = I.AUDIT.replace("import ScoringInputs", "import RankReplyPath").replace("`ScoringInputs)", "`RankReplyPath)").replace("`ScoringInputProof)", "`ReplyPathProof)")


def lean_modules():
    """Every module of this repository that the proof needs, in an order in which they compile."""
    texts, order = {}, []

    def visit(name):
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name in texts or not path.is_file():
            return
        texts[name] = path.read_text()
        for d in re.findall(r"^(?:public )?import (\S+)", texts[name], re.M):
            visit(d)
        order.append(name)
    visit("RankReplyPath")
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return [(n, texts[n]) for n in order]


def claimed():
    """The theorems of the claims and of the public file."""
    import json
    names = {n for c in json.loads((ROOT / "Inventory/claims/RankReplyPath.json").read_text()) for n in c["theorems"]}
    public = {"RankReplyPath." + n for n in re.findall(r"^theorem (\w+)", (ROOT / "RankReplyPath.lean").read_text(), re.M)}
    need(names == public, f"the claims and the public theorems differ: {sorted(names ^ public)}")
    return sorted(names)


def build_lean(lean, env, modules, compiled, job):
    """One module after the other. Those of `compiled` are not compiled again if they are not of this proof."""
    count = 0
    for name, text in modules:
        if job.done():
            job.result()  # Rust has failed or is ready.
        path = lean / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        ready = compiled and name not in OWN and compiled / (name.replace(".", "/") + ".olean")
        if ready:
            need(ready.is_file(), f"{compiled} has no {name}")
            path.with_suffix(".olean").symlink_to(ready.resolve())
            continue
        path.write_text(text)
        S.run(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path], lean, env)
        count += 1
    names = claimed()
    (lean / "Audit.lean").write_text(AUDIT + "".join(f"#check @{n}\n" for n in names))
    n = re.search(r"AXIOMS (\d+)", S.run(["lean", "Audit.lean"], lean, env))
    need(n and int(n.group(1)) > 0, "the axiom audit saw no theorem")
    print(f"proofs: {count} modules compiled, {n.group(1)} theorems here use only the standard axioms, and {len(names)} are claimed", flush=True)


# ---------------------------------------------------------------- cases

class Gen(I.Gen):
    def __init__(self, files):
        super().__init__(files)
        self.r = random.Random(SEED)
        self.kinds = dict(re.findall(r"param!\(\s*(\w+),\s*(\w+),", files["vm-ranker/params.rs"]))
        self.posts = 0

    def request(self, n, wild, cached=0.0, top=None, clean=False):
        self.posts = n
        out = super().request(n, wild, cached, top, clean)
        if self.r.random() < 0.25:  # No viewer.
            need(out[1] == "+", "the request has another form")
            out[1:3] = ["-"]
        return out

    def params(self, over):
        out = [str(len(over))]
        for name, x in over.items():
            kind = {"bool": "b", "f64": "f", "u32": "w", "u64": "n"}[self.kinds[name]]
            out += [name, self.keys[name], kind, S.bits(x) if kind == "f" else str(int(x))]
        return out

    def table(self):
        r, out = self.r, self.over()
        pick = lambda p, **kv: out.update({k: r.choice(v) for k, v in kv.items() if r.random() < p})
        pick(0.25, ComputeValueModel=[False], DppEnabled=[False], NegativityDemotionEnabled=[True, True, False], ContentDedupEnabled=[True, False], NegativityDemotionRequireBoth=[True])
        pick(0.4, TopicDppEnabled=[True, False], DppTheta=[0.1, 0.9], DppMaxSelectedRank=[0, 7, 2 ** 32 - 1], DppGreedyOrder=[True], DppWindow=[0, 1, 3, 50], DppWindowHalfDistance=[1.0, 9.5],
             DppWindowSidLambda=[-1.0, 0.0, 0.3, 1.0, 7.0], CriticWeight=[0.5, 1.0, -0.3, math.nan, math.inf, 0.0], CriticPoolTopK=[0, 2, 10],
             NegativityDemotionMultiplier=[0.5, 0.01], NegativityDemotionRepostLikeRatio=[0.001, 0.5], NegativityDemotionMinLikes=[0, 5], NegativityDemotionOpenLinkRatio=[0.5],
             NegativityDemotionReferenceSize=[0, 3])
        return out

    def case(self, n, config, dpp, model=False, fails=0.15, force={}):
        r = self.r
        out = [*self.params({**self.table(), **force}), *self.params({**self.table(), **force}), *self.request(n, False, r.choice([0.0, 0.0, 0.5, 1.0]))]
        out += [r.choice(["dpp", "dpp", "~", "other"]), self.flag(0.3)]
        out += ["+", S.bits(r.choice([0.0, -0.0, 0.7, math.nan])), str(r.choice([0, 9])), str(r.choice([0, 33]))] if r.random() < 0.5 else ["-"]
        for i in range(n):
            out += [str(r.choice([100 + i, 100 + i, 100 + r.randrange(n)])), str(r.choice([0, 0, 100 + r.randrange(n)])), *self.opt(r.choice([0, 10, 100])), *self.opt(r.choice([0, 1, 60])),
                    str(r.choice([0, 0, 1, 2])), r.choice(["-", S.bits(S.f32(r.uniform(0, 1))), S.bits(S.f32(r.uniform(0, 1)))])]
        bonus = [(a, r.choice([0.0, 0.05, -0.4])) for a in range(4) if r.random() < 0.4]
        out += [str(len(bonus)), *(x for a, b in bonus for x in (str(a), S.bits(b))), str(int(config)), self.flag(0.7)]
        out += ["+", str(r.choice([0, 50])), S.bits(r.uniform(0, 1)), str(r.choice([1, 40])), str(r.choice([0, 7])), self.flag()] if dpp else ["-"]
        history = r.sample(range(1, 40), r.choice([0, 2, 6]))
        length = n if r.random() < 0.6 else r.choice([0, max(0, n - 1), n // 2, n + 3])
        out += [str(len(history)), *map(str, history), str(length), self.flag(fails), self.flag(fails), "0" if r.random() < 0.12 else "1"]
        rows = [(h, S.bits(S.f32(r.uniform(-4, 1))), S.bits(S.f32(r.uniform(-4, 1)))) for h in I.DEBIAS_HEADS]
        out += ["+", str(len(rows)), *(x for row in rows for x in row)] if model else ["-"]
        # `ranked_candidates` alone, with lists that fit and lists that do not.
        size = lambda: n if r.random() < 0.7 else r.choice([0, max(0, n - 1), n + 2])
        numbers = lambda k: [str(k), *(S.bits(r.choice([r.uniform(-1, 2), r.uniform(0, 1), *I.SPECIAL])) for _ in range(k))]
        out += numbers(size())
        heads = lambda: [str(k := r.randrange(3)), *(x for _ in range(k) for x in (r.choice(["fav", "reply"]), S.bits(r.random()), S.bits(r.random())))]
        out += ["+", *numbers(size()), *numbers(size()), *(["+", str(k := size()), *(x for _ in range(k) for x in heads())] if r.random() < 0.6 else ["-"])] if r.random() < 0.8 else ["-"]
        return " ".join(out)

    def nan_case(self, n):
        """No config and no DPP: the sent scores are copied, NaN and all."""
        r = self.r
        out = ["0", "0", "7", "-", "0", "0", "0", "0", str(n)]
        for i in range(n):
            out += [str(100 + i), "1", *(["+", S.bits(math.nan if r.random() < 0.4 else r.random())]), "0", "0", "0", "0", "-", "-", "-", "-", "-"]
        out += ["dpp", "0", "-", *(x for i in range(n) for x in (str(100 + i), "0", "-", "-", "0", "-"))]
        return " ".join(out + ["0", "0", "0", "-", "0", "0", "0", "0", "1", "-", "0", "-"])

    def cases(self):
        r, out = self.r, []
        for config in (False, True):
            for dpp in (False, True):
                out += [self.case(n, config, dpp) for n in (0, 1, 2, *[4] * (40 if config else 20), *[14] * (30 if dpp and config else 12))]
        out += [self.case(4, True, i % 2 == 0, model=True, fails=0.0) for i in range(16)]
        # A window with each kind of weight, and each switch of the later stages with values that let it act.
        out += [self.case(14, True, True, fails=0.0, force={"DppEnabled": True, "TopicDppEnabled": True, "DppWindow": 3, "DppWindowSidLambda": w}) for w in (-1.0, 0.0, 0.0, 0.3, 7.0) for _ in range(3)]
        out += [self.case(9, True, False, force=f) for f in ({"NegativityDemotionEnabled": True, "NegativityDemotionRepostLikeRatio": 0.001, "NegativityDemotionMinLikes": 1},
                {"CriticWeight": 0.5, "CriticPoolTopK": 10, "ContentDedupEnabled": False}, {"CriticWeight": 0.5, "CriticPoolTopK": 10, "ContentDedupEnabled": True}) for _ in range(6)]
        out += [self.nan_case(n) for n in (3, 30, 60, 60, 90, 90)]
        # The stand-in for DPP returns 11 settings before the scores, so only a longer list shows one. Enable both stages and disable injected task drops and DPP panics.
        both = {"DppEnabled": True, "TopicDppEnabled": True, "ContentDedupEnabled": True, "CriticWeight": 0.5, "CriticPoolTopK": 10}
        return out + [self.case(n, True, True, fails=0.0, force=both) for n in (14, 32) for _ in range(16)]


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    start, compiled = time.time(), Path(sys.argv[2]) if len(sys.argv) == 3 else None
    files, items = load(Path(sys.argv[1])), embedded()
    check_source(files, items)
    modules, cases = lean_modules(), Gen(files).cases()
    edits = []
    for name, *pairs in EDITS:
        path, text = {**items, "dppClosing": (DPP_MODEL, closing(files))}[name]
        edits.append((name, path, text, patched(text, *zip(pairs[::2], pairs[1::2]))))
    with TemporaryDirectory() as folder:
        tmp = Path(folder).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}

        def rust(binary, tag):
            (tmp / f"{tag}.txt").write_text("\n".join(cases) + "\n")
            rows = [l.split("\t") for l in S.run([binary, tmp / f"{tag}.txt"], tmp).splitlines()]
            need(len(rows) == len(cases) and all(len(r) == 3 for r in rows), f"{tag}: the Rust program did not finish a case: {[c for c, r in zip(cases, rows) if len(r) != 3][:1]}")
            return rows

        def compiled_rust():
            libs = base_program(tmp, files)
            out = [rust(program(tmp, libs, files, items, "original"), "original")]
            for i, e in enumerate(edits):
                out.append(rust(program(tmp, libs, files, items, f"edit{i}", e[1:]), f"edit{i}"))
                changed = sum(a[0] != b[0] for a, b in zip(out[0], out[-1]))
                need(changed, f"the edit {EDITS[i]} changes nothing")
            print(f"rust: the upstream files and {len(edits)} edited copies compiled and ran on {len(cases)} cases", flush=True)
            return out

        def evaluated(numbers):
            """Compare the original text, 0, or some edits, in one run of Lean."""
            args, wanted = [], []
            for k in numbers:
                pick = list(range(len(cases)))
                if k:  # Up to 80 of the cases that the edit changes, and 30 others.
                    new = [i for i in pick if results[k][i][0] != results[0][i][0]]
                    pick = random.Random(SEED + k).sample(new, min(80, len(new))) + [i for i in pick if results[k][i][0] == results[0][i][0]][::7][:30]
                    (lean / f"edit{k}.rs").write_text(edits[k - 1][3])
                (lean / f"in{k}.txt").write_text("".join(f"{cases[i]} {results[k][i][1]}\n" for i in pick))
                args.append(f"in{k}.txt" + (f"={edits[k - 1][0]}=edit{k}.rs" if k else ""))
                wanted.append((k, pick))
            blocks = S.run(["lean", "--run", "Runner.lean", *args], lean, {**env, "LEAN_NUM_THREADS": "1"}).split("end\n")
            squeeze = lambda l: " ".join(l.split())
            need(len(blocks) == len(numbers) + 1, "a run is missing")
            for (k, pick), out in zip(wanted, blocks):
                I.compare([squeeze(results[k][i][0]) for i in pick], [squeeze(l) for l in out.splitlines()], [cases[i] for i in pick], f"edit {EDITS[k - 1]}" if k else "original")
            return sum(len(p) for _, p in wanted)

        def replay():
            for name in OWN:
                S.run(["leanchecker", name], lean, env)
            print(f"kernel: leanchecker replayed the {len(OWN)} modules of this proof", flush=True)

        # Rust and Lean side by side, each one step at a time.
        with ThreadPoolExecutor(2) as pool:
            job = pool.submit(compiled_rust)
            build_lean(lean, env, modules, compiled, job)
            results = job.result()
            (lean / "Runner.lean").write_text(runner(files))
            again = pool.submit(replay)
            evaluated([0])
            parts = [[p.strip() for p in r[0].split("|")] for r in results[0]]
            whole, method, paths = [p[3] for p in parts], [p[4] for p in parts], [r[2].strip() for r in results[0]]
            lost = sum(m == "panic" and w not in ("panic", "err") for w, m in zip(whole, method))
            seen = {"rows cut or panic alone": sum(p[2] == "panic" for p in parts), "errors": whole.count("err"), "refused": method.count("exhausted"), "internal": method.count("internal"),
                    "with a value model": paths.count("model") + paths.count("model heads"), "with heads": paths.count("model heads"), "copies": paths.count("copy"), "lost in the log sort": lost}
            need(all(seen.values()), f"a path was not taken: {seen}")
            print(f"rustc: {len(cases)} cases agree bit for bit in all six results. {seen}. The {lost} panics of the log sort are recorded, on made-up NaN scores", flush=True)
            again.result()
            compared = sum(pool.map(evaluated, [range(k, len(results), 2) for k in (1, 2)]))
        changed = [sum(a[0] != b[0] for a, b in zip(results[0], r)) for r in results[1:]]
        print(f"edits: rustc and the evaluator agree on all {len(edits)}, on {compared} runs. Each changes between {min(changed)} and {max(changed)} of {len(cases)} cases: {changed}", flush=True)
        print(f"dedup and critic swapped: {changed[5]} changed without DPP, {changed[-1]} changed with DPP", flush=True)
    print(f"done in {time.time() - start:.0f}s")


if __name__ == "__main__":
    main()
