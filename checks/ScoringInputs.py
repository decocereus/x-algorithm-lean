#!/usr/bin/env python3
"""Check ScoringInputs.lean and run the parsed Rust against rustc.

    python3 -B checks/ScoringInputs.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The stand-in crates
come from checks/Scoring.py.

1. The upstream files are the pinned ones. Each Rust text in
   ScoringInputProof/Source.lean is one whole item of the upstream file named above it.
   Literal parameters, the metrics and the feature types that the evaluator links as
   names exist upstream.
2. ScoringInputs.lean and everything it imports compile without warnings. Its theorems
   use only Lean's standard axioms. No forbidden construct appears in the owned files.
3. The parsed Rust, run by ScoringInputProof/Semantics.lean, gives the bits of the
   upstream crates compiled by rustc. This covers snowflake times, class factors, the
   context, candidate inputs with their flags, the centred mean, user video, author
   bonuses, `compute` with raw, cached and debiased scores, and the served scores.
   Integer overflow must be a panic in both.
4. Where the conditions of `published_value` hold, the scores that rustc computed are
   within 2^-36 of `ForYou.value`, and in its order if the values are 2^-35 apart. The
   request of `published_demo` is one of these.
5. Eighteen edits to the Rust go through both. Every edit must change some result, and
   both must agree on every new one. So the results depend on the text of these items.

Agreement on samples is evidence about the evaluator on this platform, not a proof. The
protobuf messages, payload decoding, feature switches, author rules, metrics, the
debias model and the random draw are stand-ins. Everything is built in a private
temporary directory.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import os
import random
import re
import struct
import subprocess
import sys

import Scoring as S

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
WORKERS = 2
OWN = ["ScoringInputs"] + ["ScoringInputProof." + p.stem for p in sorted((ROOT / "ScoringInputProof").glob("*.lean"))]
VALUE_MODEL = "vm-ranker/scoring/value_model.rs"
VM = "xai-value-model/"

# Item, old Rust, new Rust.
EDITS = [
    ("snowflakeCreationMs", "id >= FIRST", "id > FIRST"),
    ("classFactors", "{ single }", "{ factor }"),
    ("factorsNew", "f >= 0.0", "f > 0.0"),
    ("scoringContext", "age >= 0", "age > 0"),
    ("scoringContext", ">= NEW_USER_MIN_FOLLOWING", "> NEW_USER_MIN_FOLLOWING"),
    ("scoringContext", "params.get(TopicOonWeightFactor)", "params.get(OonWeightFactor)"),
    ("phoenixFrom", "share_via_dm_score: s.share_via_dm_score", "share_via_dm_score: s.share_score"),
    ("fromRankCandidate", "ms > min_video_duration_ms", "ms >= min_video_duration_ms"),
    ("excludeHeads", "scores.click_dwell_time = None", "scores.dwell_time = None"),
    ("candidateInputs", "if exclude_ineligible {", "if !exclude_ineligible {"),
    ("setFuture", "count + 1", "count + 2"),
    ("setFuture", ".filter(|secs| secs.is_finite())\n        .fold", ".fold"),
    ("setUserVideo", "opens > 0.0", "opens >= 0.0"),
    ("setBonuses", "bonus.is_finite()", "bonus >= 0.0"),
    ("computeOrFallback", "weights.future_time_5m != 0.0", "weights.future_time_5m == 0.0"),
    ("computeOrFallback", "c.weighted_score.is_some()", "c.weighted_score.is_none()"),
    ("compute", "if !compute_value_model", "if compute_value_model"),
    ("servedPreDpp", "|c| c.score", "|c| c.weighted_score"),
]

# The kinds of case that reach an item directly. Others are reached through `compute`.
REACH = {"snowflakeCreationMs": ("snow",), "classFactors": ("class",), "factorsNew": ("class",), "scoringContext": ("context",),
         "phoenixFrom": ("inputs",), "fromRankCandidate": ("inputs",), "excludeHeads": ("inputs",), "candidateInputs": ("inputs",),
         "setFuture": ("future",), "setUserVideo": ("video",), "setBonuses": ("bonus",)}


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAIL  {message}")


# ---------------------------------------------------------------- embedded text

def embedded():
    """Name, reader, upstream path and text of each item in Source.lean."""
    text = (ROOT / "ScoringInputProof/Source.lean").read_text()
    items = re.findall(r'^-- (\S+\.rs)\n(rust_item|read_item) (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(len(items) == len(re.findall(r"^(?:rust_item|read_item) ", text, re.M)) == 21, "Source.lean has an item without a path")
    return {name: (reader, path, rust) for path, reader, name, rust in items}


def check_source(files, items):
    for name, (_, path, rust) in items.items():
        need(files[path].count(rust) == 1, f"{name} is not a unique text of {path}")
        i = files[path].index(rust)
        before, after = files[path][:i], files[path][i + len(rust):]
        # A whole item: it starts a line, has balanced braces, and nothing follows on its last line.
        need(before.rsplit("\n", 1)[-1].strip() == "" and after.startswith("\n"), f"{name} is not a whole item")
        need(rust.endswith(("}", ";")) and rust.count("{") == rust.count("}"), f"{name} is cut")
        need(before.rstrip().endswith(("}", ";", "{", "]")), f"{name} has an attribute or comment that is not embedded")
    encode = (ROOT / "ScoringInputProof/Encode.lean").read_text()
    features, metrics = re.search(r"def features.*?\(\[(.*?)\]\.map.*?\(\[(.*?)\]\.map", encode, re.S).groups()
    features, metrics = (re.findall(r'"(\w+)"', x) for x in (features, metrics))
    params = files["vm-ranker/params.rs"]
    need(all(len(re.findall(rf"param!\(\s*{n},", params)) == 1 for n in features), "a parameter is missing upstream")
    need(all(re.search(rf"pub static ref {n}:", files["vm-ranker/metrics.rs"]) for n in metrics), "a metric is missing upstream")
    # The functions whose names the evaluator links to other parsed items are the only ones of that name.
    for fn, path in [("snowflake_creation_ms", "vm-ranker/ranking_config.rs"), ("class_factors", VALUE_MODEL),
                     ("now_ms", VALUE_MODEL), ("candidate_inputs", VALUE_MODEL), ("exclude_ineligible_heads", VALUE_MODEL),
                     ("set_author_exploration_bonuses", VALUE_MODEL), ("compute_or_fallback", VALUE_MODEL)]:
        need(files[path].count(f"fn {fn}(") == 1, f"{fn} is not unique")
    print(f"source: {len(items)} items equal upstream, {len(features)} parameters and {len(metrics)} metrics exist")


# ---------------------------------------------------------------- Rust

# Appended to an otherwise unchanged copy, because these functions are private.
PROBE = """
pub mod probe {
    use super::*;
    pub fn factors(e: f64, d: f64, s: f64) -> Option<ClassFactors> { class_factors(e, d, s) }
    pub fn exclude(c: &RankCandidate, s: &mut PhoenixScores) -> [bool; 3] { exclude_ineligible_heads(c, s) }
    pub fn bonuses(r: &AuthorRulesEvaluator, i: &mut [CandidateScoringInputs]) { set_author_exploration_bonuses(r, i) }
    /// What `debias::recenter` returns for the inputs that `compute_or_fallback` prepares.
    pub fn recentered(req: &RankRequest, params: &Params, rules: Option<&AuthorRulesEvaluator>, d: &DebiasModels)
        -> Option<Vec<CandidateScoringInputs>> {
        let weights = weights_from_params(params, req.viewer_id);
        let mut i = candidate_inputs(req, params, &weights);
        if weights.future_time_5m != 0.0 { set_future_time_5m_centered_secs(&mut i); }
        if weights.user_video_continuation != 0.0 { set_user_video_continuation(&mut i); }
        if let Some(r) = rules { set_author_exploration_bonuses(r, &mut i); }
        debias::recenter(req, params, d, &i)
    }
}
"""
SERVED = """
pub fn probe_served(req: &RankRequest, vm: Option<&ValueModelOutput>) -> Vec<Option<f64>> { served_pre_dpp_scores(req, vm) }
"""

MAIN = """
use std::{collections::HashMap, panic::{catch_unwind, AssertUnwindSafe}, sync::Arc};
use xai_value_model as vm; use xai_vm_ranker_proto as pb;
use vm_ranker::{ranking_config, scoring::{self, value_model as m}};
use xai_feature_switches::{AuthorRulesEvaluator, FeatureSwitches, Params};
struct T<'a>(std::str::SplitAsciiWhitespace<'a>);
impl<'a> T<'a> {
  fn s(&mut self) -> &'a str { self.0.next().unwrap() }
  fn f(&mut self) -> f64 { f64::from_bits(self.s().parse().unwrap()) }
  fn b(&mut self) -> bool { self.s() == "1" }
  fn n<X: std::str::FromStr>(&mut self) -> X { self.s().parse().ok().unwrap() }
  fn o<X>(&mut self, g: impl Fn(&mut Self) -> X) -> Option<X> { if self.s() == "+" { Some(g(self)) } else { None } }
  fn v<X>(&mut self, g: impl Fn(&mut Self) -> X) -> Vec<X> { let k: usize = self.n(); (0..k).map(|_| g(self)).collect() }
}
trait Show { fn show(&self) -> String; }
impl Show for f64 { fn show(&self) -> String { if self.is_nan() { "nan".into() } else { self.to_bits().to_string() } } }
impl Show for bool { fn show(&self) -> String { (*self as u8).to_string() } }
impl Show for u64 { fn show(&self) -> String { self.to_string() } }
impl Show for u32 { fn show(&self) -> String { self.to_string() } }
impl Show for i32 { fn show(&self) -> String { self.to_string() } }
impl Show for i64 { fn show(&self) -> String { self.to_string() } }
impl<X: Show> Show for Option<X> { fn show(&self) -> String { self.as_ref().map_or("-".into(), |x| format!("+ {}", x.show())) } }
impl<X: Show> Show for [X] { fn show(&self) -> String { self.iter().fold(self.len().to_string(), |s, x| s + " " + &x.show()) } }
impl<X: Show> Show for Vec<X> { fn show(&self) -> String { self[..].show() } }
impl Show for vm::ClassFactors { fn show(&self) -> String { format!("{} {}", self.engagement.show(), self.dwell_time.show()) } }
impl Show for vm::QueryScoringContext { fn show(&self) -> String {
  format!("{} {} {}", self.effective_oon_weight.show(), self.oon_factors.show(), self.in_network_factors.show()) } }
impl Show for vm::PhoenixScores { fn show(&self) -> String { [SCORES_SHOW].join(" ") } }
impl Show for vm::CandidateScoringInputs { fn show(&self) -> String { [CAND_SHOW].join(" ") } }
impl Show for pb::HeadContribution { fn show(&self) -> String { format!("{} {} {}", self.head, self.contribution.show(), self.share.show()) } }
impl Show for m::ValueModelOutput { fn show(&self) -> String {
  [self.weighted.show(), self.scores.show(), self.debiased.show(), self.top_heads.show()].join(" ") } }

fn wire(t: &mut T) -> pb::PhoenixScores { pb::PhoenixScores { SCORES_READ ..Default::default() } }
fn cand(t: &mut T) -> vm::CandidateScoringInputs { vm::CandidateScoringInputs { phoenix_scores: (&wire(t)).into(), CAND_READ } }
fn params(t: &mut T) -> Params { Params(t.v(|t| { t.s(); let k = t.s().to_string(); t.s(); (k, t.s().to_string()) }).into_iter().collect()) }
fn rules(t: &mut T) -> AuthorRulesEvaluator {
  let b: HashMap<u64, f64> = t.v(|t| (t.n(), t.f())).into_iter().collect();
  xai_feature_switches::BONUS.with(|x| *x.borrow_mut() = b);
  AuthorRulesEvaluator::new(Arc::new(FeatureSwitches)) }
fn request(t: &mut T) -> pb::RankRequest {
  let viewer_id = t.n();
  pb::RankRequest { viewer_id, viewer: t.o(|t| pb::ViewerContext { user_id: viewer_id, now_ms: t.n(), ..Default::default() }),
    viewer_following_count: t.n(), topic_request: t.b(), include_top_heads: t.b(), include_all_heads: t.b(),
    candidates: t.v(|t| pb::RankCandidate { tweet_id: t.n(), author_id: t.n(), score: t.o(T::f), in_network: t.b(), is_reply: t.b(),
      is_retweet: t.b(), is_mutual_follow_author: t.b(), cold_start_lift_to_rank: t.o(T::n), min_video_duration_ms: t.o(T::n),
      phoenix_scores: t.o(wire), weighted_score: t.o(T::f), experiment_payload: match t.s() { "-" => vec![], "bad" => b"bad".to_vec(),
        _ => format!("{} {} {} 0 0 0 0 -", t.s(), t.s(), t.s()).into_bytes() }, ..Default::default() }),
    value_model_id: "dpp".into(), experiment_payload: b"sequence".to_vec(), ..Default::default() } }

fn case(t: &mut T) -> String {
  match t.s() {
    "snow" => ranking_config::snowflake_creation_ms(t.n()).show(),
    "class" => { let (e, d, s) = (t.f(), t.f(), t.f()); vm::ClassFactors::new(e, d).show() + " " + &m::probe::factors(e, d, s).show() }
    "context" => { let p = params(t); m::scoring_context(&request(t), &p).show() }
    "inputs" => { let p = params(t); let r = request(t); let w = m::weights_from_params(&p, r.viewer_id);
      let mut out = vec![m::candidate_inputs(&r, &p, &w).show()];
      for c in &r.candidates {
        let i = vm::CandidateScoringInputs::from_rank_candidate(c, w.min_video_duration_ms);
        let mut s = i.phoenix_scores.clone();
        out.push(i.show()); out.push(m::probe::exclude(c, &mut s).show()); out.push(s.show());
      }
      out.join(" ") }
    "future" => { let mut c = t.v(cand); vm::set_future_time_5m_centered_secs(&mut c); c.show() }
    "video" => { let mut c = t.v(cand); vm::set_user_video_continuation(&mut c); c.show() }
    "bonus" => { let r = rules(t); let mut c = t.v(cand); m::probe::bonuses(&r, &mut c); c.show() }
    "entry" => { let p = t.o(params); let r = request(t); let a = t.o(rules); let on = t.b();
      let user = t.o(|t| { let rows = t.v(|t| (t.s().to_string(), t.f() as f32, t.f() as f32));
        Arc::new(xai_user_debias::UserDebiasModel { names: rows.iter().map(|r| r.0.clone()).collect(),
          user: rows.iter().map(|r| r.1).collect(), global: rows.iter().map(|r| r.2).collect() }) });
      let d = scoring::DebiasModels { user, ..Default::default() };
      let out = m::compute(&r, p.as_ref(), a.as_ref(), on, &d);
      let served = scoring::probe_served(&r, out.as_ref()); let shown = out.show();
      let re = p.as_ref().and_then(|p| m::probe::recentered(&r, p, a.as_ref(), &d));
      let path = match &out { None => "none", Some(o) if o.debiased => "debiased",
        Some(_) if !r.candidates.is_empty() && r.candidates.iter().all(|c| c.weighted_score.is_some()) => "cached", _ => "raw" };
      let heads = if out.is_some_and(|o| o.top_heads.is_some()) { " heads" } else { "" };
      format!("{} {}\\t{}\\t{path}{heads}", shown, served.show(), re.show()) }
    _ => unreachable!() }
}
fn main() {
  std::panic::set_hook(Box::new(|_| {}));
  for line in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().lines() {
    let mut t = T(line.split_ascii_whitespace());
    let out = catch_unwind(AssertUnwindSafe(|| { let o = case(&mut t); assert!(t.0.next().is_none(), "leftover"); o }));
    println!("{}", out.unwrap_or("panic".into()));
  }
}
"""

FLAGS = ["--edition=2024", "--cap-lints=allow", "-Coverflow-checks=on"]


def rust_crate(folder, libs, name, root, uses, level):
    ext = [x for u in uses for x in ("--extern", f"{u}={(libs if (libs / f'lib{u}.rlib').exists() else folder)}/lib{u}.rlib")]
    kind = ["-o", folder / name] if name == "run" else ["--crate-type=rlib", "--crate-name", name, "-o", folder / f"lib{name}.rlib"]
    S.run(["rustc", *FLAGS, f"-Copt-level={level}", "-L", libs, "-L", folder, *ext, *kind, root], folder)


STUBS = ["rustc_hash", "md5", "log", "rand", "anyhow", "prost", "tokio", "xai_feature_switches", "xai_vm_ranker_proto",
         "xai_user_debias"]


def rust_stubs(tmp, files):
    libs = tmp / "libs"
    libs.mkdir()
    ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
    debias = S.body(files["phoenix/crates/x-product/xai-user-debias/src/lib.rs"], "pub fn debiased_probability(", "\n}")
    for name in STUBS:
        text = S.STUBS[name].replace("SCORES", " ".join(f"pub {n}: {t}," for n, t in ps)).replace("DEBIASED", debias)
        (libs / f"{name}.rs").write_text(text)
        rust_crate(libs, libs, name, libs / f"{name}.rs", ["prost"] if name == "xai_vm_ranker_proto" else [], 3)
    return libs


def rust_program(tmp, libs, files, name, level, edit=None):
    """The upstream crates and the driver. `edit` is a path, the text of an item and its new text, then the
    changed words, which the probe repeats if it copies them."""
    src = tmp / name
    for path, text in files.items():
        if not path.startswith((VM, "vm-ranker/")):
            continue
        if edit and edit[0] == path:
            need(text.count(edit[1]) == 1, f"cannot edit {path}")
            text = text.replace(edit[1], edit[2])
        text += (PROBE.replace(*edit[3:]) if edit else PROBE) if path == VALUE_MODEL else SERVED if path == "vm-ranker/scoring/mod.rs" else ""
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        (src / path).write_text(text)
    vm = src / "vm-ranker"
    names = re.findall(r"pub static ref (\w+):", files["vm-ranker/metrics.rs"])
    (vm / "metrics.rs").write_text(S.METRICS_STUB + "".join(f"pub static {n}: M = M;\n" for n in names))
    (vm / "scoring/dpp_model.rs").write_text(S.DPP_STUB)
    (vm / "lib.rs").write_text(S.VM_LIB)
    ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
    cs = S.rust_fields(files[VM + "inputs.rs"], "CandidateScoringInputs")
    read = lambda fs: ", ".join(f"{n}: {S.READ[t]}" for n, t in fs)
    show = lambda fs: ", ".join(f"self.{n}.show()" for n, _ in fs)
    (src / "main.rs").write_text(MAIN.replace("SCORES_READ", read(ps) + ",").replace("CAND_READ", read(cs[1:]))
                                 .replace("SCORES_SHOW", show(ps)).replace("CAND_SHOW", show(cs)))
    rust_crate(src, libs, "xai_value_model", src / VM / "lib.rs", ["rustc_hash", "md5", "xai_vm_ranker_proto"], level)
    rust_crate(src, libs, "vm_ranker", vm / "lib.rs", STUBS + ["xai_value_model"], level)
    rust_crate(src, libs, "run", src / "main.rs",
               ["xai_value_model", "vm_ranker", "xai_vm_ranker_proto", "xai_feature_switches", "xai_user_debias"], level)
    return src / "run"


# ---------------------------------------------------------------- Lean

RUNNER = r'''import ScoringInputs
open ScoringInputs ForYou.Scoring
open Bridge (Val FloatModel Rs u64 u32V i32V i64V optV boolV)
open Bridge.Machine (f64 floatLibm ratLibm ctxS)
abbrev R := StateM (List String)
def tok : R String := modifyGet fun | [] => ("", []) | t :: ts => (t, ts)
def flag : R Bool := return (← tok) == "1"
def nat : R Nat := return (← tok).toNat!
def int : R Int := return (← tok).toInt!
def num : R Float := do
  let t ← tok
  return if t == "nan" then 0.0 / 0.0 else Float.ofBits t.toNat!.toUInt64
def opt {β : Type} (g : R β) : R (Option β) := do if (← tok) == "+" then return some (← g) else return none
def vec {β : Type} (g : R β) : R (List β) := do
  let mut out := []
  for _ in [0:← nat] do out := (← g) :: out
  return out.reverse

def scores : R (Scores Float) := do return { SCORES_READ }
def cand : R (Cand Float) := do return { phoenix_scores := ← scores, CAND_READ }
def request : R (Req Float) := do return { viewer_id := ← nat, viewer := ← opt int, following := ← nat, topic := ← flag, include_top_heads := ← flag, include_all_heads := ← flag, candidates := ← vec post }
where post : R (Sent Float) := do
  let c : RankCand Float := { tweet_id := ← nat, author_id := ← nat, score := ← opt num, in_network := ← flag, is_reply := ← flag, is_retweet := ← flag, is_mutual_follow_author := ← flag, cold_start_lift_to_rank := ← opt nat, min_video_duration_ms := ← opt int, phoenix_scores := ← opt scores, weighted_score := ← opt num }
  match ← tok with
  | "-" => return (true, c)
  | "bad" => return (false, c)
  | _ => return (false, { c with payload := some { reply_ineligible := ← flag, share_ineligible := ← flag, click_ineligible := ← flag } })
/-- The published parameters with some values replaced. -/
def params : R (List (String × Val Float)) := do
  let over ← vec (do
    let name ← tok; let _ ← tok
    match ← tok with
    | "f" => return (name, Val.flt (← num))
    | "b" => return (name, .bool (← flag))
    | "n" => return (name, u64 (← nat))
    | _ => return (name, .str (← tok)))
  return (publishedTable (f64 Float.pow)).map fun (n, v) => (n, (over.lookup n).getD v)

partial def show' : Val Float → String
  | .flt x => if x.isNaN then "nan" else toString x.toBits
  | .int _ n => toString n
  | .bool b => if b then "1" else "0"
  | .str s => s
  | .none => "-"
  | .some v => "+ " ++ show' v
  | .list vs => " ".intercalate (toString vs.length :: vs.map show')
  | .tup vs | .ctor _ vs => " ".intercalate (vs.map show')
  | .struct _ fs => " ".intercalate (fs.map fun f => show' f.2)
  | _ => "?"

/-- The parsed items. An edit replaces one of them. -/
abbrev Items := String → Option Rs
section
variable (I : Items)
def tree (n : String) (d : Rs) : Rs := (I n).getD d
def snowE : Fn Float := callFn { fm := f64 Float.pow, consts :=
  [("FIRST_SNOWFLAKE_ID", constV (f64 Float.pow) Src.firstSnowflake), ("SNOWFLAKE_TIMESTAMP_SHIFT", constV (f64 Float.pow) Src.snowflakeShift),
   ("TWEPOCH_MS", constV (f64 Float.pow) Src.twepoch)] } "Self" (tree I "snowflakeCreationMs" Src.snowflakeCreationMs)
def factorsE : Fn Float := callFn { fm := f64 Float.pow } "ClassFactors" (tree I "factorsNew" Src.factorsNew)
def classE : Fn Float := callFn { fm := f64 Float.pow, fns := [("ClassFactors::new", factorsE I)] } "Self" (tree I "classFactors" Src.classFactors)
def contextE (clock : Nat) : Fn Float := callFn {
    fm := f64 Float.pow
    consts := ("NEW_USER_MIN_FOLLOWING", constV (f64 Float.pow) Src.minFollowing) :: features
    fns := [("now_ms", fun _ => .ok (u64 clock, [])), ("snowflake_creation_ms", snowE I),
      ("class_factors", classE I), ("QueryScoringContext::default", ctxDefaultFn (f64 Float.pow))] }
  "QueryScoringContext" (tree I "scoringContext" Src.scoringContext)
def fromRankE : Fn Float := callFn {
    fm := f64 Float.pow
    fns := [("PhoenixScores::from", callFn { fm := f64 Float.pow } "PhoenixScores" (tree I "phoenixFrom" Src.phoenixFrom))]
    dflt := some (ofS ({} : Scores Float)).enc }
  "CandidateScoringInputs" (tree I "fromRankCandidate" Src.fromRankCandidate)
def excludeE : Fn Float :=
  callFn { fm := f64 Float.pow, fns := [("CandidatePayload::decode", decodeFn)] } "Self" (tree I "excludeHeads" Src.excludeHeads)
def candidateE : Fn Float := callFn {
    fm := f64 Float.pow
    consts := features
    fns := [("CandidateScoringInputs::from_rank_candidate", fromRankE I), ("exclude_ineligible_heads", excludeE I)] }
  "Self" (tree I "candidateInputs" Src.candidateInputs)
def futureE : Fn Float := callFn { fm := f64 Float.pow } "Self" (tree I "setFuture" Src.setFuture)
def videoE : Fn Float := callFn { fm := f64 Float.pow } "Self" (tree I "setUserVideo" Src.setUserVideo)
def bonusE (rules : Nat → Float) : Fn Float :=
  callFn { fm := f64 Float.pow, consts := features, rules := rules } "Self" (tree I "setBonuses" Src.setBonuses)
def tryE (H : Host Float) : Fn Float := callFn {
    fm := f64 Float.pow
    consts := ("SCORE_METRICS_SAMPLE_RATE", constV (f64 Float.pow) Src.sampleRate) :: features
    fns := [("Fallback::new", fallbackFn (f64 Float.pow)), ("weights_from_params", H.weights), ("scoring_context", contextE I H.clock),
      ("candidate_inputs", candidateE I), ("set_future_time_5m_centered_secs", futureE I),
      ("set_user_video_continuation", videoE I), ("set_author_exploration_bonuses", bonusE I H.rules),
      ("compute_value_scores", H.scores), ("rand::random_bool", fun _ => .ok (.bool H.coin, [none])),
      ("record_score_metrics", silent 2), ("debias::recenter", fun _ => .ok (optV candsV H.debias, List.replicate 4 none)),
      ("top_heads", H.heads)] }
  "Self" (tree I "computeOrFallback" Src.computeOrFallback)
def computeE (H : Host Float) : Fn Float := callFn { fm := f64 Float.pow, fns :=
  [("record_request", silent 2), ("record_fallback", silent 2), ("compute_or_fallback", tryE I H)] } "Self" (tree I "compute" Src.compute)
def servedE : Fn Float := callFn { fm := f64 Float.pow } "Self" (tree I "servedPreDpp" Src.servedPreDpp)
end
-- Without an edit these are the functions of the theorems.
def none' : Items := fun _ => none
example : snowE none' = snowFn (f64 Float.pow) := rfl
example : factorsE none' = factorsFn (f64 Float.pow) := rfl
example : classE none' = classFn (f64 Float.pow) := rfl
example (c : Nat) : contextE none' c = contextFn (f64 Float.pow) c := rfl
example : fromRankE none' = fromRankFn (f64 Float.pow) := rfl
example : excludeE none' = excludeFn (f64 Float.pow) := rfl
example : candidateE none' = candidateFn (f64 Float.pow) := rfl
example : futureE none' = futureFn (f64 Float.pow) := rfl
example : videoE none' = videoFn (f64 Float.pow) := rfl
example (r : Nat → Float) : bonusE none' r = bonusFn (f64 Float.pow) r := rfl
example (H : Host Float) : computeE none' H = computeFn (f64 Float.pow) H := rfl
example : servedE none' = servedFn (f64 Float.pow) := rfl

/-- `top_heads` is outside the parsed text. `Scoring.topHeads` stands for it here. -/
def decode : Val Float → Option (Cand Float)
  | .struct _ (("phoenix_scores", .struct _ s) :: c) =>
    let f := fun fs n => match Bridge.assoc n fs with | some (Val.some (.flt x)) => some x | _ => none
    let b := fun n => match Bridge.assoc n c with | some (Val.bool x) => x | _ => false
    some { phoenix_scores := { SCORES_DECODE }, CAND_DECODE }
  | _ => none
def headsOf (w : Weights Float) : Fn Float
  | [_, v, .bool all] => match decode v with
    | some c => .ok (headV (topHeads w c all), [none, none, none])
    | none => .stuck "decode"
  | _ => .stuck "top_heads"
where headV (l : List (String × Float × Float)) : Val Float := .list (l.map fun h => .tup [.str h.1, .flt h.2.1, .flt h.2.2])
-- The type of the value weights, read back from the parsed `weights_from_params`.
def weightsOf (v : Val Float) : Weights Float :=
    let w := match v with | .struct _ w => w | _ => []
    let f := fun n => match Bridge.assoc n w with | some (Val.flt x) => x | _ => 0.0 / 0.0
    let b := fun n => match Bridge.assoc n w with | some (Val.bool x) => x | _ => false
    let i := fun n => match Bridge.assoc n w with | some (Val.int _ x) => x | _ => 0
    { WEIGHTS_DECODE }

def host (H : Fn Float) (rules : Nat → Float) (debias : Option (List (Cand Float))) : Host Float :=
  machine Float.pow (fun _ _ => .panic) CLOCK true rules debias H

def ans {β : Type} (f : β → String) : Ans β → String
  | .ok a => f a
  | .panic => "panic"
  | .stuck w => "stuck: " ++ w
def res (a : Ans (Val Float × List (Option (Val Float)))) : String := ans (fun r => show' r.1) a
/-- The final value of the last `&mut` argument. -/
def out (a : Ans (Val Float × List (Option (Val Float)))) : String :=
  ans (fun r => (r.2.filterMap id).getLast?.elim "no &mut" show') a
def both (a : Ans (Val Float × List (Option (Val Float)))) : String := if (res a) == "panic" then "panic" else res a ++ " " ++ out a

/-! The conditions of `published_value`, and its conclusion for the scores just computed. -/
def okRange (r : Req Float) : Bool :=
  let K := ForYou.ScoreBounds.publishedCert.head.caps
  r.candidates.length ≤ 4096 && r.candidates.all fun c =>
    c.2.phoenix_scores.all (fun s =>
      (List.range 32).all (fun i => i == 30 || (ForYou.ScoreBounds.scoreAt s i).all fun y => y.isFinite && decide (ForYou.Numerics.ab (ForYou.Numerics.val y) ≤ (K.input i).mag)) &&
      s.home_future_time_5m_secs.all fun y => !y.isFinite || decide (ForYou.Numerics.ab (ForYou.Numerics.val y) ≤ 3600)) &&
    c.2.weighted_score.all (·.isFinite) && c.2.cold_start_lift_to_rank.all (· < 2 ^ 32)
def near (r : Req Float) (rules : Option (Nat → Float)) (same : Bool) (v : Val Float) : String :=
  let raw := r.candidates.map (·.2)
  let exact := ForYou.ScoreBounds.exactInputs ForYou.Scoring.defaults true rules raw
  let ids := raw.map (·.tweet_id)
  let met := !r.topic && same && okRange r && (raw.all fun c => (rules.elim 0.0 (· c.author_id)) == 0.0) &&
    ids.eraseDups.length == ids.length && raw.all (fun c => !c.is_mutual_follow_author || c.in_network) && raw.length < 128 &&
    ForYou.ScoreBounds.poolCheck ForYou.ScoreBounds.publishedCert ratLibm ForYou.Scoring.defaults (ctxS (exactOon false)) exact
  if !met then "unmet" else match v with
    | .some (.struct _ (_ :: (_, .list ss) :: _)) =>
      let xs := ss.filterMap fun | .flt x => some x | _ => none
      let ys := (formalPosts r).map (ForYou.value (formalPosts r))
      let close := xs.length == ys.length && (xs.zip ys).all fun (x, y) => x.isFinite && decide (ForYou.Numerics.ab (ForYou.Numerics.val x - y) ≤ ForYou.Numerics.two (-36))
      let apart := ForYou.ScoreBounds.apartCheck (ForYou.Numerics.two (-35)) ys
      if close && (!apart || ForYou.ScoreBounds.ranking xs == ForYou.ScoreBounds.ranking ys) then (if apart then "near ordered" else "near") else "FAR"
    | _ => "no output"

def case (I : Items) (check : Bool) : R String := do
  match ← tok with
  | "snow" => return res (snowE I [u64 (← nat)])
  | "class" =>
    let e ← num; let d ← num; let s ← num
    return res (factorsE I [.flt e, .flt d]) ++ " " ++ res (classE I [.flt e, .flt d, .flt s])
  | "context" => let p ← params; return res (contextE I CLOCK [reqV (← request), paramsV p])
  | "inputs" =>
    let p ← params; let r ← request
    let .ok (w, _) := (host (fun _ => .panic) (fun _ => 0) none).weights [paramsV p, u64 r.viewer_id] | return "weights"
    let limit := match w with | .struct _ fs => (Bridge.assoc "min_video_duration_ms" fs).getD .none | _ => .none
    return " ".intercalate (res (candidateE I [reqV r, paramsV p, w]) :: r.candidates.map fun c =>
      match fromRankE I [sentV c, limit] with
      | .ok (v, _) => show' v ++ " " ++ (match v with
        | .struct _ ((_, s) :: _) => both (excludeE I [sentV c, s])
        | _ => "?")
      | a => res a)
  | "future" => return out (futureE I [.list ((← vec cand).map candV)])
  | "video" => return out (videoE I [.list ((← vec cand).map candV)])
  | "bonus" =>
    let b ← vec (do return (← nat, ← num))
    return out (bonusE I (fun a => (b.lookup a).getD 0) [.ctor "AuthorRules" [], .list ((← vec cand).map candV)])
  | "entry" =>
    let p ← opt params; let r ← request; let b ← opt (vec (do return (← nat, ← num))); let on ← flag
    let _ ← opt (vec (do let _ ← tok; let _ ← tok; tok))
    let debias ← opt (vec cand)
    let H := host (fun _ => .panic) (fun a => ((b.getD []).lookup a).getD 0) debias
    let w := match p.map fun p => H.weights [paramsV p, u64 r.viewer_id] with | some (.ok (w, _)) => w | _ => .none
    let H := { H with heads := headsOf (weightsOf w) }
    match computeE I H [reqV r, p.elim .none (.some <| paramsV ·), rulesV b.isSome, .bool on, .ctor "DebiasModels" []] with
    | .ok (v, _) =>
      let plain := check && on && (p.map (·.map show2)) == some ((publishedTable (f64 Float.pow)).map show2)
      let rules := b.map fun b a => (b.lookup a).getD 0
      let same := debias.isNone || (cached (Bridge.defaults (f64 Float.pow)) (prepared (Bridge.defaults (f64 Float.pow)) true rules r))
      return show' v ++ " " ++ res (servedE I [reqV r, v]) ++ (if plain then "\t" ++ near r rules same v else "\t-")
    | a => return res a
  | k => return "unknown case " ++ k
where show2 (p : String × Val Float) : String := p.1 ++ show' p.2

def runLine (I : Items) (check : Bool) (line : String) : String :=
  let (out, rest) := (case I check).run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

/-- The request of `published_demo` as a case. -/
def demoLine : String :=
  let r := demoRequest
  let post := fun (c : Sent Float) => " ".intercalate [toString c.2.tweet_id, toString c.2.author_id, show' (optV .flt c.2.score),
    show' (.bool c.2.in_network), show' (.bool c.2.is_reply), show' (.bool c.2.is_retweet), show' (.bool c.2.is_mutual_follow_author),
    show' (optV u32V c.2.cold_start_lift_to_rank), show' (optV i32V c.2.min_video_duration_ms),
    show' (optV wireScoresV c.2.phoenix_scores), show' (optV .flt c.2.weighted_score),
    match c.2.payload with | none => "-" | some p => "= " ++ show' (payloadV p)]
  " ".intercalate (["entry", "+", "0", toString r.viewer_id, show' (optV i64V r.viewer), toString r.following, show' (.bool r.topic),
    show' (.bool r.include_top_heads), show' (.bool r.include_all_heads), toString r.candidates.length] ++ r.candidates.map post ++ ["-", "1", "-"])

/-- `demo`, or a file of cases and any number of `item=file` with new Rust text. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["demo"] => IO.println demoLine
  | file :: edits =>
    let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
    let stdout ← IO.getStdout
    let go := fun (I : Items) (check : Bool) => for l in lines do stdout.putStrLn (runLine I check l)
    if edits.isEmpty then go none' true
    for e in edits do
      let [name, path] := e.splitOn "=" | throw (.userError "usage")
      let some t := readItem (← IO.FS.readFile path) | throw (.userError s!"{name}: the edited text is outside the fragment")
      go (fun n => if n == name then some t else none) false
  | _ => throw (.userError "usage")
'''


FORBIDDEN = r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|skipKernelTC)\b"
AUDIT = """import Lean
import ScoringInputs
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let own := env.header.moduleNames.zipIdx.filter fun (m, _) => (`ScoringInputs).isPrefixOf m || (`ScoringInputProof).isPrefixOf m
  let own := own.map (·.2)
  let mut n := 0
  for (c, i) in env.constants.toList do
    if ((env.getModuleIdxFor? c).any fun k => own.contains k.toNat) then
      if i matches .axiomInfo _ then throwError "axiom {c}"
      if i matches .thmInfo _ then
        n := n + 1
        for a in ← collectAxioms c do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses {a}"
  IO.println s!"AXIOMS {n}"
"""


def lean_modules():
    texts, todo = {}, ["ScoringInputs"]
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^import (\S+)", texts[name], re.M)
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return texts


def build_lean(tmp, env, texts, workers):
    deps = {n: {d for d in re.findall(r"^import (\S+)", t, re.M) if d in texts} for n, t in texts.items()}
    above = {n: 0 for n in texts}   # length of the longest chain above: build those first
    for _ in texts:
        for n, ds in deps.items():
            for d in ds:
                above[d] = max(above[d], above[n] + 1)

    def build(name):
        path = tmp / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_text(texts[name])
        S.run(["lean", "-j1", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path], tmp, env)
    done, running, waiting = set(), {}, set(texts)
    with ThreadPoolExecutor(workers) as pool:
        while waiting or running:
            for name in sorted((n for n in waiting if deps[n] <= done), key=lambda n: -above[n]):
                if len(running) < workers:
                    running[pool.submit(build, name)] = name
                    waiting.discard(name)
            need(running, "import cycle")
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                done.add(running.pop(job))
                job.result()
    (tmp / "Audit.lean").write_text(AUDIT)
    n = re.search(r"AXIOMS (\d+)", S.run(["lean", "Audit.lean"], tmp, env))
    need(n and int(n.group(1)) > 0, "the axiom audit saw no theorem")
    print(f"proofs: {len(texts)} modules compiled, {n.group(1)} theorems here use only the standard axioms", flush=True)


CLOCK = 1_790_000_000_000


def runner(files):
    ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
    cs = S.rust_fields(files[VM + "inputs.rs"], "CandidateScoringInputs")
    ws = S.rust_fields(files[VM + "weights.rs"], "ValueModelWeights")
    need(cs[0][0] == "phoenix_scores" and len(ps) == 31 and len(cs) == 14, "the input records have other fields")
    read = {k: v.replace("num m", "num") for k, v in S.LREAD.items()}
    fields = lambda fs: ", ".join(f"{n} := {read[t]}" for n, t in fs)
    back = {"Option<f64>": 'f c "{}"', "bool": 'b "{}"'}
    text = RUNNER.replace("SCORES_READ", fields(ps)).replace("CAND_READ", fields(cs[1:])).replace("CLOCK", str(CLOCK))
    text = text.replace("SCORES_DECODE", ", ".join(f'{n} := f s "{n}"' for n, _ in ps))
    # The fields that Scoring.weightedTerms reads.
    text = text.replace("CAND_DECODE", ", ".join(
        [f"{n} := {back[t].format(n)}" for n, t in cs[1:] if t in back]
        + ['in_network := match Bridge.assoc "in_network" c with | some (Val.some (.bool x)) => some x | _ => none',
           'min_video_duration_ms := match Bridge.assoc "min_video_duration_ms" c with | some (Val.some (.int _ x)) => some x | _ => none']))
    text = text.replace("WEIGHTS_DECODE", ", ".join(f'{n} := {dict(f64="f", bool="b", i32="i")[t]} "{n}"' for n, t in ws))
    return text


# ---------------------------------------------------------------- cases

SPECIAL = [math.nan, math.inf, -math.inf, -0.0, 0.0, -0.3, 5e-324, 1e308, -1e308]
FACTORS = ["OonEngagementWeightFactor", "OonDwellTimeWeightFactor", "InNetworkEngagementWeightFactor", "InNetworkDwellTimeWeightFactor"]
FIRST = 362_387_865_600_000
DEBIAS_HEADS = ["fav", "reply", "retweet", "quote", "click", "share", "share_copylink", "share_dm"]


class Gen:
    def __init__(self, files):
        self.r = random.Random(SEED)
        self.keys = dict(re.findall(r'param!\(\s*(\w+),\s*\w+,\s*"([^"]+)"', files["vm-ranker/params.rs"]))
        self.ps = [n for n, _ in S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")]

    def opt(self, x, p=0.75):
        return ["+", str(x)] if self.r.random() < p else ["-"]

    def flag(self, p=0.5):
        return str(int(self.r.random() < p))

    def params(self, over):
        """`over` maps a parameter to a float, a bool or an int."""
        out = [str(len(over))]
        for name, x in over.items():
            kind, value = ("b", str(int(x))) if isinstance(x, bool) else ("n", str(x)) if isinstance(x, int) else ("f", S.bits(x))
            out += [name, self.keys[name], kind, value]
        return out

    def scores(self, p, wild):
        out = []
        for n in self.ps:
            r = self.r
            x = r.uniform(0, 300) if n == "dwell_time" or n.endswith("_secs") else r.choice([r.random(), 10 ** r.uniform(-6, 0)])
            if n == "home_future_time_5m_secs" and r.random() < 0.15:
                x = r.choice([math.nan, math.inf, -math.inf])
            elif wild and r.random() < 0.15:
                x = r.choice(SPECIAL)
            out += self.opt(S.bits(x), p)
        return out

    def cand(self, wild=True):
        r = self.r
        return [*self.scores(r.choice([0.1, 0.5, 1.0]), wild), str(r.randrange(4)), *self.opt(self.flag()), self.flag(), self.flag(),
                self.flag(), self.flag(), self.flag(), *self.opt(r.choice([-5, 10000, 10001])), *self.opt(r.randrange(9), 0.1),
                *self.opt(S.bits(r.uniform(-1, 3)), 0.3), S.bits(r.choice([0.0, 0.05])), *self.opt(S.bits(1.5), 0.2), *self.opt(S.bits(-2.5), 0.2)]

    def viewer(self):
        r = self.r
        return r.choice([7, FIRST - 1, FIRST, FIRST + 5, 2 ** 64 - 1, 1_700_000_000_000_000_000 + r.randrange(10 ** 15)])

    def request(self, n, wild, cached=0.0, top=None, clean=False):
        """`clean` keeps to what `published_value` allows."""
        r, viewer = self.r, self.viewer()
        created = (viewer >> 22) + 1_288_834_974_657
        now = created + r.choice([-5, 0, 0, 999, 1000, 86_400_000 * 29, 86_400_000 * 900])
        if wild and r.random() < 0.05:
            now = r.choice([-2 ** 63, 2 ** 63 - 1, -1, 0])
        out = [str(viewer), "+", str(now), str(r.choice([0, 4, 5, 6, 900])), "0" if clean else self.flag(0.15),
               self.flag(0.4) if top is None else top, self.flag(), str(n)]
        lifted = r.randrange(n) if n and r.random() < 0.4 else -1
        for i in range(n):
            network = r.random() < 0.5
            mutual = r.random() < 0.4 and (network or not clean)
            out += [str(100 + i), str(r.randrange(max(2, n // 2))), *self.opt(S.bits(r.uniform(0, 2))), str(int(network)), self.flag(0.2),
                    self.flag(0.2), str(int(mutual)), *(["+", str(r.randrange(n))] if i == lifted else ["-"]),
                    *self.opt(r.choice([9000, 10000, 10001, 45000]), 0.5)]
            out += ["+", *self.scores(r.choice([0.3, 0.8]), wild)] if r.random() < 0.93 else ["-"]
            out += self.opt(S.bits(r.uniform(-0.01, 2)), cached)
            out += r.choice([["-"], ["-"], ["bad"], ["=", self.flag(0.4), self.flag(0.4), self.flag(0.4)]])
        return out

    def over(self):
        r, out = self.r, {}
        pick = lambda name, xs: out.__setitem__(name, r.choice(xs)) if r.random() < 0.5 else None
        for name in FACTORS:
            pick(name, [0.0, 0.6, 1.2, -1.0, -0.0, math.nan, math.inf])
        pick("OonWeightFactor", [0.0, 0.5, 1.3])
        pick("TopicOonWeightFactor", [0.25, 1.0])
        pick("NewUserAgeThresholdSecs", [1, 86400 * 30, 10 ** 12])
        pick("NewUserOonWeightFactor", [0.1, 2.0])
        pick("ExcludeIneligibleEngagementHeads", [True, False])
        pick("FutureTime5mWeight", [0.0, 0.01])
        pick("UserVideoContinuationWeight", [0.0, 0.002])
        pick("EnableAuthorDiversity", [True, False])
        pick("UserDebiasEnabled", [True, False])
        return out

    def entry(self, n, plain, cached=0.0, model=False, top=None):
        r = self.r
        over = {} if plain else self.over()
        if model and not plain:  # the stand-in model was trained in 1970, and 0 turns the age limit off
            over.update({"UserDebiasMaxArtifactAgeSecs": 0.0, "UserDebiasEnabled": r.random() < 0.9})
        out = ["entry", *(["+", *self.params(over)] if plain or model or r.random() < 0.9 else ["-"])]
        out += self.request(n, False, cached, top, clean=plain)
        bonus = [(a, 0.0 if plain else r.choice([0.0, 0.05, -0.4, math.nan, math.inf])) for a in range(4) if r.random() < 0.6]
        out += ["+", str(len(bonus)), *(x for a, b in bonus for x in (str(a), S.bits(b)))] if r.random() < 0.7 else ["-"]
        out += ["1" if plain else self.flag(0.9)]
        rows = [(h, S.bits(S.f32(r.uniform(-4, 1))), S.bits(S.f32(r.uniform(-4, 1)))) for h in DEBIAS_HEADS]
        return out + (["+", str(len(rows)), *(x for row in rows for x in row)] if model else ["-"])

    def cases(self):
        r, out = self.r, []
        for i in [0, 1, FIRST - 1, FIRST, FIRST + 1, 2 ** 63, 2 ** 64 - 1, *(r.randrange(2 ** 64) for _ in range(9))]:
            out.append(["snow", str(i)])
        numbers = SPECIAL + [1.0, 0.75]
        out += [["class", *map(S.bits, (r.choice(numbers), r.choice(numbers), r.choice(numbers)))] for _ in range(80)]
        for _ in range(80):
            out.append(["context", *self.params(self.over()), *self.request(0, True)])
        for now in (-2 ** 63, 2 ** 63 - 1, -1, 0):
            out.append(["context", "0", "1700000000000000000", "+", str(now), "9", "0", "0", "0", "0"])
        for threshold in (0, 86400 * 30, 10 ** 12):  # no viewer, so the clock is read. The answer is the same for years.
            for follow in ("4", "5"):
                out.append(["context", *self.params({"NewUserAgeThresholdSecs": threshold}),
                            "1500000000000000000", "-", follow, "0", "0", "0", "0"])
        for n in [0, 1, 1, *[4] * 12]:
            out.append(["inputs", *self.params(self.over()), *self.request(n, True)])
        for kind in ("future", "video"):
            for n in [0, 1, 1, 1, 2, 3, *[6] * 10]:
                out.append([kind, str(n), *(x for _ in range(n) for x in self.cand())])
        for n in [0, 1, *[7] * 8]:
            bonus = [(a, r.choice([0.05, *SPECIAL])) for a in range(4) if r.random() < 0.8]
            out.append(["bonus", str(len(bonus)), *(x for a, b in bonus for x in (str(a), S.bits(b))), str(n),
                        *(x for _ in range(n) for x in self.cand())])
        for n in [0, 1, *[4] * 38]:
            out.append(self.entry(n, False))
        out += [self.entry(4, False, cached=1.0) for _ in range(20)]
        out += [self.entry(4, False, cached=r.choice([0.0, 0.5]), model=True) for _ in range(40)]
        out += [self.entry(n, True, cached=c, top="0") for n in (1, 3, 6, 10) for c in (0.0, 0.0, 0.0, 0.3, 1.0)]
        out += [self.entry(5, True, model=True) for _ in range(3)]
        return [" ".join(c) for c in out]


def compare(rust, lean, cases, what):
    need(len(rust) == len(lean) == len(cases), f"{what}: a case is missing")
    for c, a, b in zip(cases, rust, lean):
        need(a == b, f"{what}: rustc and the evaluator differ\ncase  {c[:1500]}\nrustc {a[:1500]}\nlean  {b[:1500]}")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    source = Path(sys.argv[1])
    files, items = S.load(source), embedded()
    check_source(files, items)
    texts = lean_modules()
    gen = Gen(files)
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": str(lean)}
        libs = rust_stubs(tmp, files)
        program = rust_program(tmp, libs, files, "original", 3)
        cases = gen.cases()

        def rust(binary, lines, tag):
            (tmp / f"{tag}.txt").write_text("\n".join(lines) + "\n")
            rows = [l.split("\t") for l in S.run([binary, tmp / f"{tag}.txt"], tmp).splitlines()]
            rows = [r + [None] * (3 - len(r)) for r in rows]
            return [[r[k] for r in rows] for k in range(3)]
        edits = []
        for name, old, new in EDITS:
            path, text = items[name][1:]
            need(text.count(old) == 1, f"cannot edit {name}: {old!r}")
            edits.append((name, path, text, text.replace(old, new), old, new))
        with ThreadPoolExecutor(WORKERS) as pool:
            edited = list(pool.map(lambda e: rust_program(tmp, libs, files, f"edit{e[0]}", 0, e[1][1:]), enumerate(edits)))
        print(f"rust: the upstream crates and {len(edits)} edited copies compiled", flush=True)
        build_lean(lean, env, texts, WORKERS)
        (lean / "Runner.lean").write_text(runner(files))
        call = ["lean", "--run", "Runner.lean"]
        cases.append(S.run([*call, "demo"], lean, env).strip())

        def write(lines, extra, tag):
            (lean / tag).write_text("".join(f"{c} {d or ''}\n" for c, d in zip(lines, extra)))

        # The original text.
        want, debias, paths = rust(program, cases, "original")
        write(cases, debias, "cases.txt")
        rows = [l.split("\t") for l in S.run([*call, "cases.txt"], lean, env).splitlines()]
        compare(want, [r[0] for r in rows], cases, "original")
        seen = {p: paths.count(p) for p in ("none", "raw", "raw heads", "cached", "cached heads", "debiased", "debiased heads")}
        need(all(seen.values()) and want.count("panic") > 0, f"a path was not taken: {seen}")
        print(f"rustc: {len(cases)} cases agree bit for bit. Overflows {want.count('panic')}, outputs {seen}", flush=True)
        near = [r[1] if len(r) > 1 else "-" for r in rows]
        bad = [c for c, n in zip(cases, near) if n in ("FAR", "no output")]
        need(not bad, f"a score is not near ForYou.value\ncase {bad[:1]}")
        ordered, met = near.count("near ordered"), near.count("near ordered") + near.count("near")
        need(near[-1] == "near ordered" and ordered >= 12, "too few requests meet the conditions of published_value")
        print(f"values: {met} requests meet the conditions of published_value. Their rustc scores are within 2^-36 of "
              f"ForYou.value, and {ordered} have the proved order", flush=True)

        # Each edit, on the cases that reach it.
        def edit(i):
            name, new = edits[i][0], edits[i][3]
            kinds = REACH.get(name, ("entry",))
            lines = [c for c in cases if c.split(" ", 1)[0] in kinds]
            base = [w for c, w in zip(cases, want) if c.split(" ", 1)[0] in kinds]
            a, d, _ = rust(edited[i], lines, f"edit{i}")
            write(lines, d, f"edit{i}.txt")
            (lean / f"edit{i}.rs").write_text(new)
            b = [l.split("\t")[0] for l in S.run([*call, f"edit{i}.txt", f"{name}=edit{i}.rs"], lean, env).splitlines()]
            compare(a, b, lines, f"edit of {name}")
            changed = sum(x != y for x, y in zip(a, base))
            need(changed, f"the edit {EDITS[i]} changes nothing")
            return changed
        with ThreadPoolExecutor(WORKERS) as pool:
            changed = list(pool.map(edit, range(len(edits))))
        print(f"edits: rustc and the evaluator agree on all {len(edits)}. Each changes between {min(changed)} and "
              f"{max(changed)} results", flush=True)


if __name__ == "__main__":
    main()
