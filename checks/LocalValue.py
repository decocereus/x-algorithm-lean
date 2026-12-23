#!/usr/bin/env python3
"""Check LocalValue.lean and run the parsed Rust against rustc.

    python3 -B checks/LocalValue.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The stand-in crates come
from checks/Scoring.py, and the ranker's driver from checks/ScoringInputs.py.

1. The upstream files are the pinned ones. Each Rust text in LocalValueProof/Source.lean is
   one whole item of the upstream file named above it. Every parameter that both sides declare
   has the same type, key and default, and config sync is off by default in the ranker.
2. LocalValue.lean and everything it imports compile without warnings. Its theorems use only
   Lean's standard axioms. No forbidden construct appears in the owned files.
3. For random parameter tables, viewers and pools, the parsed texts give the bits that rustc
   gives for the upstream files: both weight records, the local inputs and scores, the cached
   choice, the row that is sent for each post, the ranker's value-model stage on those rows in
   both modes, and what the ranker serves with and without parameters. `MultiplierPreOffset`
   stays off, because the evaluator cannot run that branch.
4. The pools of LocalValueProof/Witness.lean go through the compiled files too. There the
   order after the local scorer and after the ranker differs as `orders_change` says. Every
   number in the table of orders in notes/LocalValue.md is what compiled Rust gives.
5. The ranker's whole `rank`, compiled from upstream and without DPP, returns the scores that it
   was sent if it has no config. With a config it returns the scores of its value-model stage,
   but content dedup, which is on by default, sets a repeated post to 0. With dedup off nothing
   else changes a score.
6. Edits to the Rust go through both. Every edit must change some result, and both must agree
   on every new one. Each embedded text has at least one edit.

Agreement on samples is evidence about the evaluator on this platform, not a proof. The
protobuf messages, payload bytes, feature switches, labels, topics and metrics are stand-ins.
Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import random
import re
import sys

import Scoring as S
import ScoringInputs as I

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261223
WORKERS = 2
OWN = ["LocalValue"] + ["LocalValueProof." + p.stem for p in sorted((ROOT / "LocalValueProof").glob("*.lean"))]
VALUE, GATES, REQUEST = "home-mixer/scorers/value_model.rs", "home-mixer/util/candidates_util.rs", "home-mixer/scorers/vm_ranker_request.rs"
need, VM = I.need, I.VM
# Files that no other check reads. Only their text is looked at.
SERVER = {"vm-ranker/args.rs": "d57c5cb43e6c4c8eacf569a1249f83c4f5438e8b33cbd41b0b473722b64fb72e",
          "vm-ranker/main.rs": "d150837d8a74e6ff7d52911c56f05e5a20d3419dc161a29955e419332aa9ac39"}

# Item, old Rust, new Rust.
EDITS = [
    ("weightsFor", "video_continuation: 0.0,\n        user", "video_continuation: params.get(DwellWeight),\n        user"),
    ("weightsFor", "post_unexplored_include_out_of_network: false", "post_unexplored_include_out_of_network: true"),
    ("weightsFor", "params.get(NotDwelledPowerOffset)", "params.get(NotDwelledPowerExponent)"),
    ("scoringInputs", "is_mutual_follow_author == Some(true)", "is_mutual_follow_author != Some(false)"),
    ("scoringInputs", "in_network: candidate.in_network", "in_network: Some(candidate.in_network.is_some())"),
    ("weightedScore", "fuse_heads(weights", "-fuse_heads(weights"),
    ("sharedScores", "share_via_dm_score: s.share_via_dm_score", "share_via_dm_score: s.share_score"),
    ("maxFollowers", "10_000", "10_001"),
    ("vqvEligible", "count >= MAX", "count > MAX"),
    ("vqvEligible", "ms > min_video", "ms >= min_video"),
    ("quotedVqvEligible", "!enable_duration_check", "enable_duration_check"),
    ("requestCandidate", "c.in_network.unwrap_or(false)", "c.in_network.unwrap_or(true)"),
    ("requestCandidate", "if self.omit_cached_weighted_score {", "if !self.omit_cached_weighted_score {"),
    ("requestCandidate", "|| labels.any() ", ""),
    ("requestCandidate", "score: local.score", "score: c.weighted_score"),
    ("requestCandidate", "c.quoted_tweet_id.is_some() || c.content", "c.quoted_tweet_id.is_some() && c.content"),
    ("requestScores", "home_profile_visit_secs: s.home_profile_visit_secs", "home_profile_visit_secs: s.dwell_time"),
]


# ---------------------------------------------------------------- embedded text

def embedded():
    text = (ROOT / "LocalValueProof/Source.lean").read_text()
    items = re.findall(r'^-- (\S+\.rs)\n(rust_item|read_item) (\w+) r##"(.*?)"##$', text, re.M | re.S)
    need(len(items) == len(re.findall(r"^(?:rust_item|read_item) ", text, re.M)) == 9, "Source.lean has an item without a path")
    return {name: (reader, path, rust) for path, reader, name, rust in items}


def check_source(files, items):
    for name, (_, path, rust) in items.items():
        need(files[path].count(rust) == 1, f"{name} is not a unique text of {path}")
        i = files[path].index(rust)
        before, after = files[path][:i], files[path][i + len(rust):]
        need(before.rsplit("\n", 1)[-1].strip() == "" and after.startswith("\n"), f"{name} is not a whole item")
        need(rust.endswith(("}", ";")) and rust.count("{") == rust.count("}"), f"{name} is cut")
        need(before.rstrip().endswith(("}", ";", "{", "]")), f"{name} has an attribute or comment that is not embedded")
    need({e[0] for e in EDITS} == set(items), "an item has no edit")
    # The names that the evaluator links are the only ones of that name in the file.
    for fn, path in [("weights_for", VALUE), ("scoring_inputs", VALUE), ("shared_phoenix_scores", VALUE), ("weighted_score", VALUE),
                     ("vqv_eligible", GATES), ("quoted_vqv_eligible", GATES), ("phoenix_scores_proto", REQUEST), ("candidate", REQUEST)]:
        need(len(re.findall(rf"fn {fn}\(", files[path])) == 1, f"{fn} is not unique")
    keys = [dict(re.findall(r'param!\(\s*(\w+),\s*\w+,\s*"([^"]+)"', files[p])) for p in ("vm-ranker/params.rs", "home-mixer/params/param.rs")]
    used = set(re.findall(r"params\.get\((\w+)\)", files[VALUE]))
    need(used and all(keys[0].get(n) == keys[1].get(n) != None for n in used), "a shared parameter has two keys")
    # All shared parameters have one type, key and default.
    ranker, home = ({n: (kind, key, " ".join(d.split()).rstrip(", ")) for n, kind, key, d in
                     re.findall(r'param!\(\s*(\w+),\s*([\w<>]+),\s*"([^"]+)",\s*(.*?)\s*\);', files[p], re.S)} for p in ("vm-ranker/params.rs", "home-mixer/params/param.rs"))
    both = set(ranker) & set(home)
    need(used <= both and all(ranker[n] == home[n] for n in both), "a shared parameter has two defaults")
    print(f"source: {len(items)} items equal upstream, and the {len(both)} parameters that both sides declare have equal types, keys and defaults")


def check_server(upstream):
    text = {}
    for path, digest in SERVER.items():
        data = (upstream / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        text[path] = data.decode()
    need("#[arg(long, default_value_t = false)]\n    pub config_sync_enabled: bool," in text["vm-ranker/args.rs"], "config sync is not off by default")
    start = S.body(text["vm-ranker/main.rs"], "let ranking_config = if args.config_sync_enabled {", "\n    };")
    need(re.search(r"Some\(config\)\n    \} else \{\n        info!\([^\n]*\);\n        None\n    \};$", start), "the ranker has a config without config sync")
    print("server: config sync is off by default, and without it the ranker starts with no config")


# ---------------------------------------------------------------- Rust

HOME = """
#[path = "params/param.rs"] pub mod params;
pub mod models {
  pub mod query { #[derive(Default)] pub struct UserFeatures { pub follower_count: Option<i64> }
    #[derive(Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub user_features: UserFeatures } }
  pub mod candidate {
    #[derive(Clone, Default)] pub struct PhoenixScores { SCORES pub continuous_values: std::collections::HashMap<String, f64> }
    #[derive(Clone)] pub struct ContentMedia;
    #[derive(Clone, Default)] pub struct PostCandidate { pub tweet_id: u64, pub author_id: u64,
      pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub in_network: Option<bool>,
      pub is_mutual_follow_author: Option<bool>, pub min_video_duration_ms: Option<i32>,
      pub quoted_video_duration_ms: Option<i32>, pub weighted_score: Option<f64>, pub score: Option<f64>,
      pub cold_start_lift_to_rank: Option<u32>, pub phoenix_scores: PhoenixScores, pub semantic_ids: Option<Vec<i32>>,
      pub fav_count: Option<i64>, pub repost_count: Option<i64>, pub quoted_tweet_id: Option<u64>, pub content_media: Option<ContentMedia> } } }
pub mod util { pub mod candidates_util {
  use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
  @GATES@ } }
pub mod scorers { pub mod value_model;
pub mod local {
  use super::value_model; use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
  pub fn weighted(query: &ScoredPostsQuery, candidates: &[PostCandidate]) -> Vec<f64> {
    @LOCAL@
    weighted } }
pub mod request {
  use crate::models::candidate::{PhoenixScores, PostCandidate}; use xai_vm_ranker_proto as pb;
  pub struct PostTopics;
  /// `any` and the payload are given by the case.
  pub struct PostLabels { pub on: bool, pub bytes: Vec<u8> }
  impl PostLabels { fn any(&self) -> bool { self.on } }
  fn candidate_payload(_: &PostCandidate, _: bool, _: bool, _: bool, _: Option<&PostTopics>, l: PostLabels) -> Vec<u8> { l.bytes }
  pub struct RequestShape { pub omit_cached_weighted_score: bool, pub engagement_counts: bool, pub content_dedup_inputs: bool, pub debias: bool, pub pacing: bool }
  impl RequestShape {
    @CANDIDATE@
    pub fn probe(&self, c: &PostCandidate, l: &PostCandidate, t: Option<&PostTopics>, x: PostLabels) -> pb::RankCandidate { self.candidate(c, l, t, x) }
  }
  @PROTO@ } }
"""
PROBE = """
pub mod probe {
    use super::*;
    pub fn weights(q: &ScoredPostsQuery) -> ValueModelWeights { weights_for(q) }
    pub fn inputs(q: &ScoredPostsQuery, c: &PostCandidate) -> CandidateScoringInputs { scoring_inputs(q, &weights_for(q), c) }
    pub fn score(q: &ScoredPostsQuery, c: &PostCandidate) -> f64 { weighted_score(q, &weights_for(q), c) }
}
"""
CASE = """
use std::future::Future;
use home_mixer::{models::{candidate::{self as hc, PostCandidate}, query::{ScoredPostsQuery, UserFeatures}},
  scorers::{local, request::{PostLabels, PostTopics, RequestShape}, value_model::probe as home}};
/// The parts of `rank` that wait are not reached without DPP.
fn finish<X>(f: impl Future<Output = X>) -> X {
  match std::pin::pin!(f).poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { std::task::Poll::Ready(x) => x, _ => panic!("waits") } }
impl Show for vm::ValueModelWeights { fn show(&self) -> String { [WEIGHTS_SHOW].join(" ") } }
impl Show for pb::PhoenixScores { fn show(&self) -> String { [WIRE_SHOW].join(" ") } }
impl Show for pb::RankCandidate { fn show(&self) -> String {
  let bytes = std::str::from_utf8(&self.experiment_payload).unwrap();
  let payload = match bytes { "" => "1".into(), "bad" => "0".into(), s => format!("0 {}", &s[..5]) };
  [self.tweet_id.show(), self.author_id.show(), self.retweeted_tweet_id.show(), self.score.show(), self.in_network.show(), self.is_retweet.show(),
   self.is_reply.show(), self.is_mutual_follow_author.show(), self.cold_start_lift_to_rank.show(), self.min_video_duration_ms.show(),
   self.phoenix_scores.show(), self.weighted_score.show(), self.semantic_ids.show(), self.fav_count.show(), self.repost_count.show(), payload].join(" ") } }
struct Sent { post: PostCandidate, local: PostCandidate, topics: bool, labels: bool, bytes: Vec<u8> }
fn sent(t: &mut T) -> Sent {
  let post = PostCandidate { tweet_id: t.n(), author_id: t.n(), in_network: t.o(T::b), in_reply_to_tweet_id: t.o(T::n), retweeted_tweet_id: t.o(T::n),
    is_mutual_follow_author: t.o(T::b), min_video_duration_ms: t.o(T::n), quoted_video_duration_ms: t.o(T::n), weighted_score: t.o(T::f),
    phoenix_scores: hc::PhoenixScores { SCORES_READ ..Default::default() }, semantic_ids: t.o(|t| t.v(T::n)), fav_count: t.o(T::n), repost_count: t.o(T::n),
    quoted_tweet_id: t.o(T::n), content_media: t.b().then_some(hc::ContentMedia), ..Default::default() };
  let local = PostCandidate { score: t.o(T::f), cold_start_lift_to_rank: t.o(T::n), ..Default::default() };
  let (topics, labels) = (t.b(), t.b());
  let bytes = match t.s() { "bad" => b"bad".to_vec(), _ => format!("{} {} {} 0 0 0 0 -", t.s(), t.s(), t.s()).into_bytes() };
  Sent { post, local, topics, labels, bytes } }
fn case(t: &mut T) -> String {
  let table = params(t);
  let query = ScoredPostsQuery { params: table.clone(), user_features: UserFeatures { follower_count: t.o(T::n) } };
  let viewer_id = t.n(); let now_ms = t.n(); let viewer_following_count = t.n(); let topic_request = t.b();
  let shape = RequestShape { omit_cached_weighted_score: t.b(), engagement_counts: t.b(), content_dedup_inputs: t.b(), debias: t.b(), pacing: t.b() };
  let posts = t.v(sent);
  let mut out = vec![home::weights(&query).show(), m::weights_from_params(&table, viewer_id).show()];
  let mut rows = vec![];
  for p in posts.iter() {
    out.push(home::inputs(&query, &p.post).show()); out.push(home::score(&query, &p.post).show());
    let topics = PostTopics;
    rows.push(shape.probe(&p.post, &p.local, p.topics.then_some(&topics), PostLabels { on: p.labels, bytes: p.bytes.clone() }));
    out.push(rows.last().unwrap().show());
  }
  let candidates: Vec<PostCandidate> = posts.iter().map(|p| p.post.clone()).collect();
  let local = local::weighted(&query, &candidates);
  out.push(local.show());
  let req = pb::RankRequest { viewer_id, viewer: Some(pb::ViewerContext { user_id: viewer_id, now_ms, ..Default::default() }), viewer_following_count,
    topic_request, candidates: rows, value_model_id: "dpp".into(), ..Default::default() };
  let d = scoring::DebiasModels::default();
  let on = m::compute(&req, Some(&table), None, true, &d);
  let off = m::compute(&req, None, None, true, &d);
  out.push(on.show()); out.push(scoring::probe_served(&req, on.as_ref()).show());
  out.push(off.show()); out.push(scoring::probe_served(&req, off.as_ref()).show());
  // The whole `rank`. The table arrives as the overrides of the viewer, on top of the defaults.
  let mut full = req.clone(); full.compute_value_model = true; full.viewer.as_mut().unwrap().fs_overrides = table.0.clone();
  let config = Arc::new(ranking_config::RankingConfig::from_yaml("").unwrap());
  let stage = m::compute(&full, Some(&table), Some(config.author_rules()), true, &d).unwrap();
  let served = |req: &pb::RankRequest, config| finish(scoring::rank(req.clone(), scoring::RankContext { config, ..Default::default() })).unwrap();
  let mut plain = full.clone();
  plain.viewer.as_mut().unwrap().fs_overrides.insert(<vm_ranker::params::ContentDedupEnabled as xai_feature_switches::Param>::KEY.into(), "0".into());
  let (with, plain, without) = (served(&full, Some(config.clone())), served(&plain, Some(config)), served(&full, None));
  let ids: Vec<u64> = full.candidates.iter().map(|c| c.tweet_id).collect();
  let same = |r: &[pb::RankedCandidate], s: Vec<f64>, w: Vec<Option<f64>>| r.iter().map(|c| c.tweet_id).collect::<Vec<_>>() == ids &&
    r.iter().map(|c| c.score).collect::<Vec<_>>().show() == s.show() && r.iter().map(|c| c.weighted_score).collect::<Vec<_>>().show() == w.show();
  let weighted: Vec<_> = stage.weighted.iter().copied().map(Some).collect();
  let good = same(&plain, stage.scores.clone(), weighted.clone()) &&
    same(&without, full.candidates.iter().map(|c| c.score.unwrap_or(0.0)).collect(), vec![None; ids.len()]) &&
    same(&with, stage.scores.iter().zip(&with).map(|(s, c)| if c.score.to_bits() == 0 { 0.0 } else { *s }).collect(), weighted.clone());
  // 0 is wrong, 1 is the stage itself, and 2 is the stage with a repeated post at 0.
  let whole = if !good { 0u64 } else if same(&with, stage.scores.clone(), weighted) { 1 } else { 2 };
  format!("{}\\t{}\\t{}\\t{}", out.join(" "), local.show(), on.unwrap().scores.show(), whole.show())
}
"""


def base_program(tmp, libs, files):
    """The upstream crates that no edit touches."""
    I.rust_program(tmp, libs, files, "base", 3)
    return tmp / "base"


def program(tmp, libs, base, files, name, edit=None):
    src = tmp / name
    for d in ("params", "scorers"):
        (src / d).mkdir(parents=True)

    def text(path):
        if not (edit and edit[0] == path):
            return files[path]
        need(files[path].count(edit[1]) == 1, f"cannot edit {path}")
        return files[path].replace(edit[1], edit[2])
    ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
    ws = S.rust_fields(files[VM + "weights.rs"], "ValueModelWeights")
    cs = S.rust_fields(files[VM + "inputs.rs"], "CandidateScoringInputs")
    gates, req = text(GATES), text(REQUEST)
    home = HOME.replace("SCORES", " ".join(f"pub {n}: {t}," for n, t in ps))
    home = home.replace("@GATES@", "\n".join([S.body(gates, "const MAX_FOLLOWERS_THRESHOLD", ";"), S.body(gates, "pub fn vqv_eligible(", "\n}"),
                                              S.body(gates, "pub fn quoted_vqv_eligible(", "\n}")]))
    home = home.replace("@LOCAL@", S.body(files["home-mixer/scorers/vm_ranker.rs"], "let weights = value_model::weights_for(query);", ".collect();"))
    home = home.replace("@CANDIDATE@", S.body(req, "fn candidate(", "\n    }")).replace("@PROTO@", S.body(req, "fn phoenix_scores_proto(", "\n}"))
    (src / "lib.rs").write_text(home)
    (src / "params/param.rs").write_text(files["home-mixer/params/param.rs"])
    (src / "scorers/value_model.rs").write_text(text(VALUE) + PROBE)
    read = lambda fs: ", ".join(f"{n}: {S.READ[t]}" for n, t in fs)
    show = lambda fs: ", ".join(f"self.{n}.show()" for n, _ in fs)
    # The order of the fields in the message of the evaluator.
    wire = [(n, "") for n in re.findall(r"^\s+(\w+): s\.(?!continuous)", S.body(files[REQUEST], "fn phoenix_scores_proto(", "\n}"), re.M)]
    head, tail = I.MAIN.split("fn case(t: &mut T)")[0], I.MAIN[I.MAIN.index("fn main() {"):]
    main = (head + CASE + tail).replace("SCORES_READ", read(ps) + ",").replace("CAND_READ", read(cs[1:]))
    main = main.replace("WIRE_SHOW", show(wire)).replace("WEIGHTS_SHOW", show(ws)).replace("SCORES_SHOW", show(ps)).replace("CAND_SHOW", show(cs))
    (src / "main.rs").write_text(main)
    ext = lambda us: [x for u in us for x in ("--extern", f"{u}={(libs if (libs / f'lib{u}.rlib').exists() else base if u != 'home_mixer' else src)}/lib{u}.rlib")]
    common = ["rustc", *I.FLAGS, "-Copt-level=0" if edit else "-Copt-level=3", "-L", libs, "-L", base, "-L", src]
    S.run([*common, *ext(["rustc_hash", "xai_feature_switches", "xai_value_model", "xai_vm_ranker_proto"]), "--crate-type=rlib", "--crate-name", "home_mixer",
           "-o", src / "libhome_mixer.rlib", src / "lib.rs"], src)
    S.run([*common, *ext(["xai_value_model", "vm_ranker", "home_mixer", "xai_vm_ranker_proto", "xai_feature_switches", "xai_user_debias"]),
           "-o", src / "run", src / "main.rs"], src)
    return src / "run"


# ---------------------------------------------------------------- Lean

RUNNER = r'''import LocalValue
open LocalValueProof ForYou.Scoring
open Bridge (Val FloatModel Rs Arg Env Res callFn declFields setMultFn fuseFn constV assoc u64 u32V i32V i64V optV boolV)
open Bridge.Machine (f64)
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
def params : R (List (String × Val Float)) := do
  let over ← vec (do
    let name ← tok; let _ ← tok
    match ← tok with
    | "f" => return (name, Val.flt (← num))
    | "b" => return (name, .bool (← flag))
    | "n" => return (name, u64 (← nat))
    | "i" => return (name, i32V (← int))
    | _ => return (name, .str (← tok)))
  return (ScoringInputs.publishedTable (f64 Float.pow)).map fun (n, v) => (n, (over.lookup n).getD v)

partial def show' : Val Float → String
  | .flt x => if x.isNaN then "nan" else toString x.toBits
  | .int _ n => toString n
  | .bool b => if b then "1" else "0"
  | .str s => s
  | .none => "-"
  | .some v => "+ " ++ show' v
  | .list vs => " ".intercalate (toString vs.length :: vs.map show')
  | .tup vs | .ctor _ vs => " ".intercalate (vs.map show')
  | .struct "pb::PhoenixScores" fs => " ".intercalate ((fs.filter (·.1 != "continuous_values")).map fun f => show' f.2)
  | .struct _ fs => " ".intercalate (fs.map fun f => show' f.2)
  | _ => "?"

/-- The parsed items. An edit replaces one of them. -/
abbrev Items := String → Option Rs
abbrev fm : FloatModel Float := f64 Float.pow
section
variable (I : Items)
def tree (n : String) (d : Rs) : Rs := (I n).getD d
def weightsE := callFn (homeCtx fm) "Self" (tree I "weightsFor" Src.weightsFor)
def limitsE : List (String × Val Float) := match I "maxFollowers" with
  | some t => (constV fm t).toList.map fun v => ("MAX_FOLLOWERS_THRESHOLD", v)
  | none => limits
def vqvE := callFn { fm, consts := limitsE I } "Self" (tree I "vqvEligible" Src.vqvEligible)
def quotedE := callFn { fm } "Self" (tree I "quotedVqvEligible" Src.quotedVqvEligible)
def sharedE (as : List (Arg Float)) (s : Env Float) : Res Float (Val Float) :=
  match callFn { fm } "Self" (tree I "sharedScores" Src.sharedScores) as s with
  | .ok v s => .ok (asCrate v) s
  | r => r
def inputsE := callFn { fm, fns := [("shared_phoenix_scores", sharedE I), ("vqv_eligible", vqvE I), ("quoted_vqv_eligible", quotedE I)] } "Self"
  (tree I "scoringInputs" Src.scoringInputs)
def scoreE := callFn { fm, fns := [("fuse_heads", fuseFn fm (multFn fm)), ("scoring_inputs", inputsE I)] } "Self" (tree I "weightedScore" Src.weightedScore)
def protoE := callFn { fm } "Self" (tree I "requestScores" Src.requestScores)
def requestE (lab : Bool) (P : Option (Payload Float)) := callFn { requestCtx fm lab P with fns := ("phoenix_scores_proto", protoE I) :: (requestCtx fm lab P).fns.drop 1 }
  "RequestShape" (tree I "requestCandidate" Src.requestCandidate)
end
-- Without an edit these are the functions of the theorems.
def none' : Items := fun _ => none
example : weightsE none' = weightsFn fm := rfl
example : vqvE none' = vqvFn fm := rfl
example : quotedE none' = quotedFn fm := rfl
theorem shared_same : sharedE none' = sharedFn fm := by
  funext as s
  show (match callFn { fm } "Self" Src.sharedScores as s with | .ok v s => Res.ok (asCrate v) s | r => r) = _
  unfold sharedFn
  cases callFn { fm } "Self" Src.sharedScores as s <;> rfl
theorem inputs_same : inputsE none' = inputsFn fm := by unfold inputsE; rw [shared_same]; rfl
theorem score_same : scoreE none' = scoreFn fm := by unfold scoreE; rw [inputs_same]; rfl
example : protoE none' = protoFn fm := rfl
example (l : Bool) (P : Option (Payload Float)) : requestE none' l P = requestFn fm l P := rfl

def host : ScoringInputs.Host Float where
  clock := 0
  coin := true
  rules _ := 0
  debias := none
  weights := rankerWeights fm
  scores := rankerScores fm
  heads _ := .panic

structure Post where
  fields : List (String × Val Float)
  shown : List (String × Val Float)
  topics : Bool
  labels : Bool
  payload : Option (Payload Float)
def post : R Post := do
  let id ← nat; let author ← nat; let network ← opt flag; let reply ← opt nat; let repost ← opt nat; let follows ← opt flag
  let ms ← opt int; let quotedMs ← opt int; let weighted ← opt num
  let s : Scores Float := { SCORES_READ }
  let ids ← opt (vec int); let favs ← opt int; let reposts ← opt int; let quoted ← opt nat; let media ← flag
  let score ← opt num; let lift ← opt nat; let topics ← flag; let labels ← flag
  let payload ← do match ← tok with
    | "bad" => pure none
    | _ => pure (some ({ reply_ineligible := ← flag, share_ineligible := ← flag, click_ineligible := ← flag } : Payload Float))
  return {
    fields := [("tweet_id", u64 id), ("author_id", u64 author), ("in_network", optV boolV network), ("in_reply_to_tweet_id", optV u64 reply),
      ("retweeted_tweet_id", optV u64 repost), ("is_mutual_follow_author", optV boolV follows), ("min_video_duration_ms", optV i32V ms),
      ("quoted_video_duration_ms", optV i32V quotedMs), ("weighted_score", optV .flt weighted), ("cold_start_lift_to_rank", .none),
      ("phoenix_scores", homeScoresV s [("continuous_values", .list [])]), ("semantic_ids", optV (fun l => .list (l.map i32V)) ids),
      ("fav_count", optV i64V favs), ("repost_count", optV i64V reposts), ("quoted_tweet_id", optV u64 quoted),
      ("content_media", if media then .some (.struct "ContentMedia" []) else .none)]
    shown := [("score", optV .flt score), ("cold_start_lift_to_rank", optV u32V lift)]
    topics, labels, payload }

def res (a : Res Float (Val Float)) : String := match a with
  | .ok v _ => show' v
  | _ => "no value"
def val (a : Res Float (Val Float)) : Val Float := match a with | .ok v _ => v | _ => .str "no value"
def ans (a : ScoringInputs.Ans (Val Float × List (Option (Val Float)))) : Val Float := match a with
  | .ok a => a.1 | .panic => .str "panic" | .stuck w => .str ("stuck: " ++ w)

def case (I : Items) : R String := do
  let t ← params; let followers ← opt int; let viewer ← nat; let now ← int; let following ← nat; let topic ← flag
  let shape : ShapeOf := { omitCached := ← flag, counts := ← flag, dedup := ← flag, debias := ← flag, pacing := ← flag }
  let posts ← vec post
  let q : Val Float := .struct "ScoredPostsQuery" [("params", .struct "Params" t), ("user_features", .struct "UserFeatures" [("follower_count", optV i64V followers)])]
  let w := val (weightsE I [.val q] [])
  let mode := match w with | .struct _ fs => (match assoc "multiplicative" fs with | some (.bool b) => b | _ => false) | _ => false
  let cand := fun (p : Post) => Val.struct "PostCandidate" p.fields
  let score := fun p => val (scoreE I [.val q, .val w, .val (cand p)] [])
  let row := fun (p : Post) => val (requestE I p.labels p.payload [.val shape.enc, .val (cand p), .val (.struct "PostCandidate" p.shown),
    .val (if p.topics then .some (.struct "PostTopics" []) else .none), .val (.struct "PostLabels" [])] [])
  -- `OutcomeProof.weigh`: the cached score, unless the mode is multiplicative.
  let local' := posts.map fun p => match assoc "weighted_score" p.fields with
    | some (.some x) => if mode then score p else x
    | _ => score p
  let r : ScoringInputs.Req Float := { viewer_id := viewer, viewer := some now, following, topic, include_top_heads := false, include_all_heads := false, candidates := [] }
  let req : Val Float := match ScoringInputs.reqV r with
    | .struct n fs => .struct n (fs.map fun f => if f.1 == "candidates" then (f.1, .list (posts.map row)) else f)
    | v => v
  let on := ans (ScoringInputs.computeFn fm host [req, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV false, .bool true, .ctor "DebiasModels" []])
  let off := ans (ScoringInputs.computeFn fm host [req, .none, ScoringInputs.rulesV false, .bool true, .ctor "DebiasModels" []])
  return " ".intercalate ([show' w, show' (ans (rankerWeights fm [ScoringInputs.paramsV t, u64 viewer]))] ++
    posts.flatMap (fun p => [res (inputsE I [.val q, .val w, .val (cand p)] []), show' (score p), show' (row p)]) ++
    [show' (.list local'), show' on, show' (ans (ScoringInputs.servedFn fm [req, on])), show' off, show' (ans (ScoringInputs.servedFn fm [req, off]))])

def runLine (I : Items) (line : String) : String :=
  let (out, rest) := (case I).run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

abbrev fw : FloatModel Float := f64 Witness.pow
/-- A pool of `Witness.lean` as a case. -/
def poolLine (mode : String) (ps : Witness.PoolOf Float) (topic : Bool := false) : String :=
  let is := Witness.sentPool (Bridge.Machine.floatLibm Witness.pow) (Witness.knobs (f64 Witness.pow) mode) ps
  let one := fun (i : Item Float) =>
    let c := i.post
    " ".intercalate [toString c.tweet_id, toString c.author_id, show' (optV boolV c.in_network), show' (optV u64 c.in_reply_to), show' (optV u64 c.retweeted),
      show' (optV boolV c.mutual_follow), show' (optV i32V c.min_video_duration_ms), show' (optV i32V c.quoted_video_duration_ms), show' (optV .flt c.weighted_score),
      show' (.struct "" (ScoringInputs.ofS c.phoenix_scores).fields), "- - - - 0", "+ " ++ show' (.flt i.score), show' (optV u32V i.lift), "0",
      match i.payload with | none => "0 bad" | some p => "1 = " ++ show' (ScoringInputs.payloadV p)]
  " ".intercalate (["1 ValueModelMode MODE_KEY s", mode, "+ 120 1700000000000000000 1790000000000 120", if topic then "1" else "0", if mode == "multiplicative" then "1" else "0", "0 0 0 0",
    toString is.length] ++ is.map one)

def main (args : List String) : IO Unit := do
  match args with
  | ["pools"] =>
    for ps in [Witness.network fw, Witness.author fw, Witness.watch fw, Witness.profile fw, Witness.marked fw, Witness.cached fw, Witness.session fw] do
      IO.println (poolLine "weighted" ps)
    IO.println (poolLine "weighted" (Witness.topical fw) true)
    for ps in [Witness.almost fw, Witness.tied fw, Witness.topical fw, Witness.alike fw] do IO.println (poolLine "weighted" ps)
    for ps in [Witness.network fw, Witness.watch fw] do IO.println (poolLine "multiplicative" ps)
  | file :: edits =>
    let lines := (← IO.FS.readFile file).splitOn "\n" |>.filter (· != "")
    let stdout ← IO.getStdout
    if edits.isEmpty then for l in lines do stdout.putStrLn (runLine none' l)
    for e in edits do
      let [name, path] := e.splitOn "=" | throw (.userError "usage")
      let some t := ScoringInputs.readItem (← IO.FS.readFile path) | throw (.userError s!"{name}: the edited text is outside the fragment")
      for l in lines do stdout.putStrLn (runLine (fun n => if n == name then some t else none) l)
  | _ => throw (.userError "usage")
'''
# Two posts of each pool above, and what happens to them. The note has a row for each of the first ten pools.
ORDERS = [(0, 1, "turn"), (1, 2, "turn"), (0, 1, "turn"), (0, 1, "turn"), (0, 1, "turn"), (0, 1, "turn"), (0, 1, "turn"), (0, 1, "turn"), (10, 11, "turn"), (0, 1, "split"),
          (0, 1, "keep"), (0, 1, "same"), (0, 1, "turn"), (0, 1, "turn")]
RULES = {"turn": lambda a, b, c, d: a > b and c < d, "split": lambda a, b, c, d: a == b and c > d, "keep": lambda a, b, c, d: a > b and c > d,
         "same": lambda a, b, c, d: (a, b) == (c, d)}


def note_rows():
    """The numbers in the table of orders in the note: two local scores and two of the ranker."""
    text = (ROOT / "notes/LocalValue.md").read_text().split("## Orders that differ", 1)[1].split("\n## ", 1)[0]
    rows = [[re.sub(r"[*`]", "", c).strip() for c in l.strip("|").split("|")] for l in text.splitlines() if l.startswith("|")][2:]
    return [[x.strip() for c in r[-2:] for x in c.split(",")] for r in rows]


AUDIT = I.AUDIT.replace("import ScoringInputs", "import LocalValue").replace("`ScoringInputs)", "`LocalValue)").replace("`ScoringInputProof)", "`LocalValueProof)")


def lean_modules():
    texts, todo = {}, ["LocalValue"]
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


# ---------------------------------------------------------------- cases

class Gen(I.Gen):
    """`I.Gen` has the predictions and the viewers. The tables and the posts are of this check.

    `MultiplierPreOffset` keeps its default, off. The evaluator cannot run the scorer with it on."""

    def __init__(self, files):
        super().__init__(files)
        self.r = random.Random(SEED)
        self.kinds = {n: t for n, t in re.findall(r"param!\(\s*(\w+),\s*(\w+),", files["vm-ranker/params.rs"])}
        self.weights = sorted(set(re.findall(r"params\.get\((\w+)\)", files[VALUE])) | {
            "PostUnexploredIncludeOutOfNetwork", "VideoContinuationWeight", "UserVideoContinuationWeight", "ProfileVisitSecsWeight", "FutureTime5mWeight",
            "EnableAuthorDiversity", "AuthorDiversityDecay", "AuthorDiversityFloor", "EnableOonRescoreForInNetworkRepliesRetweets",
            "OonWeightFactor", "TopicOonWeightFactor", "ExcludeIneligibleEngagementHeads"})

    def table(self, mode):
        r, out = self.r, []
        for n in self.weights:
            if n == "ValueModelMode" or r.random() < 0.6:
                continue
            kind = self.kinds[n]
            if kind == "bool":
                out.append([n, self.keys[n], "b", self.flag()])
            elif kind == "i32":
                out.append([n, self.keys[n], "i", str(r.choice([0, 9999, 10000, 45000]))])
            else:
                need(kind == "f64", f"{n} has the type {kind}")
                x = r.choice([0.0, 0.5, 1.0]) if n.startswith("AuthorDiversity") else r.choice([0.0, r.uniform(0, 3), r.uniform(-2, 0), r.choice([2.5, 1.0])])
                out.append([n, self.keys[n], "f", S.bits(x)])
        out.append(["ValueModelMode", self.keys["ValueModelMode"], "s", mode])
        return [str(len(out)), *(x for o in out for x in o)]

    def post(self, i, n, cached):
        r = self.r
        return [str(100 + i), str(r.randrange(max(2, n // 2))), *self.opt(self.flag()), *self.opt(r.randrange(9), 0.3), *self.opt(r.randrange(9), 0.3), *self.opt(self.flag()),
                *self.opt(r.choice([9999, 10000, 10001, 45000]), 0.7), *self.opt(r.choice([9999, 10000, 10001]), 0.6), *self.opt(S.bits(r.uniform(0, 3)), cached),
                *self.scores(r.choice([0.3, 0.8, 1.0]), False),
                *(["+", "2", str(r.randrange(-5, 5)), "7"] if r.random() < 0.5 else ["-"]), *self.opt(r.randrange(99)), *self.opt(r.randrange(99)), *self.opt(5, 0.4), self.flag(0.4),
                *self.opt(S.bits(r.uniform(0, 3)), 0.95), *self.opt(r.randrange(n), 0.15), self.flag(0.2), self.flag(0.3),
                *r.choice([["bad"], ["=", self.flag(), self.flag(), self.flag()]])]

    def line(self, n, cached, plain):
        r = self.r
        mode = r.choice(["weighted", "multiplicative"])
        out = ["1", "ValueModelMode", self.keys["ValueModelMode"], "s", mode] if plain else self.table(mode)
        out += [*self.opt(r.choice([0, 9999, 10000, 10001, 500000])), str(self.viewer()), str(1_790_000_000_000), str(r.choice([0, 5, 900])), self.flag(0.2)]
        out += [str(int((mode == "multiplicative") != (r.random() < 0.1))), *(self.flag(0.4) for _ in range(4)), str(n)]
        return " ".join([*out, *(x for i in range(n) for x in self.post(i, n, cached))])

    def cases(self):
        return [self.line(n, c, p) for p in (True, False) for n in (0, 1, 2, 5, 5, 5, 8) for c in (0.0, 0.5, 1.0) for _ in range(6 if p else 8)]


def values(shown):
    """A list of doubles, as the Rust program prints it."""
    return [S.flt(t) for t in shown.split()[1:]]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    files, items = S.load(Path(sys.argv[1])), embedded()
    check_source(files, items)
    check_server(Path(sys.argv[1]))
    texts, gen = lean_modules(), Gen(files)
    with TemporaryDirectory() as name:
        tmp = Path(name).resolve()
        lean = tmp / "lean"
        lean.mkdir()
        env = {**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": str(lean)}
        libs = I.rust_stubs(tmp, files)
        base = base_program(tmp, libs, files)
        original = program(tmp, libs, base, files, "original")
        cases = gen.cases()

        def rust(binary, lines, tag):
            (tmp / f"{tag}.txt").write_text("\n".join(lines) + "\n")
            return [l.split("\t") for l in S.run([binary, tmp / f"{tag}.txt"], tmp).splitlines()]
        edits = []
        for name, old, new in EDITS:
            path, text = items[name][1:]
            need(text.count(old) == 1, f"cannot edit {name}: {old!r}")
            edits.append((name, path, text, text.replace(old, new)))
        with ThreadPoolExecutor(WORKERS) as pool:
            edited = list(pool.map(lambda e: program(tmp, libs, base, files, f"edit{e[0]}", e[1][1:]), enumerate(edits)))
        print(f"rust: the upstream files and {len(edits)} edited copies compiled", flush=True)
        I.AUDIT = AUDIT
        I.build_lean(lean, env, texts, WORKERS)
        ps = S.rust_fields(files[VM + "phoenix_scores.rs"], "PhoenixScores")
        runner = RUNNER.replace("SCORES_READ", ", ".join(f"{n} := ← opt num" for n, _ in ps)).replace("MODE_KEY", gen.keys["ValueModelMode"])
        (lean / "Runner.lean").write_text(runner)
        call = ["lean", "--run", "Runner.lean"]
        squeeze = lambda out: [" ".join(l.split()) for l in out.splitlines()]
        pools = squeeze(S.run([*call, "pools"], lean, env))
        need(len(pools) == len(ORDERS), "a pool is missing")
        cases += pools
        (lean / "cases.txt").write_text("\n".join(cases) + "\n")

        # The original text.
        want = rust(original, cases, "original")
        need(all(len(r) == 4 for r in want), "the Rust program did not finish a case")
        I.compare([r[0] for r in want], squeeze(S.run([*call, "cases.txt"], lean, env)), cases, "original")
        print(f"rustc: {len(cases)} cases with {sum(len(values(r[1])) for r in want)} posts agree bit for bit", flush=True)
        marks = [r[3] for r in want]
        need(set(marks) == {"1", "2"} and set(marks[-len(pools):]) == {"1"}, "rank serves other scores than its value-model stage or the ones it was sent")
        print(f"rank: without a config it serves the scores it was sent. With one it serves its value-model stage, and in {marks.count('2')} cases content dedup sets a repeated post to 0", flush=True)
        shown = []
        for (i, j, kind), (_, a, b, _) in zip(ORDERS, want[-len(pools):]):
            a, b = values(a), values(b)
            shown.append([a[i], a[j], b[i], b[j]])
            need(RULES[kind](*shown[-1]), f"a pool does not {kind}: {a} {b}")
        rows = note_rows()
        need(len(rows) == 10, "the note has another number of pools")
        for row, got in zip(rows, shown):
            need(len(row) == 4 and all(f"{x:.{len(s.partition('.')[2])}f}" == s for s, x in zip(row, got)), f"the note says {row}, and rustc {got}")
        turns = sum(k == "turn" for *_, k in ORDERS)
        print(f"pools: rustc turns the order of {turns} pools, splits a tie in one, keeps one and gives equal scores in one. All {4 * len(rows)} numbers of the note are its numbers", flush=True)

        # A third of the cases and all pools.
        few = list(range(0, len(cases) - len(pools), 3)) + list(range(len(cases) - len(pools), len(cases)))
        lines = [cases[k] for k in few]
        (lean / "few.txt").write_text("\n".join(lines) + "\n")

        def edit(i):
            (lean / f"edit{i}.rs").write_text(edits[i][3])
            a = [r[0] for r in rust(edited[i], lines, f"edit{i}")]
            b = squeeze(S.run([*call, "few.txt", f"{edits[i][0]}=edit{i}.rs"], lean, env))
            I.compare(a, b, lines, f"edit of {edits[i][0]}")
            changed = sum(x != want[k][0] for x, k in zip(a, few))
            need(changed, f"the edit {EDITS[i]} changes nothing")
            return changed
        with ThreadPoolExecutor(WORKERS) as pool:
            changed = list(pool.map(edit, range(len(edits))))
        print(f"edits: rustc and the evaluator agree on all {len(edits)}. Each changes between {min(changed)} and {max(changed)} of {len(few)} results", flush=True)


if __name__ == "__main__":
    main()
