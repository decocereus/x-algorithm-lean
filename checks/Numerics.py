#!/usr/bin/env python3
"""Check Numerics.lean and compare it, bit for bit, with the pinned Rust code.

    python3 -B checks/Numerics.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every cited upstream file has the pinned digest, and each cited line still
   holds the code that the model transcribes.
2. The coefficients and defaults in Numerics.lean match vm-ranker/params.rs.
3. Numerics.lean compiles without warnings. Every theorem uses only Lean's
   standard axioms.
4. Rust and Lean agree on the resulting bits:
   a. f64 +, *, /, <, f32 narrowing and total_cmp against Float.Model
   b. the original scorer against rawF, offsetF and finalF on synthetic pools
   c. a subset of (b) replayed inside Lean's kernel, so that the proved model
      and the compiled Rust are compared without Lean's native Float code
   d. powf, the selector sort and the ad floor
5. The boundary examples proved in Lean are reproduced by the original Rust.

Functions are cut out of the source unmodified. Containers, metrics and
service types are stand-ins. Agreement on samples is evidence about the
transcription and the platform. It is not a proof of source equivalence.
Everything is built in a private temporary directory.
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

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
SEED = 20261218
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
M64 = 2**64 - 1

DIGESTS = {
    "xai-value-model/scoring.rs": "00c77739a46deef8c9c1622025184a4bf21c5c015c6f535ceadeba0c482222f1",
    "xai-value-model/weights.rs": "cb6f6f30dae7c91d12abe9b0493da6edb51bb19d48f68a590b187a8f98431a26",
    "xai-value-model/inputs.rs": "22640a6ce87036cb5eabf047cbc36de774f8eaa840734419c7b36fc459e74cda",
    "xai-value-model/phoenix_scores.rs": "1476bcf38e079c1390836faad21589e944918691ba85bb465e5aa48e4f40a39c",
    "vm-ranker/params.rs": "1938e54e07657731279ddc3c761bd4e0a7be3a47669b36e9337a3b00cd0b2443",
    "vm-ranker/scoring/value_model.rs": "acc1c80fca0b23b57aae5a3f593e1be93d3efd7c8812d93b96f0e72041d7af0e",
    "candidate-pipeline/selector.rs": "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "home-mixer/filters/dedup_conversation_filter.rs": "cadf2a57f9e88b842179184641221672344582089f62afcc7c9f1f28e6fb3d30",
    "home-mixer/ads/user_load.rs": "66ac49bae9f23e7555f4f3537de734e8ee2a0330081b3c98bf31b3182e324c62",
    "home-mixer/scored_posts_server.rs": "4a1effa9f8733d9874dcf9123d3a577335663027a76e0af53247d476f6be7f56",
}

CITED = [
    ("xai-value-model/scoring.rs", 26, "score * self.author_diversity * self.oon"),
    ("xai-value-model/scoring.rs", 60, "score.unwrap_or(0.0) * weight"),
    ("xai-value-model/scoring.rs", 72, "if term.is_finite() { term } else { 0.0 }"),
    ("xai-value-model/scoring.rs", 127, ".sum()"),
    ("xai-value-model/scoring.rs", 321, "/ total_sum * NEGATIVE_SCORES_OFFSET"),
    ("xai-value-model/scoring.rs", 323, "combined_score + NEGATIVE_SCORES_OFFSET"),
    ("xai-value-model/scoring.rs", 339, "(1.0 - floor) * decay_factor.powf(exponent) + floor"),
    ("xai-value-model/scoring.rs", 348, "b.partial_cmp(a).unwrap_or(Ordering::Equal)"),
    ("xai-value-model/scoring.rs", 459, "b.total_cmp(a)"),
    ("xai-value-model/scoring.rs", 460, ".max(ranked[rank])"),
    ("candidate-pipeline/selector.rs", 100, ".partial_cmp(&self.score(a))"),
    ("home-mixer/filters/dedup_conversation_filter.rs", 24, "if score > *best_score"),
    ("home-mixer/scored_posts_server.rs", 119, "candidate.score.unwrap_or(0.0) as f32"),
    ("home-mixer/ads/user_load.rs", 214, "planned as f64 * self.keep_rate"),
    ("home-mixer/ads/user_load.rs", 215, "expected.floor()"),
]

# Index of each input in Numerics.lean, with its Rust home.
PHOENIX = {
    0: "favorite_score", 1: "reply_score", 2: "retweet_score", 3: "photo_expand_score",
    4: "video_open_score", 5: "click_score", 6: "open_link_score", 7: "profile_click_score",
    8: "vqv_score", 9: "share_score", 10: "share_via_dm_score", 11: "share_via_copy_link_score",
    12: "dwell_score", 13: "quote_score", 14: "quoted_click_score", 15: "quoted_vqv_score",
    16: "dwell_time", 17: "click_dwell_time", 18: "home_video_continuation_secs",
    20: "home_profile_visit_secs", 21: "follow_author_score", 22: "not_interested_score",
    23: "block_author_score", 24: "mute_author_score", 25: "report_score",
    26: "not_dwelled_score", 27: "post_unexplored_score", 28: "post_video_score",
    29: "grok_analyze_score", 31: "completion_score",
}
DIRECT = {19: "user_video_continuation_secs", 30: "future_time_5m_centered_secs"}
SECONDS = {16, 17, 18, 19, 20, 30}
# (weight parameter, input indices) in the order of weighted_terms.
TERMS = [
    ("FavoriteWeight", 0), ("ReplyWeight", 1), ("RetweetWeight", 2), ("PhotoExpandWeight", 3),
    ("VideoOpenWeight", 4), ("ClickWeight", 5), ("OpenLinkWeight", 6), ("ProfileClickWeight", 7),
    ("VqvWeight", 8), ("ShareWeight", 9), ("ShareViaDmWeight", 10), ("ShareViaCopyLinkWeight", 11),
    ("DwellWeight", 12), ("QuoteWeight", 13), ("QuotedClickWeight", 14), ("QuotedVqvWeight", 15),
    ("ContDwellTimeWeight", 16), ("ContClickDwellTimeWeight", 17), ("VideoContinuationWeight", (4, 18)),
    ("UserVideoContinuationWeight", (4, 19)), ("ProfileVisitSecsWeight", (7, 20)),
    ("FollowAuthorWeight", 21), ("NotInterestedWeight", 22), ("BlockAuthorWeight", 23),
    ("MuteAuthorWeight", 24), ("ReportWeight", 25), ("NotDwelledWeight", 26),
    ("PostUnexploredWeight", 27), ("PostVideoWeight", 28), ("GrokAnalyzeWeight", 29),
    ("FutureTime5mWeight", 30),
]


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(*args, cwd=None, env=None):
    p = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True, capture_output=True)
    need(p.returncode == 0, f"{args[0]} {args[-1]}\n{p.stdout[-4000:]}{p.stderr[-4000:]}")
    return p.stdout


def bits(x):
    return struct.unpack(">Q", struct.pack(">d", x))[0]


def unbits(n):
    return struct.unpack(">d", struct.pack(">Q", n))[0]


def item(source, marker):
    """Return the brace-balanced item starting at `marker`, unmodified."""
    start = source.index(marker)
    depth, i = 0, source.index("{", start)
    while True:
        depth += (source[i] == "{") - (source[i] == "}")
        i += 1
        if depth == 0:
            return source[start:i]


def load(upstream):
    files = {}
    for path, digest in DIGESTS.items():
        data = (upstream / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"unexpected contents: {path}")
        files[path] = data.decode()
    for path, line, text in CITED:
        need(text in files[path].splitlines()[line - 1], f"citation moved: {path}:{line}")
    print(f"source: {len(files)} pinned files, {len(CITED)} cited lines")
    return files


def check_constants(files, model):
    raw = dict(re.findall(r"param!\(\s*(\w+),[^,]+,[^,]+,\s*([^\n)]+)", files["vm-ranker/params.rs"]))
    p = {k: v.strip().strip('"').replace("_", "") if v[0] in "-0123456789" else v.strip().strip('"')
         for k, v in raw.items()}
    body = model.split("def terms (c : Context)")[1].split("/-- Rust's")[0]
    body = re.sub(r"\s+", " ", body)
    num = r"\(?(-?[\d.]+)\)?"
    found = {int(i): (Fraction(a), Fraction(b)) for i, a, b in re.findall(rf"w (\d+) {num} {num}", body)}
    checked = 0
    for name, index in TERMS:
        if isinstance(index, tuple):
            m = re.search(rf"\.prod {index[0]} {index[1]}\) \(\.lit {num} {num}\)", body)
            pair = (Fraction(m[1]), Fraction(m[2]))
        elif index == 1:
            continue
        else:
            pair = found[index]
        need(pair == (Fraction(p[name]),) * 2, f"coefficient {name}: {pair} vs {p[name]}")
        checked += 1
    need(Fraction(p["ReplyWeight"]) == 5 and Fraction(p["BidirectionalFollowReplyWeightBoost"]) == 15,
         "reply weights")
    expected = {"AuthorDiversityDecay": "0.5", "AuthorDiversityFloor": "0.25", "OonWeightFactor": "0.75",
                "ValueModelMode": "weighted", "MultiplierPreOffset": "false",
                "EnableAuthorDiversity": "true", "WeightPerturbationSigma": "0.0", "CompletionWeight": "0.0",
                "BidirectionalFollowDwellWeightBoost": "0.0", "PostUnexploredIncludeOutOfNetwork": "true",
                "EnableOonRescoreForInNetworkRepliesRetweets": "true"}
    for key, value in expected.items():
        need(p[key] == value, f"default {key} is {p[key]}")
    order = re.findall(r"self\.(\w+)", item(files["xai-value-model/weights.rs"], "fn positive_sum"))
    need(order == "favorite reply retweet photo_expand video_open click open_link profile_click vqv share "
         "share_via_dm share_via_copy_link dwell quote quoted_click quoted_vqv follow_author "
         "post_unexplored post_video grok_analyze".split(), "positive_sum order")
    names = re.findall(r'\(\s*"(\w+)",', item(files["xai-value-model/scoring.rs"], "pub fn weighted_terms"))
    need(len(names) == 31 and names[-1] == "future_time_5m" and names[18] == "video_continuation",
         "weighted_terms order")
    print(f"constants: {checked + 2} coefficients and {len(expected)} defaults match")
    return p


RUST_MAIN = r"""
#![allow(dead_code, unused)]
mod inputs; mod scoring; mod weights; mod phoenix_scores;
use inputs::{CandidateScoringInputs, QueryScoringContext};
use phoenix_scores::PhoenixScores;
use weights::ValueModelWeights;
use std::hint::black_box;

trait Selector<C> {
    fn score(&self, candidate: &C) -> f64;
    SELECTOR_SORT
}
struct ByScore;
impl Selector<(usize, f64)> for ByScore { fn score(&self, c: &(usize, f64)) -> f64 { c.1 } }
impl Selector<(usize, f64, [u64; 40])> for ByScore {
    fn score(&self, c: &(usize, f64, [u64; 40])) -> f64 { c.1 }
}

type FxHashMap<K, V> = std::collections::HashMap<K, V>;
struct ScoredPostsQuery;
#[derive(Clone)]
struct PostCandidate { id: u64, conversation: u64, score: Option<f64> }
struct FilterResult<T> { kept: Vec<T>, removed: Vec<T> }
fn get_conversation_id(c: &PostCandidate) -> u64 { c.conversation }
struct DedupConversationFilter;
impl DedupConversationFilter {
    CONVERSATION_FILTER
}

struct UserAdLoad { keep_rate: f64, protect_first: bool, seed: u64, state: Option<&'static str> }
fn record_slots(_: &str, _: usize, _: usize) {}
impl UserAdLoad {
    KEPT_COUNT
}
UNIT_HASH

fn f(s: &str) -> f64 { f64::from_bits(u64::from_str_radix(s, 16).unwrap()) }
fn opt(s: &str) -> Option<f64> { (s != "-").then(|| f(s)) }
fn h(x: f64) -> String { if x.is_nan() { "nan".into() } else { format!("{:016x}", x.to_bits()) } }
fn h32(x: f32) -> String { if x.is_nan() { "nan".into() } else { format!("{:08x}", x.to_bits()) } }

fn model() -> ValueModelWeights { ValueModelWeights { WEIGHTS, ..Default::default() } }
fn context() -> QueryScoringContext {
    QueryScoringContext { effective_oon_weight: OON, ..Default::default() }
}
fn candidate(v: &[&str]) -> CandidateScoringInputs {
    let x: Vec<Option<f64>> = v[5..].iter().map(|s| opt(s)).collect();
    CandidateScoringInputs {
        author_id: v[0].parse().unwrap(), in_network: Some(v[1] == "1"),
        // Ranking.lean's Context reads "mutual" as following in both directions.
        is_mutual_follow_author: v[1] == "1" && v[2] == "1", is_reply: v[3] == "1", is_retweet: v[4] == "1",
        min_video_duration_ms: Some(45000), vqv_eligible: true, quoted_vqv_eligible: true,
        phoenix_scores: PhoenixScores { SCORES ..Default::default() },
        EXTRAS ..Default::default()
    }
}
fn like(favorite: f64, not_interested: f64, in_network: bool) -> CandidateScoringInputs {
    CandidateScoringInputs { in_network: Some(in_network), phoenix_scores: PhoenixScores {
        favorite_score: Some(favorite), not_interested_score: Some(not_interested),
        ..Default::default() }, ..Default::default() }
}
fn final_scores(pool: &[CandidateScoringInputs]) -> Vec<f64> {
    scoring::compute_value_scores(&model(), &context(), pool).scores
}

fn main() {
    let mode = std::env::args().nth(1).unwrap();
    let text = std::env::args().nth(2).map(|p| std::fs::read_to_string(p).unwrap()).unwrap_or_default();
    match mode.as_str() {
        "ops" => for line in text.lines() {
            let (a, b) = line.split_once(' ').unwrap();
            let (a, b) = (black_box(f(a)), black_box(f(b)));
            println!("{} {} {} {} {} {}", h(a + b), h(a * b), h(a / b), (a < b) as u8, h32(a as f32),
                     a.total_cmp(&b) as i8);
        },
        "pools" => for block in text.split_terminator("\n\n") {
            let pool: Vec<_> = block.lines().map(|l| candidate(&l.split(' ').collect::<Vec<_>>())).collect();
            let r = scoring::compute_value_scores(&model(), &context(), &pool);
            let k = scoring::author_pool_counts(
                &pool.iter().map(|c| c.author_id).collect::<Vec<_>>(), &r.weighted);
            for i in 0..pool.len() {
                println!("{} {} {} {}", h(scoring::compute_weighted_score(&model(), &pool[i])),
                         h(r.weighted[i]), k[i], h(r.scores[i]));
            }
            if r.scores.iter().all(|s| !s.is_nan()) {
                let order = ByScore.sort(r.scores.iter().copied().enumerate().collect::<Vec<_>>());
                println!("{}", order.iter().map(|c| c.0.to_string()).collect::<Vec<_>>().join(" "));
            } else { println!("unspecified"); }
        },
        "powf" => for k in 0..=1100u32 {
            println!("{} {}", h(black_box(0.5f64).powf(black_box(f64::from(k)))),
                     h(scoring::diversity_multiplier(black_box(0.5), black_box(0.25), f64::from(k))));
        },
        "sort" => for line in text.lines() {
            let xs: Vec<f64> = line.split(' ').map(f).collect();
            let small = ByScore.sort(xs.iter().copied().enumerate().collect::<Vec<_>>());
            let large = ByScore.sort(xs.iter().enumerate().map(|(i, &s)| (i, s, [0u64; 40])).collect::<Vec<_>>());
            assert!(small.iter().map(|c| c.0).eq(large.iter().map(|c| c.0)));
            println!("{}", small.iter().map(|c| c.0.to_string()).collect::<Vec<_>>().join(" "));
        },
        "floor" => for n in 0..=400usize { for p in 50..100u64 {
            // for_request computes keep_rate exactly like this
            let keep_rate = p as f64 / 100.0;
            println!("{}", (black_box(n) as f64 * black_box(keep_rate)).floor() as usize);
        } },
        "witness" => witness(text.trim().parse().unwrap()),
        _ => unreachable!(),
    }
}

fn witness(rare_seed: u64) {
    let w = model();
    let input = |click: f64, fav: f64, link: f64| CandidateScoringInputs { in_network: Some(true),
        phoenix_scores: PhoenixScores { favorite_score: Some(fav), click_score: Some(click),
            open_link_score: Some(link), ..Default::default() }, ..Default::default() };
    // inversion
    let s = final_scores(&[input(0.51, 0.49, 0.17)])[0];
    let t = final_scores(&[input(0.05, 0.62, 0.34)])[0];
    assert!(s > t); println!("inversion {} {}", h(s), h(t));
    // seam_flip
    let mut seam = like(0.03, 0.0003436893203883495, true); seam.author_id = 1;
    let mut rival = like(0.0004, 0.0, false); rival.author_id = 2;
    assert_eq!(scoring::compute_weighted_score(&w, &seam), 0.0);
    let r = final_scores(&[seam, rival]);
    assert!(r[0] > r[1]); println!("seam_flip {} {}", h(r[0]), h(r[1]));
    // infinite_open_poisons and guard_finite
    let mut open = like(0.5, 0.0, true);
    open.phoenix_scores.video_open_score = Some(f64::INFINITY);
    assert!(final_scores(&[open])[0].is_nan() && w.video_open == 0.0);
    for bad in [f64::NAN, f64::INFINITY] {
        let mut c = like(0.5, 0.0, true); c.future_time_5m_centered_secs = Some(bad);
        assert_eq!(final_scores(&[c]), final_scores(&[like(0.5, 0.0, true)]));
    }
    println!("infinite_open_poisons");
    // finite_overflow
    let mut c = CandidateScoringInputs::default();
    c.phoenix_scores.share_via_copy_link_score = Some(1e308);
    assert_eq!(scoring::compute_weighted_score(&w, &c), f64::INFINITY);
    c.phoenix_scores.report_score = Some(1e308);
    assert!(scoring::compute_weighted_score(&w, &c).is_nan());
    println!("finite_overflow");
    // underflow
    let mut c = CandidateScoringInputs::default();
    c.phoenix_scores.click_score = Some(f64::from_bits(1));
    assert_eq!(scoring::compute_weighted_score(&w, &c), 0.0);
    println!("underflow");
    // nan_target_no_lift, through the original cold-start code
    let lifted = |top: f64| {
        let mut c = [CandidateScoringInputs::default(), CandidateScoringInputs::default()];
        c[1].cold_start_lift_to_rank = Some(0);
        scoring::apply_cold_start_decisions(&[top, 0.25], &c)[1]
    };
    assert_eq!((lifted(0.75), lifted(f64::from_bits(0x7FF8000000000000))), (0.75, 0.25));
    // A negative NaN sorts last instead, so the candidate's own score is the target.
    assert_eq!(lifted(f64::from_bits(0xFFF8000000000000)), 0.25);
    println!("nan_target_no_lift");
    // nan_incumbent, through the original conversation filter
    let post = |id, score| PostCandidate { id, conversation: 1, score: Some(score) };
    let kept = |v: Vec<PostCandidate>| DedupConversationFilter.filter(&ScoredPostsQuery, v).kept[0].id;
    assert_eq!(kept(vec![post(1, f64::NAN), post(2, 0.9)]), 1);
    assert_eq!(kept(vec![post(2, 0.9), post(1, f64::NAN)]), 2);
    assert_eq!(kept(vec![post(1, 0.1), post(2, 0.9)]), 2);
    println!("nan_incumbent");
    // comparator_not_transitive, observed as an order that depends on where NaN sits
    let sorted = |v: Vec<f64>| std::panic::catch_unwind(|| ByScore.sort(
        v.into_iter().enumerate().collect::<Vec<_>>()).iter().map(|c| c.1).collect::<Vec<_>>());
    let ok = sorted(vec![f64::NAN, 1.0, 2.0]).unwrap();
    let bad = sorted(vec![1.0, f64::NAN, 2.0]).unwrap();
    println!("nan_sort {:?} {:?}", ok, bad);
    // f32_tie
    let (a, b) = (final_scores(&[like(0.5, 0.0, true)])[0], final_scores(&[like(0.500000001, 0.0, true)])[0]);
    assert!(a < b && a as f32 == b as f32); println!("f32_tie");
    // floor_boundary, through the original kept_count
    let load = |seed| UserAdLoad { keep_rate: 58u64 as f64 / 100.0, protect_first: false, seed, state: None };
    let typical = (0..100_000u64).filter(|&s| load(s).kept_count(50) == 29).count();
    assert_eq!((typical, load(rare_seed).kept_count(50)), (100_000, 28));
    println!("floor_boundary");
}
"""

LEAN_MAIN = """import Numerics
open ForYou ForYou.Numerics
def hexNat (s : String) : Nat := s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
def F (s : String) : Float := Float.ofBits (UInt64.ofNat (hexNat s))
def pad (n : Nat) (s : String) : String := String.ofList (List.replicate (n - s.length) '0') ++ s
def hex (n k : Nat) : String := pad k (String.ofList (Nat.toDigits 16 n))
def H (x : Float) : String := if x.isNaN then "nan" else hex x.toBits.toNat 16
-- Float.Model has no native replacement, so these run the definitions the kernel sees.
def HM (x : Float.Model) : String := if x.isNaN then "nan" else hex x.toBits.toNat 16
def H32 (x : Float32) : String := if x.isNaN then "nan" else hex x.toBits.toNat 8
def cand (i : Nat) (l : String) : Cand :=
  let v := (l.splitOn " ").toArray
  let x := (v.extract 5 v.size).map fun s => if s == "-" then none else some (F s)
  { id := i, author := v[0]!.toNat!, conversation := i, x := fun j => (x[j]?).join,
    ctx := ⟨v[1]! == "1", v[2]! == "1", v[3]! == "1", v[4]! == "1"⟩ }
def lines (p : String) : IO (List String) := return ((← IO.FS.readFile p).splitOn "\\n").filter (· != "")
def nums (l : List Nat) : String := " ".intercalate (l.map toString)
def main (args : List String) : IO Unit := do
  match args with
  | ["ops", p] => for l in ← lines p do
      let ab := (l.splitOn " ").toArray
      let (na, nb) := (UInt64.ofNat (hexNat ab[0]!), UInt64.ofNat (hexNat ab[1]!))
      let (a, b) := (Float.Model.ofBits na, Float.Model.ofBits nb)
      let t := if totalKey na < totalKey nb then "-1" else if totalKey nb < totalKey na then "1" else "0"
      IO.println s!"{HM (a + b)} {HM (a * b)} {HM (a / b)} {if a < b then 1 else 0} {H32 (toF32 (.ofModel a))} {t}"
  | ["pools", p] => for block in (← IO.FS.readFile p).splitOn "\\n\\n" do
      let pool := ((block.splitOn "\\n").filter (· != "")).zipIdx.map fun (l, i) => cand i l
      if pool.isEmpty then continue
      for c in pool do
        IO.println s!"{H (rawF c.ctx c.x)} {H c.baseF} {earlierF pool c} {H (finalF pool c)}"
      let scores := pool.map (finalF pool)
      IO.println (if scores.any Float.isNaN then "unspecified" else nums ((orderedF pool).map Cand.id))
  | ["powf"] => for k in List.range 1101 do IO.println s!"{H (halfPow k)} {H (diversityF k)}"
  | ["sort", p] => for l in ← lines p do
      IO.println (nums ((sortF Prod.snd (((l.splitOn " ").map F).zipIdx.map fun (x, i) => (i, x))).map Prod.fst))
  | ["floor"] => for n in List.range 401 do for p in List.range 50 do IO.println s!"{keptFloor n (50 + p)}"
  | _ => throw (IO.userError "mode")
"""


def build_rust(tmp, files, params):
    vm = files["vm-ranker/scoring/value_model.rs"]
    mapping = re.findall(r"(\w+):\s*params\s*\.get\((\w+)\)",
                         vm.split("let mut weights = ValueModelWeights {")[1].split("..Default")[0])
    weights = ",\n".join(f"{key}: {params[name]}" for key, name in mapping)
    src = {name: files[f"xai-value-model/{name}.rs"] for name in ("inputs", "scoring", "weights", "phoenix_scores")}
    # The md5 helper is reachable only when perturbation is on. Trap any use.
    src["weights"] = src["weights"].split("pub fn perturbation_sign(")[0] + (
        "pub fn perturbation_sign(_: &str, _: u64, _: &str) -> f64 { unreachable!() }\n")
    src["scoring"] = src["scoring"].replace("use rustc_hash::FxHashMap;",
                                            "type FxHashMap<K, V> = std::collections::HashMap<K, V>;")
    for name, text in src.items():
        (tmp / f"{name}.rs").write_text(text)
    load_rs = files["home-mixer/ads/user_load.rs"]
    main = RUST_MAIN
    for key, value in {
        "SELECTOR_SORT": item(files["candidate-pipeline/selector.rs"], "fn sort(&self"),
        "CONVERSATION_FILTER": item(files["home-mixer/filters/dedup_conversation_filter.rs"], "fn filter("),
        "KEPT_COUNT": item(load_rs, "pub(crate) fn kept_count"),
        "UNIT_HASH": item(load_rs, "fn unit_hash"),
        "WEIGHTS": weights, "OON": params["OonWeightFactor"],
        "SCORES": " ".join(f"{name}: x[{i}]," for i, name in PHOENIX.items()),
        "EXTRAS": " ".join(f"{name}: x[{i}]," for i, name in DIRECT.items()),
    }.items():
        main = main.replace(key, value, 1)
    (tmp / "main.rs").write_text(main)
    jobs = [("debug", ["-C", "opt-level=0"]), ("release", ["-C", "opt-level=3"])]
    with ThreadPoolExecutor() as pool:
        list(pool.map(lambda j: run("rustc", "--edition=2024", *j[1], tmp / "main.rs", "-o", tmp / j[0],
                                    "-A", "warnings"), jobs))


def build_lean(tmp, model):
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    run("lean", "-R", ROOT, "-o", tmp / "Ranking.olean", ROOT / "Ranking.lean", cwd=ROOT, env=env)
    run("lean", "-DwarningAsError=true", "-R", ROOT, "-o", tmp / "Numerics.olean", ROOT / "Numerics.lean",
        cwd=ROOT, env=env)
    names = re.findall(r"^theorem (\w+)", model, re.M)
    audit = tmp / "Audit.lean"
    audit.write_text("import Numerics\n" + "".join(f"#print axioms ForYou.Numerics.{n}\n" for n in names))
    out = run("lean", audit, cwd=tmp, env=env)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    need(used <= AXIOMS and out.count("'ForYou.Numerics.") == len(names) and names, out[-2000:])
    print(f"proofs: {len(names)} theorems, no warnings, axioms {sorted(used)}")
    (tmp / "Main.lean").write_text(LEAN_MAIN)
    return env


def ops_cases(rng):
    special = [0, 1 << 63, 1, 2, (1 << 52) - 1, 1 << 52, (1 << 52) + 1, bits(1.0), bits(-1.0), bits(0.001),
               bits(0.5), bits(1.7976931348623157e308), bits(math.inf), bits(-math.inf),
               0x7FF8000000000000, 0xFFF8000000000000, bits(456.29), bits(1 + 2**-52), bits(1 + 2**-24),
               bits(2.0**-1022), bits(2.0**-149), bits(2.0**-150), bits(3.4028235677973366e38)]
    cases = [(a, b) for a in special for b in special]
    for i in range(12000):
        a = rng.getrandbits(64)
        kind = i % 4
        if kind == 0:
            b = rng.getrandbits(64)
        elif kind == 1:  # nearby exponents: cancellation and ties
            b = (a ^ (rng.getrandbits(1) << 63)) + rng.randrange(-(1 << 54), 1 << 54)
        elif kind == 2:  # few significant bits: exact ties
            a &= ~((1 << rng.randrange(20, 52)) - 1)
            b = (a + (rng.randrange(-54, 55) << 52)) & ~((1 << rng.randrange(20, 52)) - 1)
        else:  # products and quotients near the subnormal range
            b = (2046 + rng.randrange(-60, 60) - ((a >> 52) & 2047)) << 52 | rng.getrandbits(52)
        cases.append((a, b & M64))
    return cases


def value(rng, index, wild):
    if rng.random() < 0.25:
        return None
    if wild and rng.random() < 0.06:
        return rng.choice([math.nan, math.inf, -math.inf, 5e-324, -0.0, 1e308, -1e308, 1e-310])
    top = 3600.0 if index in SECONDS else 1.0
    x = rng.random() * top * rng.choice([1, 1e-3, 1e-6])
    return x - top / 2 * rng.random() if index == 30 else x


def pool_cases(rng):
    pools = []
    for i in range(700):
        wild = i % 5 == 4
        pool = []
        for _ in range(rng.randrange(1, 9)):
            x = [value(rng, j, wild) for j in range(32)]
            if i % 2:  # otherwise feedback terms dominate and nearly all sums are negative
                for j in (22, 23, 24, 25):
                    x[j] = None if x[j] is None else x[j] * 1e-4
            flags = [rng.randrange(2) for _ in range(4)]
            pool.append(([rng.randrange(3), *flags], x))
        if i % 7 == 0:
            pool.append(pool[0])  # an exact tie
        pools.append(pool)
    return pools


def completion(x):
    """The model takes completion after the source's finite check and clamp."""
    return x if x is None else min(max(x, 0.0), 1.0) if math.isfinite(x) else 0.0


def write_pools(path, pools, gate):
    def cell(j, x):
        x = completion(x) if gate and j == 31 else x
        return "-" if x is None else f"{bits(x):016x}"
    path.write_text("\n\n".join("\n".join(" ".join([*map(str, f), *(cell(j, v) for j, v in enumerate(x))])
                                          for f, x in pool) for pool in pools) + "\n")


def exact_raw(params, flags, x):
    get = lambda i: Fraction(0) if x[i] is None else Fraction(x[i])
    _, follows, mutual, reply, repost = flags
    total = Fraction(0)
    for name, index in TERMS:
        weight = Fraction(params[name])
        if index == 1 and mutual and follows and not reply and not repost:
            weight += Fraction(params["BidirectionalFollowReplyWeightBoost"])
        total += weight * (get(index[0]) * get(index[1]) if isinstance(index, tuple) else get(index))
    return total


def kernel_replay(tmp, env, pools, rows):
    """Assert the Rust bits for single candidates by kernel evaluation of the proved model."""
    checks = []
    for pool, out in zip(pools, rows):
        flags, x = pool[0]
        raw, weighted, k, score = out[0].split()
        if "nan" in (raw, weighted, score) or not any(v for v in x if v):
            continue
        items = ", ".join(f"({j}, .ofBits 0x{bits(completion(v) if j == 31 else v):x})"
                          for j, v in enumerate(x) if v is not None)
        b = ["false", "true"]
        ctx = f"⟨{b[flags[1]]}, {b[flags[2]]}, {b[flags[3]]}, {b[flags[4]]}⟩"
        checks.append(f"example : let x := env [{items}]\n    (rawF {ctx} x).toBits = 0x{raw} ∧ "
                      f"(offsetF (rawF {ctx} x)).toBits = 0x{weighted} ∧ "
                      f"(scoreF {ctx} {k} x).toBits = 0x{score} := by decide +kernel\n")
        if len(checks) == 48:
            break
    shards = [checks[i::4] for i in range(4)]
    def one(i):
        path = tmp / f"Kernel{i}.lean"
        path.write_text("import Numerics\nopen ForYou ForYou.Numerics\nset_option maxRecDepth 4000\n"
                        + "".join(shards[i]))
        run("lean", path, cwd=tmp, env=env)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(one, range(4)))
    return len(checks)


def invert_hash(z):
    """Invert unit_hash's finalizer, to find a seed whose hash is the largest value below one."""
    def unshift(z, s):
        x = z
        for _ in range(64 // s + 1):
            x = z ^ (x >> s)
        return x
    z = unshift(z, 31)
    z = unshift(z * pow(0x94D049BB133111EB, -1, 2**64) & M64, 27)
    return unshift(z * pow(0xBF58476D1CE4E5B9, -1, 2**64) & M64, 30)


def compare(tmp, env, params):
    rng = random.Random(SEED)
    ops, pools = ops_cases(rng), pool_cases(rng)
    (tmp / "ops").write_text("".join(f"{a:016x} {b:016x}\n" for a, b in ops))
    write_pools(tmp / "pools.rs.txt", pools, False)
    write_pools(tmp / "pools.lean.txt", pools, True)
    sorts = [[rng.choice([-0.0, 0.0, math.inf, -math.inf, 0.1, 0.1 + 2**-55, rng.random()])
              for _ in range(rng.randrange(1, 130))] for _ in range(150)]
    (tmp / "sorts").write_text("".join(" ".join(f"{bits(x):016x}" for x in xs) + "\n" for xs in sorts))
    (tmp / "seed").write_text(str(invert_hash(M64)))
    modes = {"ops": ("ops", "ops"), "pools": ("pools.rs.txt", "pools.lean.txt"), "powf": (None, None),
             "sort": ("sorts", "sorts"), "floor": (None, None)}

    def rust(binary, mode, path):
        return run(tmp / binary, mode, *([tmp / path] if path else [])).splitlines()

    def lean(mode, path):
        return run("lean", "--run", tmp / "Main.lean", mode, *([tmp / path] if path else []),
                   cwd=tmp, env=env).splitlines()

    with ThreadPoolExecutor(5) as pool:
        jobs = {m: (pool.submit(rust, "debug", m, r), pool.submit(rust, "release", m, r),
                    pool.submit(lean, m, l)) for m, (r, l) in modes.items()}
        got = {m: [j.result() for j in js] for m, js in jobs.items()}
    for mode, (debug, release, model) in got.items():
        need(len(debug) == len(release) == len(model) and debug, f"{mode}: lengths")
        need(debug == release, f"{mode}: optimisation changed a result")
        if mode != "pools":
            for i, row in enumerate(zip(debug, model)):
                need(row[0] == row[1], f"{mode} case {i}: rust, lean = {row}")
    print(f"operations: {len(ops)} f64 pairs, six results each, same bits as Float.Model")
    print("powf: 0.5^k and the diversity factor agree for k = 0..1100 on this platform")
    print(f"selector sort: {len(sorts)} lists with ties, signed zeros and infinities, both code paths")
    print("ad floor: 20,050 cases agree")

    rows, i, worst, nans, unspecified, moved = [], 0, Fraction(0), 0, 0, 0
    for pool in pools:
        ours, theirs = (got["pools"][j][i:i + len(pool) + 1] for j in (0, 2))
        i += len(pool) + 1
        rows.append(ours)
        if any(line.split()[1] == "nan" for line in ours[:-1]):
            # Rust promises no order for this comparator once a NaN is present, so only the
            # sums and base scores are comparable. Count finite rows whose author index moved.
            unspecified += 1
            need([a.split()[:2] for a in ours[:-1]] == [b.split()[:2] for b in theirs[:-1]],
                 f"pool with NaN: {ours} vs {theirs}")
            moved += any(a.split()[1] != "nan" and a.split()[2] != b.split()[2]
                         for a, b in zip(ours[:-1], theirs[:-1]))
        else:
            need(ours == theirs, f"pool: rust {ours}, lean {theirs}")
    count = 0
    for pool, out in zip(pools, rows):
        for (flags, x), line in zip(pool, out):
            count += 1
            raw = line.split()[0]
            nans += raw == "nan"
            if raw == "nan" or any(v is not None and (not math.isfinite(v) or abs(v) > 3600) for v in x):
                continue
            worst = max(worst, abs(Fraction(unbits(int(raw, 16))) - exact_raw(params, flags, x)))
    need(worst <= Fraction(1, 2**38), "proved raw error bound violated")
    print(f"scorer: {count} candidates in {len(pools)} pools ({nans} NaN), sum, base, author index, "
          "score and order agree in debug and release builds")
    print(f"pools with a NaN score: {unspecified}. Sums and base scores agree. In {moved} of them another "
          "candidate's author index depends on the sorting algorithm")
    print(f"raw error: worst seen {float(worst):.2e}, proved bound {2.0**-38:.2e}")
    print(f"kernel replay: {kernel_replay(tmp, env, pools, rows)} Rust results re-proved by evaluation")

    seen = run(tmp / "release", "witness", tmp / "seed").splitlines()
    need(seen == run(tmp / "debug", "witness", tmp / "seed").splitlines(), "witness builds differ")
    proved = [line.split()[0] for line in seen if not line.startswith("nan_sort")]
    print(f"witnesses reproduced in Rust: {', '.join(proved)}")
    print("observed " + next(line for line in seen if line.startswith("nan_sort")))


def main():
    need(len(sys.argv) == 2, "usage: python3 -B checks/Numerics.py UPSTREAM_ROOT")
    files = load(Path(sys.argv[1]).resolve())
    model = (ROOT / "Numerics.lean").read_text()
    params = check_constants(files, model)
    with TemporaryDirectory(prefix="x-numerics-") as directory:
        tmp = Path(directory)
        with ThreadPoolExecutor(2) as pool:
            rust, lean = pool.submit(build_rust, tmp, files, params), pool.submit(build_lean, tmp, model)
            rust.result()
            env = lean.result()
        compare(tmp, env, params)
    print("ok")


if __name__ == "__main__":
    main()
