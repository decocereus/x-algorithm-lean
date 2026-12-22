#!/usr/bin/env python3
"""Check MachineBridge.lean and run the parsed Rust against rustc.

    python3 -B checks/MachineBridge.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. The Rust text embedded in Bridge/ equals the upstream text.
2. MachineBridge.lean and everything it imports compile without warnings. Its
   theorems use only Lean's standard axioms.
3. The parsed Rust is evaluated by Lean on f64 and compared with the original
   crate compiled by rustc, bit for bit: the weights from the published
   parameters, then weighted and final scores of synthetic pools. The pools have
   repeated authors, ties, bonuses, cached scores, lifts, missing networks,
   infinities and NaN.
4. Where the hypotheses of source_bound hold, the rustc scores are within the
   proved distance of the parsed Rust run on exact numbers, and in its order.
5. Lean's kernel, without native Float code, gives the bits rustc gave for the
   example pools of MachineBridge.lean and some random ones.
6. f64::max, min, total_cmp, comparisons and arithmetic of the model agree with
   rustc on special values, and powf has the assumed accuracy here.
7. Altered Rust must give other bits. Altered embedded text, an altered f64 model
   and altered bounds must each break the proof.

Agreement on samples is evidence about Bridge/Semantics.lean and this platform.
It is not a proof that the evaluator means what rustc means. Hash maps, message
types and the parameter reader are stand-ins. Files are built in a private
temporary directory.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import os
import random
import re
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
WORKERS = 5
NAN = "nan"


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAIL  {message}")


def run(*args, cwd=None, env=None, ok=True):
    p = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True, capture_output=True, timeout=900)
    if ok:
        need(p.returncode == 0, f"{args[0]} {args[-1]}\n{p.stdout[-4000:]}{p.stderr[-4000:]}")
    return p.stdout if ok else (p.returncode, p.stdout + p.stderr)


def bits(x):
    return str(struct.unpack(">Q", struct.pack(">d", x))[0])


def unbits(s):
    return struct.unpack(">d", struct.pack(">Q", int(s)))[0]


def item(source, marker):
    """The brace-balanced item starting at `marker`, unmodified."""
    start = source.index(marker)
    depth, i = 0, source.index("{", start)
    while True:
        depth += (source[i] == "{") - (source[i] == "}")
        i += 1
        if depth == 0:
            return source[start:i]


# ---------------------------------------------------------------- Rust

MAIN = r"""
#![allow(dead_code, unused)]
use xai_value_model::*;
use std::hint::black_box as b;
use std::panic::{catch_unwind, AssertUnwindSafe};

trait Param { type T; fn read() -> Self::T; }
struct Params;
impl Params { fn get<P: Param>(&self, _: P) -> P::T { P::read() } }
PARAMS

fn f(s: &str) -> f64 { f64::from_bits(s.parse().unwrap()) }
fn o<T>(s: &str, g: impl Fn(&str) -> T) -> Option<T> { (s != "-").then(|| g(s)) }
fn show(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn list(v: &[f64]) -> String { v.iter().map(|x| show(*x)).collect::<Vec<_>>().join(" ") }

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let args: Vec<String> = std::env::args().collect();
    let w = weights_from_params(&Params, 7);
    if args[1] == "weights" { WEIGHTS return; }
    if args[1] == "powf" {
        for k in 0..=4096u32 { println!("{}", b(0.5f64).powf(b(f64::from(k))).to_bits()); }
        return;
    }
    let text = std::fs::read_to_string(&args[2]).unwrap();
    if args[1] == "ops" {
        for line in text.lines() {
            let (x, y) = line.split_once(' ').unwrap();
            let (x, y) = (b(f(x)), b(f(y)));
            println!("{} {} {} {} {} {} {} {} {} {}", show(x + y), show(x - y), show(x * y), show(x / y),
                show(x.max(y)), show(x.min(y)), x < y, x <= y, x == y,
                if x.is_nan() || y.is_nan() { 9 } else { x.total_cmp(&y) as i32 });
        }
        return;
    }
    for block in text.split_terminator("\n\n") {
        let mut lines = block.lines();
        let ctx = QueryScoringContext { effective_oon_weight: f(lines.next().unwrap()),
            oon_factors: None, in_network_factors: None };
        let inputs: Vec<CandidateScoringInputs> = lines.map(|line| {
            let v: Vec<&str> = line.split(' ').collect();
            let s: Vec<Option<f64>> = v[13..].iter().map(|s| o(s, f)).collect();
            CandidateScoringInputs { author_id: v[0].parse().unwrap(), in_network: o(v[1], |s| s == "1"),
                is_reply: v[2] == "1", is_retweet: v[3] == "1", is_mutual_follow_author: v[4] == "1",
                vqv_eligible: v[5] == "1", quoted_vqv_eligible: v[6] == "1",
                min_video_duration_ms: o(v[7], |s| s.parse().unwrap()),
                cold_start_lift_to_rank: o(v[8], |s| s.parse().unwrap()), weighted_score: o(v[9], f),
                author_exploration_bonus: f(v[10]), user_video_continuation_secs: o(v[11], f),
                future_time_5m_centered_secs: o(v[12], f), phoenix_scores: PhoenixScores { SCORES } }
        }).collect();
        match catch_unwind(AssertUnwindSafe(|| compute_value_scores(&w, &ctx, &inputs))) {
            Ok(r) => println!("{}\n{}\n", list(&r.weighted), list(&r.scores)),
            Err(_) => println!("panic\n"),
        }
    }
}
"""

# Changes to the original Rust that the pools must notice: file, old, new.
RUST_MUTANTS = [
    ("scoring.rs", "k + 1", "k + 2"),
    ("scoring.rs", "(1.0 - floor) * decay_factor.powf(exponent) + floor",
     "decay_factor.powf(exponent).max(floor)"),
    ("scoring.rs", "score * self.author_diversity * self.oon", "score * (self.author_diversity * self.oon)"),
    ("scoring.rs", "ranked.sort_by(|a, b| b.total_cmp(a))", "ranked.sort_by(|a, b| a.total_cmp(b))"),
    ("scoring.rs", "effective[index].max(ranked[rank])", "ranked[rank]"),
    ("scoring.rs", ".map(|(_, t)| t)\n        .sum()", ".map(|(_, t)| t)\n        .rev()\n        .sum()"),
    ("weights.rs", "candidate.bidirectional_boost_eligible()", "candidate.is_mutual_follow_author"),
]


def build_rust(files, fields, weights, tmp):
    params = files["vm-ranker/params.rs"]
    found = re.findall(r'param!\(\s*(\w+),\s*(\w+),\s*"[^"]+",\s*([^)]*?),?\s*\)', params)
    code = item(files["vm-ranker/scoring/value_model.rs"], "pub fn weights_from_params")
    used = set(re.findall(r"\.get\((\w+)\)", code))
    lines = [f"struct {n}; impl Param for {n} {{ type T = {t}; fn read() -> {t} {{ {v}"
             + (".to_string()" if t == "String" else "") + " } }" for n, t, v in found if n in used]
    need(len(lines) == len(used), "a weight parameter is missing from params.rs")
    shown = {"f64": "show(w.%s)", "bool": "w.%s", "i32": "w.%s"}
    main = (MAIN.replace("PARAMS", "\n".join(lines) + "\n" + code)
            .replace("WEIGHTS", " ".join(f'println!("{n} {{}}", {shown[t] % n});' for n, t in weights))
            .replace("SCORES", ", ".join(f"{f}: s[{i}]" for i, f in enumerate(fields))))
    proto = ("#[derive(Clone, Debug, Default)] pub struct PhoenixScores { "
             + " ".join(f"pub {f}: Option<f64>," for f in fields)
             + " pub continuous_values: std::collections::HashMap<String, f64> }\n"
             "#[derive(Clone, Default)] pub struct RankCandidate { pub author_id: u64, pub in_network: bool, "
             "pub is_reply: bool, pub is_retweet: bool, pub is_mutual_follow_author: bool, "
             "pub cold_start_lift_to_rank: Option<u32>, pub min_video_duration_ms: Option<i32>, "
             "pub weighted_score: Option<f64>, pub phoenix_scores: Option<PhoenixScores> }")
    stand_ins = {"rustc_hash": "pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;",
                 "md5": "pub fn compute<T>(_: T) -> [u8; 16] { unreachable!() }", "xai_vm_ranker_proto": proto}
    for name, text in {**stand_ins, "main": main}.items():
        (tmp / f"{name}.rs").write_text(text)
    rustc = ["rustc", "--edition=2024", "-Awarnings", "-L", tmp]
    for n in stand_ins:
        run(*rustc, "--crate-type=rlib", "--out-dir", tmp, f"--crate-name={n}", tmp / f"{n}.rs")
    ext = [a for n in stand_ins for a in ("--extern", f"{n}={tmp}/lib{n}.rlib")]

    def program(name, flags, change=None):
        """The crate, unmodified unless `change` names an edit, and the driver."""
        folder = tmp / f"rust-{name}"
        folder.mkdir()
        for path, text in files.items():
            if path.startswith("xai-value-model/"):
                leaf = Path(path).name
                if change and change[0] == leaf:
                    need(text.count(change[1]) >= 1, f"cannot alter {leaf}: {change[1]!r}")
                    text = text.replace(change[1], change[2])
                (folder / leaf).write_text(text)
        run(*rustc, *flags, *ext, "--crate-type=rlib", "--crate-name=xai_value_model", "--out-dir", folder,
            folder / "lib.rs")
        run(*rustc, *flags, *ext, "--extern", f"xai_value_model={folder}/libxai_value_model.rlib", "-o",
            folder / "run", tmp / "main.rs")
        return folder / "run"
    jobs = [("release", ["-O"]), ("debug", ["-Cdebug-assertions=on"])] + \
        [(f"mutant{i}", ["-O"], m) for i, m in enumerate(RUST_MUTANTS)]
    with ThreadPoolExecutor(2) as pool:
        return list(pool.map(lambda j: program(*j), jobs))


# ---------------------------------------------------------------- Lean

AXIOMS = """import Lean
import MachineBridge
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  for (c, i) in env.constants.toList do
    if (`Bridge.Machine).isPrefixOf c then
      if i matches .axiomInfo _ then throwError "axiom {c}"
      if i matches .thmInfo _ then
        n := n + 1
        for a in ← collectAxioms c do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "{c} uses {a}"
  IO.println s!"AXIOMS {n}"
"""

RUNNER = r"""
import MachineBridge
open Bridge Bridge.Src Bridge.Machine ForYou
open ForYou.Numerics (val ab)

def flt (s : String) : Float := Float.ofBits s.toNat!.toUInt64
def opt {α : Type} (g : String → α) (s : String) : Option α := if s == "-" then none else some (g s)
def show' (x : Float) : String := if x.isNaN then "nan" else toString x.toBits

def candidate (v : Array String) : Inputs Float :=
  let s := fun i => opt flt v[13 + i]!
  { author_id := v[0]!.toNat!, in_network := opt (· == "1") v[1]!, is_reply := v[2]! == "1"
    is_retweet := v[3]! == "1", is_mutual_follow_author := v[4]! == "1", vqv_eligible := v[5]! == "1"
    quoted_vqv_eligible := v[6]! == "1", min_video_duration_ms := opt (fun s => (s.toNat! : Int)) v[7]!
    cold_start_lift_to_rank := opt String.toNat! v[8]!, weighted_score := opt flt v[9]!
    author_exploration_bonus := flt v[10]!, user_video_continuation_secs := opt flt v[11]!
    future_time_5m_centered_secs := opt flt v[12]!, phoenix_scores := { SCORES } }

def columns {F : Type} : Val F → Option (List F × List F)
  | .struct "ValueScores" [("weighted", .list w), ("scores", .list s)] => do
    let get : Val F → Option F := fun | .flt x => some x | _ => none
    some (← w.mapM get, ← s.mapM get)
  | _ => none

def noMult {F : Type} : List (Arg F) → Env F → Res F (Val F) := fun _ _ => .panic
def fmF := f64 Float.pow

/-- The weights are those the parsed `weights_from_params` returns for the parsed parameter table. -/
def weightsOf {F : Type} (fm : FloatModel F) : Option (Val F) :=
  run (paramCtx fm) weightsFromParams [.struct "Params" (featureTable fm vmParams), u64 7]

def scoreF (w : Val Float) (o : Float) (cs : List (Inputs Float)) :=
  run (scoresFnCtx fmF noMult) computeValueScores [w, plainCtx o, .list (cs.map Inputs.enc)] >>= columns
def scoreR (w : Val Rat) (o : Float) (cs : List (Inputs Float)) :=
  run (scoresFnCtx rat noMult) computeValueScores
    [w, plainCtx (val o), .list (cs.map fun c => (exactI c).enc)] >>= columns

/-- The hypotheses of `source_bound`, or those of `lifted_bound` if a post is lifted. -/
def met (C : ScoreBounds.Cert) (o : Float) (cs : List (Inputs Float)) : Bool :=
  let clear := fun c : Inputs Float =>
    decide (ab (val c.author_exploration_bonus) ≤ C.bonus) &&
    c.weighted_score.all (fun s => decide (-C.head.band.low.mag ≤ val s) && decide (val s ≤ C.head.band.high.mag)) &&
    (c.weighted_score.isSome || decide (C.head.head.err < ab (weightedSum rat (defaults rat) (exactI c)))) &&
    (val c.author_exploration_bonus == 0 || decide (C.net.err <
      ab (unoffsetSpec rat (defaults rat) (weightedF rat (defaults rat) (exactI c)) + val c.author_exploration_bonus)))
  let n := cs.length
  let gaps := (List.range n).all fun i => (List.range n).all fun j => match cs[i]?, cs[j]? with
    | some c, some d => i == j || c.author_id != d.author_id || decide (2 * C.joined.err < ab (baseX c - baseX d))
    | _, _ => true
  o.isFinite && decide (ab (val o) ≤ 1) && cs.all inputCheck &&
    if cs.all (·.cold_start_lift_to_rank.isNone) then cs.all clear && gaps
    else ScoreBounds.poolCheck C ratLibm Scoring.defaults (ctxS (val o)) ((cs.map exactI).map toC)

def pools (text : String) : IO Unit := do
  let some wF := weightsOf fmF | throw (.userError "weights")
  let some wR := weightsOf rat | throw (.userError "exact weights")
  for block in text.splitOn "\n\n" do
    match (block.splitOn "\n").filter (· ≠ "") with
    | [] => pure ()
    | head :: rows =>
      let cs := rows.map fun l => candidate (l.splitOn " ").toArray
      let o := flt head
      match scoreF wF o cs with
      | none => IO.println "stuck"
      | some (w, s) =>
        let line := fun xs : List Float => String.intercalate " " (xs.map show')
        IO.println s!"{line w}\n{line s}"
        let C := if cs.all (val ·.author_exploration_bonus == 0) then ScoreBounds.publishedCert else ScoreBounds.bonusCert
        if met C o cs then
          let some (_, q) := scoreR wR o cs | throw (.userError "the exact run is stuck")
          let far := (s.zip q).foldl (fun e (a, b) => max e (ab (val a - b))) (0 : Rat)
          let order := (s.zip q).all fun (a, x) => (s.zip q).all fun (b, y) =>
            !decide (2 * C.out.err < y - x) || decide (a < b)
          IO.println s!"met {s.all Float.isFinite && decide (far ≤ C.out.err) && order} {(far / C.out.err * 1000000).floor}"
      IO.println ""

def main (args : List String) : IO Unit := do
  match args with
  | ["weights"] =>
    let some (.struct _ fs) := weightsOf fmF | throw (.userError "weights")
    for (n, v) in fs do
      IO.println s!"{n} {match v with | .flt x => show' x | .bool b => toString b | .int _ i => toString i | _ => "?"}"
  | ["ops", file] =>
    for line in (← IO.FS.readFile file).splitOn "\n" do
      if let [x, y] := line.splitOn " " then
        let x := flt x; let y := flt y
        let t := if x.isNaN || y.isNaN then 9 else match fmF.total x y with | .lt => (-1 : Int) | .eq => 0 | .gt => 1
        IO.println (String.intercalate " " ([fmF.add x y, fmF.sub x y, fmF.mul x y, fmF.div x y, fmF.max x y,
          fmF.min x y].map show' ++ [toString (fmF.lt x y), toString (fmF.le x y), toString (fmF.eq x y), toString t]))
  | ["pools", file] => pools (← IO.FS.readFile file)
  | _ => throw (.userError "usage")
"""

REPLAY = """import MachineBridge
open Bridge Bridge.Src Bridge.Machine ForYou
/-- The parsed function run on `cs`, by the theorem `f64_reads_source` and kernel evaluation. -/
theorem replay (o : Float) (cs : List (Inputs Float)) (w s : List UInt64)
    (h1 : ((Scoring.coldStart (cs.map toC) (basesS (floatLibm ScoreBounds.modelF.pow)
      (defaults (f64 ScoreBounds.modelF.pow)) cs)).all fun x => !x.isNaN) = true)
    (h2 : (cs.all fun c => c.cold_start_lift_to_rank.all (· < 2 ^ 32)) = true) (h3 : cs.length < 128)
    (h4 : let r := Scoring.valueScores (floatLibm ScoreBounds.modelF.pow) ScoreBounds.published (ctxS o) (cs.map toC)
      r.weighted.map Float.toBits = w ∧ r.scores.map Float.toBits = s) :
    ∃ a b, run (scoresFnCtx (f64 ScoreBounds.modelF.pow) fun _ _ => .panic) computeValueScores
      [(defaults (f64 ScoreBounds.modelF.pow)).enc, plainCtx o, .list (cs.map Inputs.enc)] = some (scoresV a b) ∧
      a.map Float.toBits = w ∧ b.map Float.toBits = s :=
  ⟨_, _, f64_reads_source _ _ o cs (fun x h => by simpa using List.all_eq_true.mp h1 x h)
    (fun c h r e => by have := List.all_eq_true.mp h2 c h; rw [e] at this; simpa using this)
    (fun _ => Nat.lt_of_le_of_lt List.count_le_length (by simpa using h3)), h4⟩
macro "evaluate" : tactic => `(tactic|
  (simp only [Scoring.valueScores, Scoring.valueScoresWith, Scoring.multipliers, Scoring.authorPoolCounts,
      Scoring.coldStart, Scoring.sortDesc, Scoring.descOrder, ScoreBounds.sort_fuel]
   decide +kernel))
"""


def closure(*names):
    texts, todo = {}, list(names)
    while todo:
        name = todo.pop()
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name not in texts and path.is_file():
            texts[name] = path.read_text()
            todo += re.findall(r"^import (\S+)", texts[name], re.M)
    return texts


def build_lean(tmp, env):
    texts = closure("MachineBridge")
    own = re.sub(r"/-.*?-/|--[^\n]*", "", texts["MachineBridge"], flags=re.S)
    need(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|rust_items?)\b", own),
         "MachineBridge.lean uses a word this check forbids")
    deps = {n: {d for d in re.findall(r"^import (\S+)", t, re.M) if d in texts} for n, t in texts.items()}
    users = {n: 0 for n in texts}   # length of the longest chain above: build those first
    for _ in texts:
        for n, ds in deps.items():
            for d in ds:
                users[d] = max(users[d], users[n] + 1)

    def build(name):
        path = tmp / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_text(texts[name])
        run("lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path, cwd=tmp, env=env)
    done, running, waiting = set(), {}, set(texts)
    with ThreadPoolExecutor(WORKERS) as pool:
        while waiting or running:
            for name in sorted((n for n in waiting if deps[n] <= done), key=lambda n: -users[n]):
                if len(running) < WORKERS:
                    running[pool.submit(build, name)] = name
                    waiting.discard(name)
            need(running, "import cycle")
            for job in wait(running, return_when=FIRST_COMPLETED).done:
                done.add(running.pop(job))
                job.result()
    return len(texts)


# Edits to a copy of MachineBridge.lean. Each must break the named theorem.
def replace(text, old, new, at=0):
    i = text.index(old, at)
    return text[:i] + new + text[i + len(old):]


def after(text, mark, old, new):
    return replace(text, old, new, text.index(mark))


LEAN_MUTANTS = [
    ("f64::max is min", lambda t: replace(t, "  max := Scoring.rmax", "  max := rmin"), "f64_reads"),
    ("sums start at +0.0", lambda t: replace(t, "  sum0 := -0.0", "  sum0 := 0.0"), "f64_reads"),
    ("total_cmp is reversed", lambda t: replace(
        t, "compare (Scoring.totalKey a) (Scoring.totalKey b)", "compare (Scoring.totalKey b) (Scoring.totalKey a)"),
     "totals_float"),
    ("the bound is 2^-40", lambda t: after(t, "theorem final_scores_f64", "score p i) ≤ Numerics.two (-36)",
                                           "score p i) ≤ Numerics.two (-40)"), "final_scores_f64"),
    ("NaN is allowed", lambda t: after(t, "theorem f64_reads_source", "x.isNaN = false", "x = x"), "f64_reads_source"),
]
# Item, old Rust, new Rust, theorem of MachineBridge.lean about it.
SOURCE_MUTANTS = [
    ("authorPoolCounts", "k + 1", "k + 2", "pool_on"),
    ("postFusionMultipliers", "ctx.effective_oon_weight", "0.5", "multipliers_on"),
    ("applyColdStart", "b.total_cmp(a)", "a.total_cmp(b)", "cold_on"),
    ("scoresWithAdjustment", "candidates, &adjusted)", "candidates, &base)", "adjusted_on"),
    ("computeValueScores", "apply_cold_start_decisions(scores, candidates)", "Vec::new()", "scores_form"),
]


# Definitions in Bridge/ that hand one parsed function to another. The copies need their own.
GLUE = [("Pool", "poolFn"), ("Pool", "multipliersFn"), ("Scores", "coldFn"), ("Scores", "scoresCtx"),
        ("Scores", "adjustedFn"), ("Scores", "scoresFnCtx")]


def source_mutant(tmp, env, alter):
    """Theorems that fail when MachineBridge.lean is about copies of the embedded items, altered or not."""
    names = [name for name, *_ in SOURCE_MUTANTS] + [name for _, name in GLUE]
    rename = lambda t: re.sub(rf"(?<![\w.\"])({'|'.join(names)})\b", r"\1Copy", t)
    source = (ROOT / "Bridge/SourceValue.lean").read_text()
    out = ["import Bridge.Scores", "namespace Bridge.Src", "set_option maxRecDepth 100000"]
    for name, old, new, _ in SOURCE_MUTANTS:
        rust = re.search(rf'^rust_item {name} r##"(.*?)"##$', source, re.M | re.S)[1]
        need(rust.count(old) == 1, f"cannot alter {name}: {old!r}")
        out.append(f'rust_item {name}Copy r##"{rust.replace(old, new) if alter else rust}"##')
    out += ["end Bridge.Src", "namespace Bridge", "open Src", "variable {F : Type}"]
    for module, name in GLUE:
        text = (ROOT / f"Bridge/{module}.lean").read_text()
        start = text.index(f"\ndef {name} ")
        out.append(rename(text[start:text.index("\n\n", start)]))
    module = f"Items{alter}"
    (tmp / f"{module}.lean").write_text("\n".join(out) + "\nend Bridge\n")
    run("lean", "-o", tmp / f"{module}.olean", tmp / f"{module}.lean", cwd=tmp, env=env)
    text = rename((ROOT / "MachineBridge.lean").read_text())
    # Later theorems rest on these five, so the copy ends with the last one.
    text = text[:text.rindex("\n\n", 0, text.index("theorem post_plain"))]
    return lean_mutant(tmp, env, f"Source{alter}", f"import {module}\n{text}\nend\nend Bridge.Machine\n")


def failing(text, output):
    """The declarations in which Lean reported errors."""
    owner, name, start = {}, "none", None
    for n, line in enumerate(text.split("\n"), 1):
        if line.startswith("/--"):
            start = n
        if m := re.match(r"(?:theorem|def|structure|instance) (\S+)", line):
            name = m[1]
            owner.update((k, name) for k in range(start or n, n))
            start = None
        owner[n] = name
    return {owner[int(m)] for m in re.findall(r"\.lean:(\d+):\d+: error", output)}


def lean_mutant(tmp, env, tag, text):
    path = tmp / f"Altered{tag}.lean"
    path.write_text(text)
    code, output = run("lean", path, cwd=tmp, env=env, ok=False)
    return failing(text, output) if code else set()


# ---------------------------------------------------------------- Inputs

TIMES = {"dwell_time", "click_dwell_time", "home_video_continuation_secs", "home_profile_visit_secs",
         "home_future_time_5m_secs"}
HARSH = {"not_interested_score", "block_author_score", "mute_author_score", "report_score"}
WILD = [math.inf, -math.inf, math.nan, 1e308, -1e308, 5e-324, -0.0, 0.0, 1.0]


def make_pool(rng, fields, kind, n=None):
    """`rough` pools use few distinct values, so they tie. `wild` ones hold non-finite and huge numbers."""
    n = n or rng.randint(1, 6)
    lift = rng.randrange(n) if kind != "wild" and rng.random() < 0.4 else -1
    keep = {"plain": 0.6, "rough": 0.2, "wild": 0.15}[kind]
    rows = []
    for i in range(n):
        s = []
        for field in fields:
            if rng.random() > keep:
                s.append(None)
            elif kind == "wild" and rng.random() < 0.3:
                s.append(rng.choice(WILD))
            elif field in TIMES:
                s.append(rng.choice([0.1, 60.0]) if kind == "rough" else rng.uniform(0, 90))
            elif kind == "rough":
                s.append(rng.randint(0, 10) / 10)
            else:
                s.append(rng.random() * (0.004 if field in HARSH and rng.random() < 0.8 else 0.6))
        cached = rng.choice([0.25, rng.uniform(0, 3)]) if rng.random() < 0.15 else None
        bonus = rng.choice([0.0, 0.0, 0.5, rng.uniform(-0.2, 1)])
        flag = lambda p: int(rng.random() < p)
        opt = lambda x: "-" if x is None else bits(x)
        rows.append(" ".join(map(str, [
            rng.randint(1, 3), rng.choice(["-", 0, 0, 1, 1]), flag(.2), flag(.2), flag(.5), flag(.5), flag(.5),
            rng.choice(["-", 5000, 45000]), rng.randrange(n + 2) if i == lift else "-", opt(cached), bits(bonus),
            opt(rng.choice([None, rng.uniform(0, 90)])), opt(rng.choice([None, rng.uniform(-90, 90)]))]
            + [opt(x) for x in s])))
    return "\n".join([bits(rng.choice([0.75, 0.75, 1.0, 0.3]))] + rows)


def row(fields, author, network, scores, bonus=0.0, lift="-", cached=None):
    return " ".join(map(str, [author, network, 0, 0, 0, 0, 0, "-", lift, "-" if cached is None else bits(cached),
                              bits(bonus), "-", "-"] + [bits(scores[f]) if f in scores else "-" for f in fields]))


def examples(fields):
    """The three pools of MachineBridge.lean."""
    r = lambda *a, **k: row(fields, *a, **k)
    fav = "favorite_score"
    return {
        "demo.map (·.2)": [r(1, 1, {fav: 0.2, "reply_score": 0.01}), r(1, 1, {fav: 0.1, "dwell_time": 12.5}),
                           r(1, 1, {}, cached=0.3), r(2, 0, {fav: 0.3, "block_author_score": 0.01})],
        "liftPool": [r(1, 1, {fav: 0.2}, bonus=0.05), r(2, 0, {fav: 0.3, "block_author_score": 0.01}),
                     r(1, "-", {fav: 0.1}), r(3, 1, {"reply_score": 0.001}, lift=1)],
        "seam": [r(1, 0, {fav: 0.0002}), r(2, 1, {"block_author_score": 0.004}, bonus=0.1248)],
    }


def lean_pool(block, fields):
    """A pool as a Lean term, from the numbers sent to Rust."""
    out = []
    num = lambda b: f"(Float.ofBits {b})"
    opt = lambda b, g=str: "none" if b == "-" else f"(some {g(b)})"
    flag = lambda b: "true" if b == "1" else "false"
    for line in block.split("\n")[1:]:
        v = line.split(" ")
        scores = ", ".join(f"{f} := {opt(b, num)}" for f, b in zip(fields, v[13:]))
        out.append(f"{{ author_id := {v[0]}, in_network := {opt(v[1], flag)}, is_reply := {flag(v[2])}, is_retweet := "
                   f"{flag(v[3])}, is_mutual_follow_author := {flag(v[4])}, vqv_eligible := {flag(v[5])}, "
                   f"quoted_vqv_eligible := {flag(v[6])}, min_video_duration_ms := {opt(v[7])}, "
                   f"cold_start_lift_to_rank := {opt(v[8])}, weighted_score := {opt(v[9], num)}, "
                   f"author_exploration_bonus := {num(v[10])}, user_video_continuation_secs := {opt(v[11], num)}, "
                   f"future_time_5m_centered_secs := {opt(v[12], num)}, phoenix_scores := {{ {scores} }} }}")
    return "[" + ",\n  ".join(out) + "]"


# ---------------------------------------------------------------- Main

def main():
    need(len(sys.argv) == 2, "usage: MachineBridge.py UPSTREAM_ROOT")
    up = Path(sys.argv[1]).resolve()
    print(run(sys.executable, "-I", "-B", ROOT / "checks/SourceBridge.py", "--compare", up).strip())
    files = {p: (up / p).read_text() for p in
             [f"xai-value-model/{n}.rs" for n in ("lib", "proto", "inputs", "phoenix_scores", "scoring", "weights")]
             + ["vm-ranker/params.rs", "vm-ranker/scoring/value_model.rs"]}
    fields = re.findall(r"pub (\w+): Option<f64>", files["xai-value-model/phoenix_scores.rs"])
    need(len(fields) == 31, "PhoenixScores fields")
    weights = re.findall(r"^    pub (\w+): (\w+),", item(files["xai-value-model/weights.rs"],
                                                        "pub struct ValueModelWeights"), re.M)
    rng = random.Random(SEED)
    known = examples(fields)
    blocks = ["\n".join([bits(0.75)] + rows) for rows in known.values()]
    blocks += [make_pool(rng, fields, kind) for kind, n in (("plain", 160), ("rough", 80), ("wild", 80)) for _ in range(n)]
    blocks.append(make_pool(rng, fields, "plain", 40))
    special = WILD + [-1.0, 0.1, -0.3, 0.5, 2.0 ** -1022, 1 + 2.0 ** -52, -5e-324, 1.7976931348623157e308]
    pairs = [f"{bits(x)} {bits(y)}" for x in special for y in special]
    pairs += [f"{bits(rng.uniform(-3, 3))} {bits(rng.uniform(-3, 3))}" for _ in range(400)]

    with TemporaryDirectory(prefix="machine-bridge-") as folder:
        tmp = Path(folder)
        env = dict(os.environ, LEAN_PATH=str(tmp), LEAN_NUM_THREADS="2")
        with ThreadPoolExecutor(2) as pool:
            rust, lean = pool.submit(build_rust, files, fields, weights, tmp), pool.submit(build_lean, tmp, env)
            release, debug, *mutants = rust.result()
            modules = lean.result()
        (tmp / "Axioms.lean").write_text(AXIOMS)
        (tmp / "Runner.lean").write_text(RUNNER.replace("SCORES", ", ".join(f"{f} := s {i}" for i, f in enumerate(fields))))
        (tmp / "ops").write_text("\n".join(pairs) + "\n")
        (tmp / "pools").write_text("\n\n".join(blocks) + "\n\n")
        answers = [run(b, "pools", tmp / "pools").split("\n\n")[:-1] for b in (release, debug, *mutants)]
        original, checked, *changed = answers
        need(len(original) == len(blocks) and original == checked, "debug and release builds differ")

        # Kernel replay: the examples, and small random pools of every kind.
        names = [*known] + [None] * (len(blocks) - len(known))
        small = [i for i, b in enumerate(blocks) if NAN not in original[i] and original[i] != "panic"
                 and b.count("\n") <= 3 and i >= len(known)]
        chosen = [*range(len(known))] + small[:4] + [i for i in small if i >= len(blocks) - 81][:2]

        def replay(k):
            out = [REPLAY]
            for i in chosen[k::2]:
                w, s = (", ".join(l.split(" ")) for l in original[i].split("\n"))
                term = f"({names[i]})" if names[i] else lean_pool(blocks[i], fields)
                out.append(f"example := replay (Float.ofBits {blocks[i].split(chr(10))[0]}) {term}\n  [{w}] [{s}]\n"
                           "  (by evaluate) (by decide +kernel) (by decide +kernel) (by evaluate)\n")
            (tmp / f"Replay{k}.lean").write_text("\n".join(out))
            run("lean", tmp / f"Replay{k}.lean", cwd=tmp, env=env)

        shards = [list(range(k, len(blocks), 3)) for k in range(3)]

        def evaluate(k):
            (tmp / f"shard{k}").write_text("\n\n".join(blocks[i] for i in shards[k]) + "\n\n")
            return run("lean", "--run", "Runner.lean", "pools", tmp / f"shard{k}", cwd=tmp, env=env).split("\n\n")[:-1]
        text = (ROOT / "MachineBridge.lean").read_text()
        with ThreadPoolExecutor(WORKERS) as pool:
            audit = pool.submit(run, "lean", "Axioms.lean", cwd=tmp, env=env)
            parts = [pool.submit(evaluate, k) for k in range(3)]
            replays = [pool.submit(replay, k) for k in range(2)]
            ops = pool.submit(run, "lean", "--run", "Runner.lean", "ops", tmp / "ops", cwd=tmp, env=env)
            table = pool.submit(run, "lean", "--run", "Runner.lean", "weights", cwd=tmp, env=env)
            altered = [pool.submit(lean_mutant, tmp, env, i, edit(text)) for i, (_, edit, _) in enumerate(LEAN_MUTANTS)]
            source = [pool.submit(source_mutant, tmp, env, a) for a in (False, True)]

            theorems = int(re.search(r"AXIOMS (\d+)", audit.result())[1])
            written = len(re.findall(r"^theorem ", text, re.M))
            need(theorems >= written, "a theorem was not audited")
            print(f"ok    {modules} modules compile. The {written} theorems of MachineBridge.lean use only standard axioms")

            need(table.result() == run(release, "weights"), "the weights differ from rustc")
            print(f"ok    {len(weights)} fields of the weights equal those of the compiled weights_from_params")

            zero = 0
            for pair, a, b in zip(pairs, ops.result().splitlines(), run(release, "ops", tmp / "ops").splitlines(), strict=True):
                a, b = a.split(" "), b.split(" ")
                if all(unbits(x) == 0 for x in pair.split(" ")):  # Rust leaves the sign of max(0.0, -0.0) open
                    a[4:6] = b[4:6]
                    zero += 1
                need(a == b, f"f64 operations differ on {[unbits(x) for x in pair.split(' ')]}: {a} {b}")
            print(f"ok    ten f64 operations agree on {len(pairs)} pairs, except the sign of max and min of {zero} pairs of zeros")

            model = [None] * len(blocks)
            for k, part in enumerate(parts):
                for i, answer in zip(shards[k], part.result(), strict=True):
                    model[i] = answer
            stuck, met, worst, panics = 0, 0, 0, 0
            for i, (block, answer) in enumerate(zip(blocks, model)):
                if answer == "stuck":
                    # `sort_by` got a NaN beside two different scores, where Rust promises no order.
                    need(original[i] == "panic" or NAN in original[i], f"evaluator stuck without a NaN\n{block}")
                    stuck += 1
                    panics += original[i] == "panic"
                    continue
                lines = answer.split("\n")
                need("\n".join(lines[:2]) == original[i], f"pool {i} differs\n{block}\nLean\n{answer}\nRust\n{original[i]}")
                if len(lines) == 3:
                    _, good, share = lines[2].split(" ")
                    need(good == "true", f"pool {i} breaks the proved bound or order\n{block}")
                    met, worst = met + 1, max(worst, int(share))
            exact = len(blocks) - stuck
            need(stuck >= 5 and met >= 100 and sum(NAN in m for m in model) >= 5, "the pools miss a case")
            print(f"ok    {exact} of {len(blocks)} pools: the parsed Rust and the compiled Rust give the same bits. "
                  f"In the other {stuck} a NaN was ranked and the evaluator gives no result (rustc's sort panicked in {panics})")
            print(f"ok    {met} pools meet the hypotheses. Their error is at most {worst / 10000:.3f}% of the proved bound "
                  "and the order is the exact one")

            for r in replays:
                r.result()
            print(f"ok    kernel evaluation gives the bits rustc gave on {len(chosen)} pools")

            halves = run(release, "powf").splitlines()
            need(all(abs(Fraction(unbits(x)) - Fraction(1, 2 ** k)) <= Fraction(1, 2 ** 52) for k, x in enumerate(halves)),
                 "powf(0.5, k) is less accurate than assumed")
            print(f"ok    powf(0.5, k) is as accurate as assumed for {len(halves)} exponents")

            for (_, old, new), answer in zip(RUST_MUTANTS, changed, strict=True):
                need(any(a != b for a, b, m in zip(answer, original, model) if m != "stuck"), f"unnoticed in Rust: {old!r} to {new!r}")
            for (what, _, theorem), job in zip(LEAN_MUTANTS, altered):
                need(theorem in job.result(), f"unnoticed in Lean: {what}: {job.result()}")
            control, broken = (j.result() for j in source)
            need(not control, f"the unaltered copy fails: {control}")
            want = {t for *_, t in SOURCE_MUTANTS}
            need(broken == want, f"altered embedded Rust: expected errors in {want}, got {broken}")
            print(f"ok    {len(RUST_MUTANTS)} changes to the Rust change the bits, {len(SOURCE_MUTANTS)} to the embedded text "
                  f"and {len(LEAN_MUTANTS)} to the model or bounds break the proof")


if __name__ == "__main__":
    main()
