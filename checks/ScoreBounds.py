#!/usr/bin/env python3
"""Check ScoreBounds.lean and compare it with the pinned Rust value model.

    python3 -B checks/ScoreBounds.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every cited upstream file has the pinned digest, and each cited line still
   holds the code that the model transcribes.
2. ScoreBounds.lean compiles without warnings. Every theorem uses only Lean's
   standard axioms.
3. The original value-model crate and the f64 reading of Scoring.lean return
   the same bits on synthetic pools in six settings: published, with a bonus,
   with class factors, multipliers before the offset, multiplicative, and both.
   Compared: centred session time, weighted score, final score, f32 score and
   order.
4. On every pool that meets the conditions of the theorems, the distance from
   the exact scores stays below the proved bound and the order is the exact one.
5. Some Rust results are replayed in Lean's kernel, without native Float code.
6. The three counterexamples are reproduced by the original Rust.
7. The accuracy assumed of powf holds here for every exponent the theorems use.

The six files of xai-value-model are compiled unmodified. weights_from_params
and the selector sort are cut out of their files unmodified. Hash maps, message
types and the parameter reader are stand-ins. Agreement on samples is evidence
about the transcription and this platform. It is not a proof of equivalence.
Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import random
import re
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
POOLS = 60          # per setting
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DIGESTS = {
    "xai-value-model/lib.rs": "6057d83884f1f06586f486760ba155533ce729effe90acb30a1c9141b612343e",
    "xai-value-model/proto.rs": "d5179fa8505681c8b89566b698b7283e794e76c94d1238b264f065d8a71eb44f",
    "xai-value-model/inputs.rs": "22640a6ce87036cb5eabf047cbc36de774f8eaa840734419c7b36fc459e74cda",
    "xai-value-model/phoenix_scores.rs": "1476bcf38e079c1390836faad21589e944918691ba85bb465e5aa48e4f40a39c",
    "xai-value-model/scoring.rs": "00c77739a46deef8c9c1622025184a4bf21c5c015c6f535ceadeba0c482222f1",
    "xai-value-model/weights.rs": "cb6f6f30dae7c91d12abe9b0493da6edb51bb19d48f68a590b187a8f98431a26",
    "vm-ranker/params.rs": "1938e54e07657731279ddc3c761bd4e0a7be3a47669b36e9337a3b00cd0b2443",
    "vm-ranker/scoring/value_model.rs": "acc1c80fca0b23b57aae5a3f593e1be93d3efd7c8812d93b96f0e72041d7af0e",
    "candidate-pipeline/selector.rs": "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "home-mixer/scored_posts_server.rs": "4a1effa9f8733d9874dcf9123d3a577335663027a76e0af53247d476f6be7f56",
}
CITED = [
    ("vm-ranker/scoring/value_model.rs", 264, "if weights.future_time_5m != 0.0 {"),
    ("vm-ranker/scoring/value_model.rs", 265, "set_future_time_5m_centered_secs(&mut inputs);"),
    ("vm-ranker/scoring/value_model.rs", 267, "if weights.user_video_continuation != 0.0 {"),
    ("vm-ranker/scoring/value_model.rs", 274, "compute_value_scores(&weights, &ctx, &inputs)"),
    ("vm-ranker/scoring/value_model.rs", 365, "if bonus.is_finite() { bonus } else { 0.0 }"),
    ("xai-value-model/scoring.rs", 306, "sum / f64::from(count)"),
    ("home-mixer/scored_posts_server.rs", 119, "candidate.score.unwrap_or(0.0) as f32"),
]

# Name, Lean weights, exact weights, certificate, has a bonus.
SETTINGS = [
    ("published", "published", "Scoring.defaults", "publishedCert", False),
    ("bonus", "published", "Scoring.defaults", "bonusCert", True),
    ("class factors", "published", "Scoring.defaults", "classCert", False),
    ("pre-offset", "preF", "preR", "preCert", True),
    ("multiplicative", "multF", "multR", "multCert", False),
    ("multiplicative and pre-offset", "multPreF", "multPreR", "multPreCert", True),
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


# ---------------------------------------------------------------- Rust

RUST = r"""
#![allow(dead_code, unused)]
use xai_value_model::*;
use xai_vm_ranker_proto as pb;
use std::hint::black_box;

trait Param { type T; fn read(p: &Params) -> Self::T; }
struct Params { pre: bool, mult: bool }
impl Params { fn get<P: Param>(&self, _: P) -> P::T { P::read(self) } }
PARAMS
WEIGHTS_FROM_PARAMS

trait Selector<C> { fn score(&self, candidate: &C) -> f64; SELECTOR_SORT }
struct ByScore;
impl Selector<(usize, f64)> for ByScore { fn score(&self, c: &(usize, f64)) -> f64 { c.1 } }

fn f(s: &str) -> f64 { f64::from_bits(s.parse().unwrap()) }
fn o<T>(s: &str, g: impl Fn(&str) -> T) -> Option<T> { (s != "-").then(|| g(s)) }
fn show(x: Option<f64>) -> String { x.map_or("-".into(), |x| x.to_bits().to_string()) }

fn main() {
    if std::env::args().nth(1).as_deref() == Some("powf") {
        for k in 0..4096u32 { println!("{}", black_box(0.5f64).powf(black_box(f64::from(k))).to_bits()); }
        for i in 0..20000u32 {
            let x = 0.01 + f64::from(i) * 5.05e-5;
            println!("{} {}", x.to_bits(), black_box(x).powf(black_box(-1.0)).to_bits());
        }
        return;
    }
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for block in text.split_terminator("\n\n") {
        let mut lines = block.lines();
        let head: Vec<&str> = lines.next().unwrap().split(' ').collect();
        let setting: usize = head[0].parse().unwrap();
        let weights = weights_from_params(&Params { pre: setting == 3 || setting == 5, mult: setting >= 4 }, 7);
        let split = setting == 2;
        let ctx = QueryScoringContext { effective_oon_weight: f(head[1]),
            oon_factors: if split { ClassFactors::new(0.5, 1.0) } else { None },
            in_network_factors: if split { ClassFactors::new(1.0, 0.5) } else { None } };
        let mut inputs: Vec<CandidateScoringInputs> = vec![];
        for line in lines {
            let v: Vec<&str> = line.split(' ').collect();
            let s: Vec<Option<f64>> = v[9..].iter().map(|s| o(s, f)).collect();
            let c = pb::RankCandidate { author_id: v[0].parse().unwrap(), in_network: v[1] == "1",
                is_reply: v[2] == "1", is_retweet: v[3] == "1", is_mutual_follow_author: v[4] == "1",
                cold_start_lift_to_rank: o(v[5], |s| s.parse().unwrap()),
                min_video_duration_ms: o(v[6], |s| s.parse().unwrap()), weighted_score: o(v[7], f),
                phoenix_scores: Some(pb::PhoenixScores { SCORES ..Default::default() }) };
            let mut i = CandidateScoringInputs::from_rank_candidate(&c, weights.min_video_duration_ms);
            i.author_exploration_bonus = f(v[8]);
            inputs.push(i);
        }
        if weights.future_time_5m != 0.0 { set_future_time_5m_centered_secs(&mut inputs); }
        if weights.user_video_continuation != 0.0 { set_user_video_continuation(&mut inputs); }
        let r = compute_value_scores(&weights, &ctx, &inputs);
        for i in 0..inputs.len() {
            println!("{} {} {} {}", show(inputs[i].future_time_5m_centered_secs), r.weighted[i].to_bits(),
                r.scores[i].to_bits(), (r.scores[i] as f32).to_bits());
        }
        let order = ByScore.sort(r.scores.iter().copied().enumerate().collect::<Vec<_>>());
        println!("{}\n", order.iter().map(|c| c.0.to_string()).collect::<Vec<_>>().join(" "));
    }
}
"""


def build_rust(files, fields, tmp):
    crate = tmp / "value-model"
    crate.mkdir()
    for path, text in files.items():
        if path.startswith("xai-value-model/"):
            (crate / Path(path).name).write_text(text)
    found = re.findall(r'param!\(\s*(\w+),\s*(\w+),\s*"[^"]+",\s*([^)]*?),?\s*\)', files["vm-ranker/params.rs"])
    code = item(files["vm-ranker/scoring/value_model.rs"], "pub fn weights_from_params")
    used = set(re.findall(r"\.get\((\w+)\)", code))
    # The only overrides: the two mode switches, the exponent and the bias.
    special = {"MultiplierPreOffset": "p.pre", "NotDwelledPowerExponent": "if p.mult { -1.0 } else { %s }",
               "MultiplicativeVmEngageBias": "if p.mult { 0.5 } else { %s }",
               "ValueModelMode": 'if p.mult { "multiplicative".to_string() } else { %s.to_string() }'}
    lines = []
    for name, kind, value in found:
        if name in used:
            body = special.get(name, "%s.to_string()" if kind == "String" else "%s")
            lines.append(f"struct {name}; impl Param for {name} {{ type T = {kind}; fn read(p: &Params) -> {kind} "
                         f"{{ {body % value if '%s' in body else body} }} }}")
    need(len(lines) == len(used), "a weight parameter is missing from params.rs")
    scores = " ".join(f"pub {f}: Option<f64>," for f in fields)
    sources = {
        "rustc_hash": "pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;",
        "md5": "pub fn compute<T>(_: T) -> [u8; 16] { unreachable!() }",
        "xai_vm_ranker_proto": "#[derive(Clone, Debug, Default)] pub struct PhoenixScores { " + scores +
            " pub continuous_values: std::collections::HashMap<String, f64> }\n"
            "#[derive(Clone, Default)] pub struct RankCandidate { pub author_id: u64, pub in_network: bool, "
            "pub is_reply: bool, pub is_retweet: bool, pub is_mutual_follow_author: bool, "
            "pub cold_start_lift_to_rank: Option<u32>, pub min_video_duration_ms: Option<i32>, "
            "pub weighted_score: Option<f64>, pub phoenix_scores: Option<PhoenixScores> }",
        "main": RUST.replace("PARAMS\nWEIGHTS_FROM_PARAMS", "\n".join(lines) + "\n" + code)
            .replace("SELECTOR_SORT", item(files["candidate-pipeline/selector.rs"], "fn sort"))
            .replace("SCORES", " ".join(f"{f}: s[{i}]," for i, f in enumerate(fields))),
    }
    for name, text in sources.items():
        (tmp / f"{name}.rs").write_text(text)
    lib = ["rustc", "--edition=2024", "-Awarnings", "-O", "-L", tmp, "--out-dir", tmp, "--crate-type=rlib"]
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda n: run(*lib, f"--crate-name={n}", tmp / f"{n}.rs"),
                      ["rustc_hash", "md5", "xai_vm_ranker_proto"]))
    ext = [a for n in ("rustc_hash", "md5", "xai_vm_ranker_proto") for a in ("--extern", f"{n}={tmp}/lib{n}.rlib")]
    run(*lib, *ext, "--crate-name=xai_value_model", crate / "lib.rs")
    out = []
    for name, flags in (("release", ["-O"]), ("debug", ["-Cdebug-assertions=on"])):
        run("rustc", "--edition=2024", "-Awarnings", *flags, "-L", tmp, *ext, "--extern",
            f"xai_value_model={tmp}/libxai_value_model.rlib", "-o", tmp / name, tmp / "main.rs")
        out.append(tmp / name)
    return out


# ---------------------------------------------------------------- Lean

RUNNER = r"""
import ScoreBounds
open ForYou ForYou.Numerics ForYou.ScoreBounds

def flt (s : String) : Float := Float.ofBits s.toNat!.toUInt64
def opt {α : Type} (g : String → α) (s : String) : Option α := if s == "-" then none else some (g s)
def show' (x : Option Float) : String := match x with | none => "-" | some x => toString x.toBits

def candidate (v : Array String) : Scoring.RankCand Float :=
  let s := fun i => opt flt v[9 + i]!
  { author_id := v[0]!.toNat!, in_network := v[1]! == "1", is_reply := v[2]! == "1", is_retweet := v[3]! == "1"
    is_mutual_follow_author := v[4]! == "1", cold_start_lift_to_rank := opt String.toNat! v[5]!
    min_video_duration_ms := opt (fun s => (s.toNat! : Int)) v[6]!, weighted_score := opt flt v[7]!
    phoenix_scores := some { SCORES } }

def settings : Array (Scoring.Weights Float × Scoring.Weights Rat × Cert) := #[SETTINGS]

/-- |x| / bound, as a Float for the report only. The comparisons below are exact. -/
def ratio (x y : Rat) : Float :=
  let q := x / y * 1000000
  (q.floor.toNat).toFloat / 1000000

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args[0]!
  for block in text.splitOn "\n\n" do
    let lines := (block.splitOn "\n").filter (· ≠ "")
    match lines with
    | [] => pure ()
    | head :: rest =>
      let h := (head.splitOn " ").toArray
      let i := h[0]!.toNat!
      let (wF, w, C) := settings.getD i (published, Scoring.defaults, publishedCert)
      let rows := rest.map fun l => (l.splitOn " ").toArray
      let cs := rows.map candidate
      let table := rows.map fun v => (v[0]!.toNat!, flt v[8]!)
      let rule := fun a => (table.lookup a).getD 0
      let xF : Scoring.Ctx Float := { (if i == 2 then splitF else {}) with effective_oon_weight := flt h[1]! }
      let x : Scoring.Ctx Rat := { (if i == 2 then splitR else {}) with effective_oon_weight := val (flt h[1]!) }
      let rules := if i % 2 == 1 then some rule else none
      let inF := Scoring.vmInputs wF false rules cs
      let r := Scoring.valueScores Scoring.floatLibm wF xF inF
      for (c, a, b) in inF.zip (r.weighted.zip r.scores) do
        IO.println s!"{show' c.future_time_5m_centered_secs} {a.toBits} {b.toBits} {(toF32 b).toBits}"
      IO.println (String.intercalate " " ((ranking r.scores).map toString))
      let inR := exactInputs w false rules cs
      let q := Scoring.valueScores modelR w x inR
      let far := (r.scores.zip q.scores).foldl (fun e (a, b) => max e (ab (val a - b))) 0
      let ok := poolCheck C modelR w x inR
      let sep := apartCheck (2 * C.out.err) (settled modelR w x inR)
      IO.println s!"{ok} {sep} {decide (far ≤ C.out.err)} {ranking r.scores == ranking q.scores} {ratio far C.out.err}"
      IO.println ""
"""


def build_lean(tmp, env):
    text = (ROOT / "ScoreBounds.lean").read_text()
    need(not re.search(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b|^\s*axiom\b", text, re.M),
         "ScoreBounds.lean uses a construct this check forbids")

    def build(name):
        (tmp / f"{name}.lean").write_text((ROOT / f"{name}.lean").read_text())
        run("lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean", cwd=tmp, env=env)
    build("Ranking")
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(build, ["Numerics", "Scoring"]))
    build("ScoreBounds")
    names, space = [], []
    for line in text.splitlines():
        if m := re.match(r"namespace (\S+)", line):
            space = [m[1]]
        elif m := re.match(r"theorem ([\w.']+)", line):
            names.append(f"{space[0]}.{m[1]}")
    (tmp / "Audit.lean").write_text("import ScoreBounds\n" + "".join(f"#print axioms {n}\n" for n in names))
    out = run("lean", "Audit.lean", cwd=tmp, env=env)
    used = {a.strip() for g in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in g.split(",")}
    need(used <= AXIOMS and out.count("'ForYou.ScoreBounds.") == len(names) > 150, out[-2000:])
    print(f"proofs: {len(names)} theorems, no warnings, axioms {sorted(used)}")


# ---------------------------------------------------------------- Inputs

def make_pool(rng, setting, fields, rough):
    """`rough` pools use few distinct values, so ties and near-ties are common."""
    n = rng.randint(1, 5 if rough else 9)
    bonus = SETTINGS[setting][4]
    by_author = {a: rng.choice([0.0, 0.0, rng.uniform(-0.2, 1)]) if bonus else 0.0 for a in range(1, 5)}
    lift = rng.randrange(n) if rng.random() < 0.4 else -1
    times = {"dwell_time", "click_dwell_time", "home_video_continuation_secs", "home_profile_visit_secs",
             "home_future_time_5m_secs"}
    harsh = {"not_interested_score", "block_author_score", "mute_author_score", "report_score"}
    rows = []
    for i in range(n):
        negative = rng.random() < 0.3
        s = []
        for field in fields:
            if rng.random() < (0.7 if rough else 0.35):
                s.append(None)
            elif field in times:
                s.append(rng.choice([0.1, 60.0, 3600.0]) if rough else rng.uniform(0, 3600 if rng.random() < 0.2 else 90))
            elif rough:
                s.append(rng.randint(0, 100) / 100)
            elif field in harsh:
                s.append(rng.random() * (0.5 if negative else 0.004))
            else:
                s.append(rng.random() ** 3 * (0.05 if negative else 1))
        author = rng.randint(1, 4)
        cached = rng.uniform(0, 3) if setting < 4 and rng.random() < 0.15 else None
        row = [author, rng.randint(0, 1), int(rng.random() < 0.2), int(rng.random() < 0.2), rng.randint(0, 1),
               rng.randrange(n + 1) if i == lift else "-", rng.choice(["-", 5000, 45000]),
               "-" if cached is None else bits(cached), bits(by_author[author])]
        rows.append(" ".join(map(str, row + ["-" if x is None else bits(x) for x in s])))
    return "\n".join([f"{setting} {bits(0.75)}"] + rows)


def witness(setting, oon, posts, fields):
    rows = []
    for author, inside, bonus, scores in posts:
        need(set(scores) <= set(fields), "unknown prediction name")
        rows.append(" ".join(map(str, [author, inside, 0, 0, 0, "-", "-", "-", bits(bonus)] +
                                 [bits(scores[f]) if f in scores else "-" for f in fields])))
    return "\n".join([f"{setting} {bits(oon)}"] + rows)


def replay(tag, blocks, answers, fields, tmp, env):
    """Ask the kernel for the bits that Rust returned."""
    out = ["import ScoreBounds", "open ForYou ForYou.Numerics ForYou.ScoreBounds", "set_option maxHeartbeats 1000000"]
    number = lambda b: f"(Float.ofBits {b})"
    for i, (block, answer) in enumerate(zip(blocks, answers)):
        head, *rows = [line.split(" ") for line in block.split("\n")]
        setting = int(head[0])
        cs = []
        for v in rows:
            given = ", ".join(f"{f} := some {number(b)}" for f, b in zip(fields, v[9:]) if b != "-")
            flags = [f"{n} := {str(b == '1').lower()}" for n, b in
                     zip(["in_network", "is_reply", "is_retweet", "is_mutual_follow_author"], v[1:5])]
            rest = [f"{n} := some {number(b) if n == 'weighted_score' else b}" for n, b in
                    zip(["cold_start_lift_to_rank", "min_video_duration_ms", "weighted_score"], v[5:8]) if b != "-"]
            cs.append("{ " + ", ".join([f"author_id := {v[0]}"] + flags + rest + [f"phoenix_scores := some {{ {given} }}"]) + " }")
        rule = "0"
        for v in rows:
            rule = f"if a = {v[0]} then {number(v[8])} else {rule}"
        ctx = f"{{ (if {setting} = 2 then splitF else {{}}) with effective_oon_weight := {number(head[1])} }}"
        rules = f"(some fun a => {rule})" if setting % 2 else "none"
        want = ", ".join(line.split(" ")[2] for line in answer.split("\n")[:-1])
        w = SETTINGS[setting][1]
        out.append(f"example : ((Scoring.valueScores modelF {w} {ctx} (Scoring.vmInputs {w} false {rules}\n  ["
                   + ",\n   ".join(cs) + f"])).scores.map Float.toBits) = [{want}] := by evaluate")
    path = tmp / f"Replay{tag}.lean"
    path.write_text("\n".join(out) + "\n")
    run("lean", path.name, cwd=tmp, env=env)


# ---------------------------------------------------------------- Main

def main():
    need(len(sys.argv) == 2, "usage: ScoreBounds.py UPSTREAM_ROOT")
    files = load(Path(sys.argv[1]).resolve())
    fields = re.findall(r"pub (\w+): Option<f64>", files["xai-value-model/phoenix_scores.rs"])
    need(len(fields) == 31, "PhoenixScores fields")
    rng = random.Random(SEED)
    with TemporaryDirectory(prefix="score-bounds-") as name:
        tmp = Path(name)
        env = dict(os.environ, LEAN_PATH=str(tmp))
        with ThreadPoolExecutor(2) as pool:
            rust, lean = pool.submit(build_rust, files, fields, tmp), pool.submit(build_lean, tmp, env)
            binaries = rust.result()
            lean.result()

        def rust_answers(binary, blocks):
            path = tmp / f"pools-{binary.name}"
            path.write_text("\n\n".join(blocks) + "\n\n")
            return run(binary, path).split("\n\n")[:-1]

        # Pools
        blocks = [make_pool(rng, s, fields, i % 4 == 3) for s in range(6) for i in range(POOLS)]
        release, debug = (rust_answers(b, blocks) for b in binaries)
        need(release == debug, "debug and release builds differ")
        names = ", ".join(f"{f} := s {i}" for i, f in enumerate(fields))
        (tmp / "Runner.lean").write_text(RUNNER.replace("SCORES", names).replace(
            "SETTINGS", ", ".join(f"({f}, {r}, {c})" for _, f, r, c, _ in SETTINGS)))
        workers = 4
        shards = [list(range(k, len(blocks), workers)) for k in range(workers)]

        def lean_shard(k):
            path = tmp / f"shard{k}"
            path.write_text("\n\n".join(blocks[i] for i in shards[k]) + "\n\n")
            return run("lean", "--run", "Runner.lean", path, cwd=tmp, env=env).split("\n\n")[:-1]

        # Small pools whose powers of 0.5 and reciprocals the kernel model covers, and the counterexamples.
        seam = [(1, 0, 0.0, {"favorite_score": 0.0002})] + \
            [(a, 1, 0.0, {"home_future_time_5m_secs": 0.1}) for a in (2, 3, 4)]
        cancel = [(1, 0, 0.0, {"favorite_score": 0.0002}), (2, 1, 0.1248, {"block_author_score": 0.004})]
        tiny = [(1, 1, 0.0, {"report_score": 1e-17})]
        cases = [witness(0, 0.75, seam, fields), witness(1, 0.75, cancel, fields),
                 witness(0, 1.0, tiny, fields), witness(3, 1.0, tiny, fields)]
        known = rust_answers(binaries[0], cases)
        small = [i for s in range(6) for i in
                 [j for j in range(s * POOLS, (s + 1) * POOLS) if 2 <= blocks[j].count("\n") <= 5][:4]]
        jobs = [([blocks[i] for i in small[k::3]], [release[i] for i in small[k::3]]) for k in range(3)]
        jobs.append((cases, known))
        with ThreadPoolExecutor(4) as pool:
            replays = [pool.submit(replay, k, a, b, fields, tmp, env) for k, (a, b) in enumerate(jobs)]
            parts = list(pool.map(lean_shard, range(workers)))
            for r in replays:
                r.result()

        model = [None] * len(blocks)
        for k, part in enumerate(parts):
            need(len(part) == len(shards[k]), "Lean returned too few pools")
            for i, text in zip(shards[k], part):
                model[i] = text.rsplit("\n", 1)
        posts = 0
        for i, block in enumerate(blocks):
            need(model[i][0] == release[i], f"pool {i} differs\n{block}\nLean\n{model[i][0]}\nRust\n{release[i]}")
            posts += block.count("\n")
        print(f"value model: {posts} posts in {len(blocks)} pools. Centred time, weighted score, final score, f32 score "
              "and order have the same bits in Lean and in debug and release Rust")
        for s, (label, *_) in enumerate(SETTINGS):
            rows = [model[i][1].split(" ") for i in range(s * POOLS, (s + 1) * POOLS)]
            met = [r for r in rows if r[0] == "true"]
            apart = [r for r in met if r[1] == "true"]
            need(all(r[2] == "true" for r in met), f"{label}: error above the proved bound")
            need(all(r[3] == "true" for r in apart), f"{label}: order differs although the conditions hold")
            need(len(apart) >= POOLS // 4, f"{label}: the conditions almost never hold")
            print(f"  {label}: {len(met)} of {len(rows)} pools meet the error conditions, {len(apart)} also the order "
                  f"condition. Largest error is {100 * max(float(r[4]) for r in met):.3f}% of the bound")
        print(f"kernel replay: {len(small)} random pools and {len(cases)} counterexample pools give the bits Rust gave")

        # Counterexamples
        order = [a.split("\n")[-1] for a in known]
        need(order[0] == "0 1 2 3" and order[1] == "1 0", f"counterexample order {order}")
        need([a.split(" ")[0] for a in known[0].split("\n")[1:4]] == [str(bits(0.1 - (0.1 + 0.1 + 0.1) / 3))] * 3 and
             0.1 - (0.1 + 0.1 + 0.1) / 3 < 0, "the centred time is not negative")
        plain, early = (unbits(int(a.split(" ")[2])) for a in known[2:])
        need(early - plain > 1e-4, "pre_offset_jump")
        print(f"counterexamples reproduced in Rust: centering_seam_flip, bonus_seam_flip, pre_offset_jump "
              f"({plain!r} becomes {early!r})")

        # powf
        lines = run(binaries[0], "powf").splitlines()
        halves, inverse = lines[:4096], lines[4096:]
        need(all(abs(Fraction(unbits(int(b))) - Fraction(1, 2**k)) <= Fraction(1, 2**52) for k, b in enumerate(halves)),
             "powf(0.5, k)")
        for line in inverse:
            x, y = (Fraction(unbits(int(b))) for b in line.split(" "))
            need(abs(y - 1 / x) <= Fraction(1, 2**40), f"powf({float(x)}, -1)")
        print(f"powf: 0.5^k for {len(halves)} exponents and x^-1 for {len(inverse)} bases are within the assumed error")
    print("ok")


if __name__ == "__main__":
    main()
