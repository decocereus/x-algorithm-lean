#!/usr/bin/env python3
"""Compare the value model of two X releases, in compiled Rust and in Lean.

    python3 -B ReleaseComparison/Score/check.py OLD_ROOT NEW_ROOT

OLD_ROOT is a clean copy of xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122 and NEW_ROOT
one at 7e15606a396122627075f34345461fa9090c8ac2, without build output or a changed file.
Needs lean 4.37.1, leanchecker and rustc 1.97.1 on PATH, plus the Python standard library.

source    Both folders have the pinned git trees. Without its tests, the value model of the newer release is
          the older text plus the listed additions. No other file of the release names the new fields.
defaults  weights_from_params (VM ranker) and weights_for (Home Mixer) run at the declared defaults of both
          releases. The shared weights are equal and the six new ones are 0.0. A switch then sets each new
          weight, which reaches the VM ranker only.
releases  The original crate of each release runs on the same synthetic pools. With zero weights the bits
          must agree. With nonzero weights they must not.
edits     Three altered copies of the newer Rust. Compare the finite guard edit with the old release at zero weights and the others with the unedited new release.
proofs    DormantTerms.lean compiles without warnings, uses only Lean's standard axioms and passes
          leanchecker. Two altered copies must not compile.
lean      The definitions of DormantTerms.lean give the bits of each release's Rust.

A failed part does not stop the others. Any failure gives exit code 1.

Stand-ins: rustc_hash (std's HashMap), md5 (written here, checked against hashlib), the parameter reader and
the `param!` macro. `proto.rs` is left out, because its message crate is not published. All inputs are made
up. Agreement on samples is evidence that the Lean definitions follow the Rust, not a proof of it.
Every NaN is printed as `nan`, so "equal bits" does not cover the sign or payload of a NaN.
"""
from hashlib import md5, sha1, sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import difflib
import math
import os
import random
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = "DormantTerms.lean"
MODULE = "ReleaseComparison.Score.DormantTerms"
SEED = 20261223
TREES = {"old": "a14ba98a66f681c9389af3d1bf82cb2867f2e428", "new": "bc29b3de24756d1635671db4364163d3b4ead311"}
CRATE = "xai-value-model/"
VM, HOME = "vm-ranker/scoring/value_model.rs", "home-mixer/scorers/value_model.rs"
VM_PARAMS, HOME_PARAMS = "vm-ranker/params.rs", "home-mixer/params/param.rs"
HEADS = ["favorite", "dwell", "large_dwell", "large_favorite", "retweet", "favorite_or_retweet"]
PREFIX = "dormant_in_network_"
MENTIONS = {CRATE + f for f in ("phoenix_scores.rs", "proto.rs", "scoring.rs", "weights.rs")} | {
    VM, HOME, VM_PARAMS, "vm-ranker/scoring/mod.rs", "home-mixer/scorers/phoenix_scorer.rs",
    "home-mixer/scorers/vm_ranker_request.rs"}
# Lines that the newer release replaces, outside tests. Everything else that differs is an addition.
REPLACED = {
    CRATE + "scoring.rs": [(") -> [(&'static str, f64); 31] {", ") -> [(&'static str, f64); 37] {")],
    CRATE + "weights.rs": [("    fn weights_mut(&mut self) -> [(&'static str, &mut f64); 31] {",
                            "    fn weights_mut(&mut self) -> [(&'static str, &mut f64); 37] {")],
    VM_PARAMS: [("// mirrored from config feature-switch defaults; last sync 2026-12-17T16:00:32Z",
                 "// mirrored from config feature-switch defaults; last sync 2026-12-22T16:00:30Z")],
    CRATE + "phoenix_scores.rs": [], VM: [], HOME: [],
}
FORBIDDEN = r"\b(sorry|admit|native_decide|unsafe|axiom|opaque|implemented_by|extern|csimp|ofReduceBool|set_option linter\S*)\b"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROBES = [-0.5, -0.0, 0.0, 0.0005, 0.001, 0.25]
MINUS, PLUS = str(1 << 63), "0"

RUST_EDITS = [
    ("the network condition is gone", "scoring.rs",
     "    if candidate.in_network != Some(true) {\n        return 0.0;\n    }\n    let term = apply(score, weight);",
     "    let term = apply(score, weight);", "nonzero"),
    ("the finite check is gone", "scoring.rs",
     "    let term = apply(score, weight);\n    if term.is_finite() { term } else { 0.0 }", "    apply(score, weight)", "zero"),
    ("one weight is missing from the divisor", "weights.rs",
     "            + self.dormant_in_network_retweet\n", "", "nonzero"),
]
LEAN_EDITS = [
    ("a declared weight is not zero", "def declared : Dormant := {}", "def declared : Dormant := { retweet := 0.1 }"),
    ("the finite check is gone",
     "  else if (applyW score weight).isFinite then applyW score weight else 0.0\n\n/-- The six entries",
     "  else applyW score weight\n\n/-- The six entries"),
]


class Failure(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Failure(message)


def run(*args, env=None, ok=True, timeout=1500):
    p = subprocess.run([str(a) for a in args], env={**os.environ, **(env or {})}, text=True,
                       stdin=subprocess.DEVNULL, capture_output=True, timeout=timeout)
    if ok:
        need(p.returncode == 0, f"{args[0]} {args[-1]}\n{p.stdout[-6000:]}{p.stderr[-6000:]}")
        return p.stdout
    return p.returncode, p.stdout + p.stderr


def bits(x):
    return str(struct.unpack(">Q", struct.pack(">d", x))[0])


def unbits(s):
    return math.nan if s == "nan" else struct.unpack(">d", struct.pack(">Q", int(s)))[0]


def once(text, old, new):
    need(text.count(old) == 1, f"{text.count(old)} places for {old!r}")
    return text.replace(old, new)


# ---------------------------------------------------------------- source text

def git_tree(root):
    """The git object ID of a folder, computed without git."""
    def digest(kind, body):
        return sha1(kind + b" %d\0" % len(body) + body).digest()

    def tree(path, top=False):
        rows = []
        for e in os.scandir(path):
            if top and e.name == ".git":
                continue
            if e.is_symlink():
                rows.append((e.name, b"120000", digest(b"blob", os.readlink(e.path).encode())))
            elif e.is_dir():
                rows.append((e.name + "/", b"40000", tree(e.path)))
            else:
                mode = b"100755" if e.stat().st_mode & 0o100 else b"100644"
                rows.append((e.name, mode, digest(b"blob", Path(e.path).read_bytes())))
        rows.sort(key=lambda r: r[0].encode())
        return digest(b"tree", b"".join(m + b" " + n.rstrip("/").encode() + b"\0" + h for n, m, h in rows))
    return tree(root, True).hex()


def shipped(root, path):
    """A file without its test module, which is last."""
    return (root / path).read_text().split("#[cfg(test)]")[0]


def additions(path, old, new):
    """Line count of what `new` adds to `old`. Fails if anything else differs."""
    a, b, added, replaced = old.splitlines(), new.splitlines(), 0, []
    for tag, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal":
            continue
        if tag == "insert":
            need("dormant" in "\n".join(b[k:l]).lower(), f"{path} adds unrelated text:\n" + "\n".join(b[k:l]))
            added += l - k
        else:
            need(j - i == 1 and l - k == 1, f"{path} changes more than one line at {i + 1}")
            replaced.append((a[i], b[k]))
    need(replaced == REPLACED[path], f"{path} replaces other lines: {replaced}")
    return added


def check_source(old, new):
    for name, root in (("old", old), ("new", new)):
        found = git_tree(root)
        need(found == TREES[name], f"{name}: git tree {found}, expected {TREES[name]}")
    for path in ("inputs.rs", "lib.rs"):
        need((old / CRATE / path).read_bytes() == (new / CRATE / path).read_bytes(), f"{path} differs")
    need(shipped(old, "vm-ranker/scoring/mod.rs") == shipped(new, "vm-ranker/scoring/mod.rs"), "vm-ranker/scoring/mod.rs differs")
    counts = {p: additions(p, shipped(old, p), shipped(new, p)) for p in REPLACED}
    named = {str(p.relative_to(new)) for p in new.rglob("*") if p.is_file() and not p.is_symlink()
             and re.search(rb"(?i)dormant_?in_?network", p.read_bytes())}
    need(named == MENTIONS, f"files that name the new fields: {sorted(named ^ MENTIONS)}")
    print("  both git trees match. Added lines outside tests: " + ", ".join(f"{p} {n}" for p, n in counts.items()))


# ---------------------------------------------------------------- fields

def fields(text, struct_name):
    body = re.search(r"pub struct " + struct_name + r" \{(.*?)\n\}", text, re.S)[1]
    return re.findall(r"pub (\w+): ([\w<>]+),", body)


def lean_fields(struct_name):
    text = (HERE / LEAN).read_text()
    body = re.search(r"^structure " + struct_name + r" where\n(.*?)\n\n", text, re.S | re.M)[1]
    return re.findall(r"^  (\w+) : (.+?) := ", body, re.M)


LEAN_TYPE = {"f64": "Float", "bool": "Bool", "i32": "Int", "u32": "Nat", "u64": "Nat", "PhoenixScores": "Scores"}


def as_lean(kind):
    return "Option " + LEAN_TYPE[kind[7:-1]] if kind.startswith("Option<") else LEAN_TYPE[kind]


def read_fields(old, new):
    """The Rust structs of both releases, checked against each other and against Lean."""
    w, w2 = (fields((r / CRATE / "weights.rs").read_text(), "ValueModelWeights") for r in (old, new))
    s, s2 = (fields((r / CRATE / "phoenix_scores.rs").read_text(), "PhoenixScores") for r in (old, new))
    c = fields((old / CRATE / "inputs.rs").read_text(), "CandidateScoringInputs")
    need([f for f in w2 if f not in w] == [(PREFIX + h, "f64") for h in HEADS] and [f for f in w2 if f in w] == w, "weights")
    need(s2 == s + [(PREFIX + h + "_score", "Option<f64>") for h in HEADS], "predictions")
    for rust, name in ((w, "Weights"), (s, "Scores"), (c, "Cand")):
        need([(n, as_lean(t)) for n, t in rust] == lean_fields(name), f"the fields of {name} differ from Rust")
    need(lean_fields("Dormant") == [(h, "Float") for h in HEADS], "Dormant")
    need(lean_fields("DormantScores") == [(h, "Option Float") for h in HEADS], "DormantScores")
    need((len(w), len(s), len(c)) == (47, 31, 14), f"{len(w)} weights, {len(s)} predictions, {len(c)} inputs")
    return w, s, c[1:]


# ---------------------------------------------------------------- Rust

FX = "pub type FxHashMap<K, V> = std::collections::HashMap<K, V>;\n"
MD5 = """
pub fn compute<T: AsRef<[u8]>>(data: T) -> [u8; 16] {
    let turns = [[7, 12, 17, 22], [5, 9, 14, 20], [4, 11, 16, 23], [6, 10, 15, 21]];
    let k: Vec<u32> = (0..64).map(|i| ((i as f64 + 1.0).sin().abs() * 4294967296.0) as u32).collect();
    let mut m = data.as_ref().to_vec();
    let length = (m.len() as u64).wrapping_mul(8);
    m.push(0x80);
    while m.len() % 64 != 56 { m.push(0); }
    m.extend(length.to_le_bytes());
    let mut state = [0x67452301u32, 0xefcdab89, 0x98badcfe, 0x10325476];
    for chunk in m.chunks(64) {
        let x: Vec<u32> = chunk.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        let [mut a, mut b, mut c, mut d] = state;
        for i in 0..64usize {
            let (f, g) = match i / 16 {
                0 => ((b & c) | (!b & d), i),
                1 => ((d & b) | (!d & c), (5 * i + 1) % 16),
                2 => (b ^ c ^ d, (3 * i + 5) % 16),
                _ => (c ^ (b | !d), (7 * i) % 16),
            };
            let sum = f.wrapping_add(a).wrapping_add(k[i]).wrapping_add(x[g]);
            a = d;
            d = c;
            c = b;
            b = b.wrapping_add(sum.rotate_left(turns[i / 16][i % 4]));
        }
        for (s, v) in state.iter_mut().zip([a, b, c, d]) { *s = s.wrapping_add(v); }
    }
    let mut out = [0u8; 16];
    for (i, v) in state.iter().enumerate() { out[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes()); }
    out
}
"""
READ = r"""
fn f(s: &str) -> f64 { f64::from_bits(s.parse().unwrap()) }
fn b(s: &str) -> bool { s == "1" }
fn n<T: std::str::FromStr>(s: &str) -> T { s.parse().ok().unwrap() }
fn o<T>(s: &str, g: impl Fn(&str) -> T) -> Option<T> { (s != "-").then(|| g(s)) }
fn show(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn list(v: &[f64]) -> String { v.iter().map(|x| show(*x)).collect::<Vec<_>>().join(" ") }
"""
POOLS = r"""
use std::panic::{catch_unwind, AssertUnwindSafe};
use xai_value_model::*;
READ
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut w = ValueModelWeights::default();
    let mut ctx = QueryScoringContext::default();
    let mut pool: Vec<CandidateScoringInputs> = vec![];
    for line in text.lines() {
        let v: Vec<&str> = line.split(' ').collect();
        match v[0] {
            "W" => {
                w = ValueModelWeights { WEIGHTS };
                let mut out = vec![w.offset_total_sum(), w.offset_negative_sum()];
                for x in [PROBES] { out.push(offset_score(std::hint::black_box(x), &w)); }
                for x in [PROBES] { out.push(unoffset_score(std::hint::black_box(x), &w)); }
                println!("W {}", list(&out));
            }
            "X" => ctx = QueryScoringContext {
                effective_oon_weight: f(v[1]),
                oon_factors: o(v[2], f).map(|e| ClassFactors { engagement: e, dwell_time: f(v[3]) }),
                in_network_factors: o(v[4], f).map(|e| ClassFactors { engagement: e, dwell_time: f(v[5]) }),
            },
            "C" => {
                let c = CandidateScoringInputs { INPUTS, phoenix_scores: PhoenixScores { SCORES } };
                println!("C {} {}", show(compute_weighted_score(&w, &c)), show(fuse_heads(&w, &c)));
                pool.push(c);
            }
            _ => {
                match catch_unwind(AssertUnwindSafe(|| compute_value_scores(&w, &ctx, &pool))) {
                    Ok(r) => println!("E {} {}", list(&r.weighted), list(&r.scores)),
                    Err(_) => println!("E panic"),
                }
                pool.clear();
            }
        }
    }
}
"""
DEFAULTS = r"""
use std::collections::HashMap;
use xai_value_model::{ValueModelWeights, VALUE_MODEL_MULTIPLICATIVE};
READ
pub trait Param { type T: std::str::FromStr; const KEY: &'static str; fn fallback() -> Self::T; }
macro_rules! param {
    ($n:ident, String, $k:expr, $d:expr $(,)?) => {
        pub struct $n;
        impl Param for $n { type T = String; const KEY: &'static str = $k; fn fallback() -> String { $d.to_string() } }
    };
    ($n:ident, $t:ty, $k:expr, $d:expr $(,)?) => {
        pub struct $n;
        impl Param for $n { type T = $t; const KEY: &'static str = $k; fn fallback() -> $t { $d } }
    };
}
pub struct Params(HashMap<String, String>);
impl Params {
    pub fn get<P: Param>(&self, _: P) -> P::T {
        match self.0.get(P::KEY) { Some(v) => v.parse().ok().unwrap(), None => P::fallback() }
    }
}
mod vm {
    use super::*;
VM_ITEMS
}
mod home {
    use super::*;
    pub struct ScoredPostsQuery { pub params: Params }
HOME_ITEMS
}
fn main() {
    let switches = || Params(std::env::args().skip(1).map(|a| {
        let (k, v) = a.split_once('=').unwrap();
        (k.to_string(), v.to_string())
    }).collect());
    let print = |w: ValueModelWeights| println!("{}", [SHOWN].join(" "));
    print(vm::weights_from_params(&switches(), 7));
    print(home::weights_for(&home::ScoredPostsQuery { params: switches() }));
}
"""


def convert(kind, token):
    inner = kind[7:-1] if kind.startswith("Option<") else kind
    fn = {"f64": "f", "bool": "b"}.get(inner, "n")
    return f"o({token}, {fn})" if kind.startswith("Option<") else f"{fn}({token})"


def shown(w, new):
    form = {"f64": "show(w.{})", "bool": "(w.{} as u8).to_string()", "i32": "w.{}.to_string()"}
    return ", ".join([form[t].format(n) for n, t in w] + [f"show(w.{PREFIX}{h})" for h in HEADS if new])


def item(source, marker):
    """The brace-balanced item that starts at `marker`, unmodified."""
    need(source.count(marker) == 1, marker)
    start = source.index(marker)
    depth, i = 0, source.index("{", start)
    while True:
        depth += (source[i] == "{") - (source[i] == "}")
        i += 1
        if depth == 0:
            return source[start:i]


def with_params(root, fn_file, marker, params_file):
    """A weight function with the declarations of the parameters that it reads, all unmodified."""
    body, declared = item((root / fn_file).read_text(), marker), (root / params_file).read_text()
    out = []
    for name in dict.fromkeys(re.findall(r"params\s*\.get\((\w+)\)", body)):
        found = re.findall(r"^param!\(\s*" + name + r",.*?\);", declared, re.S | re.M)
        need(len(found) == 1, f"{len(found)} declarations of {name}")
        out.append(found[0])
    return "\n".join([*out, body])


class Rust:
    """The crate of one release and the two programs that call it."""

    def __init__(self, tmp, name, root, w, s, c, edit=None):
        self.dir, self.new = tmp / name, name != "old"
        src = self.dir / "crate"
        src.mkdir(parents=True)
        for path in ("inputs.rs", "phoenix_scores.rs", "scoring.rs", "weights.rs"):
            text = (root / CRATE / path).read_text()
            (src / path).write_text(once(text, edit[2], edit[3]) if edit and edit[1] == path else text)
        exports = (root / CRATE / "lib.rs").read_text()
        (src / "lib.rs").write_text(once(exports, "mod proto;\n", ""))
        for crate, text in (("rustc_hash", FX), ("md5", MD5)):
            (self.dir / f"{crate}.rs").write_text(text)
            self.rustc(self.dir / f"{crate}.rs", crate)
        self.rustc(src / "lib.rs", "xai_value_model", "rustc_hash", "md5")
        at = [f"{n}: {convert(t, f'v[{i}]')}" for i, (n, t) in enumerate(w, 1)]
        inputs = [f"{n}: {convert(t, f'v[{i}]')}" for i, (n, t) in enumerate(c, 1)]
        scores = [f"{n}: {convert(t, f'v[{i}]')}" for i, (n, t) in enumerate(s, 1 + len(c))]
        if self.new:
            at += [f"{PREFIX}{h}: f(v[{i}])" for i, h in enumerate(HEADS, 1 + len(w))]
            scores += [f"{PREFIX}{h}_score: o(v[{i}], f)" for i, h in enumerate(HEADS, 1 + len(c) + len(s))]
        main = POOLS.replace("READ", READ).replace("WEIGHTS", ", ".join(at)).replace("INPUTS", ", ".join(inputs))
        main = main.replace("SCORES", ", ".join(scores)).replace("PROBES", ", ".join(f"{x!r}f64" for x in PROBES))
        self.program("pools", main)
        if edit is None:
            text = DEFAULTS.replace("READ", READ).replace("SHOWN", shown(w, self.new))
            text = text.replace("VM_ITEMS", with_params(root, VM, "pub fn weights_from_params(", VM_PARAMS))
            self.program("defaults", text.replace(
                "HOME_ITEMS", with_params(root, HOME, "pub(crate) fn weights_for(", HOME_PARAMS)))

    def rustc(self, path, crate, *uses):
        run("rustc", "--edition=2024", "-O", "-Awarnings", "--crate-type=rlib", f"--crate-name={crate}",
            *(f"--extern={u}={self.dir}/lib{u}.rlib" for u in uses), "--out-dir", self.dir, path)

    def program(self, name, text):
        path = self.dir / f"{name}.rs"
        path.write_text(text)
        run("rustc", "--edition=2024", "-O", "-Awarnings", "-L", self.dir, "--extern",
            f"xai_value_model={self.dir / 'libxai_value_model.rlib'}", "-o", self.dir / name, path)

    def pools(self, path):
        return run(self.dir / "pools", path).splitlines()

    def defaults(self, *switches):
        return [line.split(" ") for line in run(self.dir / "defaults", *switches).splitlines()]


# ---------------------------------------------------------------- synthetic pools

SPECIAL = [0.0, -0.0, math.nan, math.inf, -math.inf, 5e-324, 1e308, -1e308]


class Pools:
    def __init__(self, w, s, c, defaults):
        self.r, self.w, self.s, self.c = random.Random(SEED), w, s, c
        self.published = dict(zip([n for n, _ in w], defaults))
        self.lines, self.kinds = [], []

    def value(self, kind, low, high, wild):
        if kind == "bool":
            return str(self.r.randrange(2))
        if kind == "i32":
            return str(self.r.choice([0, 10000, 30000]))
        return bits(self.r.choice(SPECIAL) if self.r.random() < wild else self.r.uniform(low, high))

    def weights(self, style):
        """`published`, `zero` (all weights), or random ones."""
        if style == "published":
            return dict(self.published)
        out = {n: self.value(t, -4, 6, 0.04 if style == "wild" else 0) for n, t in self.w}
        for n in ("not_interested", "block_author", "mute_author", "report", "not_dwelled"):
            if self.r.random() < 0.8:
                out[n] = bits(-self.r.uniform(0, 60))
        out["multiplicative"] = str(int(self.r.random() < 0.5))
        out["not_dwelled_power_exponent"] = bits(self.r.choice([0.0, -0.5, 0.7]))
        out["not_dwelled_power_offset"] = bits(self.r.choice([0.01, 0.11]))
        out["author_diversity_decay"], out["author_diversity_floor"] = bits(0.5), bits(0.25)
        if style == "zero":
            out.update({n: PLUS for n, t in self.w if t == "f64"})
        return out

    def candidate(self, wild):
        r, out = self.r, {}
        for n, t in self.c:
            if t == "bool":
                out[n] = str(r.randrange(2))
        out["author_id"] = str(r.randrange(1, 4))
        out["in_network"] = r.choice(["1", "1", "0", "-"])
        out["min_video_duration_ms"] = r.choice(["-", "5000", "45000"])
        out["cold_start_lift_to_rank"] = r.choice(["-"] * 7 + ["0", "2"])
        out["weighted_score"] = bits(r.uniform(-0.01, 2)) if r.random() < 0.1 else "-"
        out["author_exploration_bonus"] = bits(r.choice([0.0, 0.0, 0.3, -0.2]))
        for n in ("user_video_continuation_secs", "future_time_5m_centered_secs"):
            out[n] = "-" if r.random() < 0.4 else self.value("f64", -5, 9, wild)
        seconds = ("dwell_time", "click_dwell_time", "home_")
        for n, _ in self.s:
            out[n] = "-" if r.random() < 0.3 else self.value("f64", 0, 20 if n.startswith(seconds) else 1, wild)
        for h in HEADS:
            out[PREFIX + h] = "-" if r.random() < 0.15 else self.value("f64", 0, 1, 0.25)
        return out

    def add(self, kind, weights, dormant, candidates, ctx=(0.75, None, None, None, None)):
        start = len(self.lines)
        self.lines.append(" ".join(["W", *(weights[n] for n, _ in self.w), *(bits(x) for x in dormant)]))
        self.lines.append(" ".join(["X", *("-" if x is None else bits(x) for x in ctx)]))
        for c in candidates:
            names = [n for n, _ in self.c] + [n for n, _ in self.s] + [PREFIX + h for h in HEADS]
            self.lines.append(" ".join(["C", *(c[n] for n in names)]))
        self.lines.append("E")
        self.kinds.append((kind, start, len(candidates)))

    def plain(self, **given):
        """A post with no prediction, apart from what is given."""
        out = {n: {"bool": "0", "f64": PLUS, "u64": "1"}.get(t, "-") for n, t in [*self.c, *self.s]}
        return {**out, **{PREFIX + h: "-" for h in HEADS}, **given}

    def bare(self, **given):
        """Rust's default weights, apart from what is given."""
        return {**{n: PLUS if t == "f64" else "0" for n, t in self.w}, **given}

    def make(self):
        r = self.r
        factors = lambda: (0.9, 1.1) if r.random() < 0.3 else (None, None)
        ctx = lambda: (r.choice([0.75, 0.5, 1.0]), *factors(), *factors())
        zeros = lambda: [r.choice([0.0, -0.0]) for _ in HEADS]
        for style, count in (("random", 240), ("wild", 120), ("zero", 30), ("published", 150)):
            for _ in range(count):
                wild = 0.05 if style == "wild" else 0
                self.add("zero", self.weights(style), zeros() if style != "published" else [0.0] * 6,
                         [self.candidate(wild) for _ in range(r.randrange(1, 7))], ctx())
        for _ in range(240):
            self.add("nonzero", self.weights(r.choice(["random", "published"])),
                     [r.choice([0.0, r.uniform(-1, 9)]) for _ in HEADS],
                     [self.candidate(0) for _ in range(r.randrange(1, 7))], ctx())
        # Each new weight alone, on a post in network, one outside and one of unknown origin.
        liked = {"favorite_score": bits(0.2)}
        for i in range(6):
            self.add("head", self.bare(favorite=bits(2.0)), [3.0 * (j == i) for j in range(6)],
                     [self.plain(in_network=n, **liked, **{PREFIX + h: bits(0.11 + 0.01 * k) for k, h in enumerate(HEADS)})
                      for n in ("1", "0", "-")])
        # The examples of DormantTerms.lean, section 6.
        flip = self.bare(favorite=bits(0.125), not_interested=bits(-1.0))
        disliked, stranger = self.plain(in_network="1", not_interested_score=bits(0.1)), self.plain(in_network="0")
        self.add("flip", flip, [1.0, 0, 0, 0, 0, 0], [disliked, stranger])
        negative = {n: bits(-1.0) for n, t in self.w if t == "f64" and not re.search(
            "^bidirectional|^author|^not_dwelled_power|^engage|^completion", n)}
        self.add("corner", self.bare(**negative, post_unexplored_include_out_of_network="1"), [0.0] * 6,
                 [self.plain(in_network="0", vqv_eligible="1", quoted_vqv_eligible="1")])
        self.add("rounding", self.bare(favorite=bits(1.0)), [1.0, 1.0, 0, 0, 0, 0],
                 [self.plain(in_network="1", favorite_score=bits(1.0), **{PREFIX + h: bits(2.0 ** -53) for h in HEADS[:2]})])
        # Multiplicative mode: a new term takes the engagement sum from negative to positive.
        self.add("crossing", {**flip, "multiplicative": "1"}, [1.0, 0, 0, 0, 0, 0],
                 [{**disliked, PREFIX + "favorite": bits(0.5)}])

    def split(self, lines):
        """Output lines by pool: the weights line, the candidate lines, the pool line."""
        out, at = [], 0
        for kind, _, count in self.kinds:
            block = [line.split(" ") for line in lines[at:at + count + 2]]
            need([b[0] for b in block] == ["W", *["C"] * count, "E"], f"{kind}: unexpected output {block[:1]}")
            out.append((kind, block[0][1:], [b[1:] for b in block[1:-1]], block[-1][1:]))
            at += count + 2
        need(at == len(lines), f"{len(lines)} lines, expected {at}")
        return out


def equal(a, b, zeros=False):
    """Equal bits. With `zeros`, 0.0 and -0.0 count as equal."""
    return len(a) == len(b) and all(x == y or zeros and {x, y} == {PLUS, MINUS} for x, y in zip(a, b))


def difference(before, after):
    """What differs between the releases beyond what the theorems allow, or None."""
    (_, w, cs, e), (_, w2, cs2, e2) = before, after
    zero = w[0] in (PLUS, MINUS)  # Only then does offset_score call max(score, 0.0).
    if not (equal(w[:1], w2[:1], True) and equal(w[1:], w2[1:], zero)):
        return f"divisor or offsets {w} {w2}"
    for (raw, fused), (raw2, fused2) in zip(cs, cs2):
        if raw != raw2 and (raw, raw2) != (MINUS, PLUS):
            return f"weighted sum {raw} {raw2}"
        if not equal([fused], [fused2], zero):
            return f"fused score {fused} {fused2}"
    return None if equal(e, e2, zero) else f"pool {e} {e2}"


# ---------------------------------------------------------------- parts

def check_defaults(old, new, w):
    before, after = old.defaults(), new.defaults()
    keys = {h: f"rust_home_mixer_{PREFIX}{h}_weight" for h in HEADS}
    for name, a, b in zip(("VM ranker", "Home Mixer"), before, after):
        need(len(a) == len(w) and b[:len(w)] == a, f"{name}: a shared default changed")
        need(b[len(w):] == [PLUS] * 6, f"{name}: the new defaults are {b[len(w):]}")
    for i, h in enumerate(HEADS):
        vm, home = new.defaults(f"{keys[h]}=2.0")
        want = list(after[0])
        want[len(w) + i] = bits(2.0)
        need(vm == want, f"{h}: the switch does not reach the VM ranker alone")
        need(home == after[1], f"{h}: the switch reaches Home Mixer")
        need(old.defaults(f"{keys[h]}=2.0") == before, f"{h}: the old release reads the switch")
    sigma = "rust_home_mixer_weight_perturbation_sigma="
    a, b = old.defaults(sigma + "0.5")[0], new.defaults(sigma + "0.5")[0]
    need(a != before[0] and b[:len(w)] == a and b[len(w):] == [PLUS] * 6, "sigma 0.5")
    signs = [md5(f":7:{PREFIX}{h}".encode()).digest()[0] & 1 for h in HEADS]
    huge = new.defaults(sigma + "1000")[0][len(w):]
    need(huge == ["nan" if up else PLUS for up in signs], f"sigma 1000: {huge}, signs {signs}")
    print("  VM ranker and Home Mixer: 47 shared weights equal, six new ones 0.0 in both\n"
          "  each switch changes one weight of the VM ranker and none of Home Mixer\n"
          f"  sigma 0.5 keeps the six at 0.0. Sigma 1000 makes {sum(signs)} of them NaN")


def check_releases(pools, before, after):
    count = {}
    moved = corners = signed = odd = panics = active = 0
    for a, b, (_, start, _) in zip(before, after, pools.kinds, strict=True):
        kind, diff = a[0], difference(a, b)
        count[kind] = count.get(kind, 0) + 1
        if kind == "zero":
            panics += a[3] == ["panic"]
        if kind in ("zero", "corner"):
            need(diff is None, f"{kind} pool: {diff}")
            changes = sum(x[0] != y[0] for x, y in zip(a[2], b[2], strict=True))
            if kind == "corner":
                corners += changes
            else:
                signed += changes
            odd += sum(x[0] == "nan" or not math.isfinite(unbits(x[0])) for x in a[2])
        if kind == "nonzero":
            enabled = any(x not in (MINUS, PLUS) for x in pools.lines[start].split()[-6:])
            need(enabled or diff is None, "a mixed pool changed with all new weights zero")
            active += enabled
            moved += diff is not None
        if kind == "corner":
            need((a[2][0][0], b[2][0][0]) == (MINUS, PLUS), f"corner: {a[2]} {b[2]}")
        if kind == "head":
            need(a[1][0] == bits(2.0) and b[1][0] == bits(5.0), f"head: divisors {a[1][0]} {b[1][0]}")
            changed = [x[0] != y[0] for x, y in zip(a[2], b[2])]
            need(changed == [True, False, False], f"head: changed sums {changed}")
        if kind == "flip":
            need([x[0] for x in a[2]] == [x[0] for x in b[2]], "flip: a weighted sum changed")
            (x, y), (x2, y2) = ([unbits(v) for v in p[3][2:]] for p in (a, b))
            need(x > y and x2 < y2, f"flip: {x} {y}, then {x2} {y2}")
            print(f"  one nonzero weight reorders two posts without a new prediction: {x:.6f} > {y:.6f}, then {x2:.6f} < {y2:.6f}")
        if kind == "rounding":
            need(a[2] == b[2] and a[2][0][0] == bits(1.0), f"rounding: {a[2]} {b[2]}")
        if kind == "crossing":
            need(unbits(a[2][0][1]) < 0.001 < unbits(b[2][0][1]), f"crossing: {a[2]} {b[2]}")
    need(count["head"] == 6 and corners and odd, f"{count}, {corners} corners, {odd} sums not finite")
    need(moved > count["nonzero"] // 2, f"only {moved} of {count['nonzero']} pools notice nonzero weights")
    posts = sum(len(a[2]) for a in before if a[0] == "zero")
    print(f"  zero weights: {count['zero']} pools, {posts} posts agree under the stated comparison rules. "
          f"{odd} old sums are nonfinite, {signed} change from -0.0 to 0.0, {panics} pools panic in both")
    print(f"  separate signed-zero control: {corners} weighted sum changes from -0.0 to 0.0")
    print(f"  mixed weights: {moved} of {count['nonzero']} pools differ. {active} have at least one new nonzero weight.")
    print("  each individual head changes only the in-network post in its three-post test")


def check_edits(tmp, new_root, layout, pools, path, before, after):
    for i, edit in enumerate(RUST_EDITS):
        got = pools.split(Rust(tmp, f"edit{i}", new_root, *layout, edit=edit).pools(path))
        if edit[4] == "zero":
            seen = sum(difference(a, b) is not None for a, b in zip(before, got) if a[0] == "zero")
        else:
            seen = sum(a != b for a, b in zip(after, got) if a[0] in ("nonzero", "head"))
        need(seen, f"{edit[0]}: not noticed")
        print(f"  {edit[0]}: {seen} pools notice")


def compile_lean(folder, text):
    path = folder / (MODULE.replace(".", "/") + ".lean")
    out = folder / "build" / (MODULE.replace(".", "/") + ".olean")
    path.parent.mkdir(parents=True)
    out.parent.mkdir(parents=True)
    path.write_text(text)
    code, log = run("lean", "-R", folder, "-DwarningAsError=true", "-o", out, path, ok=False)
    return code == 0 and out.exists(), log


def check_proofs(tmp):
    text = (HERE / LEAN).read_text()
    code = re.sub(r'"(?:[^"\\]|\\.)*"', '""', re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S)))
    need(not re.search(FORBIDDEN, code), f"forbidden word {re.search(FORBIDDEN, code)}")
    need(not re.search(r"^\s*import\b", code, re.M), "the file imports a module")
    ok, log = compile_lean(tmp / "lean", text)
    need(ok, "DormantTerms.lean does not compile:\n" + log[-12000:])
    names = re.findall(r"^theorem (\S+)", code, re.M)
    audit = tmp / "Audit.lean"
    audit.write_text(f"import {MODULE}\n" + "".join(f"#print axioms ReleaseComparison.Score.{n}\n" for n in names))
    env = {"LEAN_PATH": str(tmp / "lean/build")}
    out = run("lean", audit, env=env)
    used = {a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out) for a in group.split(",")}
    need(out.count("'ReleaseComparison.Score.") == len(names) and names, f"audited {len(names)} theorems:\n{out[-3000:]}")
    need(used <= AXIOMS, f"axioms {sorted(used)}")
    run("leanchecker", MODULE, env=env)
    print(f"  {len(names)} theorems, axioms {sorted(used)}, replayed by leanchecker")
    for i, (name, old, new) in enumerate(LEAN_EDITS):
        ok, log = compile_lean(tmp / f"lean{i}", once(text, old, new))
        need(not ok and "error" in log, f"{name}: still compiles")
        first = next(line for line in log.splitlines() if "error" in line)
        print(f"  {name}: refused ({first[:320]})")


HARNESS = r"""import ReleaseComparison.Score.DormantTerms
open ReleaseComparison.Score
def f (s : String) : Float := Float.ofBits s.toNat!.toUInt64
def b (s : String) : Bool := s == "1"
def o {α : Type} (s : String) (g : String → α) : Option α := if s == "-" then none else some (g s)
def out (x : Float) : String := if x.isNaN then "nan" else toString x.toBits
def flag (x : Bool) : String := if x then "1" else "0"
def list (xs : List Float) : String := " ".intercalate (xs.map out)
def host : Host := ⟨Float.pow, fun _ y => y, fun _ _ => Or.inr rfl⟩
def probes : List Float := [PROBES]
def weights (v : Array String) : Weights := { WEIGHTS }
def dormant (v : Array String) : Dormant := { DORMANT }
def cand (v : Array String) : Cand := { INPUTS, phoenix_scores := { SCORES } }
def extra (v : Array String) : DormantScores := { EXTRA }
def shown (w : Weights) (d : Dormant) : String := " ".intercalate [SHOWN]
def main (args : List String) : IO Unit := do
  IO.println (shown vmDefaults declared)
  IO.println (shown homeDefaults declared)
  let mut w : Weights := {}
  let mut d : Dormant := {}
  for line in (← IO.FS.readFile args.head!).splitOn "\n" do
    let v := (line.splitOn " ").toArray
    if v[0]! == "W" then
      w := weights v
      d := dormant v
      let n := offsetNegative w
      let old := total w (positive18 w) :: n :: (probes.map (offset18 host w) ++ probes.map (unoffset18 w))
      let new := total w (positive23 w d) :: n :: (probes.map (offset23 host w d) ++ probes.map (unoffset23 w d))
      IO.println s!"W {list old}|W {list new}"
    if v[0]! == "C" then
      let c := cand v
      let s := extra v
      IO.println s!"C {list [weighted18 w c, fuse18 host w c]}|C {list [weighted23 w d c s, fuse23 host w d c s]}"
"""


def check_lean(tmp, layout, pools, path, before, after, defaults):
    w, s, c = layout
    need((tmp / "lean/build" / (MODULE.replace(".", "/") + ".olean")).exists(), "needs the compiled proofs")

    def read(kind, i):
        inner = kind[7:-1] if kind.startswith("Option<") else kind
        fn = {"f64": "f", "bool": "b", "i32": "String.toInt!"}.get(inner, "String.toNat!")
        return f"o v[{i}]! {fn}" if kind.startswith("Option<") else f"{fn} v[{i}]!"

    def record(rows, start):
        return ", ".join(f"{n} := {read(t, i)}" for i, (n, t) in enumerate(rows, start))
    form = {"f64": "out w.{}", "bool": "flag w.{}", "i32": "toString w.{}"}
    text = HARNESS
    for key, value in (
            ("PROBES", ", ".join(f"({x!r})" for x in PROBES)), ("WEIGHTS", record(w, 1)),
            ("DORMANT", record([(h, "f64") for h in HEADS], 1 + len(w))), ("INPUTS", record(c, 1)),
            ("SCORES", record(s, 1 + len(c))),
            ("EXTRA", record([(h, "Option<f64>") for h in HEADS], 1 + len(c) + len(s))),
            ("SHOWN", ", ".join([form[t].format(n) for n, t in w] + [f"out d.{h}" for h in HEADS]))):
        text = text.replace(key, value)
    main = tmp / "Harness.lean"
    main.write_text(text)
    lines = run("lean", "--run", main, path, env={"LEAN_PATH": str(tmp / "lean/build")}).splitlines()
    need([line.split(" ") for line in lines[:2]] == defaults, "vmDefaults or homeDefaults differ from Rust")
    lines, values = lines[2:], 0
    flat = lambda blocks: [["W", *b[1]] if i == 0 else ["C", *b[2][i - 1]] for b in blocks for i in range(1 + len(b[2]))]
    a, b = flat(before), flat(after)
    need(len(lines) == len(a) == len(b), f"{len(lines)} Lean lines, {len(a)} Rust lines")
    zero = [False, False]
    for line, *rust in zip(lines, a, b):
        for k, (mine, theirs) in enumerate(zip([x.split(" ") for x in line.split("|")], rust, strict=True)):
            if theirs[0] == "W":
                zero[k] = theirs[1] in (PLUS, MINUS)
            # Rust leaves the sign of max(-0.0, 0.0) open. Only a zero divisor reaches that call.
            need(mine[:2] == theirs[:2] and equal(mine[2:], theirs[2:], zero[k]),
                 f"{('old', 'new')[k]} release\n  Lean {mine}\n  Rust {theirs}")
            values += len(theirs) - 1
    print(f"  {values} values of both releases agree. The published weights agree on both paths")


def main():
    need(len(sys.argv) == 3, __doc__.split("\n\n")[1])
    roots = {"old": Path(sys.argv[1]).resolve(), "new": Path(sys.argv[2]).resolve()}
    have, failed = {}, []

    def part(name, action):
        print(name, flush=True)
        try:
            action()
            print("  ok", flush=True)
        except (Failure, AssertionError, KeyError, ValueError, TypeError, IndexError, OSError,
                subprocess.TimeoutExpired) as error:
            failed.append(name)
            print(f"  FAIL {type(error).__name__}: {error}", flush=True)

    with TemporaryDirectory() as folder:
        tmp = Path(folder)

        def build():
            have["layout"] = layout = read_fields(roots["old"], roots["new"])
            for name, root in roots.items():
                have[name] = Rust(tmp, name, root, *layout)
            have["defaults"] = have["new"].defaults()
            pools = have["pools"] = Pools(*layout, have["defaults"][0])
            pools.make()
            have["path"] = tmp / "pools.txt"
            have["path"].write_text("\n".join(pools.lines) + "\n")
            print(f"  {len(pools.kinds)} pools, sha256 {sha256(have['path'].read_bytes()).hexdigest()}")
            have["before"], have["after"] = (pools.split(have[n].pools(have["path"])) for n in ("old", "new"))

        part("source", lambda: check_source(roots["old"], roots["new"]))
        part("build", build)
        part("defaults", lambda: check_defaults(have["old"], have["new"], have["layout"][0]))
        part("releases", lambda: check_releases(have["pools"], have["before"], have["after"]))
        part("edits", lambda: check_edits(tmp, roots["new"], have["layout"], have["pools"], have["path"], have["before"], have["after"]))
        part("proofs", lambda: check_proofs(tmp))
        part("lean", lambda: check_lean(tmp, have["layout"], have["pools"], have["path"], have["before"], have["after"], have["defaults"]))
    if failed:
        raise SystemExit("FAIL  " + ", ".join(failed))
    print("ok")


if __name__ == "__main__":
    try:
        main()
    except Failure as error:
        raise SystemExit(f"FAIL  {error}")
