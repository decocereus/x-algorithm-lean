#!/usr/bin/env python3
"""Check SelectorOrder.lean against an upstream checkout.

    python3 -B checks/SelectorOrder.py /path/to/x-algorithm

1. The embedded Rust must equal upstream byte for byte. Altered copies must fail.
2. No implementor of `Selector` may replace `sort`.
   The declaration of `score` must take `&self`.
3. The whole of candidate-pipeline/selector.rs is compiled unchanged, with stand-ins
   for its crates, and its own tests are run.
4. `sort` and `select` from that build are compared with the parsed `sort` run by Lean
   and with the order that the theorems state, on both sides of both limits. The number
   of calls to `score` shows which branch ran.
5. With a NaN score the compiled `sort` must return its input when the other scores are
   equal, and otherwise keep every candidate or panic. What it did is printed.
6. Twelve edits to the Rust must each change the compiled result and break the proof.

Lean runs one command at a time. SelectorOrder.lean itself needs MachineBridge.lean,
so VerifyAll.py compiles it and reads its axioms. This script does not.
Standard library only, plus `lean` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
SELECTOR = "candidate-pipeline/selector.rs"
TOP_K = "home-mixer/selectors/top_k_score_selector.rs"
PASS = "home-mixer/selectors/passthrough_selector.rs"
# Lean file, lean name, upstream files with the same text, first line of the item
ITEMS = [
    ("SelectorProof/Source.lean", "sort", [SELECTOR], "    fn sort(&self"),
    ("SelectorProof/Source.lean", "score", [TOP_K, PASS], "    fn score(&self"),
    ("Bridge/SourceFilters.lean", "selectorSelect", [SELECTOR], "    fn select(&self"),
]
# `self.score` cannot change `self`. The parser relies on the `&self` of `sort` for that.
DECLARED = "    fn score(&self, candidate: &C) -> f64;\n"
BY_SCORE = "self.score(b)\n                .partial_cmp(&self.score(a))\n                .unwrap_or(std::cmp::Ordering::Equal)"
# The proof that must break, the text, its replacement. Each text occurs once in `sort`.
EDITS = [
    ("Legacy", ">= 256", ">= 248"),
    ("Legacy", ">= 64", ">= 63"),
    ("Large", ">= 64", ">= 65"),
    ("Large", "score.is_nan()", "score.is_finite()"),
    ("Large", "b.0.partial_cmp(&a.0)", "a.0.partial_cmp(&b.0)"),
    ("Large", "a.1.cmp(&b.1)", "b.1.cmp(&a.1)"),
    ("Large", "destinations[source] = target", "destinations[target] = source"),
    ("Large", "destinations[index] != index", "destinations[index] == index"),
    ("Large", "sorted.swap(index, next);", ""),
    ("Large", "destinations.swap(index, next);", ""),
    ("Legacy", BY_SCORE, BY_SCORE.replace("(b)", "(x)").replace("(a)", "(b)").replace("(x)", "(a)")),
    ("Legacy", BY_SCORE, BY_SCORE.replace("Equal", "Less")),
]


def fail(text):
    raise SystemExit(f"FAIL  {text}")


def read(path):
    """The exact text. `read_text` would hide a change of line endings."""
    return Path(path).read_bytes().decode()


def run(args, cwd, stdin=None, timeout=300, **env):
    return subprocess.run([str(a) for a in args], cwd=cwd, input=stdin, text=True, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env={**os.environ, **env})


# --- Source text ------------------------------------------------------------------

def cut(text, first, path):
    """A method that starts with `first` and ends with a brace at the same indentation."""
    head = text.split("#[cfg(test)]")[0]
    hits = [m.start() for m in re.finditer("^" + re.escape(first), head, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{path}: {first!r} occurs {len(hits)} times")
    return head[hits[0]:head.index("\n    }\n", hits[0]) + 6]


ENTRY = re.compile(r'^(?:selector_item|rust_item) (\w+) r##"(.*?)"##$', re.M | re.S)


def compare(up, root):
    """Problems found when comparing the embedded text with upstream."""
    problems = []
    for file, name, paths, first in ITEMS:
        found = [text for n, text in ENTRY.findall(read(root / file)) if n == name]
        for path in paths:
            try:
                if found != [cut(read(up / path), first, path)]:
                    problems.append(f"{name} differs from {path}")
            except (OSError, ValueError) as e:
                problems.append(str(e))
    if read(up / SELECTOR).split("#[cfg(test)]")[0].count(DECLARED) != 1:
        problems.append("the declaration of score differs")
    known = [name for file, name, _, _ in ITEMS if file.startswith("SelectorProof")]
    for path in [root / "SelectorOrder.lean", *sorted((root / "SelectorProof").glob("*.lean"))]:
        names = re.findall(r"^\s*(?:selector|rust)_items?\s+(\w+)", read(path), re.M)
        if names != (known if path.name == "Source.lean" else []):
            problems.append(f"{path.name} embeds {names}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    shutil.copytree(ROOT / "SelectorProof", root / "SelectorProof")
    (root / "Bridge").mkdir()
    for file in ["SelectorOrder.lean", "Bridge/SourceFilters.lean"]:
        shutil.copy(ROOT / file, root / file)
    for path in {p for _, _, paths, _ in ITEMS for p in paths}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])
    changes = [(root / "SelectorOrder.lean", "namespace SelectorOrder\n",
                'namespace SelectorOrder\nrust_item own r##"fn f() {}"##\n')]
    changes.append((src / SELECTOR, DECLARED, DECLARED.replace("&self", "&mut self")))
    for file, name, paths, first in ITEMS:
        text = cut(read(up / paths[0]), first, paths[0])
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        other = text[:middle] + text[middle].swapcase() + text[middle + 1:]
        changes += [(root / file, text, other), (root / file, text, text.replace("\n", "\r\n"))]
        changes += [(src / path, text, other) for path in paths]
    for path, old, new in changes:
        before = path.read_bytes()
        if before.decode().count(old) != 1:
            fail(f"cannot alter {path.name}")
        path.write_bytes(before.decode().replace(old, new).encode())
        if not compare(src, root):
            fail(f"a change to {path.name} is not noticed")
        path.write_bytes(before)
        count += 1
    return count


def implementors(up):
    """Every `impl … Selector<…> for`, none of which may define its own `sort`."""
    found = []
    for path in sorted(up.rglob("*.rs")):
        text = path.read_bytes().decode(errors="replace").split("#[cfg(test)]")[0]
        for m in re.finditer(r"^impl\b[^{;]*\bSelector<[^{;]*\bfor (\w+)[^{;]*\{\n(.*?)^\}", text, re.M | re.S):
            if re.search(r"\bfn sort\b", m[2]):
                fail(f"{path.relative_to(up)}: {m[1]} has its own sort")
            found.append(m[1])
    if not {"TopKScoreSelector", "PassthroughSelector"} <= set(found):
        fail(f"unexpected selectors {found}")
    return found


# --- Cases ------------------------------------------------------------------------

NAN, INF = math.nan, math.inf


def cases():
    """[(padding, scores)]. A candidate has 16 bytes plus padding."""
    rng = random.Random(706805)
    out = [(pad, [float(rng.choice([rng.randrange(6), rng.randrange(1000), 0.5])) for _ in range(n)])
           for pad in [0, 232, 240, 1008] for n in [0, 1, 2, 3, 20, 21, 63, 64, 65]]
    special = [0.0, -0.0, INF, -INF, 5e-324, -5e-324, 1.7976931348623157e308, 1.0, 1.0000000000000002]
    out += [(pad, [rng.choice(special) for _ in range(66)]) for pad in [0, 240]]
    n = 66
    out += [(240, s) for s in [[float(i) for i in range(n)], [float(n - i) for i in range(n)], [1.0] * n,
                               [float((i + 1) % n) for i in range(n)], [float(i ^ 1) for i in range(n)]]]
    # NaN beside equal scores: still an order.
    out += [(pad, [NAN if i % 3 == 0 else 2.0 for i in range(n)]) for pad in [0, 240] for n in [2, 30, 66]]
    out += [(240, [NAN] * 66)]
    return out


def big_cases():
    """For the compiled code only. Lean would need minutes."""
    rng = random.Random(1)
    return [(pad, [float(rng.randrange(top)) for _ in range(n)])
            for pad in [0, 240, 1008] for n in [100, 500, 3000] for top in [7, 10 ** 6]]


def nan_cases():
    """NaN beside different scores, where nothing is promised."""
    rng = random.Random(2)
    return [(0, [1.0, NAN, 2.0])] + [
        (pad, [NAN if i == n // 2 or rng.randrange(4) == 0 else float(rng.randrange(10 ** 6)) for i in range(n)])
        for pad in [0, 240] for n in [8, 20, 32, 50, 64, 100, 1000] for _ in range(20)]


def lawful(scores):
    """Whether the comparator is a total order on the list: `comparator_total_iff`."""
    rest = [s for s in scores if s == s]
    return len(rest) == len(scores) or all(a == b for a in rest for b in rest)


def expected(scores):
    """What the theorems say: a stable descending order, or the input when a NaN leaves only ties."""
    ids = range(len(scores))
    return list(ids) if any(s != s for s in scores) else sorted(ids, key=lambda i: -scores[i])


def encode(items):
    return "".join(" ".join([str(pad), *(str(struct.unpack("<Q", struct.pack("<d", s))[0]) for s in scores)]) + "\n"
                   for pad, scores in items)


# --- Compiled Rust ------------------------------------------------------------------

ATTRIBUTES = """extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_attribute] pub fn receive_stats(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute] pub fn instrument(_: TokenStream, item: TokenStream) -> TokenStream { item }
"""
CRATES = {
    "tracing": """pub use xai_stats_macro::instrument;
pub mod field { pub struct Empty; }
pub struct Span;
impl Span { pub fn current() -> Span { Span } pub fn record<T>(&self, _: &str, _: T) {} }
""",
    "xai_stats_receiver": """pub enum HistogramBuckets { Bucket0To50 }
pub struct Receiver;
pub fn global_stats_receiver() -> Option<Receiver> { None }
impl Receiver {
    pub fn observe(&self, _: &str, _: &[(&'static str, &'static str)], _: f64, _: HistogramBuckets) {}
    pub fn incr(&self, _: &str, _: &[(&'static str, &'static str)], _: u64) {}
}
""",
    "xai_feature_switches": "#[derive(Clone, Default)] pub struct Params;\n",
    "xai_decider": "pub struct Decider;\n",
}
# Stand-ins for what selector.rs takes from its own crate. The two traits are as published.
CRATE = """#![allow(dead_code, unused_variables)]
pub const SPAN_LEVEL: u8 = 0;
pub mod candidate_pipeline {
    pub trait PipelineQuery: Clone + Send + Sync + 'static {
        fn params(&self) -> &xai_feature_switches::Params;
        fn decider(&self) -> Option<&xai_decider::Decider>;
    }
    pub trait PipelineCandidate: Clone + Send + Sync + 'static {}
    impl<T> PipelineCandidate for T where T: Clone + Send + Sync + 'static {}
    #[derive(Clone, Copy)] pub enum PipelineStage { Selector }
    impl PipelineStage {
        pub fn stat_labels(self, a: &'static str, b: &'static str) -> [(&'static str, &'static str); 1] { [(a, b)] }
    }
}
pub mod pipeline_summary {
    pub struct ComponentStats;
    impl ComponentStats {
        pub fn begin(_: crate::candidate_pipeline::PipelineStage, _: &'static str, _: &'static str) -> Self { Self }
        pub fn finish_with_input(self, _: usize) {}
    }
}
#[path = "UPSTREAM/candidate-pipeline/util.rs"] pub mod util;
"""
# Prints the order from `sort`, how often `score` was called, and the two halves of `select`.
DRIVER = """mod driver_MODULE {
    use crate::MODULE::Selector;
    use crate::candidate_pipeline::{PipelineQuery, PipelineStage};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    #[derive(Clone)] struct Q(xai_feature_switches::Params);
    impl PipelineQuery for Q {
        fn params(&self) -> &xai_feature_switches::Params { &self.0 }
        fn decider(&self) -> Option<&xai_decider::Decider> { None }
    }
    #[derive(Clone)] struct Cand<const P: usize> { id: usize, score: f64, pad: [u8; P] }
    struct Sel(AtomicUsize, Option<usize>);
    impl<const P: usize> Selector<Q, Cand<P>> for Sel {
        fn score(&self, c: &Cand<P>) -> f64 { self.0.fetch_add(1, Relaxed); c.score }
        fn size(&self) -> Option<usize> { self.1 }
    }
    fn ids<const P: usize>(cs: &[Cand<P>]) -> String {
        assert!(cs.iter().all(|c| c.pad == [c.id as u8; P]));
        cs.iter().map(|c| c.id.to_string()).collect::<Vec<_>>().join(" ")
    }
    fn go<const P: usize>(scores: &[f64]) -> String {
        assert_eq!(std::mem::size_of::<Cand<P>>(), 16 + P);
        let make = || scores.iter().enumerate()
            .map(|(id, &score)| Cand::<P> { id, score, pad: [id as u8; P] }).collect::<Vec<_>>();
        let n = scores.len();
        let sel = Sel(AtomicUsize::new(0), None);
        let out = ids(&sel.sort(make()));
        let calls = sel.0.load(Relaxed);
        let mut line = format!("{out};{calls}");
        for size in [None, Some(0), Some(n / 2), Some(n + 1)] {
            let r = Sel(AtomicUsize::new(0), size).run(&Q(Default::default()), make(), PipelineStage::Selector);
            line += &format!(";{},{}", ids(&r.selected), ids(&r.non_selected));
        }
        line
    }
    pub fn main() {
        std::panic::set_hook(Box::new(|_| {}));
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let mut words = line.split(' ');
            let pad: usize = words.next().unwrap().parse().unwrap();
            let scores: Vec<f64> = words.map(|w| f64::from_bits(w.parse().unwrap())).collect();
            let r = std::panic::catch_unwind(|| match pad {
                0 => go::<0>(&scores), 232 => go::<232>(&scores), 240 => go::<240>(&scores),
                1008 => go::<1008>(&scores), _ => unreachable!(),
            });
            println!("{}", r.unwrap_or_else(|_| "panic".into()));
        }
    }
}
"""


def build_rust(up, tmp, sort):
    """The driver over upstream's file and one edited copy per entry of EDITS, and upstream's tests."""
    out = tmp / "rust"
    out.mkdir()

    def rustc(name, text, *options):
        (out / f"{name}.rs").write_text(text)
        done = run(["rustc", "--edition", "2021", "-L", out, "--out-dir", out, "--crate-name", name,
                    *options, out / f"{name}.rs"], out)
        if done.returncode:
            fail(f"rustc {name}\n{done.stdout}")

    rustc("xai_stats_macro", ATTRIBUTES, "--crate-type", "proc-macro")
    for name, text in CRATES.items():
        rustc(name, text, "--crate-type", "rlib", "--extern", "xai_stats_macro")
    externs = [x for name in ["xai_stats_macro", *CRATES] for x in ["--extern", name]]
    crate = CRATE.replace("UPSTREAM", str(up))
    source, names = read(up / SELECTOR), ["selector"]
    body = crate + f'#[path = "{up / SELECTOR}"] pub mod selector;\n'
    rustc("upstream_tests", body, "--test", "-O", *externs)
    for k, (_, old, new) in enumerate(EDITS):
        if sort.count(old) != 1:
            fail(f"cannot edit {old!r}")
        (out / f"edit{k}_body.rs").write_text(source.replace(sort, sort.replace(old, new)))
        body += f'#[path = "{out}/edit{k}_body.rs"] pub mod edit{k};\n'
        names.append(f"edit{k}")
    body += "".join(DRIVER.replace("MODULE", name) for name in names)
    arms = " ".join(f'"{name}" => driver_{name}::main(),' for name in names)
    body += f"fn main() {{ match std::env::args().nth(1).unwrap().as_str() {{ {arms} _ => panic!() }} }}\n"
    rustc("driver", body, "-C", "opt-level=1", *externs)
    return out


def rust_results(out, name, items, timeout=60):
    """One result per case, or None if it did not finish."""
    try:
        done = run([out / "driver", name], out, stdin=encode(items), timeout=timeout)
    except subprocess.TimeoutExpired:
        return None
    lines = done.stdout.split("\n")[:-1]
    return lines if done.returncode == 0 and len(lines) == len(items) else None


def ints(text):
    return [int(x) for x in text.split()]


def judge(items, lines):
    """The first case that disagrees with the theorems, or None. Every case must be lawful."""
    for (pad, scores), line in zip(items, lines):
        n, want, parts = len(scores), expected(scores), line.split(";")
        where = f"{n} candidates of {16 + pad} bytes"
        if ints(parts[0]) != want:
            return f"sort of {where}"
        large = pad + 16 >= 256 and n >= 64 and not any(s != s for s in scores)
        # The large branch scores each candidate once. `sort_by` scores two per comparison.
        if n >= 3 and (int(parts[1]) == n) != large:
            return f"the branch taken for {where}"
        for size, part in zip([n, 0, n // 2, n + 1], parts[2:], strict=True):
            left, right = part.split(",")
            if (ints(left), ints(right)) != (want[:size], want[size:]):
                return f"select {size} of {where}"
    return None


def check_rust(up, tmp, sort):
    out = build_rust(up, tmp, sort)
    done = run([out / "upstream_tests"], out)
    if done.returncode or "2 passed" not in done.stdout:
        fail(f"the tests in {SELECTOR}\n{done.stdout}")
    items = cases() + big_cases()
    start = time.monotonic()
    lines = rust_results(out, "selector", items)
    limit = max(3, 20 * (time.monotonic() - start))  # Some edits loop forever.
    if lines is None:
        fail("the compiled selector did not finish")
    if bad := judge(items, lines):
        fail(f"compiled Rust disagrees with the theorems: {bad}")
    for k, (_, old, new) in enumerate(EDITS):
        got = rust_results(out, f"edit{k}", items, limit)
        if got is not None and "panic" not in got and judge(items, got) is None:
            fail(f"the edit {old!r} to {new!r} changes nothing in compiled Rust")
    nans = nan_cases()
    panics = wrong = 0
    got = rust_results(out, "selector", nans)
    if got is None:
        fail("the compiled selector did not finish with NaN")
    for (_, scores), line in zip(nans, got):
        if lawful(scores):
            fail("a NaN case is an order after all")
        if line == "panic":
            panics += 1
            continue
        order = ints(line.split(";")[0])
        if sorted(order) != list(range(len(scores))):
            fail("a candidate was lost or repeated with NaN")
        rest = [scores[i] for i in order if scores[i] == scores[i]]
        wrong += any(a < b for a, b in zip(rest, rest[1:]))
    version = run(["rustc", "--version"], out).stdout.split()[1]
    return [f"ok    the two tests in {SELECTOR} pass in the unchanged file",
            f"ok    compiled sort, select and run match the theorems on {len(items)} lists, up to 3000 long",
            f"ok    each of {len(EDITS)} edits changes the compiled result",
            f"note  NaN beside different scores, rustc {version}: of {len(nans)} lists {panics} panicked, "
            f"{wrong} came back not descending. [1, NaN, 2] gave {got[0].split(';')[0]}"]


# --- Lean ---------------------------------------------------------------------------

# Runs the parsed `sort`. The two sorts keep their contracts. The unstable one reverses first.
RUNNER = """import SelectorProof.Run
open Bridge SelectorProof
-- What the parser must accept and refuse.
#guard (SelectorProof.parseItem "fn f(&self, v: Vec<u64>) -> Vec<f64> { v.iter().map(|x| self.score(x)).collect() }").isSome
#guard (SelectorProof.parseItem "fn f(&self, v: Vec<u64>) -> Vec<f64> { v.iter().map(|x| self.other(x)).collect() }").isNone
#guard (SelectorProof.parseItem "fn f(&self, v: Vec<u64>) -> Vec<f64> { v.iter().map(|x| v.score(x)).collect() }").isNone
#guard (SelectorProof.parseItem "fn f(&mut self, v: Vec<u64>) -> Vec<f64> { v.iter().map(|x| self.score(x)).collect() }").isNone
-- A comparator with a side effect. The evaluator would drop the effect.
def comparing (sort effect : String) := SelectorProof.parseItem
  ("fn f(v: Vec<u64>, w: Vec<u64>) -> Vec<u64> { let mut v = v; let mut w = w; v." ++ sort ++
    "(|a, b| { " ++ effect ++ " a.cmp(b) }); w }")
#guard ["sort_by", "sort_unstable_by"].all fun s => (comparing s "").isSome &&
  ["w.swap(0, 1);", "w.sort_unstable_by(|c, d| c.cmp(d));", "w.other();"].all fun e => (comparing s e).isNone
#guard (SelectorProof.parseItem "fn f(x: u64) -> u64 { if x < 1 { while x < 0 { g(x); } } x }").isSome
#guard (SelectorProof.parseItem "fn f(x: u64) -> u64 { while x < 0 { g(x); } x }").isNone
#guard (SelectorProof.parseItem "fn f(x: u64) -> u64 { while x < 0 { g(x); } .h() }").isNone
#guard (Bridge.parseItem Src.sort.src).isNone
def fm : FloatModel Float where
  lit m e := Float.ofScientific m true e
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := a < b
  le a b := a ≤ b
  eq a b := a == b
  max a _ := a
  min a _ := a
  powf a _ := a
  finite := Float.isFinite
  nan := Float.isNaN
  negInf := -(1 / 0)
  ofInt := Float.ofInt
  total _ _ := .eq
  sum0 := 0
def order (l : List (Val Float)) (c : Cmp Float) := l.mergeSort fun a b => c a b != some .gt
def link (size fuel : Nat) : Link Float where
  fm := fm
  size := size
  fuel := fuel
  score := fun as s => match as with
    | [_, .val (.struct _ [_, (_, x)])] => .ok x s
    | _ => .stuck "score"
  stable c l := some (order l c)
  unstable c l := some (order l.reverse c)
def show1 : Val Float → String
  | .struct _ [(_, .int _ n), _] => toString n
  | _ => "?"
def one (line : String) : String :=
  let ws := (line.splitOn " ").map String.toNat!
  let xs := ws.tail.map fun b => Float.ofBits b.toUInt64
  let cs := xs.zipIdx.map fun (x, i) => Val.struct "C" [("id", usz i), ("score", .flt x)]
  match (link (16 + ws.head!) (cs.length + 1)).sort [.val me, .val (.list cs)] [] with
  | .ok (.list out) _ => " ".intercalate (out.map show1)
  | .panic => "panic"
  | .stuck w => "stuck " ++ w
  | _ => "other"
def main : IO Unit := do
  let mut lines := (← (← IO.getStdin).readToEnd).splitOn "\\n"
  for l in lines do
    if l != "" then IO.println (one l)
"""


def imports(path):
    return [m for m in re.findall(r"^import (\S+)", read(path), re.M) if (ROOT / f"{m.replace('.', '/')}.lean").exists()]


def edited(sort):
    """One Lean file with the text of `sort` and its proof for each edit, and for no edit.
    Also [(old, new, first line, first line of the proof, line after)]."""
    lines = ["import SelectorProof.Eval", "import SelectorProof.Syntax", "set_option maxRecDepth 100000"]
    if any("SelectorProof.Source" in imports(ROOT / f"SelectorProof/{m}.lean") for m in ["Eval", "Syntax"]):
        fail("the edited proofs would see the unedited text")
    spans = []
    for k, (proof, old, new) in enumerate([("Large", "", ""), ("Legacy", "", ""), *EDITS]):
        start = len(lines) + 1
        body = [read(ROOT / f"SelectorProof/{m}.lean").split("namespace SelectorProof\n")[1]
                .split("end SelectorProof")[0] for m in ["Run", proof]]
        lines += [f"namespace SelectorProof.Edit{k}", "open Bridge", "namespace Src"]
        lines += f'selector_item sort r##"{sort.replace(old, new) if old else sort}"##'.split("\n")
        lines += ["end Src"]
        middle = len(lines) + 1
        # `L.sort` would look in the namespace of `Link`, outside the copy.
        lines += re.sub(r"\bL\.sort\b", "(Link.sort L)", "\n".join(body)).split("\n")
        lines += [f"end SelectorProof.Edit{k}"]
        spans.append((old, new, start, middle, len(lines) + 1))
    return "\n".join(lines) + "\n", spans


def check_lean(tmp, sort):
    build = tmp / "build"
    env = {"LEAN_NUM_THREADS": "2"}
    order = []

    def visit(module):
        if module not in order:
            for m in imports(ROOT / f"{module.replace('.', '/')}.lean"):
                visit(m)
            order.append(module)

    def compile(source, target, root):
        target.parent.mkdir(parents=True, exist_ok=True)
        return run(["lean", "-R", root, "-DwarningAsError=true", "-o", target, source], root,
                   LEAN_PATH=str(build), **env)

    for module in ["SelectorProof.Large", "SelectorProof.Legacy"]:
        visit(module)
    for module in order:
        name = module.replace(".", "/")
        done = compile(ROOT / f"{name}.lean", build / f"{name}.olean", ROOT)
        if done.returncode:
            fail(f"{module} does not compile\n{done.stdout}")
    (tmp / "Runner.lean").write_text(RUNNER)
    items = cases()
    done = run(["lean", "--run", tmp / "Runner.lean"], tmp, stdin=encode(items), LEAN_PATH=str(build), **env)
    got = done.stdout.split("\n")[:-1]
    if done.returncode or len(got) != len(items):
        fail(f"the parsed sort does not run\n{done.stdout[:2000]}")
    for (pad, scores), line in zip(items, got):
        if not re.fullmatch(r"[\d ]*", line) or ints(line) != expected(scores):
            fail(f"the parsed sort of {len(scores)} candidates of {16 + pad} bytes gave {line[:200]}")

    text, spans = edited(sort)
    (tmp / "Edited.lean").write_text(text)
    done = compile(tmp / "Edited.lean", build / "Edited.olean", tmp)
    errors = [int(n) for n in re.findall(r"^\S*Edited\.lean:(\d+):\d+: error", done.stdout, re.M)]
    if not errors:
        fail(f"no error in the edited proofs\n{done.stdout[:2000]}")
    for old, new, start, middle, end in spans:
        if any(start <= n < middle for n in errors):
            fail(f"the edit {old!r} to {new!r} no longer parses, so it tests nothing")
        if any(middle <= n < end for n in errors) != bool(old):
            fail(f"a proof still compiles after the edit {old!r} to {new!r}" if old
                 else f"an unedited copy does not compile\n{done.stdout[:2000]}")
    if any(not spans[0][2] <= n < spans[-1][4] for n in errors):
        fail("an error outside the edited proofs")
    return [f"ok    {len(order)} modules compile and the parser refuses what it must",
            f"ok    the parsed sort, run by Lean on f64, gives the same order on {len(items)} lists",
            f"ok    each of {len(EDITS)} edits breaks its proof, and the unedited copies compile"]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    if problems := compare(up, ROOT):
        fail("; ".join(problems))
    sort = cut(read(up / SELECTOR), ITEMS[0][3], SELECTOR)
    with TemporaryDirectory() as folder:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    {len(ITEMS)} embedded items match upstream, {test_compare(up, tmp / 'drift')} altered copies do not")
        print(f"ok    no implementor replaces sort: {', '.join(implementors(up))}")
        with ThreadPoolExecutor(2) as pool:
            for part in [pool.submit(check_rust, up, tmp, sort), pool.submit(check_lean, tmp, sort)]:
                print("\n".join(part.result()), flush=True)


if __name__ == "__main__":
    main()
