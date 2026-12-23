#!/usr/bin/env python3
"""Check the Rust behind ColdStartSelection.lean and run it beside rustc.

    python3 -B checks/ColdStartSelection.py UPSTREAM_ROOT
    python3 -B checks/ColdStartSelection.py --write UPSTREAM_ROOT    # writes ColdProof/Source.lean

Needs lean and rustc on PATH, plus the Python standard library.

1. The upstream files have the pinned digests. ColdProof/Source.lean is what this script cuts from them, byte for
   byte. A change of one character in any of the 35 items is noticed.
2. X's own author_cold_start.rs and param.rs, compiled by rustc without edits, and the parsed text, run by
   ColdProof/Semantics.lean, get the same random requests. They return the same score bits, the same lift, the same
   answers of `lift_to_rank`, and read the clock and the random generator equally often. A switch that is not set has
   its default from param.rs on both sides. Every reading depends on how many came before, so a changed order shows.
   Lists of unequal length must panic in both or in neither.
3. The arithmetic of MachineBridge.lean and the cast to usize agree with rustc on edge values.
4. Edits to the Rust go through both sides. Both agree again, and some result differs from the published one, so no
   theorem that states the published result can hold for the edited text. Four of them are also given to the proofs,
   which must fail. One edit lets a score of zero be lifted, and Rust's `f64::max` may return either of two zeros of
   different sign. Only for that edit and that one score, `agree` takes both from Rust. Lean must return the first.
5. Code that the evaluator gives no meaning must be `stuck` or refused by the parser.
6. The examples of ColdStartSelection.lean go through the same two programs, and the scores that come out through X's
   candidate-pipeline/selector.rs, compiled without edits. The lifts and final places are those of the theorems. With two
   passing posts no draw changes the result, and with three some do.

It does not compile the proofs, except in step 4. VerifyAll.py compiles them and reads their axioms. The stand-ins for
unpublished crates are below and in checks/Reranking.py. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import shutil
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from Reranking import DIGESTS, READER, SWITCHES as SWITCH_CRATE
import SelectorOrder

ROOT = Path(__file__).resolve().parent.parent
COLD = "home-mixer/scorers/author_cold_start.rs"
QUERY = "home-mixer/models/query.rs"
PARAMS = "home-mixer/params/param.rs"
SELECTOR = SelectorOrder.SELECTOR
SELECTOR_DIGEST = "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e"
# Lean name, upstream file, start of the item
ITEMS = [
    ("read", COLD, "    fn read("),
    ("textless", COLD, "const TEXTLESS_LANGUAGES:"),
    ("viewerLanguages", COLD, "fn viewer_languages("),
    ("aliases", COLD, "const TWEET_LANGUAGE_ALIASES:"),
    ("readable", COLD, "fn readable_by_viewer("),
    ("viewerArm", COLD, "fn viewer_arm("),
    ("positions", COLD, "fn positions_among_nonzero("),
    ("baseEligible", COLD, "fn cold_start_base_eligible("),
    ("authorCorpus", COLD, "fn author_corpus("),
    ("target", COLD, "fn cold_start_target("),
    ("corpusEligible", COLD, "fn cold_start_corpus_eligible("),
    ("pickByScore", COLD, "fn pick_by_score("),
    ("sampleReward", COLD, "fn sample_reward<"),
    ("pickThompson", COLD, "fn pick_thompson<"),
    ("applyColdStart", COLD, "fn apply_cold_start("),
    ("unchanged", COLD, "    fn unchanged("),
    ("liftToRank", COLD, "    pub fn lift_to_rank("),
    ("applyWithDecisions", COLD, "    pub(crate) fn apply_with_decisions("),
    ("decide", COLD, "    fn decide("),
    ("isTopicRequest", QUERY, "    pub fn is_topic_request("),
]
# In the order in which `read` asks for them, then the two that `viewer_arm` reads.
SWITCHES = ["EnableViewerColdStart", "ColdStartTrackedIds", "ColdStartFollowerCap", "ColdStartImpressionThreshold",
            "ColdStartMaxPostAgeSecs", "LowImpressionsMaxPositionRatio", "ColdStartSlotMin", "ColdStartSlotMax",
            "EnableColdStartThompsonSampling", "ColdStartBetaAlpha0", "ColdStartBetaBeta0", "ColdStartImpressionScale",
            "ColdStartTsTopK", "PhoenixMoeCodivertViewerIsTreatment", "PhoenixMoeCodivertViewerIsControl"]
ITEMS += [("p" + n, PARAMS, f"param!(\n    {n},") for n in SWITCHES]

HEADER = '''import ColdProof.Semantics

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
`checks/ColdStartSelection.py` writes this file and compares every byte with upstream.
-/
namespace ColdProof.Src
open ScoringInputs
set_option maxRecDepth 100000

open Lean in
/-- `read_item`, and its theorem `X.reads` once more as `X.parses`, where `Inventory/Audit.lean` looks for it. -/
macro "cold_item " n:ident s:str : command => do
  let of (x : Name) := mkIdentFrom n (n.getId ++ x)
  `(read_item $n $s
    theorem $(of `parses) : readItem $(of `src) = some $n := $(of `reads))
'''


def cut(text, first, path):
    """One whole item: up to the closing line at the same indentation."""
    text = text.split("#[cfg(test)]\nmod tests")[0]
    hits = [m.start() for m in re.finditer("^" + re.escape(first), text, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{path}: {first!r} occurs {len(hits)} times")
    pad = first[:len(first) - len(first.lstrip())]
    close = {"const": "\n];\n", "param": "\n);\n"}.get(first[:5], f"\n{pad}}}\n")
    return text[hits[0]:text.index(close, hits[0]) + len(close) - 1]


def render(up):
    out, last = [HEADER], None
    for name, path, first in ITEMS:
        if path != last:
            out.append(f"\n-- {path}\n")
            last = path
        out.append(f'cold_item {name} r##"{cut((up / path).read_text(), first, path)}"##\n')
    return "".join(out) + "\nend ColdProof.Src\n"


# ---------------------------------------------------------------- rustc

SCRIPT = """
use std::cell::RefCell;
use std::collections::HashMap;
#[derive(Default)] pub struct State {
    pub tick: u64, pub slot: u64, pub draws: Vec<f64>, pub ages: HashMap<u64, u64>, pub author: HashMap<u64, (bool, bool)> }
thread_local! { pub static STATE: RefCell<State> = RefCell::default(); }
pub fn with<T>(f: impl FnOnce(&mut State) -> T) -> T { STATE.with(|s| f(&mut s.borrow_mut())) }
pub fn tick() -> u64 { with(|s| { s.tick += 1; s.tick - 1 }) }
"""
RAND = """
use std::ops::Range;
pub struct Thread;
pub fn rng() -> Thread { Thread }
pub trait Rng { fn random_range(&mut self, r: Range<usize>) -> usize {
    assert!(r.start < r.end, "empty range");
    let t = script::tick(); r.start + ((script::with(|s| s.slot) + t) % (r.end - r.start) as u64) as usize } }
impl Rng for Thread {}
"""
BETA = """
use rand::Rng;
pub trait Distribution<T> { fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> T; }
pub struct Beta(f64, f64);
impl Beta { pub fn new(a: f64, b: f64) -> Result<Beta, ()> { if a > 0.0 && b > 0.0 { Ok(Beta(a, b)) } else { Err(()) } } }
impl Distribution<f64> for Beta { fn sample<R: Rng + ?Sized>(&self, _: &mut R) -> f64 {
    let t = script::tick() as usize; script::with(|s| s.draws[t % s.draws.len()]) * (1.0 + self.0) - self.1 / 16.0 } }
"""
CRATES = [
    ("script", SCRIPT, []), ("rand", RAND, ["script"]), ("rand_distr", BETA, ["rand", "script"]),
    ("xai_feature_switches", SWITCH_CRATE, ["script"]),
    ("xai_stats_receiver", "pub struct R; impl R { pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {} }\n"
                           "pub fn global_stats_receiver() -> Option<R> { Some(R) }", []),
    ("xai_candidate_pipeline", """pub mod component_library { pub mod utils {
        pub fn duration_since_creation_opt(id: u64) -> Option<std::time::Duration> { let t = script::tick();
            script::with(|s| s.ages.get(&id).map(|&ns| std::time::Duration::from_nanos(ns + t * 977))) } } }""", ["script"]),
]
RUST_MAIN = """
pub mod params;
pub mod scorers { pub mod author_cold_start; }
pub mod models {
    pub mod candidate { #[derive(Clone, Default)] pub struct PostCandidate {
        pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>,
        pub author_followers_count: Option<i32>, pub view_count_on_home: Option<u64>, pub fav_count: Option<i64>,
        pub language_code: Option<String>, pub served_type: Option<i32> } }
    pub mod query { #[derive(Clone, Default)] pub struct ScoredPostsQuery {
        pub params: xai_feature_switches::Params, pub understood_languages: Option<Vec<String>>, pub topic_ids: Vec<i64>,
        pub in_network_only: bool, pub has_cached_posts: bool }
        impl ScoredPostsQuery {
@TOPIC@
        } }
}
use models::{candidate::PostCandidate, query::ScoredPostsQuery};
use params::*;
use xai_feature_switches::Param;
""" + READER + """
fn key<P: Param>(_: P) -> String { P::KEY.to_string() }
fn bits(x: f64) -> String { if x.is_nan() { "nan".into() } else { x.to_bits().to_string() } }
fn case(r: &mut Read) -> String {
    let mut q = ScoredPostsQuery { topic_ids: r.list(Read::i), ..Default::default() };
    macro_rules! set { ($r:ident: $($n:ident)*) => { $(if let Some(v) = r.opt(|r| one!($r r)) { q.params.0.insert(key($n), v); })* } }
    macro_rules! one { (b $x:ident) => { $x.b().to_string() }; (n $x:ident) => { $x.i().to_string() };
        (f $x:ident) => { format!("{:?}", $x.f()) }; (s $x:ident) => { text($x.s()) } }
@SETS@
    q.understood_languages = r.opt(|r| r.list(|r| text(r.s())));
    let (slot, draws) = (r.n(), r.list(Read::f));
    script::with(|s| *s = script::State { slot, draws, ..Default::default() });
    let posts = r.list(|r| {
        let (id, author, t, c) = (r.n(), r.n(), r.b(), r.b());
        let age = r.opt(Read::n);
        script::with(|s| { s.author.insert(author, (t, c)); if let Some(a) = age { s.ages.insert(id, a); } });
        PostCandidate { tweet_id: id, author_id: author, in_reply_to_tweet_id: r.opt(Read::n), retweeted_tweet_id: r.opt(Read::n),
            author_followers_count: r.opt(|r| r.i() as i32), view_count_on_home: r.opt(Read::n), fav_count: r.opt(Read::i),
            language_code: r.opt(|r| text(r.s())), served_type: None } });
    let scores = r.list(Read::f);
    let cold = scorers::author_cold_start::AuthorColdStart { author_rules: std::sync::Arc::new(xai_feature_switches::AuthorRulesEvaluator) };
    let run = std::panic::AssertUnwindSafe(|| cold.apply_with_decisions(&q, &posts, &scores));
    let Ok(out) = std::panic::catch_unwind(run) else { return "panic".into() };
    let mut o: Vec<String> = out.scores.iter().map(|&s| bits(s)).collect();
    o.push(out.lift.as_ref().map_or("none".into(), |l| format!("{}:{}", l.index, l.rank)));
    o.extend((0..posts.len() + 1).filter_map(|i| out.lift_to_rank(i).map(|k| format!("{i}={k}"))));
    o.push(format!("t{}", script::with(|s| s.tick)));
    o.join(" ")
}
fn number(r: &mut Read) -> String {
    let (a, b, n) = (r.f(), r.f(), r.i());
    [bits(a + b), bits(a - b), bits(a * b), bits(a.max(b)), bits(a.min(b)), (a < b).to_string(), (a <= b).to_string(),
     (a == b).to_string(), (a.total_cmp(&b) as i8).to_string(), (a as usize).to_string(), bits(n as f64)].join(" ")
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for l in std::io::stdin().lines() {
        let l = l.unwrap(); let mut r = Read(l.split_whitespace());
        println!("{}", if r.s() == "case" { case(&mut r) } else { number(&mut r) });
    }
}
"""

# ---------------------------------------------------------------- Lean

# The runner parses the items when it starts, so one build serves every edit. `readItem` is the parser of `read_item`.
CHOOSE = """import ColdProof.Semantics
namespace ColdProof.Src
open ScoringInputs Bridge
initialize edit : Option (String × Option Rs) ← do
  match ← IO.getEnv "COLD_ITEM", ← IO.getEnv "COLD_TEXT" with
  | some name, some text => return some (name, readItem text)
  | _, _ => return none
def item (name text : String) : Rs :=
  match edit with
  | some (n, r) => if n == name then r.getD .nil else (readItem text).getD .nil
  | none => (readItem text).getD .nil
"""

LEAN_MAIN = """
import ColdProof.Model
open ColdProof
open Bridge (Val FloatModel)
namespace Arithmetic
def Scoring.rmax (a b : Float) : Float := if a < b then b else if a == a then a else b
namespace Scoring
@KEY@
end Scoring
@F64@
end Arithmetic

abbrev R := StateM (List String)
def s : R String := modifyGet fun l => (l.head!, l.tail!)
def i : R Int := return (← s).toInt!
def n : R Nat := return (← s).toNat!
def b : R Bool := return (← n) == 1
def f : R Float := return Float.ofBits (← n).toUInt64
def text : R String := do let x ← s; return if x == "_" then "" else x
def list {α} (g : R α) : R (List α) := do (List.range (← n)).mapM fun _ => g
def opt {α} (g : R α) : R (Option α) := do if ← b then some <$> g else return none
def bits (x : Float) : String := if x.isNaN then "nan" else toString x.toBits.toNat
def fm : FloatModel Float := Arithmetic.f64 fun x _ => x
def usize (x : Float) : Nat := x.toUInt64.toNat

def switches (W : World Float) : List (String × Val Float) := [@PARAMS@].map (defaultV W)
/-- A value for the switch, of the type that its default has. -/
def given : Val Float → R (Val Float)
  | .bool _ => .bool <$> b
  | .int t _ => .int t <$> i
  | .flt _ => .flt <$> f
  | .str _ => .str <$> text
  | v => pure v

structure Entry where
  post : Post Float
  age : Option Nat
  rules : Bool × Bool

def entry : R Entry := do
  let id ← n; let author ← n; let t ← b; let c ← b; let age ← opt n
  let reply ← opt n; let repost ← opt n; let followers ← opt i; let views ← opt n; let likes ← opt i; let code ← opt text
  let post : Post Float := {
    tweet_id := id, author_id := author, in_reply_to_tweet_id := reply, retweeted_tweet_id := repost,
    author_followers_count := followers, view_count_on_home := views, fav_count := likes, language_code := code }
  return { post := post, age := age, rules := (t, c) }

def case : R String := do
  let topics ← list i
  let base : World Float := {
    fm := fm, toUsize := usize, age := fun _ _ => none, slot := fun _ lo _ => lo, betaOk := fun _ _ => true,
    beta := fun _ a _ => a, rules := fun _ _ => false }
  let params ← (switches base).mapM fun (k, d) => do return (k, (← opt (given d)).getD d)
  let langs ← opt (list text)
  let slot ← n
  let draws := (← list f).toArray
  let posts ← list entry
  let scores ← list f
  -- as with a hash map that is filled in order, the last entry counts
  let last := posts.reverse
  let W : World Float := { base with
    age := fun t id => ((last.find? fun e => e.post.tweet_id == id && e.age.isSome).bind (·.age)).map (· + t * 977)
    slot := fun t lo hi => lo + (slot + t) % (hi - lo)
    betaOk := fun a b => decide (a > 0) && decide (b > 0)
    beta := fun t a b => draws[t % draws.size]! * (1 + a) - b / 16
    rules := fun p a => match last.find? fun e => e.post.author_id == a with
      | some e => if p == "AuthorIsTreatment" then e.rules.1 else if p == "AuthorIsControl" then e.rules.2 else false
      | none => false }
  let q : Query Float := { topic_ids := topics, understood_languages := langs, params := params }
  return match coldStartFn W [scorer, q.enc, .list (posts.map (·.post.enc)), flts scores] 0 with
  | .ok o t => match o with
    | .struct _ [("scores", .list xs), ("lift", l)] =>
      let lift := match l with
        | .none => "none"
        | .some (.struct _ [("index", .int .usize a), ("rank", .int .usize r)]) => s!"{a}:{r}"
        | _ => "?"
      let marks := (List.range (posts.length + 1)).filterMap fun k => match liftToRankFn W [o, usz k] 0 with
        | .ok (.some (.int .u32 r)) _ => some s!"{k}={r}"
        | .ok .none _ => none
        | _ => some "?"
      " ".intercalate (xs.map (fun | .flt x => bits x | _ => "?") ++ [lift] ++ marks ++ [s!"t{t}"])
    | _ => "?"
  | .panic => "panic"
  | .stuck w => "stuck " ++ w

def number : R String := do
  let x ← f; let y ← f; let k ← i
  let sign := match fm.total x y with | .lt => "-1" | .eq => "0" | .gt => "1"
  return " ".intercalate [bits (fm.add x y), bits (fm.sub x y), bits (fm.mul x y), bits (fm.max x y), bits (fm.min x y),
    toString (fm.lt x y), toString (fm.le x y), toString (fm.eq x y), sign, toString (usize x), bits (fm.ofInt k)]

def main : IO Unit := do
  if let some (_, none) := Src.edit then IO.println "refused"; return
  for l in (← (← IO.getStdin).readToEnd).splitOn "\\n" do
    if l != "" then
      let (kind, rest) := ((l.splitOn " ").head!, (l.splitOn " ").tail!)
      IO.println ((if kind == "case" then case else number).run rest).1
"""


def need(ok, why):
    if not ok:
        raise SystemExit(f"FAIL {why}")


def sh(args, text=None, **env):
    done = subprocess.run([str(a) for a in args], input=text, text=True, capture_output=True, cwd=ROOT, env={**os.environ, **env})
    need(done.returncode == 0, f"{' '.join(map(str, args[:4]))}\n{done.stdout[-3000:]}{done.stderr[-3000:]}")
    return done.stdout


def between(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)]


# ---------------------------------------------------------------- cases

SHORT = {"b": SWITCHES[:1] + SWITCHES[8:9] + SWITCHES[13:], "s": SWITCHES[1:2], "f": [SWITCHES[5], *SWITCHES[9:12]]}
KIND = {n: next((k for k, ns in SHORT.items() if n in ns), "n") for n in SWITCHES}
fl = lambda x: [struct.unpack("<Q", struct.pack("<d", x))[0]]
one = lambda x: [int(x) if isinstance(x, bool) else x]
opt = lambda x, g=one: [0] if x is None else [1, *g(x)]
seq = lambda xs, g=one: [len(xs), *(y for x in xs for y in g(x))]
LANGS = ["en", "EN", "En-gb", "en-gb", "he", "iw", "fil", "tl", "zxx", "und", "gl", "sp", "zh-cn", "zh", "ES", "_"]


def case(rng, plain):
    """`plain`: only the published defaults, and mostly posts that can pass."""
    n = rng.choice([0, 1, 15, 16, 17, 18, 19, 24]) if rng.random() < .5 else rng.randrange(25)
    if plain:
        n = rng.randrange(14, 26)
    good = rng.choice([.98, .9, .6])
    pick = lambda a, b: a if rng.random() < good else rng.choice(b)
    level = [rng.randrange(1, 80) / 8 for _ in range(4)]
    odd = [0.0, 0.0, -0.5, -0.0] + ([float("inf"), -float("inf"), float("nan"), 5e-324] if rng.random() < .1 else [])
    score = lambda: rng.choice(level) if rng.random() < .4 else rng.choice(odd) if rng.random() < .15 else rng.random() * 9
    small = rng.choice([1, .5, .2])

    def post(i):
        same = rng.random() < .1
        return [1000 if same else 1000 + i, i % 5, (i % 5) in (1, 2), (i % 5) in (2, 3),
                *opt(pick(rng.randrange(7_190_000_000_000), [7_200_000_000_000 - 977 * rng.randrange(20) + rng.randrange(2), 7_200_000_000_001, None])),
                *opt(pick(None, [1])), *opt(pick(None, [2])),
                *opt(pick(100 if rng.random() < small else 60000, [50000, 50001, -1, None])), *opt(pick(rng.randrange(200), [199, 200, None])),
                *opt(rng.choice([None, -3, 0, 5, 40, 500])), *opt(rng.choice([None, None, *LANGS]))]
    some = lambda x: None if plain or rng.random() < .5 else x
    values = {
        "EnableViewerColdStart": some(rng.random() < .97), "ColdStartTrackedIds": some(rng.choice(["_", "1003,x,,7", "1"])),
        "ColdStartFollowerCap": some(rng.choice([50000, 0, -5, 10 ** 12])), "ColdStartImpressionThreshold": some(rng.choice([200, 0, 100, 2 ** 32 - 1])),
        "ColdStartMaxPostAgeSecs": some(rng.choice([7200, 0, 3600, 2 ** 62])),
        "LowImpressionsMaxPositionRatio": some(rng.choice([.97, 1.0, .5, 1.5, -1.0, float("nan"), 1e300])),
        "ColdStartSlotMin": some(rng.choice([0, 1, 3, 15, 30])), "ColdStartSlotMax": some(rng.choice([1, 2, 6, 16, 90])),
        "EnableColdStartThompsonSampling": some(rng.random() < .7),
        "ColdStartBetaAlpha0": some(rng.choice([.75, 0.0, -1.0, float("nan"), 3.0])), "ColdStartBetaBeta0": some(rng.choice([49.25, 0.0, 1.0, float("nan")])),
        "ColdStartImpressionScale": some(rng.choice([1.0, .5, 0.0, 20.0, -1.0])), "ColdStartTsTopK": some(rng.choice([0, 1, 2, 5, 50])),
        "PhoenixMoeCodivertViewerIsTreatment": some(rng.random() < .3), "PhoenixMoeCodivertViewerIsControl": some(rng.random() < .4)}
    m = max(0, n + rng.choice([-9, -5, -1, 1])) if not plain and rng.random() < .25 else n
    row = ["case", *seq([4] if rng.random() < .05 else []), *(y for k in SWITCHES for y in opt(values[k], fl if KIND[k] == "f" else one)),
           *opt(rng.choice([None, None, 1]), lambda _: seq(rng.sample(LANGS, rng.randrange(5)))), rng.randrange(100),
           *seq([rng.random() for _ in range(rng.randrange(1, 9))], fl), *seq(range(n), post), *seq([score() for _ in range(m)], fl)]
    return " ".join(str(int(x) if isinstance(x, bool) else x) for x in row)


def example(n, small, order=None, draws=(.5,)):
    """A row for the posts and scores of an example. `small`: index: (views, likes) of the small accounts. `order`: the post at
    each place of the list. Every switch has its default."""
    order = list(order or range(n))
    row = ["case", 0, *[0] * len(SWITCHES), 0, 0, *seq(draws, fl), n]
    for i in order:
        views, likes = small.get(i, (5000, 50))
        row += [i, i, 0, 0, 1, 3_600_000_000_000, 0, 0, 1, 300 if i in small else 60000, 1, views, 1, likes, 0]
    return " ".join(map(str, row + seq([100 - i for i in order], fl)))


def examples():
    """(name, row, scores that come back, lift, posts in the order of the selector). Places in the list count from zero."""
    down, first = [100 - i for i in range(19)], [16, *(i for i in range(18) if i != 16)]
    # Readings 1 to 3 are ages and 4 to 6 are draws. The stand-in returns draw * (1 + a) - b / 16.
    beta = [(.75, 199.25), (10.75, 79.25), (8.75, 81.25)]
    draws = lambda f: [0.0] * 4 + [(f(a, b) + b / 16) / (1 + a) for a, b in beta]
    return [
        ("raised_still_17th", example(18, {16: (40, 2)}), [*down[:16], 85, 83], "16:15", list(range(18))),
        ("raised_to_16th", example(18, {16: (40, 2)}, first), [85, *down[:16], 83], "0:15", [*range(1, 16), 0, 16, 17]),
        ("lifted_from_first", example(18, {0: (40, 2)}), down[:18], "0:15", list(range(18))),
        ("better_post_takes_it", example(18, {0: (40, 2), 16: (40, 2)}), down[:18], "0:15", list(range(18))),
        ("likes_can_decide", example(19, {0: (150, 0), 16: (40, 10), 17: (40, 8)}, draws=draws(lambda a, b: a / (a + b))),
         [*down[:16], 85, *down[17:]], "16:15", list(range(19))),
        ("draw_decides", example(19, {0: (150, 0), 16: (40, 10), 17: (40, 8)}, draws=draws(lambda a, b: b / (a + b))),
         down, "0:15", list(range(19)))]


def build_selector(up, out):
    """X's selector.rs with the driver of checks/SelectorOrder.py."""
    out.mkdir()

    def rustc(name, text, *options):
        (out / f"{name}.rs").write_text(text)
        sh(["rustc", "--edition=2021", "-Awarnings", "-L", out, "--out-dir", out, "--crate-name", name, *options, out / f"{name}.rs"])
    rustc("xai_stats_macro", SelectorOrder.ATTRIBUTES, "--crate-type=proc-macro")
    for name, text in SelectorOrder.CRATES.items():
        rustc(name, text, "--crate-type=rlib", "--extern", "xai_stats_macro")
    rustc("driver", SelectorOrder.CRATE.replace("UPSTREAM", str(up)) + f'#[path = "{up / SELECTOR}"] pub mod selector;\n'
          + SelectorOrder.DRIVER.replace("MODULE", "selector") + "fn main() { driver_selector::main() }\n",
          *(x for n in ("xai_stats_macro", *SelectorOrder.CRATES) for x in ("--extern", n)))
    return out / "driver"


def numbers():
    edge = [0.0, -0.0, 1.0, -1.0, .97, 16.49, 5e-324, 1e300, -1e300, 2.0 ** 63, 2.0 ** 64, 2.0 ** 64 - 2048, float("inf"), -float("inf"), float("nan")]
    ints = [0, 1, 2 ** 53 + 1, -7, 2 ** 63 - 1, 50000]
    # f64::max and f64::min may return either zero if the signs differ
    rows = [(a, b, ints[(i + j) % 6]) for i, a in enumerate(edge) for j, b in enumerate(edge) if a or b or fl(a) == fl(b)]
    rows += [(.97 * k, float(k), k) for k in range(400)]
    return ["number " + " ".join(map(str, [*fl(a), *fl(b), k])) for a, b, k in rows]


# ---------------------------------------------------------------- edits

# Item, a text that occurs once in it, its replacement, and the proof module that must fail, if it is tried
ZEROS_PASS = ("positions", "usize::MAX; scores.len()", "0; scores.len()", None)
EDITS = [
    ("positions", "**s != 0.0", "**s > 0.0", None),
    ("positions", ".then(a.cmp(&b))", ".then(b.cmp(&a))", "Places"),
    ZEROS_PASS,
    ("target", "random_range(lo..hi)", "random_range(lo..hi + 1).min(hi)", None),
    ("target", "b.total_cmp(a)", "a.total_cmp(b)", None),
    ("pickByScore", ".then(i.cmp(&j))", ".then(j.cmp(&i))", None),
    ("pickThompson", "top_k == 0 ||", "", None),
    ("pickThompson", "b.1.total_cmp(&a.1)", "a.1.total_cmp(&b.1)", None),
    ("sampleReward", ".max(0) as f64).min(n)", ".max(0) as f64)", None),
    ("sampleReward", "beta0 + (n - x).max(0.0)", "beta0 + n", "Draws"),
    ("applyColdStart", "age <= params.max_post_age", "age < params.max_post_age", None),
    ("applyColdStart", "positions[*i] < max_cold_start_slot", "positions[*i] <= max_cold_start_slot", "Whole"),
    ("applyColdStart", "imp < params.impression_threshold", "imp <= params.impression_threshold", None),
    ("applyColdStart", "effective[best_idx].max(target)", "target", None),
    ("baseEligible", "<= follower_cap", "< follower_cap", "Leaves"),
    ("baseEligible", "c.in_reply_to_tweet_id.is_none()\n        && ", "", None),
    ("corpusEligible", "ViewerArm::Control => corpus == AuthorCorpus::Control", "ViewerArm::Control => corpus == AuthorCorpus::NotBucketed", None),
    ("viewerArm", "(true, _) => ViewerArm::Treatment", "(true, _) => ViewerArm::Control", None),
    ("readable", "*alias == lowercase", "*alias == language.as_str()", None),
    ("viewerLanguages", ".any(|language| !", ".any(|language| ", None),
    ("applyWithDecisions", "query.is_topic_request()", "!query.is_topic_request()", None),
    ("decide", "if !params.enabled {", "if params.enabled {", None),
    ("liftToRank", "lift.index == index", "lift.index <= index", None),
    ("pColdStartSlotMin", "    15\n", "    14\n", None),
    ("pLowImpressionsMaxPositionRatio", "0.97", "0.9", None),
]
# Item, text, replacement, and what the parser or the evaluator has to say
REFUSED = [
    ("pickByScore", ".copied()", ".rev()", "stuck rev"),
    ("applyColdStart", ".map(|(i, _)| i)", ".filter(|(_, c)| duration_since_creation_opt(c.tweet_id).is_some()).map(|(i, _)| i)", "stuck lazy effect"),
    ("target", "let hi = params.slot_max.min(ranked.len());", "let hi = params.slot_top.min(ranked.len());", "stuck slot_top"),
    ("target", "if lo >= hi {", "while lo >= hi {", "refused"),
    ("corpusEligible", "ViewerArm::Holdout => true", "ViewerArm::Holdout => unsafe { true }", "refused"),
]


def altered(up, name, old, new):
    """(path, text of the file, item, edited item)"""
    path, first = next((p, f) for n, p, f in ITEMS if n == name)
    text = (up / path).read_text()
    item = cut(text, first, path)
    need(item.count(old) == 1 and text.count(item) == 1, f"{name} has {item.count(old)} copies of {old!r}")
    return path, text, item, item.replace(old, new)


# ---------------------------------------------------------------- the lifted zero

def scores_of(row):
    """The bits of the scores of a row of `case` or `example`, read in the order in which `case` writes them."""
    words = iter(row.split()[1:])
    n = lambda: int(next(words))
    many = lambda g: [g() for _ in range(n())]
    maybe = lambda g: g() if n() else None
    skip = lambda: next(words)
    many(n)
    for _ in SWITCHES:
        maybe(skip)
    maybe(lambda: many(skip))
    n(), many(n), many(lambda: [*(n() for _ in range(4)), *(maybe(skip) for _ in range(7))])
    scores = many(n)
    need(next(words, None) is None, f"words after the scores: {row}")
    return scores


def zero_tie(row, line):
    """(index, score, target) if the lift in `line` is the `max` of two zeros of different sign, else None."""
    scores, words = scores_of(row), line.split()
    lift = re.fullmatch(r"(\d+):(\d+)", words[len(scores)]) if len(words) > len(scores) else None
    i, rank = map(int, lift.groups()) if lift else (len(scores), 0)
    if max(i, rank) >= len(scores):
        return None
    # `cold_start_target`: the score at `rank`, sorted down by `total_cmp`
    target = sorted(scores, key=lambda b: b if b < 2 ** 63 else 2 ** 63 - 1 - b, reverse=True)[rank]
    return (i, str(scores[i]), str(target)) if {scores[i], target} == {0, 2 ** 63} else None


def agree(row, theirs, ours, edit=None):
    """Whether the lines of Rust and Lean are the same. In a `zero_tie` under ZEROS_PASS, the lifted score is instead the
    first operand in Lean, as `Scoring.rmax` says, and either operand in Rust. Every other word is still the same."""
    tie = zero_tie(row, ours) if edit == ZEROS_PASS else None
    if not tie:
        return theirs == ours
    i, score, target = tie
    words = ours.split(" ")
    return words[i] == score and theirs in (ours, " ".join([*words[:i], target, *words[i + 1:]]))


def check_agree():
    """`agree` takes the two zeros where it may, and nothing else."""
    P, N, high = 0, 2 ** 63, [fl(20.0 - i)[0] for i in range(16)]

    def lines(scores, i, rank=15):
        """A row with these scores, and what comes back if post `i` is lifted and gets the given score."""
        row = example(18, {}).rsplit(" ", 18)[0] + " " + " ".join(map(str, scores))
        return row, lambda got, lift=f"{i}:{rank}", mark=f"{i}={rank}", t="t3", **other: " ".join(
            [*(str(got if k == i else other.get(f"s{k}", s)) for k, s in enumerate(scores)), lift, mark, t])
    # The post at 14 or 16 is lifted, and the zero of the other sign is the target, at rank 15
    for first, second, i, scores in ((P, N, 14, [*high[:14], P, N, N, N]), (N, P, 16, [*high[:15], P, N, N])):
        row, line = lines(scores, i)
        yes = lambda x, y, edit=ZEROS_PASS: need(agree(row, x, y, edit), f"agree refuses\n{x}\n{y}")
        no = lambda x, y, edit=ZEROS_PASS: need(not agree(row, x, y, edit), f"agree takes\n{x}\n{y}")
        ours = line(first)
        yes(line(first), ours)
        yes(line(second), ours)
        for edit in (None, *(e for e in EDITS if e != ZEROS_PASS)):
            yes(ours, ours, edit)
            no(line(second), ours, edit)
        for x in (first, second):
            no(line(x), line(second))  # Lean returns its first operand, even where Rust returns the other
        for x in (1, N + 1, high[0], "nan"):
            no(line(x), ours)
            no(line(x), line(x))
        for x in (first, second):
            for other in ({"s17": P}, {"s0": high[1]}, {"lift": f"{i}:16"}, {"lift": "13:15"}, {"lift": "none"}, {"mark": f"{i}=14"}, {"t": "t4"}):
                no(line(x, **other), ours)
            for bad in (line(x) + " t3", line(x).rsplit(" ", 1)[0], line(x).split(" ", 1)[1], "panic", ""):
                no(bad, ours)
        for bad in ("none", f"{i}:18", "18:15"):  # no lift, or a place that does not exist
            no(line(second, lift=bad), line(first, lift=bad))
    # Not two zeros of different sign: equal zeros, a zero and another target, another score and a zero
    for scores, i in (([*high[:14], P, P, N, N], 14), ([*high[:15], N, N, N], 16), ([*high, P, N], 16), ([*high[:15], 1, P, N], 16),
                      ([*high[:14], P, N, N, N], 3)):
        row, line = lines(scores, i)
        for x in {P, N, *scores}:
            for y in {P, N, *scores}:
                need(agree(row, line(x), line(y), ZEROS_PASS) == (x == y), f"agree on {x} and {y} for a lift of {scores[i]} in {scores}")


# In the order of their imports
BASE = ["Bridge/Syntax", "Bridge/Semantics", "ScoringInputProof/Reader", "ScoringInputProof/Semantics", "ColdProof/Attr", "ColdProof/Semantics"]
# What Lean says of a proof that no longer closes, as against a missing name or file
BROKEN = r"unsolved goals|`simp` made no progress"
PROOFS = ["Leaves", "Lists", "Places", "Draws", "Whole"]


def main(up):
    check_agree()
    for path in (COLD, QUERY, PARAMS):
        need(sha256((up / path).read_bytes()).hexdigest() == DIGESTS[path], f"{path} is not the pinned file")
    need(sha256((up / SELECTOR).read_bytes()).hexdigest() == SELECTOR_DIGEST, f"{SELECTOR} is not the pinned file")
    ours, real = (ROOT / "ColdProof/Source.lean").read_text(), render(up)
    need(ours == real, "ColdProof/Source.lean is not what upstream says")
    for name, path, first in ITEMS:
        item = cut((up / path).read_text(), first, path)
        k = len(item) // 2
        need(ours.count(f'cold_item {name} r##"{item}"##\n') == 1 and ours.replace(item, item[:k] + "~" + item[k + 1:]) != real, name)
    print(f"{len(ITEMS)} items match three pinned upstream files, and a changed character in any of them is noticed", flush=True)

    rng = random.Random(706805)
    slices = [[case(rng, i % 2 == 0) for i in range(260)] for _ in range(4)]
    slices[0] += numbers()
    pool_of_cases = [case(rng, i % 3 == 0) for i in range(4000)]

    with TemporaryDirectory(prefix="cold-start-") as temp, ThreadPoolExecutor(3) as pool, ThreadPoolExecutor(2) as rust:
        work = Path(temp)
        lib = work / "lib"
        lib.mkdir()
        for name, body, deps in CRATES:
            (lib / f"{name}.rs").write_text(body)
            sh(["rustc", "--edition=2024", "-Awarnings", "-O", "--crate-type=rlib", "--crate-name", name, "-L", lib, "--out-dir", lib, lib / f"{name}.rs",
                *(x for d in deps for x in ("--extern", f"{d}={lib}/lib{d}.rlib"))])

        def binary(i, edit=None):
            """X's files, or a copy with one edit."""
            text = {p: (up / p).read_text() for p in (COLD, QUERY, PARAMS)}
            if edit:
                path, whole, item, changed = altered(up, *edit[:3])
                text[path] = whole.replace(item, changed)
            top = work / f"rust{i}"
            (top / "scorers").mkdir(parents=True)
            (top / "scorers/author_cold_start.rs").write_text(text[COLD])
            (top / "params.rs").write_text(text[PARAMS])
            sets = "".join(f"    set!({KIND[n]}: {n});\n" for n in SWITCHES)
            topic = cut(text[QUERY], "    pub fn is_topic_request(", QUERY)
            (top / "main.rs").write_text(RUST_MAIN.replace("@TOPIC@", topic).replace("@SETS@", sets))
            sh(["rustc", "--edition=2024", "-Awarnings", "-L", lib, *(x for n, _, _ in CRATES for x in ("--extern", f"{n}={lib}/lib{n}.rlib")),
                top / "main.rs", "-o", top / "run"])
            return top / "run"

        def module(m, out, *path, root=ROOT, code=False):
            (out / m).parent.mkdir(parents=True, exist_ok=True)
            sh(["lean", "-DwarningAsError=true", "-R", root, "-o", out / f"{m}.olean", *(["-c", out / f"{m}.c"] if code else []), root / f"{m}.lean"],
               LEAN_PATH=":".join(map(str, [out, *path])), LEAN_NUM_THREADS="1")
            if code:
                return rust.submit(sh, ["leanc", "-c", "-O1", "-o", out / f"{m}.o", out / f"{m}.c"])

        selector = rust.submit(build_selector, up, work / "selector")
        builds = [rust.submit(binary, i, e) for i, e in enumerate([None] + EDITS)]
        plain, top = work / "lean", work / "own"
        objects = [module(m, plain, code=True) for m in BASE]
        (top / "ColdProof").mkdir(parents=True)
        (top / "ColdProof/Source.lean").write_text(CHOOSE + re.sub(r"^cold_item (\w+) ", r'def \1 : Rs := item "\1" ', real[len(HEADER):], flags=re.M))
        (top / "ColdProof/Model.lean").write_text((ROOT / "ColdProof/Model.lean").read_text())
        scoring, machine = (ROOT / "Scoring.lean").read_text(), (ROOT / "MachineBridge.lean").read_text()
        need("def rmax (a b : α) : α := if lt a b then b else if beq a a then a else b" in scoring, "Scoring.rmax has changed")
        (top / "Runner.lean").write_text(LEAN_MAIN.replace("@KEY@", between(scoring, "def totalKey", "\n\n"))
                                         .replace("@F64@", between(machine, "def rmin", "\nsection\n"))
                                         .replace("@PARAMS@", ", ".join(f"Src.p{n}" for n in SWITCHES)))
        native = work / "native"
        shutil.copytree(plain, native, ignore=shutil.ignore_patterns("*.c", "*.o"))

        def trial(i):
            """The proofs, given the text of one edit."""
            name, old, new, stop = EDITS[i]
            _, _, item, changed = altered(up, name, old, new)
            here, out = work / f"edit{i}", work / f"edit{i}.out"
            shutil.copytree(plain, out, ignore=shutil.ignore_patterns("*.c", "*.o"))
            (here / "ColdProof").mkdir(parents=True)
            for m in ("Model", *PROOFS):
                (here / f"ColdProof/{m}.lean").write_text((ROOT / f"ColdProof/{m}.lean").read_text())
            (here / "ColdProof/Source.lean").write_text(real.replace(f'cold_item {name} r##"{item}"##', f'cold_item {name} r##"{changed}"##'))
            for m in ("Source", "Model", *PROOFS[:PROOFS.index(stop)]):
                module(f"ColdProof/{m}", out, root=here)
            done = subprocess.run(["lean", "-DwarningAsError=true", "-R", here, here / f"ColdProof/{stop}.lean"], text=True, capture_output=True,
                                  cwd=ROOT, env={**os.environ, "LEAN_PATH": str(out), "LEAN_NUM_THREADS": "1"})
            why = re.findall(r"^\S+\.lean:\d+:\d+: error: (.*)", done.stdout, re.M)
            need(done.returncode and why and all(re.match(BROKEN, w) for w in why), f"edit {i} of {name} and {stop}: {why[:9]} {done.stderr[-500:]}")

        trials = [pool.submit(trial, i) for i, e in enumerate(EDITS) if e[3]]
        objects += [module(m, native, root=top, code=True) for m in ("ColdProof/Source", "ColdProof/Model", "Runner")]
        for x in objects:
            x.result()
        runner = work / "runner"
        sh(["leanc", "-o", runner, *(plain / f"{m}.o" for m in BASE), *(native / f"{m}.o" for m in ("ColdProof/Source", "ColdProof/Model", "Runner"))])
        lean = lambda rows, **env: sh([runner], "\n".join(rows), **env).splitlines()
        theirs = lambda i, rows: sh([builds[i].result()], "\n".join(rows)).splitlines()

        def same(a, b, what, rows, edit=None):
            need(len(a) == len(b) == len(rows), f"{what}: {len(a)} rows from Rust and {len(b)} from Lean for {len(rows)}")
            for x, y, t in zip(a, b, rows):
                need(agree(t, x, y, edit), f"{what}\n{t}\nRust {x}\nLean {y}")

        found = [pool.submit(lean, rows) for rows in slices]
        lifts = panics = cases = 0
        for i, (rows, x) in enumerate(zip(slices, found)):
            want = theirs(0, rows)
            same(want, x.result(), f"slice {i}", rows)
            want = [r.split() for r, t in zip(want, rows) if t[0] == "c"]
            cases += len(want)
            panics += sum(r == ["panic"] for r in want)
            lifts += sum(r != ["panic"] and "none" not in r for r in want)
        need(cases / 5 < lifts < cases * .9 and panics > 5, f"{lifts} lifts and {panics} panics in {cases} cases")
        print(f"{cases} random requests: rustc and Lean agree on every score bit, lift and reading. {lifts} lifted a post, {panics} panicked in both")
        print(f"{len(numbers())} rows of f64 arithmetic and casts agree", flush=True)

        shown = examples()
        rows = [row for _, row, *_ in shown]
        got = theirs(0, rows)
        same(got, lean(rows), "examples", rows)
        for (name, _, scores, lift, _), line in zip(shown, got):
            need(line.split()[:len(scores) + 1] == [*(str(fl(x)[0]) for x in scores), lift], f"{name} in rustc: {line}")
        # A candidate of 16 bytes and one of 256, as `PostCandidate` is large
        for pad in (0, 240):
            out = sh([selector.result()], SelectorOrder.encode([(pad, scores) for _, _, scores, _, _ in shown])).splitlines()
            for (name, *_, order), line in zip(shown, out, strict=True):
                need(SelectorOrder.ints(line.split(";")[0]) == order, f"{name} in X's selector: {line}")
        luck = random.Random(17)
        result = lambda rows: [line.rsplit(" t", 1)[0] for line in theirs(0, rows)]
        chance = [[luck.random() * 9 for _ in range(7)] for _ in range(300)]
        two = set(result([example(18, {0: (199, 0), 16: (40, 40)}, draws=d) for d in chance]))
        need(len(two) == 1, "a draw matters with two passing posts")
        three = set(result([example(19, {0: (150, 0), 16: (40, 10), 17: (40, 8)}, draws=d) for d in chance]))
        need(len(three) == 2, f"{len(three)} results with three passing posts")
        print(f"{len(shown)} examples: rustc, Lean and X's selector give the scores, lifts and places of the theorems")
        print(f"{len(chance)} sets of draws: one result with two passing posts, {len(three)} with three", flush=True)

        published = theirs(0, pool_of_cases)

        def edited(i):
            name, old, new, _ = EDITS[i]
            changed = altered(up, name, old, new)[3]
            want = theirs(i + 1, pool_of_cases)
            differ = [k for k, (x, y) in enumerate(zip(want, published)) if x != y]
            need(differ, f"edit {i} of {name} changes nothing")
            keep = sorted(set(differ[:30]) | set(range(10)))
            same([want[k] for k in keep], lean([pool_of_cases[k] for k in keep], COLD_ITEM=name, COLD_TEXT=changed), f"edit {i} of {name}",
                 [pool_of_cases[k] for k in keep], EDITS[i])
            return len(differ)

        moved = list(pool.map(edited, range(len(EDITS))))
        print(f"{len(EDITS)} edits: each changes between {min(moved)} and {max(moved)} of {len(pool_of_cases)} results in rustc, "
              "and Lean gives the new results too")

        def refuse(i):
            name, old, new, says = REFUSED[i]
            got = lean(pool_of_cases[:40], COLD_ITEM=name, COLD_TEXT=altered(up, name, old, new)[3])
            need(says in got, f"{new!r} was given a meaning")

        list(pool.map(refuse, range(len(REFUSED))))
        print(f"{len(REFUSED)} texts outside the fragment are stuck or do not parse", flush=True)
        for x in trials:
            x.result()
        print(f"The proofs fail for each of the {len(trials)} edits that they were given")
    print("PASS")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--write"] and len(sys.argv) == 3:
        (ROOT / "ColdProof/Source.lean").write_text(render(Path(sys.argv[2])))
    else:
        need(len(sys.argv) == 2, __doc__)
        main(Path(sys.argv[1]).resolve())
