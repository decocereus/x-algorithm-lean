#!/usr/bin/env python3
"""Check PageRerank.lean and PageProof/ against an upstream checkout.

    python3 -B checks/PageRerank.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte. What they take from the text around them must hold: the order of the
   scorers, that neither page scorer replaces `run` or `update_all`, and the types of the fields. Each of a list of altered copies must be
   noticed. The texts in PageProof/Changed.lean must be upstream with one edit each. The texts of the selector are compared by the
   function of TopKSelection.py.
2. Upstream's two scorer files, candidate-pipeline/scorer.rs, selector.rs and top_k_score_selector.rs are compiled without edits, with
   stand-ins for other files and crates. The tests of the two scorer files must pass.
3. On random pages of up to 12 posts the program runs `enable`, `Scorer::run` and `update_all` of both scorers and then the selector. Lean
   runs the parsed texts, and Python computes what the theorems state. All three must agree on every score and probability, bit for bit,
   and on what is selected. On small pages the metric calls must agree too. Pages of 40 to 199 posts are compared between Rust and Python only.
4. The requests of PageProof/Examples.lean give the same order in compiled Rust. On the three pages of PageProof/Cut.lean, compiled Rust
   must select other posts than the 50 that were chosen first.
5. With a NaN among the scores, compiled Rust must panic or keep every post and every score.
6. Each edit must change compiled Rust, and Lean must follow it.
7. Texts outside the fragment have no tree, and a forged proof that an altered text parses to the published tree must fail when the kernel
   replays it.

It does not compile the proofs. VerifyAll.py compiles them and reads their axioms. Lean's `Float.exp` and Rust's `f64::exp` both call the C
library here. Needs lean, leanchecker and rustc on PATH, and the Python standard library. Work happens in a temporary folder.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import math
import random
import re
import shutil
import struct
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import RunnerComposition
import TopKSelection as Top

ROOT = Path(__file__).resolve().parent.parent
MINE, UPDATES, CHANGED = "PageProof/Source.lean", "OutcomeProof/Source.lean", "PageProof/Changed.lean"
DECODE, EXPLORE = "home-mixer/scorers/page_decode_rerank_scorer.rs", "home-mixer/scorers/page_rl_exploration_scorer.rs"
SCORER, PARAMS = "candidate-pipeline/scorer.rs", "home-mixer/params/param.rs"
CANDIDATE, PIPELINE, PHOENIX = "home-mixer/models/candidate.rs", "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs", "home-mixer/scorers/phoenix_scorer.rs"
# Lean file, Lean name, upstream file, start of the item
ITEMS = [
    (MINE, "byScoreDesc", DECODE, "fn by_score_desc("), (MINE, "decodedOnTop", DECODE, "pub(crate) fn decoded_on_top("),
    (MINE, "recordRerank", DECODE, "fn record_rerank("), (MINE, "picksApplied", DECODE, "const PICKS_APPLIED_METRIC"), (MINE, "failOpen", DECODE, "const FAIL_OPEN_METRIC"),
    (MINE, "decodeEnable", DECODE, "    fn enable("), (MINE, "decodeScore", DECODE, "    async fn score("),
    (MINE, "minTemperature", EXPLORE, "const MIN_TEMPERATURE"), (MINE, "requestsMetric", EXPLORE, "const REQUESTS_METRIC"),
    (MINE, "samplePlackettLuce", EXPLORE, "fn sample_plackett_luce<"), (MINE, "topKByScore", EXPLORE, "fn top_k_by_score("),
    (MINE, "exploreTopK", EXPLORE, "pub(crate) fn explore_top_k<"), (MINE, "recordRequest", EXPLORE, "fn record_request("),
    (MINE, "exploreEnable", EXPLORE, "    fn enable("), (MINE, "exploreScore", EXPLORE, "    async fn score("),
    (MINE, "enablePageDecodeRerank", PARAMS, "param! EnablePageDecodeRerank"), (MINE, "enablePageRlExploration", PARAMS, "param! EnablePageRlExploration"),
    (MINE, "pageRlExplorationTemperature", PARAMS, "param! PageRlExplorationTemperature"), (MINE, "pageRlExplorationTopK", PARAMS, "param! PageRlExplorationTopK"),
    (UPDATES, "decodeUpdate", DECODE, "    fn update("), (UPDATES, "exploreUpdate", EXPLORE, "    fn update("),
    (UPDATES, "scorerRun", SCORER, "    async fn run("), (UPDATES, "updateAll", SCORER, "    fn update_all("),
]
# Text that no item holds and the proofs or the notes rely on.
FIXED = [
    (DECODE, "pub struct PageDecodeRerankScorer;\n"), (EXPLORE, "pub struct PageRlExplorationScorer;\n"),
    (EXPLORE, "pub(crate) struct ExploredPage {\n    pub scores: Vec<Option<f64>>,\n    pub slot_probs: Vec<Option<f64>>,\n}\n"),
    (EXPLORE, "struct SlotPick {\n    pool_index: usize,\n    prob: f64,\n}\n"),
    (CANDIDATE, "#[derive(Clone, Debug, Default, Serialize, Deserialize)]\npub struct PostCandidate {\n"),
    (CANDIDATE, "    pub page_decode_slot: Option<u32>,\n"), (CANDIDATE, "    pub page_rl_exploration_prob: Option<f64>,\n"),
    ("home-mixer/models/query.rs", "    pub has_cached_posts: bool,\n"),
    (PIPELINE, "            vm_ranker,\n            Box::new(PageDecodeRerankScorer),\n            Box::new(PageRlExplorationScorer),\n        ];\n\n        let selector = TopKScoreSelector;\n"),
    ("candidate-pipeline/candidate_pipeline.rs", "let scorers: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();"),
    (PHOENIX, "                    page_decode_slot: decode_slot.map(|&(slot, _)| slot),\n"),
]
IMPLS = [(DECODE, "impl Scorer<ScoredPostsQuery, PostCandidate> for PageDecodeRerankScorer {\n"),
         (EXPLORE, "impl Scorer<ScoredPostsQuery, PostCandidate> for PageRlExplorationScorer {\n")]
# Lean name: the item it is made of, the text that is replaced, what replaces it
EDITS = {
    "ignoreSlots": ("decodedOnTop", "    picks.sort_unstable();\n\n", "\n"),
    "keepScores": ("decodedOnTop", "scores[by_score[rank]]", "scores[index]"),
    "repeatPicks": ("decodedOnTop", ".filter(|&index| !is_picked[index])", ".filter(|&index| is_picked[index] || !is_picked[index])"),
    "noGuard": ("exploreScore", "query.params.get(EnablePageDecodeRerank)\n", "!query.params.get(EnablePageDecodeRerank)\n"),
    "wrongPlace": ("exploreTopK", "explored.scores[candidate_index] = scores[pool[slot]];", "explored.scores[pool[slot]] = scores[candidate_index];"),
    "strictDraw": ("samplePlackettLuce", "if draw <= 0.0", "if draw < 0.0"),
}
REFUSED = {
    "`loop`": ("samplePlackettLuce", "while !remaining.is_empty() {", "loop {"),
    "`unsafe`": ("samplePlackettLuce", "remaining.remove(chosen);", "unsafe { remaining.remove(chosen) };"),
    "a labelled loop": ("samplePlackettLuce", "while !remaining.is_empty() {", "'all: while !remaining.is_empty() {"),
    "a macro it does not know": ("exploreTopK", "vec![None; scores.len()]", "list![None; scores.len()]"),
}
CASES, LARGE, NANS, FEW, WORKERS = 800, 400, 600, 150, 3
fail, need, read, run = RunnerComposition.fail, RunnerComposition.need, RunnerComposition.read, RunnerComposition.run
INF, NAN = math.inf, math.nan


# --- Source text ------------------------------------------------------------------

def cut(text, first, path):
    if first.startswith("param! "):
        found = re.findall(rf"^param!\(\s*{first[7:]},.*?\);", text, re.M | re.S)
        if len(found) != 1:
            raise ValueError(f"{path}: {first} occurs {len(found)} times")
        return found[0]
    return Top.cut(text, first, path)


ENTRY = re.compile(r'^(?:page|rust|outcome)_item (\w+) r##"(.*?)"##$', re.M | re.S)


def problems(files, lean):
    found = []
    mine = {f: ENTRY.findall(lean[f]) for f in (MINE, UPDATES, CHANGED)}
    for file, name, path, first in ITEMS:
        try:
            if [t for n, t in mine[file] if n == name] != [cut(files[path], first, path)]:
                found.append(f"{name} differs from {path}")
        except ValueError as e:
            found.append(str(e))
    if [n for n, _ in mine[MINE]] != [n for f, n, _, _ in ITEMS if f == MINE]:
        found.append(f"{MINE} embeds other texts")
    for path, text in FIXED:
        if files[path].split("#[cfg(test)]")[0].count(text) != 1:
            found.append(f"{path} does not have {text.strip().splitlines()[0]!r} once")
    for path, head in IMPLS:
        body = files[path].split(head)
        names = re.findall(r"^    (?:async )?fn (\w+)", body[1].split("\n}\n")[0], re.M) if len(body) == 2 else []
        if names != ["enable", "score", "update"]:
            found.append(f"{path} implements {names}")
    have = dict(mine[MINE])
    want = [(n, have.get(item, "").replace(old, new)) for n, (item, old, new) in EDITS.items()]
    if mine[CHANGED] != want or any(have.get(item, "").count(old) != 1 for item, old, _ in [*EDITS.values(), *REFUSED.values()]):
        found.append(f"{CHANGED} has other edits")
    for name, text in lean.items():
        if name not in (MINE, UPDATES, CHANGED) and re.search(r"^\s*\w+_items?\s", text, re.M):
            found.append(f"{name} embeds a text")
    return found


def altered(files, lean):
    """Every altered copy must be noticed. Returns how many there were."""
    def other(text):
        k = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:k] + text[k].swapcase() + text[k + 1:]

    copies = [(files, path, text, other(text)) for path, text in FIXED]
    copies += [(files, path, head, head + "    fn update_all(&self, _: &mut [PostCandidate], _: Vec<Result<PostCandidate, String>>) {}\n") for path, head in IMPLS]
    for file, name, path, first in ITEMS:
        text = cut(files[path], first, path)
        copies += [(files, path, text, other(text)), (lean, file, f'{name} r##"{text}"##', f'{name} r##"{other(text)}"##')]
        if "\n" in text:
            copies.append((lean, file, f'{name} r##"{text}"##', f'{name} r##"{text}"##'.replace("\n", "\r\n")))
    copies += [(lean, CHANGED, new, new + " ") for _, _, new in EDITS.values() if lean[CHANGED].count(new) == 1]
    copies.append((lean, "PageRerank.lean", "namespace PageRerank\n", 'namespace PageRerank\nrust_item own r##"fn f() {}"##\n'))
    for group, name, old, new in copies:
        need(group[name].count(old) == 1 and old != new, f"cannot alter {name}: {old[:60]!r}")
        changed = {**group, name: group[name].replace(old, new)}
        need(problems(*((changed, lean) if group is files else (files, changed))), f"a change to {name} is not noticed: {old[:60]!r}")
    return len(copies)


# --- Pages ------------------------------------------------------------------------

bits = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]
opt = lambda x, f=lambda x: x: "-" if x is None else str(f(x))
key = lambda x: -INF if x is None else x


def page(posts, decode=0, explore=0, top_k=64, temperature=0.2, draws=(), cached=0, receiver=1):
    """`posts` are (score, slot, carousel only, id)."""
    return dict(posts=[(*p, *(None, 0, 7)[len(p) - 1:]) for p in posts], decode=decode, explore=explore, top_k=top_k, temperature=temperature,
                draws=[*draws, *[0.5] * (len(posts) - len(draws))], cached=cached, receiver=receiver)


def encode(c):
    head = [c["cached"], c["decode"], c["explore"], c["top_k"], bits(c["temperature"]), c["receiver"], ",".join(str(bits(x)) for x in c["draws"]) or "-"]
    return ";".join([" ".join(map(str, head)), *(f"{i} {opt(s, bits)} {opt(slot)} {only}" for s, slot, only, i in c["posts"])])


def pages(rng, count, sizes=(0, 1, 2, 3, 3, 4, 4, 5, 6, 8, 12)):
    out = []
    for k in range(count):
        n = rng.choice(sizes)
        kind = rng.randrange(4)
        pool = [None, 0.0, -0.0, 1.0, 1.0, 2.0, -1.0, -INF, *([INF] if kind == 3 else [])]
        score = lambda: rng.choice(pool) if kind else rng.uniform(-2, 2)
        slot = lambda: None if rng.random() < 0.5 else rng.choice([0, 1, 2, 3, 7, 7, 2**32 - 1])
        some = rng.random() < 0.7
        posts = [(score(), slot() if some else None, int(rng.random() < 0.1), rng.choice([7, 7, 8, 9, 10])) for _ in range(n)]
        draws = [rng.choice([0.0, 1 - 2**-53, 0.5]) if rng.random() < 0.2 else rng.random() for _ in range(n)]
        out.append(page(posts, rng.random() < 0.6, rng.random() < 0.7, rng.choice([0, 1, 2, 3, 5, max(n, 1), n + 1, 64]),
                        rng.choice([0.2, 0.2, 1.0, 5.0, 0.0, -3.0, 1e-9, NAN, INF]), draws, rng.randrange(2), rng.choice([0, 1, 1, 1, 2])))
        out[-1].update(decode=int(out[-1]["decode"]), explore=int(out[-1]["explore"]))
    return out


def selected(posts, scores):
    """The first 50 contenders by score. Ties go by the place in the list."""
    return sorted((i for i, p in enumerate(posts) if not p[2]), key=lambda i: (-key(scores[i]), i))[:50]


def stated(c):
    """What the theorems say: the scores, the probabilities, the selected places, the metric calls, and the chosen order. None for a panic."""
    scores, slots = [p[0] for p in c["posts"]], [p[1] for p in c["posts"]]
    n, by, probs, calls = len(scores), sorted(range(len(scores)), key=lambda i: (-key(scores[i]), i)), [0.25] * len(scores), []
    order, picks = by, sorted((i for i in range(n) if slots[i] is not None), key=lambda i: (slots[i], i))
    if c["decode"]:
        kind = "cached" if c["cached"] else "fresh"
        calls.append(f"PageDecodeRerank.picks_applied {kind} {len(picks)}" if picks else f"PageDecodeRerank.fail_open {kind} 1")
        order = picks + [i for i in by if i not in picks]
    if c["explore"]:
        probs, pool = [None] * n, by[:c["top_k"]]
        done = bool(c["decode"] and picks)
        calls.append("PageRlExploration.requests " + ("decoded" if done else "pool_too_small" if len(pool) < 2 else "sampled") + " 1")
        if not done and len(pool) >= 2:
            tau = 1e-6 if c["temperature"] != c["temperature"] else max(c["temperature"], 1e-6)
            logits, left, drawn = [(0.0 if scores[i] is None else scores[i]) / tau for i in pool], list(range(len(pool))), []
            for u in c["draws"][:len(pool)]:
                top = -INF
                for i in left:
                    top = max(top, logits[i])
                weights = [math.exp(logits[i] - top) for i in left]
                total = 0.0
                for w in weights:
                    total += w
                rest, at = u * total, len(left) - 1
                for j, w in enumerate(weights):
                    rest -= w
                    if rest <= 0.0:
                        at = j
                        break
                probs[pool[left[at]]] = weights[at] / total
                drawn.append(pool[left.pop(at)])
            order = drawn + by[c["top_k"]:]
    if c["receiver"] == 2 and calls:
        return None
    after = [None] * n
    for place, i in zip(order, by):
        after[place] = scores[i]
    return after, probs, selected(c["posts"], after), calls if c["receiver"] else [], order


num = lambda x: "-" if x is None else "nan" if x != x else str(bits(x))


def show(c, calls=False):
    r = stated(c)
    if r is None:
        return "panic"
    return " ".join(f"{num(s)}:{num(p)}" for s, p in zip(r[0], r[1])) + "|" + " ".join(map(str, r[2])) + ("|" + ",".join(r[3]) if calls else "")


# The posts of PageProof/Examples.lean, whose `exp` is rounded: name, page, scores after, selected places.
EXAMPLES = [
    ("decode_run", page([(3.0,), (2.0, 1), (1.0, 0)], 1), [1.0, 2.0, 3.0], [2, 1, 0]), ("tied_run", page([(2.0, 1), (2.0, 0)], 1), [2.0, 2.0], [0, 1]),
    ("missing_run", page([(None,), (-INF, 0)], 1), [-INF, None], [0, 1]), ("carousel_run", page([(3.0,), (2.0,), (1.0, 0, 1)], 1), [2.0, 1.0, 3.0], [0, 1]),
    ("slots_run", page([(3.0,), (2.0, 2**32 - 1), (1.0, 7)], 1), [1.0, 2.0, 3.0], [2, 1, 0]),
    ("slots_run", page([(3.0, None, 0, 5), (1.0, 0, 0, 5), (2.0, 0, 0, 5)], 1), [1.0, 3.0, 2.0], [1, 2, 0]),
    ("idle_run", page([(3.0,), (2.0, 0)]), [3.0, 2.0], [0, 1]),
    ("explore_ties", page([(1.0,), (3.0,), (3.0,), (2.0,)], 0, 1, 2, draws=[0.75] * 4), [1.0, 3.0, 3.0, 2.0], [1, 2, 3, 0]),
    ("missing_wins", page([(-1.0,), (None,)], 0, 1), [None, -1.0], [1, 0]), ("infinite_run", page([(INF,), (2.0,), (1.0,)], 0, 1), [1.0, 2.0, INF], [2, 1, 0]),
    ("zero_draw", page([(-1.0,), (None,)], 0, 1, draws=[0.0, 0.0]), [-1.0, None], [0, 1]), ("small_pool", page([(1.0,), (3.0,)], 0, 1, 1), [1.0, 3.0], [1, 0]),
    ("both_run", page([(3.0,), (3.0,), (1.0, 0)], 1, 1, draws=[0.75] * 3), [3.0, 1.0, 3.0], [0, 2, 1]),
    ("all_low_run", page([(1.0,), (-INF,), (-INF,)], 0, 1), [1.0, -INF, -INF], [0, 1, 2]),
]
# The 51 posts of PageProof/Cut.lean, with the published temperature and topK: name, page, places chosen among the first 50, places selected.
CUTS = [
    ("cut_decode", page([*((100.0 - i,) for i in range(48)), (1.0,), (2.0,), (1.0, 0)], 1), [50, *range(48), 49], [50, *range(49)]),
    ("cut_pick", page([(1.0,)] * 50 + [(1.0, 0)], 1), [50, *range(49)], [*range(50)]),
    ("cut_explore", page([*((100.0 - i,) for i in range(49)), (1.0,), (1.0,)], 0, 1, draws=[0.5] * 49 + [0.75]), [*range(49), 50], [*range(50)]),
]


# --- Compiled Rust ------------------------------------------------------------------

ATTRIBUTES = Top.ATTRIBUTES + """#[proc_macro_attribute] pub fn async_trait(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute] pub fn test(_: TokenStream, item: TokenStream) -> TokenStream {
    let text = item.to_string().replacen("async fn", "fn", 1);
    let at = text.find('{').unwrap();
    format!("#[test] {} {{ ::tokio::run(async {}) }}", &text[..at], &text[at..]).parse().unwrap()
}
"""
RUN = """pub fn run<F: std::future::Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    match f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { std::task::Poll::Ready(x) => x, _ => panic!() }
}
"""
CRATES = {
    **Top.CRATES,
    "calls": Top.CRATES["calls"] + "thread_local! { pub static RECEIVER: Cell<u8> = Cell::new(1); pub static DRAWS: RefCell<Option<Vec<f64>>> = RefCell::new(None); }\n",
    "tracing": Top.CRATES["tracing"] + "#[macro_export] macro_rules! warn { ($($t:tt)*) => {{ let _ = format!($($t)*); }} }\n",
    "xai_stats_receiver": """#[derive(Debug)] pub enum HistogramBuckets { Bucket0To50 }
pub struct Receiver;
pub fn global_stats_receiver() -> Option<Receiver> { (calls::RECEIVER.get() != 0).then_some(Receiver) }
impl Receiver {
    pub fn observe(&self, _: &str, _: &[(&'static str, &'static str)], _: f64, _: HistogramBuckets) {}
    pub fn incr(&self, m: &str, l: &[(&str, &str)], n: u64) {
        if calls::RECEIVER.get() == 2 && m.starts_with("Page") { panic!("told to") }
        calls::log(format!("{m} {} {n}", l[0].1)) }
}
""",
    "tonic": "pub use xai_stats_macro::async_trait;\n",
    "tokio": "pub use xai_stats_macro::test;\n" + RUN,
    "xai_recsys_proto": """#[derive(Clone, Debug, Default)] pub struct PageDecodeParams { pub pool_n: u32, pub steps: u32, pub temperature: f32,
    pub reward_head: Option<u32>, pub ranking_score_weights: Option<RankingScoreWeights>, PARAMS }
#[derive(Clone, Debug, Default)] pub struct RankingScoreWeights { WEIGHTS }
""",
    "rand": """pub trait Draw { fn from(x: f64) -> Self; }
impl Draw for f64 { fn from(x: f64) -> f64 { x } }
pub trait Rng { fn next(&mut self) -> f64; fn random<T: Draw>(&mut self) -> T { T::from(self.next()) } }
// With a script, one draw too many panics. Upstream's tests have no script.
pub struct Scripted;
pub fn rng() -> Scripted { Scripted }
impl Rng for Scripted { fn next(&mut self) -> f64 { calls::DRAWS.with_borrow_mut(|d| d.as_mut().map_or(0.5, |d| d.remove(0))) } }
pub trait SeedableRng { fn seed_from_u64(s: u64) -> Self; }
pub mod rngs { pub struct StdRng(pub u64); }
impl SeedableRng for rngs::StdRng { fn seed_from_u64(s: u64) -> Self { rngs::StdRng(s) } }
impl Rng for rngs::StdRng { fn next(&mut self) -> f64 {
    self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
    let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
    let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
    ((z ^ z >> 31) >> 11) as f64 / (1u64 << 53) as f64 } }
""",
}
SWAPS = [
    (Top.PIPELINE, "pub enum PipelineStage { Selector }", "pub enum PipelineStage { Selector, Scorer }"),
    (Top.PIPELINE, "        pub fn finish_with_input(self, n: usize)", "        pub fn finish_with_results<T>(self, _: &[Result<T, String>]) {}\n        pub fn finish_with_input(self, n: usize)"),
    (Top.HOME, "pub mod scorers { ", '''pub mod scorers {
#[path = "DECODE"] pub mod page_decode_rerank_scorer;
#[path = "EXPLORE"] pub mod page_rl_exploration_scorer;
'''),
    (Top.HOME, "            pub video_carousel_extra: bool,", "            pub page_decode_slot: Option<u32>, pub page_decode_prob: Option<f64>, pub page_rl_exploration_prob: Option<f64>,\n            pub video_carousel_extra: bool,"),
    (Top.HOME, "pub struct ScoredPostsQuery {\n", "pub struct ScoredPostsQuery {\n            pub has_cached_posts: bool,\n"),
]
DRIVER = """
use models::{candidate::*, query::*};
use scorers::{page_decode_rerank_scorer::PageDecodeRerankScorer, page_rl_exploration_scorer::PageRlExplorationScorer};
use xai_candidate_pipeline::{candidate_pipeline::PipelineStage, scorer::Scorer, selector::Selector};
fn opt<T: std::str::FromStr>(s: &str) -> Option<T> { if s == "-" { None } else { s.parse().ok().or_else(|| panic!("{s}")) } }
fn num(s: &str) -> Option<f64> { opt::<u64>(s).map(f64::from_bits) }
fn turn<S: Scorer<ScoredPostsQuery, PostCandidate>>(s: S, q: &ScoredPostsQuery, posts: &mut Vec<PostCandidate>) {
    if s.enable(q) { let r = tokio::run(s.run(q, posts, PipelineStage::Scorer)); s.update_all(posts, r); }
}
fn one(line: &str) -> String {
    let mut parts = line.split(';');
    let w: Vec<&str> = parts.next().unwrap().split(' ').collect();
    let mut r = xai_feature_switches::Results::default();
    for (key, x) in [("enable_page_decode_rerank", (w[1] == "1").to_string()), ("enable_page_rl_exploration", (w[2] == "1").to_string()),
        ("page_rl_exploration_top_k", w[3].to_string()), ("page_rl_exploration_temperature", format!("{:?}", num(w[4]).unwrap()))] {
        r.override_fs(format!("rust_home_mixer_{key}"), &x);
    }
    let q = ScoredPostsQuery { params: r.into(), has_cached_posts: w[0] == "1", ..Default::default() };
    calls::RECEIVER.set(w[5].parse().unwrap());
    calls::DRAWS.with_borrow_mut(|d| *d = Some(w[6].split(',').filter_map(num).collect()));
    calls::SEEN.with_borrow_mut(|v| v.clear());
    let mut posts: Vec<PostCandidate> = parts.enumerate().map(|(i, p)| {
        let w: Vec<&str> = p.split(' ').collect();
        PostCandidate { tweet_text: i.to_string(), tweet_id: opt(w[0]).unwrap(), score: num(w[1]), page_decode_slot: opt(w[2]), carousel_only: w[3] == "1",
            page_decode_prob: Some(0.5), page_rl_exploration_prob: Some(0.25), weighted_score: Some(i as f64), author_id: 5, ..Default::default() }
    }).collect();
    let before = posts.clone();
    turn(PageDecodeRerankScorer, &q, &mut posts);
    turn(PageRlExplorationScorer, &q, &mut posts);
    let calls = calls::SEEN.with_borrow(|v| v.iter().filter(|x| x.starts_with("Page")).cloned().collect::<Vec<_>>().join(","));
    assert_eq!(before.len(), posts.len());
    for (a, b) in before.iter().zip(&posts) {
        // Nothing else may change.
        let same = PostCandidate { score: b.score, page_rl_exploration_prob: b.page_rl_exploration_prob, ..a.clone() };
        if format!("{same:?}") != format!("{b:?}") { return "another field".into() }
    }
    let show = |x: Option<f64>| x.map_or("-".into(), |x| if x.is_nan() { "nan".into() } else { x.to_bits().to_string() });
    let list: Vec<String> = posts.iter().map(|c| format!("{}:{}", show(c.score), show(c.page_rl_exploration_prob))).collect();
    let r = top_k::TopKScoreSelector.run(&q, posts, PipelineStage::Selector);
    let ids: Vec<&str> = r.selected.iter().map(|c| c.tweet_text.as_str()).collect();
    format!("{}|{}|{calls}", list.join(" "), ids.join(" "))
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        println!("{}", std::panic::catch_unwind(|| one(&line)).unwrap_or_else(|_| "panic".into()));
    }
}
"""


def swapped(text):
    for whole, old, new in SWAPS:
        if whole is text:
            need(text.count(old) == 1, f"a stand-in of TopKSelection.py changed: {old!r}")
    for whole, old, new in SWAPS:
        text = text.replace(old, new)
    return text


def stubs(files, base):
    base.mkdir()
    # The message types are generated upstream. These have the fields that the two functions name.
    text = CRATES["xai_recsys_proto"]
    for word, fn, known in (("PARAMS", "page_decode_params", text), ("WEIGHTS", "ranking_score_weights", "")):
        body = files[DECODE].split(f"fn {fn}(")[1].split("\n}\n")[0]
        names = [n for n in re.findall(r"^        (\w+):", body, re.M) if f"pub {n}:" not in known]
        text = text.replace(word, ", ".join(f"pub {n}: " + ("Option<f32>" if known else "f32") for n in names))
    Top.rustc(base, "xai_stats_macro", ATTRIBUTES, "--crate-type", "proc-macro")
    done = ["xai_stats_macro"]
    for name in ["calls", *(n for n in CRATES if n != "calls")]:
        Top.rustc(base, name, text if name == "xai_recsys_proto" else CRATES[name], "--crate-type", "rlib", "-L", base,
                  *(x for n in done[:2] for x in ["--extern", n]))
        done.append(name)
    return base


def build(up, base, out, edit=None, tests=False):
    """The driver over upstream's files, of which one may have an edit. Returns the program."""
    out.mkdir()
    paths = {p: up / p for p in [DECODE, EXPLORE]}
    if edit:
        path, old, new = edit
        paths[path] = out / "edited.rs"
        paths[path].write_text(read(up / path).replace(old, new))
    link = ["-L", base, "-L", out] + [x for name in ["xai_stats_macro", *CRATES] for x in ["--extern", name]]
    pipeline = swapped(Top.PIPELINE).replace("UPSTREAM", str(up)).replace("SELECTOR", str(up / Top.SELECTOR))
    Top.rustc(out, "xai_candidate_pipeline", pipeline + f'#[path = "{up / SCORER}"] pub mod scorer;\n', "--crate-type", "rlib", *link)
    link += ["--extern", "xai_candidate_pipeline"]
    helpers = "\n".join(Top.cut(read(up / CANDIDATE), f"    fn {n}(&self{more}", CANDIDATE) for n, more in [
        ("get_original_tweet_id", ") -> u64 {"), ("get_original_author_id", ") -> u64 {"), ("semantic_id_prefix", ", levels: usize) -> Option<&[i32]> {")])
    (out / "carousel.rs").write_text(read(up / Top.CAROUSEL).split("#[cfg(test)]")[0])
    (out / "top_k.rs").write_text(read(up / Top.TOP_K).split("#[cfg(test)]")[0])
    home = (swapped(Top.HOME).replace("HELPERS", helpers).replace("SIDSOURCE", Top.cut(read(up / Top.SID), "pub fn sid_source_enabled(", Top.SID))
            .replace("UPSTREAM", str(up)).replace("CAROUSEL", str(out / "carousel.rs")).replace("TOPK", str(out / "top_k.rs"))
            .replace("DECODE", str(paths[DECODE])).replace("EXPLORE", str(paths[EXPLORE])))
    if tests:
        Top.rustc(out, "upstream_tests", home, "--test", *link)
        done = run([out / "upstream_tests", "scorers::page", "--test-threads=2"], out)
        want = sum(len(re.findall(r"#\[(?:tokio::)?test\]", read(up / p))) for p in [DECODE, EXPLORE])
        need(f"{want} passed; 0 failed" in done, f"the tests of the two scorers\n{done[-2000:]}")
        return want
    Top.rustc(out, "driver", home + DRIVER, *link)
    return out / "driver"


# --- Lean ---------------------------------------------------------------------------

LEAN = r"""import PageProof.Context
import OutcomeProof.Model
import TopKProof.Context
open Bridge
open OutcomeProof (fieldOf)
abbrev V := Val Float
def key (x : Float) : Int := let b := x.toBits.toNat; if b < 2^63 then (b : Int) else -((b - 2^63 : Nat) : Int) - 1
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
  max a b := if a.isNaN then b else if b.isNaN then a else if a < b then b else a
  min a _ := a
  powf a _ := a
  finite := Float.isFinite
  nan := Float.isNaN
  negInf := -(1 / 0)
  ofInt := Float.ofInt
  total a b := compare (key a) (key b)
  sum0 := -0.0
def order (l : List V) (c : V → V → Option Ordering) := l.mergeSort fun a b => c a b != some .gt
-- Sorts that keep their contracts and nothing more.
def unstable (c : V → V → Option Ordering) (l : List V) := if totalOn c l then some (order l.reverse c) else none
def nth (c : V → V → Option Ordering) (k : Nat) (l : List V) := if totalOn c l then some (((order l c).take k).reverse ++ ((order l c).drop k).reverse) else none
def outside : OutcomeProof.Outside Float where
  cold := { fm, toUsize := fun _ => 0, age := fun _ _ => none, slot := fun _ _ _ => 0, betaOk := fun _ _ => false, beta := fun _ _ _ => 0, rules := fun _ _ => false }
  blank := { post := { tweet_id := 0, author_id := 0 } }
  multiplicative _ := false
  value _ _ := 0
  shape _ := ⟨false, false, false⟩
  union a _ := a
  decode _ := none
  overridden _ := false
  helper g _ := .str g
  topics _ _ := .panics
  labels _ _ := .panics
  build _ _ := .panics
  recent _ _ := .panics
  gate _ _ := .panics
  xds _ _ := .panics
  dns _ _ := .panics
  phoenix _ _ := .panics
def selector (n : Nat) : TopKProof.World Float where
  sel := { fm, size := 8, fuel := n + 1, stable := fun c l => some (order l c), unstable
           score := callFn { fm, consts := [("f64::NEG_INFINITY", .flt fm.negInf)] } "Self" SelectorProof.Src.score }
  scoring _ := .unit
  carouselScore := fun _ s => .ok (.flt 0) s
structure Case where
  cached : Bool
  decode : Bool
  explore : Bool
  topK : Nat
  temperature : Float
  receiver : Nat
  draws : Array Float
  posts : List V
deriving Inhabited
/-- `stop` is a metric call that panics. -/
def Case.world (c : Case) (stop : Option (String × String × Int)) : PageProof.World Float where
  fm := fm
  exp := Float.exp
  draw i := c.draws.getD i 0
  unstable := unstable
  nth := nth
  fuel := c.posts.length + 1
  blank := [("tweet_id", .int .u64 0), ("score", .none), ("page_decode_slot", .none), ("page_rl_exploration_prob", .none), ("tweet_text", .str "blank")]
  receiver := if c.receiver == 0 then some none else some (some [])
  incr m l n := match m, l, n with
    | .str m, .list [.tup [.str _, .str v]], .int _ n => if c.receiver == 2 || stop == some (m, v, n) then none else some ()
    | _, _, _ => none
def Case.query (c : Case) : V := .struct "ScoredPostsQuery" [("has_cached_posts", .bool c.cached), ("params", .struct "Params"
  [("EnablePageDecodeRerank", .bool c.decode), ("EnablePageRlExploration", .bool c.explore), ("PageRlExplorationTopK", usz c.topK), ("PageRlExplorationTemperature", .flt c.temperature)])]
abbrev Texts := List (String × Rs)
def Texts.get (t : Texts) (n : String) (d : Rs) : Rs := (t.lookup n).getD d
abbrev Run := List (Arg Float) → Env Float → Res Float V
def decodeRun (W : PageProof.World Float) (t : Texts) : Run :=
  if t.isEmpty then W.decodeScore else W.decodeScoreWith (t.get "decodeScore" PageProof.Src.decodeScore) (t.get "decodedOnTop" PageProof.Src.decodedOnTop)
/-- The published texts run as the theorems link them. An edit of a function further down needs its own link, which is a copy of that one. -/
def exploreRun (W : PageProof.World Float) (t : Texts) : Run :=
  if t.isEmpty then W.exploreScore else
  let explore : Run := callFn { fm := W.fm, consts := PageProof.const W.fm "MIN_TEMPERATURE" PageProof.Src.minTemperature
                                fns := [("top_k_by_score", W.topK), ("sample_plackett_luce", W.sampleWith (t.get "samplePlackettLuce" PageProof.Src.samplePlackettLuce))] }
    "Self" (PageProof.norm (t.get "exploreTopK" PageProof.Src.exploreTopK))
  callFn { fm := W.fm
           fns := [("explore_top_k", PageProof.lending explore), ("rand::rng", PageProof.rngFn), ("record_request", W.recordRequest), ("Ok", PageProof.okFn),
                   ("Default::default", W.defaults)] } "Self" (PageProof.norm (t.get "exploreScore" PageProof.Src.exploreScore))
def asScore (run : Run) : OutcomeProof.Fn Float := fun vs h => match run (vs.map .val) [] with
  | .ok v _ => .ok v h | .panic => .panic h | .stuck w => .stuck w | _ => .stuck "control flow"
def turn (enable : Rs) (self : String) (c : Case) (run : Run) (update : Rs) (vs : List V) : OutcomeProof.Out Float V :=
  match callFn { fm } "Self" enable [.val (.struct self []), .val c.query] [] with
  | .ok (.bool true) _ => OutcomeProof.stageFn outside (asScore run) (OutcomeProof.updateFn outside update) (.struct self []) c.query (.str "Scorer") vs {}
  | .ok (.bool false) _ => .ok (.list vs) {}
  | _ => .stuck "enable"
def number : Option V → String
  | some (.some (.flt x)) => if x.isNaN then "nan" else toString x.toBits
  | some .none => "-"
  | _ => "?"
def word : Option V → String
  | some (.str s) => s
  | _ => "?"
def Case.scored (c : Case) (t : Texts) (stop : Option (String × String × Int)) : OutcomeProof.Out Float V :=
  let W := c.world stop
  match turn PageProof.Src.decodeEnable "PageDecodeRerankScorer" c (decodeRun W t) OutcomeProof.Src.decodeUpdate c.posts with
  | .ok (.list vs) _ => turn PageProof.Src.exploreEnable "PageRlExplorationScorer" c (exploreRun W t) OutcomeProof.Src.exploreUpdate vs
  | r => r
def Case.show (c : Case) (t : Texts) : String :=
  match c.scored t none with
  | .panic _ => "panic"
  | .ok (.list us) _ =>
    match (selector us.length).select [.val SelectorProof.me, .val ({} : TopKProof.Request Float).enc, .val (.list us)] [] with
    | .ok r _ => match fieldOf "selected" r with
      | some (.list ss) => " ".intercalate (us.map fun v => number (fieldOf "score" v) ++ ":" ++ number (fieldOf "page_rl_exploration_prob" v)) ++ "|" ++
          " ".intercalate (ss.map fun v => word (fieldOf "tweet_text" v))
      | _ => "no list"
    | .panic => "panic"
    | .stuck w => "stuck in select: " ++ w
    | _ => "other"
  | .stuck w => "stuck: " ++ w
  | _ => "other"
/-- The metric calls: those that stop the scorers if they panic. -/
def Case.calls (c : Case) (t : Texts) : String :=
  let all := (List.range (c.posts.length + 2)).flatMap fun (n : Nat) =>
    ["cached", "fresh"].flatMap (fun k => [("PageDecodeRerank.picks_applied", k, Int.ofNat n), ("PageDecodeRerank.fail_open", k, Int.ofNat n)]) ++
      ["decoded", "sampled", "pool_too_small"].map fun k => ("PageRlExploration.requests", k, Int.ofNat n)
  ",".intercalate ((all.filter fun m => match c.scored t (some m) with | .panic _ => true | _ => false).map fun (m, k, n) => s!"{m} {k} {n}")
def num (s : String) : Option Float := s.toNat?.map fun b => Float.ofBits b.toUInt64
def read (line : String) : Case :=
  match line.splitOn ";" with
  | [] => panic! "case"
  | h :: ps => match h.splitOn " " with
    | [a, d, e, k, t, r, u] => { cached := a == "1", decode := d == "1", explore := e == "1", topK := k.toNat!, temperature := (num t).getD 0, receiver := r.toNat!
                                 draws := ((u.splitOn ",").filterMap num).toArray
                                 posts := ps.zipIdx.map fun (p, i) => match p.splitOn " " with
        | [id, s, slot, only] => let c : TopKProof.Post Float := { tweet_id := id.toNat!, score := num s, carousel_only := only == "1" }
          .struct "PostCandidate" (c.fields ++ [("page_decode_slot", optV (fun n : Nat => .int .u32 n) slot.toNat?), ("page_rl_exploration_prob", .some (.flt 0.25)), ("tweet_text", .str (toString i))])
        | _ => .unit }
    | _ => panic! "case"
def main (args : List String) : IO Unit := do
  if args.head? == some "parse" then
    for f in args.drop 1 do IO.println s!"{(PageProof.parseItem (← IO.FS.readFile f)).isSome}"
    return
  let texts ← (args.drop 2).mapM fun a => match a.splitOn "=" with
    | [n, f] => do
      let some r := PageProof.parseItem (← IO.FS.readFile f) | throw <| IO.userError s!"{f} has no tree"
      return (n, r)
    | _ => throw <| IO.userError a
  for l in (← IO.FS.readFile args[0]!).splitOn "\n" do
    if l != "" then
      let c := read l
      let out := c.show texts
      IO.println (if args[1]! == "calls" && out != "panic" then out ++ "|" ++ c.calls texts else out)
"""
FORGED = """import PageProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) (mkConst ``PageProof.Src.@NAME@)
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``PageProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def compile_lean(pool, lib):
    """The modules that the driver needs. As in RunnerComposition.compile_all, proofs become `sorry`. VerifyAll.py checks them."""
    todo, done, running = {}, set(), {}
    for top in re.findall(r"^import (\S+)", LEAN, re.M):
        RunnerComposition.TOP = top
        todo |= RunnerComposition.modules()
    count = len(todo)

    def one(m):
        file = m.replace(".", "/")
        (lib / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / f"{file}.lean", lib / f"{file}.lean")
        run(["lean", "-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true", "-o", f"{file}.olean", f"{file}.lean"], lib, LEAN_PATH=str(lib))

    while todo or running:
        for m in [m for m, needs in todo.items() if done.issuperset(needs)]:
            running[pool.submit(one, m)] = m
            del todo[m]
        for f in wait(running, return_when=FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
    return count


def replay_forged(lib, name, text, ok):
    module = "ForgedSame" if ok else "ForgedOther"
    (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
    run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
    done = Top.run(["leanchecker", module], lib, LEAN_PATH=str(lib))
    need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- All together -------------------------------------------------------------------

def reached(cases):
    names = {"decoded": 0, "failed open": 0, "sampled": 0, "pool too small": 0, "off": 0, "panic in a metric": 0, "chosen order not selected": 0}
    for c in cases:
        r = stated(c)
        if r is None:
            names["panic in a metric"] += 1
            continue
        text = ",".join(r[3])
        for name, part in (("decoded", "picks_applied"), ("failed open", "fail_open"), ("sampled", "sampled"), ("pool too small", "pool_too_small")):
            names[name] += part in text
        names["off"] += not (c["decode"] or c["explore"])
        names["chosen order not selected"] += [i for i in r[4] if not c["posts"][i][2]][:50] != r[2]
    need(all(names.values()), f"the pages do not reach every branch: {names}")
    return ", ".join(f"{n} {k}" for n, k in names.items())


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files = {p: read(up / p) for p in {p for _, _, p, _ in ITEMS} | {p for p, _ in FIXED}}
    lean = {str(p.relative_to(ROOT)): read(p) for p in [ROOT / "PageRerank.lean", ROOT / UPDATES, *sorted((ROOT / "PageProof").glob("*.lean"))]}
    need(not (bad := problems(files, lean) + Top.compare(up, ROOT)), "\n".join(bad))
    print(f"ok    {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, lean)} altered copies are noticed. "
          f"The {len(Top.ITEMS)} texts of the selector equal upstream too", flush=True)

    have = dict(ENTRY.findall(lean[MINE]))
    file_of = {n: p for f, n, p, _ in ITEMS if f == MINE}
    rng = random.Random(4)
    cases, examples = pages(rng, CASES), [x[1] for x in EXAMPLES]
    large = pages(rng, LARGE, range(40, 200))
    small = [c for c in cases if len(c["posts"]) <= 4][:FEW]
    few = [c for c in cases if c["receiver"] == 1][:FEW] + examples
    nans = []
    for c in pages(rng, NANS // 2) + pages(rng, NANS // 2, range(40, 200)):
        if len(c["posts"]) > 1 and c["receiver"] == 1:
            at = set(rng.sample(range(len(c["posts"])), rng.randint(1, min(len(c["posts"]), max(2, len(c["posts"]) // 4)))))
            nans.append({**c, "posts": [(NAN, *p[1:]) if i in at else p for i, p in enumerate(c["posts"])]})
    lines = lambda cs: "\n".join(map(encode, cs)) + "\n"
    with TemporaryDirectory(prefix="page-rerank-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = stubs(files, tmp / "crates")
        rust, tests = pool.submit(build, up, base, tmp / "published"), pool.submit(build, up, base, tmp / "tests", None, True)
        count = compile_lean(pool, lib)
        print(f"ok    the {tests.result()} tests of the two scorer files pass", flush=True)
        ask = lambda exe, cs: run([exe], tmp, stdin=lines(cs)).split("\n")[:-1]
        real = ask(rust.result(), cases)
        RunnerComposition.agree("what the theorems state", list(map(encode, cases)), real, [show(c, True) for c in cases])
        RunnerComposition.agree("what the theorems state, large pages", list(map(encode, large)), ask(rust.result(), large), [show(c, True) for c in large])
        for name, c, scores, places in EXAMPLES:
            got = ask(rust.result(), [c])[0]
            want = (list(map(num, scores)), " ".join(map(str, places)))
            need(got != "panic" and ([x.split(":")[0] for x in got.split("|")[0].split()], got.split("|")[1]) == want, f"{name}: Rust gives {got}, the theorem {want}")
        for name, c, chosen, kept in CUTS:
            got = ask(rust.result(), [c])[0]
            need(stated(c)[4][:50] == chosen and got == show(c, True) and got.split("|")[1] == " ".join(map(str, kept)) and set(chosen) != set(kept), f"{name}: Rust gives {got}")
        # Post 51 is drawn from two posts with equal weights, and post 50 after it from one. Rust records that.
        need([x.split(":")[1] for x in got.split("|")[0].split()][49:] == [num(1.0), num(0.5)], f"cut_explore: Rust draws in another order: {got}")
        panics = 0
        for c, line in zip(nans, ask(rust.result(), nans), strict=True):
            if line == "panic":
                panics += 1
                continue
            got = [x.split(":")[0] for x in line.split("|")[0].split()]
            need(line != "another field" and sorted(got) == sorted(num(p[0]) for p in c["posts"]), f"NaN: {encode(c)}\n{line}")

        (lib / "Driver.lean").write_text(LEAN)
        run(["lean", "-DmaxRecDepth=100000", "-o", "Driver.olean", "Driver.lean"], lib, LEAN_PATH=str(lib))
        parts = {f"cases{k}": cases[k::2] for k in range(2)} | {"small": small, "few": few}
        for name, cs in parts.items():
            (lib / name).write_text(lines(cs))
        for name, (item, old, new) in {**EDITS, "same": ("exploreTopK", "", "")}.items():
            (lib / f"{name}.rs").write_text(have[item].replace(old, new) if old else have[item])
        forms = [*(have[i].replace(old, new) for i, old, new in REFUSED.values()), *(have[i] for i, _, _ in REFUSED.values())]
        for k, text in enumerate(forms):
            (lib / f"form{k}").write_text(text)
        follow = lambda *args: run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = {n: pool.submit(follow, n, "calls" if n == "small" else "no") for n in parts if n != "few"}
        edits = {n: pool.submit(follow, "few", "no", f"{item}={n}.rs") for n, (item, _, _) in {**EDITS, "same": ("exploreTopK", "", "")}.items()}
        swaps = {n: pool.submit(build, up, base, tmp / n, (file_of[i], have[i], have[i].replace(old, new))) for n, (i, old, new) in EDITS.items()}
        forged = [pool.submit(replay_forged, lib, "decodedOnTop", have["decodedOnTop"].replace(*edit), ok) for edit, ok in ((("", ""), True), (EDITS["ignoreSlots"][1:], False))]
        refused = pool.submit(follow, "parse", *(f"form{k}" for k in range(len(forms))))

        def calls_sorted(line):  # Lean finds which calls there are, and not their order. Rust and the statements also agree on the order.
            head, bar, calls = line.rpartition("|")
            return head + bar + ",".join(sorted(calls.split(",")))
        for name in jobs:
            RunnerComposition.agree("Lean", list(map(encode, parts[name])), [calls_sorted(show(c, True)) if name == "small" else show(c) for c in parts[name]],
                                    list(map(calls_sorted, jobs[name].result())) if name == "small" else jobs[name].result())
        print(f"ok    {len(cases)} random pages come out the same, bit for bit, in compiled Rust, in the parsed texts run by Lean ({count} modules) and as the theorems state. "
              f"Reached: {reached(cases)}", flush=True)
        print(f"ok    {len(large)} pages of 40 to 199 posts come out in compiled Rust as the theorems state. Lean does not run these", flush=True)
        print(f"ok    the metric calls agree on {len(small)} small pages, and compiled Rust gives the order of {len(EXAMPLES)} examples", flush=True)
        print(f"ok    on {len(CUTS)} pages of 51 posts, compiled Rust selects other posts than the first 50 that were chosen, as PageProof/Cut.lean proves", flush=True)
        version = run(["rustc", "--version"], tmp).split()[1]
        print(f"note  with NaN scores, rustc {version}: {panics} of {len(nans)} made-up pages panicked, the others kept every post and score", flush=True)

        strip = lambda x: x.rsplit("|", 1)[0] if "|" in x else x
        plain = [strip(x) for x in ask(rust.result(), few)]
        RunnerComposition.agree("the published text, given as an edit", few, plain, edits["same"].result())
        changed = {}
        for name in EDITS:
            got = [strip(x) for x in ask(swaps[name].result(), few)]
            changed[name] = sum(a != b for a, b in zip(plain, got, strict=True))
            need(changed[name], f"{name}: compiled Rust does not change")
            RunnerComposition.agree(name, list(map(encode, few)), got, edits[name].result())
        print(f"ok    {len(EDITS)} edits change compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in changed.items()) + f" of {len(few)}", flush=True)
        need(refused.result() == ["false"] * len(REFUSED) + ["true"] * len(REFUSED), f"the parser gives {refused.result()} for {list(REFUSED)}, with and without that form")
        print(f"ok    {len(REFUSED)} texts have no tree, and each has one without that form: " + ", ".join(REFUSED))
        for job in forged:
            job.result()
        print("ok    the kernel accepts that the published `decoded_on_top` parses to the tree, and rejects a forged proof about an altered one")
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
