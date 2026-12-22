#!/usr/bin/env python3
"""Check TopKSelection.lean against an upstream checkout.

    python3 -B checks/TopKSelection.py /path/to/x-algorithm

1. The embedded Rust must equal upstream byte for byte. Altered copies must fail.
2. top_k_score_selector.rs, video_carousel.rs, selector.rs and the two params files are
   compiled unchanged, with stand-ins for the rest, and the selector's own tests are run.
3. `run` from that build is compared with the result that the theorems state, on requests
   with ties, missing scores, infinities, signed zeros, carousel posts and every switch.
   The statistics calls must be the stated ones, and a panic in any of them must stop it.
4. The parsed `run`, `select` and `sort`, run by Lean, must give the same results.
5. With a NaN score the compiled `select` must panic or keep the stated counts.
6. Each edit to the Rust must change the compiled result and break its proof.

Lean runs one command at a time. TopKSelection.lean itself needs MachineBridge.lean, so
VerifyAll.py compiles it and reads its axioms. This script does not.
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

ROOT = Path(__file__).resolve().parent.parent
SELECTOR = "candidate-pipeline/selector.rs"
TOP_K = "home-mixer/selectors/top_k_score_selector.rs"
CAROUSEL = "home-mixer/util/video_carousel.rs"
SID = "home-mixer/sources/sid_source.rs"
CONFIG = "home-mixer/params/config.rs"
CANDIDATE = "home-mixer/models/candidate.rs"
QUERY = "home-mixer/models/query.rs"
OWN = "TopKProof/Source.lean"
# Lean file, lean name, upstream file, start of the item
ITEMS = [
    (OWN, "select", TOP_K, "    fn select("),
    (OWN, "size", TOP_K, "    fn size("),
    (OWN, "isEnabled", CAROUSEL, "pub(crate) fn is_enabled("),
    (OWN, "isWanted", CAROUSEL, "pub(crate) fn is_wanted("),
    (OWN, "moeSourceIsCarouselOnly", CAROUSEL, "pub(crate) fn moe_source_is_carousel_only("),
    (OWN, "sidSourceEnabled", SID, "pub fn sid_source_enabled("),
    (OWN, "isCarouselOnly", CAROUSEL, "pub(crate) fn is_carousel_only("),
    (OWN, "allowedSource", CAROUSEL, "pub(crate) fn allowed_source("),
    (OWN, "wasSeen", CAROUSEL, "pub(crate) fn was_seen("),
    (OWN, "isCarouselVideo", CAROUSEL, "pub(crate) fn is_carousel_video("),
    (OWN, "videoOpenScore", CAROUSEL, "fn video_open_score("),
    (OWN, "rank", CAROUSEL, "    pub(crate) fn rank("),
    (OWN, "topVideos", CAROUSEL, "pub(crate) fn top_videos_by_carousel_score<"),
    (OWN, "run", SELECTOR, "    fn run("),
    (OWN, "resultLen", SELECTOR, "    pub fn len("),
    (OWN, "resultIsEmpty", SELECTOR, "    pub fn is_empty("),
    (OWN, "stat", SELECTOR, "    fn stat("),
    ("SelectorProof/Source.lean", "sort", SELECTOR, "    fn sort("),
    ("SelectorProof/Source.lean", "score", TOP_K, "    fn score("),
    ("Bridge/SourceFilters.lean", "topKCandidates", CONFIG, "pub const TOP_K_CANDIDATES_TO_SELECT"),
    ("Bridge/SourceFilters.lean", "getOriginalTweetId", CANDIDATE, "    fn get_original_tweet_id(&self) -> u64 {"),
]
# Text that no item holds and the proofs rely on: the traits' receivers, the attributes on `run`, and
# that `rank` belongs to `CarouselScoring`, whose `score` cannot change it.
FIXED = [
    (SELECTOR, "    fn score(&self, candidate: &C) -> f64;\n"),
    (SELECTOR, '''    #[xai_stats_macro::receive_stats(latency=Bucket0To50)]
    #[tracing::instrument(level = SPAN_LEVEL, skip_all, name = "selector", fields(
        name = self.name(),
        input_count = candidates.len(),
        selected_count = Empty,
        non_selected_count = Empty,
    ))]
    fn run(&self'''),
    (SELECTOR, "pub struct SelectResult<C> {\n    pub selected: Vec<C>,\n    pub non_selected: Vec<C>,\n}\n"),
    (TOP_K, "impl Selector<ScoredPostsQuery, PostCandidate> for TopKScoreSelector {\n    fn select("),
    (CAROUSEL, "    pub(crate) fn score(&self, candidate: &PostCandidate) -> f64 {\n"),
    (CAROUSEL, "    pub(crate) fn from_query(query: &'a ScoredPostsQuery) -> Self {\n"),
    # The selector has no state behind `&self`. A model that can arrive during the call is read once.
    (TOP_K, "pub struct TopKScoreSelector;\n"),
    (CAROUSEL, "            ctr_model: query.video_carousel_ctr_model.get().cloned(),\n"),
    # `clone` and `==` are the derived ones.
    (CANDIDATE, "#[derive(Clone, Debug, Default, Serialize, Deserialize)]\npub struct PostCandidate {\n"),
    (QUERY, "#[derive(Clone, Copy, Default, Debug, PartialEq, Eq, Serialize, strum::Display)]\npub enum RequestType {\n"),
]
# Item, text, replacement, what the proof is about. Each text occurs once in the item.
EDITS = [
    ("select", ".min(selected.len())", ".min(selected.len() + 1)", "select"),
    ("select", "score: None,", "", "select"),
    ("select", "carousel_only: true,", "carousel_only: false,", "select"),
    ("select", "|candidate| video_carousel::", "|candidate| !video_carousel::", "select"),
    ("select", "if video", "if !video", "select"),
    ("select", "allowed_source(candidate))", "!allowed_source(candidate))", "select"),
    ("select", "                non_selected\n", "                selected\n", "select"),
    ("isWanted", "!query.video_carousel_hidden", "query.video_carousel_hidden", "wanted"),
    ("isEnabled", "&&", "||", "enabled"),
    ("moeSourceIsCarouselOnly", "!sid", "sid", "moe"),
    ("isCarouselOnly", ".all(", ".any(", "carouselOnly"),
    ("allowedSource", "=> moe_only", "=> popular_only", "allowed"),
    ("wasSeen", "||", "&&", "seen"),
    ("isCarouselVideo", "count <= 1", "count < 1", "video"),
    ("rank", "video_open_score(b).total_cmp(&video_open_score(a))", "video_open_score(a).total_cmp(&video_open_score(b))", "rank"),
    ("topVideos", ".take(count)", ".take(count + 1)", "top"),
    ("topVideos", "video_carousel_extra: true", "video_carousel_extra: false", "top"),
    ("topVideos", "rank(a, b)", "rank(b, a)", "top"),
    ("run", "result.non_selected.len()", "result.selected.len()", "run"),
    ("stat", "result_size == 0.0", "result_size == 1.0", "stat"),
]
# What to state again about an edited item: file, definitions and theorems, and dotted names to redirect.
PROOFS = {
    "select": [("Context", ["World.select"]), ("Select", ["select_of_sort"])],
    "wanted": [("Context", ["isWantedFn"]), ("Leaves", ["wanted_eq"])],
    "enabled": [("Context", ["isEnabledFn"]), ("Leaves", ["enabled_eq"])],
    "moe": [("Context", ["moeFn"]), ("Leaves", ["moe_eq"])],
    "carouselOnly": [("Context", ["isCarouselOnlyFn"]), ("Leaves", ["carouselOnly_eq"])],
    "allowed": [("Context", ["allowedFn", "allowedCall"]), ("Leaves", ["allowed_eq", "allowedCall_eq"])],
    "seen": [("Context", ["wasSeenFn"]), ("Leaves", ["seen_eq"])],
    "video": [("Context", ["isVideoFn"]), ("Leaves", ["video_eq"])],
    "rank": [("Context", ["World.rank"]), ("Leaves", ["rank_eq"])],
    "top": [("Context", ["World.top"]), ("Leaves", ["top_eq"])],
    "run": [("Run", ["Probes.run", "run_eq"])],
    "stat": [("Run", ["Probes.stat", "stat_eq"])],
}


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
    """An item that starts with `first` and ends with a brace at the same indentation, or a constant."""
    head = text.split("#[cfg(test)]")[0]
    hits = [m.start() for m in re.finditer("^" + re.escape(first), head, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{path}: {first!r} occurs {len(hits)} times")
    if "const " in first:
        return head[hits[0]:head.index("\n", hits[0])]
    end = "\n" + first[:len(first) - len(first.lstrip())] + "}\n"
    return head[hits[0]:head.index(end, hits[0]) + len(end) - 1]


ENTRY = re.compile(r'^(?:topk_item|selector_item|rust_item) (\w+) r##"(.*?)"##$', re.M | re.S)


def compare(up, root):
    """Problems found when comparing the embedded text with upstream."""
    problems = []
    for file, name, path, first in ITEMS:
        try:
            if [t for n, t in ENTRY.findall(read(root / file)) if n == name] != [cut(read(up / path), first, path)]:
                problems.append(f"{name} differs from {path}")
        except (OSError, ValueError) as e:
            problems.append(str(e))
    for path, text in FIXED:
        if read(up / path).split("#[cfg(test)]")[0].count(text) != 1:
            problems.append(f"{path} does not have {text.strip().splitlines()[0]!r}")
    known = [name for file, name, _, _ in ITEMS if file == OWN]
    for path in [root / "TopKSelection.lean", *sorted((root / "TopKProof").glob("*.lean"))]:
        names = re.findall(r"^\s*(?:topk|selector|rust)_items?\s+(\w+)", read(path), re.M)
        if names != (known if path.name == "Source.lean" else []):
            problems.append(f"{path.name} embeds {names}")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    for folder in ["TopKProof", "SelectorProof"]:
        shutil.copytree(ROOT / folder, root / folder)
    (root / "Bridge").mkdir()
    for file in ["TopKSelection.lean", "Bridge/SourceFilters.lean"]:
        shutil.copy(ROOT / file, root / file)
    for path in {p for _, _, p, _ in ITEMS} | {p for p, _ in FIXED}:
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail(problems[0])
    changes = [(root / "TopKSelection.lean", "namespace TopKSelection\n",
                'namespace TopKSelection\nrust_item own r##"fn f() {}"##\n')]

    def other(text):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        return text[:middle] + text[middle].swapcase() + text[middle + 1:]

    changes += [(src / path, text, other(text)) for path, text in FIXED]
    for file, name, path, first in ITEMS:
        text = cut(read(up / path), first, path)
        changes += [(root / file, text, other(text)), (src / path, text, other(text))]
        if "\n" in text:
            changes.append((root / file, text, text.replace("\n", "\r\n")))
    for path, old, new in changes:
        before = path.read_bytes()
        if before.decode().count(old) != 1 or old == new:
            fail(f"cannot alter {path.name}: {old[:60]!r}")
        path.write_bytes(before.decode().replace(old, new).encode())
        if not compare(src, root):
            fail(f"a change to {path.name} is not noticed")
        path.write_bytes(before)
        count += 1
    return count


# --- Cases ------------------------------------------------------------------------

NAN, INF = math.nan, math.inf
SWITCHES = ["for_you", "eligible", "hidden", "bottom", "on", "moe_source", "moe_home", "sid", "moe_only", "popular_only"]
ON = dict(for_you=True, eligible=True, on=True)


def request(extras=30, seen=(), weights=(1.0, 0.0), **switches):
    return {**dict.fromkeys(SWITCHES, False), "for_you": True, "extras": extras, "seen": list(seen),
            "weights": weights, **switches}


def post(id, score=None, **more):
    return {"id": id, "score": score, "retweet": None, "reply": None, "has_video": None, "media": None,
            "only": False, "extra": False, "sources": "", "open": None, "weighted": None, **more}


def video(id, score, open, **more):
    return post(id, score, has_video=True, open=open, **more)


def cases():
    """[(request, posts)] with no NaN among the scores of contenders."""
    rng = random.Random(706805)
    special = [0.0, -0.0, INF, -INF, 5e-324, 1.7976931348623157e308, 1.0, 1.0000000000000002, None]
    some = [video(100 + i, float(i), i / 10) for i in range(6)]
    out = [(request(), []), (request(**ON), []), (request(), [post(1)]),
           # The first three are the counterexamples in TopKSelection.lean.
           (request(**ON), [video(7, 9.0, 0.5, only=True)]),
           (request(), [post(1, 1.0), video(7, 9.0, 0.5, only=True)]),
           (request(**ON), [post(1)] * 50 + [video(7, 9.0, 0.5, only=True)]),
           (request(), [post(i, float(i % 3)) for i in range(49)]),
           (request(), [post(i, float(i % 3)) for i in range(50)]),
           (request(), [post(i, float(i % 3)) for i in range(51)]),
           (request(), [post(i, float((i * 7) % 11)) for i in range(130)]),
           # Every post ties, and every post is equal as a value.
           (request(), [post(3, 1.0)] * 70),
           (request(), [post(i, special[i % len(special)]) for i in range(100)]),
           # A NaN that does not compete changes nothing.
           (request(**ON), [post(1, 1.0), video(7, NAN, 0.5, only=True), post(2, 2.0)]),
           (request(**ON), [post(1, 1.0), video(7, NAN, 0.5, sources="P")]),
           (request(extras=0, **ON), [post(i, 9.0) for i in range(50)] + some),
           (request(extras=2, **ON), [post(i, 9.0) for i in range(50)] + some),
           (request(extras=30, **ON), [post(i, 9.0) for i in range(50)] + some),
           (request(extras=3, weights=(0.0, 0.0), **ON), [post(i, 9.0) for i in range(50)] + some),
           (request(extras=9, **ON), [post(i, 9.0) for i in range(50)] +
            [video(200 + i, 0.0, [0.0, -0.0, None, INF, -INF, NAN, 0.5, 0.5][i % 8]) for i in range(16)])]
    # Each switch on its own, against posts that depend on it.
    probe = [post(i, 5.0) for i in range(50)] + some + [
        video(300, 99.0, 0.9, sources="P"), video(301, 98.0, 0.8, sources="M"), video(302, 97.0, 0.7, sources="PM"),
        video(303, 96.0, 0.6, sources="PO"), video(304, 4.0, 0.5, media=0), video(305, 4.0, 0.5, media=1),
        video(306, 4.0, 0.5, media=2), video(307, 4.0, 0.5, reply=1), video(308, 4.0, 0.5, retweet=105),
        post(309, 4.0, has_video=False, open=0.5), post(310, 4.0, has_video=True), video(311, 4.0, 0.5, only=True),
        video(312, 4.0, 0.5, extra=True), video(313, 4.0, 0.5, sources="O"), video(314, 4.0, 0.5, sources="M"),
        post(315, None, only=True), video(316, 4.0, 0.5, retweet=999), video(105, 4.0, 0.5, retweet=998)]
    for name in SWITCHES:
        flipped = {**ON, name: not ON.get(name, False)}
        out.append((request(seen=[105, 999, 102], **flipped), probe))
        out.append((request(moe_source=True, **{k: v for k, v in flipped.items() if k != "moe_source"}), probe))
        out.append((request(moe_only=True, popular_only=name == "sid",
                            **{k: v for k, v in flipped.items() if k not in ("moe_only", "popular_only")}), probe))
    for _ in range(40):
        q = request(extras=rng.choice([0, 1, 3, 30]), seen=rng.sample(range(60), 8),
                    weights=rng.choice([(1.0, 0.0), (0.0, 0.0), (0.0, 1.0), (0.5, 0.25)]),
                    **{k: rng.random() < (0.9 if k in ON else 0.25) for k in SWITCHES})
        n = rng.choice([5, 40, 60, 64, 90])
        out.append((q, [post(rng.randrange(60), rng.choice([None, 0.0, -0.0, float(rng.randrange(8)), rng.random()]),
                             retweet=rng.choice([None, None, rng.randrange(60)]), reply=rng.choice([None] * 5 + [4]),
                             has_video=rng.choice([None, True, True, False]), media=rng.choice([None, 0, 1, 1, 3]),
                             only=rng.random() < .15, extra=rng.random() < .1,
                             sources="".join(rng.choices("PMO", k=rng.choice([0, 0, 1, 1, 2]))),
                             open=rng.choice([None, 0.0, -0.0, 0.5, rng.random()]),
                             weighted=rng.choice([None, 1.0, rng.random()])) for _ in range(n)]))
    return out


def nan_cases():
    rng = random.Random(2)
    return [(request(extras=5, **ON), [video(i, NAN if rng.randrange(5) == 0 or i == n // 2 else rng.random(), 0.5,
                                             only=i % 9 == 0) for i in range(n)])
            for n in [3, 20, 40, 60, 64, 100, 400] for _ in range(12)]


# --- What the theorems state --------------------------------------------------------

def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def total(x):
    """A key with the order of `total_cmp`."""
    return bits(x) if bits(x) < 2 ** 63 else -(bits(x) - 2 ** 63) - 1


def carousel_score(q, c):
    """`CarouselScoring::score` with every other weight zero, in its order of operations."""
    a, b = q["weights"]
    o, w = (0.0 if x is None else x for x in (c["open"], c["weighted"]))
    return a * o + 0.0 * 0.0 + 0.0 * o * 0.0 + b * w + 0.0 * o * 0.0 + 0.0 * 0.0 + 0.0


def carousel_only(q, c):
    moe = q["moe_source"] and not q["moe_home"] and not q["sid"]
    return c["only"] or c["sources"] != "" and all(s == "P" or s == "M" and moe for s in c["sources"])


def is_on(q):
    return q["for_you"] and q["on"] and not q["hidden"] and not q["bottom"] and q["eligible"]


def eligible(q, c):
    moe, popular = q["moe_only"] and not q["sid"], q["popular_only"]
    allowed = not (moe or popular) or any(s == "M" and moe or s == "P" and popular for s in c["sources"])
    original = c["id"] if c["retweet"] is None else c["retweet"]
    return (allowed and c["has_video"] is True and (c["media"] is None or c["media"] <= 1) and c["reply"] is None
            and c["open"] is not None and c["id"] not in q["seen"] and original not in q["seen"])


def pick(q, posts):
    """`TopKProof.pick`: (selected, non_selected) as (input position, score, flag, extra)."""
    rows = [(i, c, c["score"], c["only"], c["extra"]) for i, c in enumerate(posts)]
    order = sorted((r for r in rows if not carousel_only(q, r[1])), key=lambda r: -(-INF if r[2] is None else r[2]))
    rest = order[50:] + [(i, c, None, True, e) for i, c, _, _, e in rows if carousel_only(q, c)]
    best = sorted((r for r in rest if eligible(q, r[1])),
                  key=lambda r: (-total(carousel_score(q, r[1])), -total(r[1]["open"])))
    extra = [(i, c, s, o, True) for i, c, s, o, _ in best[:q["extras"]]] if is_on(q) else []
    return [[(i, s, o, e) for i, _, s, o, e in part] for part in (order[:50] + extra, rest)]


def show(result):
    return "|".join(" ".join(f"{i}:{'-' if s is None else 'nan' if s != s else bits(s)}:{int(o)}{int(e)}"
                             for i, s, o, e in part) for part in result)


def calls(n, a, b):
    """`Probes.before` and `Probes.after`, for the calls that a stand-in can see."""
    return ["begin Selector TopKScoreSelector", f"finish {n}", "current", f"record selected_count {a}",
            f"record non_selected_count {b}", "receiver", "labels Selector TopKScoreSelector result_size",
            f"observe TopKScoreSelector.run result_size {a} Bucket0To50"] + (
            ["labels Selector TopKScoreSelector result_empty", "incr TopKScoreSelector.run result_empty 1"] if a == 0 else [])


def encode(items):
    def num(x):
        return "-" if x is None else str(bits(x))

    def opt(x):
        return "-" if x is None else str(int(x))

    lines = []
    for q, posts in items:
        head = ["".join(str(int(q[k])) for k in SWITCHES), str(q["extras"]), num(q["weights"][0]), num(q["weights"][1]),
                ",".join(map(str, q["seen"])) or "-"]
        lines.append(";".join([" ".join(head)] + [" ".join([
            str(c["id"]), opt(c["retweet"]), opt(c["reply"]), num(c["score"]), opt(c["has_video"]), opt(c["media"]),
            str(int(c["only"])), str(int(c["extra"])), c["sources"] or "-", num(c["open"]), num(c["weighted"])])
            for c in posts]))
    return "\n".join(lines) + "\n"


# --- Compiled Rust ------------------------------------------------------------------

ATTRIBUTES = """extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_attribute] pub fn receive_stats(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute] pub fn instrument(_: TokenStream, item: TokenStream) -> TokenStream { item }
"""
# `calls::log` notes a call, and panics if it is the one that is meant to.
CRATES = {
    "calls": """use std::cell::{Cell, RefCell};
thread_local! { pub static SEEN: RefCell<Vec<String>> = RefCell::new(vec![]); pub static STOP: Cell<usize> = Cell::new(usize::MAX); }
pub fn log(s: String) {
    let n = SEEN.with(|v| { v.borrow_mut().push(s); v.borrow().len() });
    if n > STOP.with(|x| x.get()) { panic!("told to") }
}
""",
    "tracing": """pub use xai_stats_macro::instrument;
pub mod field { pub struct Empty; }
pub struct Span;
impl Span {
    pub fn current() -> Span { calls::log("current".into()); Span }
    pub fn record<T: std::fmt::Display>(&self, k: &str, v: T) { calls::log(format!("record {k} {v}")) }
}
""",
    "xai_stats_receiver": """#[derive(Debug)] pub enum HistogramBuckets { Bucket0To50 }
pub struct Receiver;
pub fn global_stats_receiver() -> Option<Receiver> { calls::log("receiver".into()); Some(Receiver) }
impl Receiver {
    pub fn observe(&self, m: &str, l: &[(&'static str, &'static str)], x: f64, b: HistogramBuckets) {
        calls::log(format!("observe {m} {} {x} {b:?}", l[0].1)) }
    pub fn incr(&self, m: &str, l: &[(&'static str, &'static str)], n: u64) { calls::log(format!("incr {m} {} {n}", l[0].1)) }
}
""",
    "xai_feature_switches": """use std::collections::HashMap;
pub trait Read { fn read(s: &str) -> Self; }
macro_rules! read { ($($t:ty)*) => { $(impl Read for $t { fn read(s: &str) -> Self { s.parse().unwrap() } })* } }
read!(bool u32 u64 usize i32 i64 f64 String);
impl<T: Read> Read for Vec<T> { fn read(s: &str) -> Self { s.split(',').map(T::read).collect() } }
pub trait Param { type T: Read; const KEY: &'static str; fn default() -> Self::T; }
#[macro_export] macro_rules! param {
    ($n:ident, String, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, String, $k, $d.to_string()); };
    ($n:ident, $t:ty, $k:expr, $d:expr $(,)?) => { $crate::param!(@ $n, $t, $k, $d); };
    (@ $n:ident, $t:ty, $k:expr, $d:expr) => {
        #[derive(Clone, Copy)] pub struct $n;
        impl $crate::Param for $n { type T = $t; const KEY: &'static str = $k; fn default() -> $t { $d } }
    };
}
#[derive(Clone, Debug, Default)] pub struct Results(HashMap<String, String>);
impl Results { pub fn override_fs(&mut self, k: String, v: &str) { self.0.insert(k, v.into()); } }
#[derive(Clone, Debug, Default)] pub struct Params(pub Option<Results>);
impl From<Results> for Params { fn from(r: Results) -> Self { Params(Some(r)) } }
impl Params {
    pub fn get<P: Param>(&self, _: P) -> P::T {
        self.0.as_ref().and_then(|r| r.0.get(P::KEY)).map_or_else(P::default, |s| P::T::read(s)) }
}
pub struct FeatureSwitches;
impl FeatureSwitches {
    pub fn new(_: Vec<String>) -> Result<Self, ()> { Ok(Self) }
    pub fn match_recipient(&self, _: &()) -> Results { Results::default() }
}
pub struct RecipientBuilder;
impl RecipientBuilder { pub fn new() -> Self { Self } pub fn build(self) {} }
""",
    "xai_decider": "pub struct Decider;\n",
    "xai_home_mixer_proto": """#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(i32)] pub enum ServedType { ForYouInNetwork, ForYouPhoenixRetrievalPopularVideo, ForYouPhoenixRetrievalMoe }
""",
    "xai_value_model": """pub const VALUE_MODEL_MULTIPLICATIVE: i32 = 1;
#[derive(Clone, Debug, Default)] pub struct ValueModelWeights { pub cont_dwell_time: f64, pub video_continuation: f64 }
impl ValueModelWeights { pub fn set_multiplicative(&mut self, _: i32, _: f64, _: f64, _: f64) {} }
""",
    "serde_json": "pub fn to_value<T: std::fmt::Debug>(x: &T) -> Result<String, ()> { Ok(format!(\"{x:?}\")) }\n",
}
# What selector.rs takes from its own crate.
PIPELINE = """#![allow(dead_code)]
pub const SPAN_LEVEL: u8 = 0;
pub mod candidate_pipeline {
    pub trait PipelineQuery: Clone + Send + Sync + 'static {
        fn params(&self) -> &xai_feature_switches::Params;
        fn decider(&self) -> Option<&xai_decider::Decider>;
    }
    pub trait PipelineCandidate: Clone + Send + Sync + 'static {}
    impl<T> PipelineCandidate for T where T: Clone + Send + Sync + 'static {}
    #[derive(Clone, Copy, Debug)] pub enum PipelineStage { Selector }
    impl PipelineStage {
        pub fn stat_labels(self, c: &'static str, r: &'static str) -> [(&'static str, &'static str); 1] {
            calls::log(format!("labels {self:?} {c} {r}")); [("requests", r)] }
    }
}
pub mod pipeline_summary {
    pub struct ComponentStats;
    impl ComponentStats {
        pub fn begin(s: crate::candidate_pipeline::PipelineStage, n: &'static str, t: &'static str) -> Self {
            assert!(t.ends_with(n)); calls::log(format!("begin {s:?} {n}")); Self }
        pub fn finish_with_input(self, n: usize) { calls::log(format!("finish {n}")) }
    }
}
#[path = "UPSTREAM/candidate-pipeline/util.rs"] pub mod util;
#[path = "SELECTOR"] pub mod selector;
"""
# What the selector takes from Home Mixer. The bodies in HELPERS are upstream's.
HOME = """#![allow(dead_code, unused_imports)]
#[path = "UPSTREAM/home-mixer/params/mod.rs"] pub mod params;
pub mod models {
    pub mod candidate {
        use xai_home_mixer_proto as pb;
        #[derive(Clone, Debug, Default)] pub struct PhoenixScores {
            pub favorite_score: Option<f64>, pub reply_score: Option<f64>, pub video_open_score: Option<f64>,
            pub vqv_score: Option<f64>, pub dwell_time: Option<f64>, pub home_video_continuation_secs: Option<f64>,
            pub not_interested_score: Option<f64>,
        }
        #[derive(Clone, Copy, Debug, PartialEq)] pub struct RetrievalSource { pub served_type: pb::ServedType }
        impl RetrievalSource { pub fn from_served_type(served_type: pb::ServedType) -> Self { Self { served_type } } }
        #[derive(Clone, Debug, Default)] pub struct PostCandidate {
            pub tweet_id: u64, pub author_id: u64, pub tweet_text: String, pub retweeted_tweet_id: Option<u64>,
            pub retweeted_user_id: Option<u64>, pub in_reply_to_tweet_id: Option<u64>, pub quoted_tweet_id: Option<u64>,
            pub phoenix_scores: PhoenixScores, pub immersive_scores: Option<PhoenixScores>,
            pub video_embedding: Option<Vec<f32>>, pub weighted_score: Option<f64>, pub score: Option<f64>,
            pub ancestors: Vec<u64>, pub video_aspect_ratio: Option<f32>, pub video_media_id: Option<u64>,
            pub video_md5_hashes: Option<Vec<String>>, pub has_video: Option<bool>, pub media_count: Option<i32>,
            pub author_screen_name: Option<String>, pub semantic_ids: Option<Vec<i32>>, pub carousel_only: bool,
            pub video_carousel_extra: bool, pub retrieval_sources: Vec<RetrievalSource>,
        }
        pub trait CandidateHelpers {
            fn get_original_tweet_id(&self) -> u64;
            fn get_original_author_id(&self) -> u64;
            fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]>;
        }
        impl CandidateHelpers for PostCandidate {
HELPERS
        }
    }
    pub mod query {
        use std::{collections::HashSet, sync::{Arc, OnceLock}};
        #[derive(Clone, Copy, Debug, Default, PartialEq)] pub enum RequestType { #[default] ForYou, RankedFollowing }
        #[derive(Clone, Debug, Default)] pub struct ScoredPostsQuery {
            pub params: xai_feature_switches::Params, pub request_type: RequestType, pub video_carousel_eligible: bool,
            pub video_carousel_hidden: bool, pub is_bottom_request: bool, pub seen_carousel_video_ids: HashSet<u64>,
            pub video_carousel_ctr_model: Arc<OnceLock<Arc<crate::util::video_carousel_ctr_model::CtrModel>>>,
        }
        impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for ScoredPostsQuery {
            fn params(&self) -> &xai_feature_switches::Params { &self.params }
            fn decider(&self) -> Option<&xai_decider::Decider> { None }
        }
    }
}
pub mod scorers { pub mod value_model {
    use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
    use xai_value_model::ValueModelWeights;
    pub(crate) fn weights_for(_: &ScoredPostsQuery) -> ValueModelWeights { Default::default() }
    pub(crate) fn weighted_score(_: &ScoredPostsQuery, _: &ValueModelWeights, _: &PostCandidate) -> f64 { unreachable!() }
} }
pub mod sources { pub mod sid_source {
    use crate::{models::query::ScoredPostsQuery, params::EnableSidSource};
SIDSOURCE
} }
pub mod util {
    pub mod video_carousel_ctr_model {
        #[derive(Debug)] pub struct CtrModel;
        impl CtrModel { pub fn score(&self, _: f64, _: Option<&[f32]>) -> f64 { unreachable!() } }
    }
    #[path = "CAROUSEL"] pub mod video_carousel;
}
#[path = "TOPK"] pub mod top_k;
"""
# Reads cases. Prints the result of `run`, then `|` and its calls, or `panic`.
DRIVER = """
use models::{candidate::*, query::*};
use xai_candidate_pipeline::{candidate_pipeline::PipelineStage, selector::Selector};
use xai_home_mixer_proto::ServedType::*;
fn opt<T: std::str::FromStr>(s: &str) -> Option<T> { if s == "-" { None } else { s.parse().ok().or_else(|| panic!("{s}")) } }
fn num(s: &str) -> Option<f64> { opt::<u64>(s).map(f64::from_bits) }
fn yes(s: &str) -> bool { s == "1" }
fn one(line: &str, stop: usize) -> String {
    let mut parts = line.split(';');
    let w: Vec<&str> = parts.next().unwrap().split(' ').collect();
    let s: Vec<bool> = w[0].chars().map(|c| c == '1').collect();
    let mut r = xai_feature_switches::Results::default();
    for (key, on) in [("enable_video_carousel", s[4]), ("enable_video_carousel_moe_source", s[5]),
        ("enable_phoenix_moe_source", s[6]), ("enable_sid_source", s[7]), ("enable_video_carousel_moe_only", s[8]),
        ("enable_video_carousel_popular_only", s[9])] {
        r.override_fs(format!("rust_home_mixer_{key}"), &on.to_string());
    }
    for (key, x) in [("video_open_weight", num(w[2]).unwrap()), ("weighted_score_weight", num(w[3]).unwrap()),
        ("immersive_vqv_weight", 0.0), ("open_times_immersive_dwell_weight", 0.0), ("video_continuation_weight", 0.0),
        ("not_interested_weight", 0.0), ("value_model_weight", 0.0)] {
        r.override_fs(format!("rust_home_mixer_video_carousel_{key}"), &x.to_string());
    }
    r.override_fs("rust_home_mixer_video_carousel_extra_candidates".into(), w[1]);
    let q = ScoredPostsQuery {
        params: r.into(), request_type: if s[0] { RequestType::ForYou } else { RequestType::RankedFollowing },
        video_carousel_eligible: s[1], video_carousel_hidden: s[2], is_bottom_request: s[3],
        seen_carousel_video_ids: w[4].split(',').filter_map(opt).collect(), ..Default::default()
    };
    let posts: Vec<PostCandidate> = parts.enumerate().map(|(i, p)| {
        let w: Vec<&str> = p.split(' ').collect();
        PostCandidate {
            tweet_text: i.to_string(), author_id: 5, ancestors: vec![i as u64], tweet_id: opt(w[0]).unwrap(),
            retweeted_tweet_id: opt(w[1]), in_reply_to_tweet_id: opt(w[2]), score: num(w[3]),
            has_video: opt::<u8>(w[4]).map(|x| x == 1), media_count: opt(w[5]), carousel_only: yes(w[6]),
            video_carousel_extra: yes(w[7]),
            retrieval_sources: w[8].chars().filter(|c| *c != '-').map(|c| RetrievalSource { served_type: match c {
                'P' => ForYouPhoenixRetrievalPopularVideo, 'M' => ForYouPhoenixRetrievalMoe, _ => ForYouInNetwork } }).collect(),
            phoenix_scores: PhoenixScores { video_open_score: num(w[9]), ..Default::default() },
            weighted_score: num(w[10]), ..Default::default()
        }
    }).collect();
    calls::SEEN.with(|v| v.borrow_mut().clear());
    calls::STOP.with(|x| x.set(stop));
    let r = top_k::TopKScoreSelector.run(&q, posts.clone(), PipelineStage::Selector);
    let show = |cs: &[PostCandidate]| cs.iter().map(|c| {
        // Nothing else may change.
        let i: usize = c.tweet_text.parse().unwrap();
        let same = PostCandidate { score: c.score, carousel_only: c.carousel_only,
            video_carousel_extra: c.video_carousel_extra, ..posts[i].clone() };
        assert_eq!(format!("{same:?}"), format!("{c:?}"));
        let score = c.score.map_or("-".into(), |x| if x.is_nan() { "nan".into() } else { x.to_bits().to_string() });
        format!("{i}:{score}:{}{}", c.carousel_only as u8, c.video_carousel_extra as u8)
    }).collect::<Vec<_>>().join(" ");
    format!("{}|{}|{}", show(&r.selected), show(&r.non_selected), calls::SEEN.with(|v| v.borrow().join(",")))
}
fn main() {
    // `sort` takes its other branch for candidates this large in lists of 64 or more.
    assert!(std::mem::size_of::<PostCandidate>() >= 256);
    std::panic::set_hook(Box::new(|_| {}));
    let stop = std::env::args().nth(1).map_or(usize::MAX, |s| s.parse().unwrap());
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        println!("{}", std::panic::catch_unwind(|| one(&line, stop)).unwrap_or_else(|_| "panic".into()));
    }
}
"""


def rustc(out, name, text, *options):
    (out / f"{name}.rs").write_text(text)
    done = run(["rustc", "--edition", "2024", "-A", "warnings", "--out-dir", out, "--crate-name", name, *options,
                out / f"{name}.rs"], out)
    if done.returncode:
        fail(f"rustc {name}\n{done.stdout}")


def build_rust(up, base, out, edit=None):
    """The driver over upstream's files, of which one may have an edit."""
    out.mkdir()
    paths = {p: up / p for p in [SELECTOR, TOP_K, CAROUSEL]}
    if edit:
        item, old, new, _ = edit
        path, first = next((p, f) for file, n, p, f in ITEMS if (file, n) == (OWN, item))
        text = cut(read(up / path), first, path)
        if text.count(old) != 1:
            fail(f"cannot edit {old!r}")
        paths[path] = out / "edited.rs"
        paths[path].write_text(read(up / path).replace(text, text.replace(old, new)))
    link = ["-L", base, "-L", out] + [x for name in ["xai_stats_macro", *CRATES] for x in ["--extern", name]]
    rustc(out, "xai_candidate_pipeline", PIPELINE.replace("UPSTREAM", str(up)).replace("SELECTOR", str(paths[SELECTOR])),
          "--crate-type", "rlib", "-C", "opt-level=1", *link)
    link += ["--extern", "xai_candidate_pipeline"]
    helpers = "\n".join(cut(read(up / CANDIDATE), f"    fn {n}(&self{more}", CANDIDATE) for n, more in [
        ("get_original_tweet_id", ") -> u64 {"), ("get_original_author_id", ") -> u64 {"),
        ("semantic_id_prefix", ", levels: usize) -> Option<&[i32]> {")])
    home = (HOME.replace("HELPERS", helpers).replace("SIDSOURCE", cut(read(up / SID), "pub fn sid_source_enabled(", SID))
            .replace("UPSTREAM", str(up)).replace("CAROUSEL", str(paths[CAROUSEL])).replace("TOPK", str(paths[TOP_K])))
    rustc(out, "driver", home + DRIVER, *link)
    if not edit:
        # The tests of video_carousel.rs are about other functions and need more of Home Mixer.
        (out / "carousel.rs").write_text(read(up / CAROUSEL).split("#[cfg(test)]")[0])
        rustc(out, "upstream_tests", home.replace(str(paths[CAROUSEL]), str(out / "carousel.rs")), "--test", "-O", *link)
    return out / "driver"


# What the refused programs of TopKProof/Refused.lean call, and what they return. The tree of each would say
# that the bytes and `n` do not change, so [1, 1, 1] and 1, and would not show the `x` in the template.
REFUSED = """trait Take { fn take_first(&mut self) -> u64; }
impl Take for &[u8] { fn take_first(&mut self) -> u64 { let x = self[0]; *self = &self[1..]; x as u64 } }
mod mutable_reference { use super::*; pub PROGRAM0 }
mod lent_to_closure {
    fn make<'a>(n: &'a mut u64) -> &'a mut (dyn FnMut(u64) + 'a) { Box::leak(Box::new(move |x| *n += x)) }
    pub PROGRAM1
}
mod named_in_template { pub PROGRAM2 }
fn main() {
    assert_eq!(mutable_reference::f(&[1, 2, 3], vec![0; 3]), [1, 2, 3]);
    assert_eq!(lent_to_closure::f(), 2);
    assert_eq!(named_in_template::f("a"), "a.run");
}
"""


def check_refused(tmp):
    """The refused programs are Rust, and do what the trees would hide."""
    text = REFUSED
    for k, name in enumerate(["mutable_reference", "lent_to_closure", "named_in_template"]):
        m = re.search(rf'theorem {name} :\n    parseItem "(fn f.*)" = none', read(ROOT / "TopKProof/Refused.lean"))
        if not m:
            fail(f"no refused program in {name}")
        text = text.replace(f"PROGRAM{k}", m[1].replace('\\"', '"'))
    rustc(tmp, "refused", text)
    if (done := run([tmp / "refused"], tmp)).returncode:
        fail(f"the refused programs\n{done.stdout}")


def results(driver, text, count, *options):
    done = run([driver, *options], driver.parent, stdin=text)
    lines = done.stdout.split("\n")[:-1]
    if done.returncode or len(lines) != count:
        fail(f"the compiled selector stopped\n{done.stdout[-2000:]}")
    return lines


def check_rust(up, tmp, items, want):
    base = tmp / "crates"
    base.mkdir()
    check_refused(tmp)
    rustc(base, "xai_stats_macro", ATTRIBUTES, "--crate-type", "proc-macro")
    for name, text in CRATES.items():
        rustc(base, name, text, "--crate-type", "rlib", "-L", base, *(x for n in ["xai_stats_macro", *(
            ["calls"] if name != "calls" else [])] for x in ["--extern", n]))
    driver = build_rust(up, base, tmp / "rust")
    done = run([driver.parent / "upstream_tests", "--test-threads=2"], tmp)
    passed = re.search(r"(\d+) passed; 0 failed", done.stdout)
    tests = read(up / TOP_K).count("#[test]")
    if done.returncode or not passed or int(passed[1]) != tests:
        fail(f"the tests in {TOP_K}\n{done.stdout[-3000:]}")
    text = encode(items)
    lines = results(driver, text, len(items))
    for (q, posts), line, good in zip(items, lines, want):
        if line != good:
            fail(f"compiled run differs from the theorems\n{q}\n{len(posts)} posts\ngot  {line}\nwant {good}")
    # A panic in the k-th statistics call stops `run`. One after the last call changes nothing.
    few = [k for k, (q, posts) in enumerate(items) if len(posts) < 3]
    part = encode([items[k] for k in few])
    for stop in range(11):
        for k, line in zip(few, results(driver, part, len(few), stop)):
            if line != ("panic" if stop < want[k].count(",") + 1 else want[k]):
                fail(f"a panic in statistics call {stop + 1} gave {line}")
    nans, panics = nan_cases(), 0
    for (q, posts), line in zip(nans, results(driver, encode(nans), len(nans))):
        if line == "panic":
            panics += 1
            continue
        a, b = (part.split() for part in line.split("|")[:2])
        only = [i for i, c in enumerate(posts) if carousel_only(q, c)]
        extra = len(a) - min(50, len(posts) - len(only))
        first, rest = a[:len(a) - extra], [x.split(":") for x in b]
        ids = [int(x.split(":")[0]) for x in first] + [int(x[0]) for x in rest]
        free = sum(eligible(q, posts[int(x[0])]) for x in rest)
        if (sorted(ids) != list(range(len(posts))) or extra != min(q["extras"], free)
                or [x[1:] for x in rest if int(x[0]) in only] != [["-", "10"]] * len(only)):
            fail(f"NaN among {len(posts)} posts gave {line}")

    def edited(k):
        got = results(build_rust(up, base, tmp / f"edit{k}", EDITS[k]), text, len(items))
        return sum(a != b for a, b in zip(got, want))

    with ThreadPoolExecutor(2) as pool:
        for edit, changed in zip(EDITS, pool.map(edited, range(len(EDITS)))):
            if not changed:
                fail(f"the edit {edit[1]!r} to {edit[2]!r} changes nothing in compiled Rust")
    version = run(["rustc", "--version"], tmp).stdout.split()[1]
    return [f"ok    the {tests} tests in {TOP_K} pass, with stand-ins for other files",
            f"ok    compiled run matches the theorems on {len(items)} requests, and so do its statistics calls",
            "ok    a panic in any statistics call stops run, and nothing else changes",
            f"ok    each of {len(EDITS)} edits changes the compiled result",
            "ok    three programs that the parser refuses compile, and have the effect that their trees would hide",
            f"note  NaN among contenders, rustc {version}: of {len(nans)} requests {panics} panicked, the others kept the counts"]


# --- Lean ---------------------------------------------------------------------------

# Runs the parsed `run`. The unstable sort reverses first, and every statistics call succeeds.
RUNNER = r"""import TopKProof.Select
import TopKProof.Run
open Bridge SelectorProof
open TopKProof hiding parseItem scoreOf
def ok (s : String) := (TopKProof.parseItem s).isSome
-- `Bridge.parseItem` refuses the four functions that need the wider parser, and no other.
#guard [Src.select.src, Src.allowedSource.src, Src.topVideos.src, Src.stat.src].all fun s => (Bridge.parseItem s).isNone
-- `move` closures: only where a block returns them.
#guard ok "fn f(n: u64) -> impl Fn(u64) -> bool { move |x| x < n }"
#guard !ok "fn f(n: u64) -> bool { let g = move |x| x < n; g(1) }"
#guard !ok "fn f(v: Vec<u64>, n: u64) -> Vec<u64> { v.into_iter().filter(move |x| *x < n).collect() }"
-- A local that holds a closure: made by one call, not `mut`, not bound again.
#guard ok "fn f(v: Vec<u64>) -> Vec<u64> { let g = h(1); v.into_iter().filter(|x| g(x)).collect() }"
#guard !ok "fn f(v: Vec<u64>) -> Vec<u64> { let mut g = h(1); v.into_iter().filter(|x| g(x)).collect() }"
#guard !ok "fn f(v: Vec<u64>) -> Vec<u64> { let g = h(1); let g = h(2); v.into_iter().filter(|x| g(x)).collect() }"
#guard !ok "fn f(g: u64, v: Vec<u64>) -> Vec<u64> { let g = h(1); v.into_iter().filter(|x| g(x)).collect() }"
#guard !ok "fn f(v: Vec<u64>) -> Vec<u64> { let g = 1; v.into_iter().filter(|x| g(x)).collect() }"
-- A method of an unknown type in a closure: only on a parameter behind a shared reference.
#guard ok "fn f(m: &M, v: Vec<u64>) -> Vec<u64> { v.into_iter().filter(|x| m.good(x)).collect() }"
#guard !ok "fn f(m: &mut M, v: Vec<u64>) -> Vec<u64> { v.into_iter().filter(|x| m.good(x)).collect() }"
#guard !ok "fn f(m: M, v: Vec<u64>) -> Vec<u64> { v.into_iter().filter(|x| m.good(x)).collect() }"
#guard !ok "fn f(m: &M, v: Vec<u64>) -> Vec<u64> { let m = k(1); v.into_iter().filter(|x| m.good(x)).collect() }"
#guard !ok "fn f(m: &M, v: Vec<u64>) -> Vec<u64> { v.into_iter().filter(|x| m.a.good(x)).collect() }"
def key (x : Float) : Int :=
  let b := x.toBits.toNat
  if b < 2^63 then (b : Int) else -((b - 2^63 : Nat) : Int) - 1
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
  total a b := compare (key a) (key b)
  sum0 := 0
def order (l : List (Val Float)) (c : Cmp Float) := l.mergeSort fun a b => c a b != some .gt
def flt (f : String) (fs : List (String × Val Float)) : Float :=
  match assoc f fs with | some (.some (.flt x)) => x | _ => 0
def world (size fuel : Nat) (a b : Float) : World Float where
  sel := { fm := fm, size := size, fuel := fuel, stable := fun c l => some (order l c)
           unstable := fun c l => some (order l.reverse c)
           score := callFn { fm, consts := [("f64::NEG_INFINITY", .flt fm.negInf)] } "Self" SelectorProof.Src.score }
  scoring _ := .tup [.flt a, .flt b]
  carouselScore := fun as s => match as with
    | [.val (.tup [.flt a, .flt b]), .val (.struct _ fs)] =>
      let o := match assoc "phoenix_scores" fs with | some (.struct _ ps) => flt "video_open_score" ps | _ => 0
      .ok (.flt (a * o + 0 * 0 + 0 * o * 0 + b * flt "weighted_score" fs + 0 * o * 0 + 0 * 0 + 0)) s
    | _ => .stuck "carousel score"
def probes : Probes Float where
  name vs := match vs with | [.ctor "Self" []] => some "TopKScoreSelector" | _ => none
  typeName vs := match vs with | [.ctor "Self" []] => some "type" | _ => none
  begin vs := match vs with | [.ctor "Stage" [], .str "TopKScoreSelector", .str "type"] => some [.str "b"] | _ => none
  finish vs := match vs with | [.ctor "ComponentStats" [.str "b"], .int .usize _] => some () | _ => none
  current vs := if vs.isEmpty then some [.str "s"] else none
  record vs := match vs with
    | [.ctor "Span" [.str "s"], .str k, .int .usize _] => if k ∈ ["selected_count", "non_selected_count"] then some () else none
    | _ => none
  receiver vs := if vs.isEmpty then some (some []) else none
  labels vs := match vs with
    | [.ctor "Stage" [], .str "TopKScoreSelector", .str k] => some [.str k] | _ => none
  observe vs := match vs with
    | [.ctor "StatsReceiver" [], .str "TopKScoreSelector.run", .list [.str "result_size"], .flt _, _] => some () | _ => none
  incr vs := match vs with
    | [.ctor "StatsReceiver" [], .str "TopKScoreSelector.run", .list [.str "result_empty"], .int .u64 1] => some () | _ => none
def nat (s : String) : Option Nat := s.toNat?
def num (s : String) : Option Float := s.toNat?.map fun b => Float.ofBits b.toUInt64
def flag (s : String) : Option Bool := s.toNat?.map (· == 1)
def readPost (s : String) (i : Nat) : Val Float :=
  match s.splitOn " " with
  | [id, rt, re, sc, hv, me, on, ex, so, op, we] =>
    let src := (so.toList.filter (· != '-')).map fun c =>
      ({ served := if c == 'P' then popular else if c == 'M' then moe else "ServedType::ForYouInNetwork" } : Source Float)
    let c : Post Float := {
      tweet_id := id.toNat!, retweeted_tweet_id := nat rt, in_reply_to_tweet_id := nat re, score := num sc
      has_video := flag hv, media_count := (nat me).map Int.ofNat, carousel_only := on == "1"
      video_carousel_extra := ex == "1", retrieval_sources := src, video_open_score := num op }
    Val.struct "PostCandidate" (c.fields ++
      [("weighted_score", optV .flt (num we)), ("tweet_text", .str (toString i))])
  | _ => .unit
def showPost : Val Float → String
  | .struct _ fs =>
    let score := match assoc "score" fs with
      | some (.some (.flt x)) => if x.isNaN then "nan" else toString x.toBits | some .none => "-" | _ => "?"
    let b := fun f => match assoc f fs with | some (.bool b) => if b then "1" else "0" | _ => "?"
    let i := match assoc "tweet_text" fs with | some (.str i) => i | _ => "?"
    s!"{i}:{score}:{b "carousel_only"}{b "video_carousel_extra"}"
  | _ => "?"
def one (line : String) (size : Nat) : String :=
  match line.splitOn ";" with
  | [] => ""
  | h :: ps => match h.splitOn " " with
    | [sw, n, a, b, seen] =>
      let s := sw.toList.map (· == '1')
      let g := fun i => s.getD i false
      let q : Request Float := {
        request_type := if g 0 then "RequestType::ForYou" else "RequestType::RankedFollowing"
        video_carousel_eligible := g 1, video_carousel_hidden := g 2, is_bottom_request := g 3
        enable_video_carousel := g 4, enable_video_carousel_moe_source := g 5, enable_phoenix_moe_source := g 6
        enable_sid_source := g 7, enable_video_carousel_moe_only := g 8, enable_video_carousel_popular_only := g 9
        video_carousel_extra_candidates := n.toNat!, seen_carousel_video_ids := (seen.splitOn ",").filterMap nat }
      let cs := ps.zipIdx.map fun (p, i) => readPost p i
      let W := world size (cs.length + 1) ((num a).getD 0) ((num b).getD 0)
      match probes.run fm W.select [.val me, .val q.enc, .val (.list cs), .val (ctorV "Stage")] [] with
      | .ok (.struct _ [(_, .list l), (_, .list r)]) _ =>
        " ".intercalate (l.map showPost) ++ "|" ++ " ".intercalate (r.map showPost)
      | .panic => "panic"
      | .stuck w => "stuck " ++ w
      | _ => "other"
    | _ => "bad case"
def main : IO Unit := do
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  for (l, i) in lines.zipIdx do
    if l != "" then IO.println (one l (if i % 2 == 0 then 1024 else 8))
"""


def imports(path):
    return [m for m in re.findall(r"^import (\S+)", read(path), re.M) if (ROOT / f"{m.replace('.', '/')}.lean").exists()]


def declaration(file, name):
    """The text of one definition or theorem, up to the next line that starts another."""
    text = read(ROOT / f"TopKProof/{file}.lean")
    m = re.search(rf"^(?:@\[rust\] )?(?:def|theorem) {re.escape(name)}\b.*\n(?:[ \t].*\n)*", text, re.M)
    if not m:
        fail(f"no {name} in {file}.lean")
    return m[0]


def edited(up):
    """A Lean file that states each proof again, about the text as it is and about each edit of it.
    Also [(old, new, first line, first line of the proof, line after)]."""
    lines = ["import TopKProof.Select", "import TopKProof.Run", "set_option maxRecDepth 100000"]
    spans = []
    item = {proof: name for name, _, _, proof in EDITS}
    for k, (name, old, new, proof) in enumerate([(item[p], "", "", p) for p in PROOFS] + EDITS):
        start = len(lines) + 1
        path, first = next((p, f) for file, n, p, f in ITEMS if (file, n) == (OWN, name))
        text = cut(read(up / path), first, path)
        lines += [f"namespace TopKProof.Edit{k}", "open Bridge SelectorProof", "variable {F : Type}", "namespace Src"]
        # `rust_item` does not let the same file unfold what it defines. The wider parser gives the same tree.
        lines += f'topk_item {name} r##"{text.replace(old, new) if old else text}"##'.split("\n") + ["end Src"]
        middle = len(lines) + 1
        body = "\n".join(declaration(file, n) for file, names in PROOFS[proof] for n in names)
        # `W.select` would look in the namespace of `World`, outside the copy.
        for owner, var in [("World", "W"), ("Probes", "P")]:
            for n in re.findall(rf"^def {owner}\.(\w+)", body, re.M):
                body = re.sub(rf"\b{var}\.{n}\b", f"({owner}.{n} {var})", body)
        lines += body.split("\n") + [f"end TopKProof.Edit{k}"]
        spans.append((old, new, start, middle, len(lines) + 1))
    return "\n".join(lines) + "\n", spans


def check_lean(up, tmp, items, want):
    build = tmp / "build"
    env = {"LEAN_NUM_THREADS": "2", "LEAN_PATH": str(build)}
    order = []

    def visit(module):
        if module not in order:
            for m in imports(ROOT / f"{module.replace('.', '/')}.lean"):
                visit(m)
            order.append(module)

    def compile(source, target, root):
        target.parent.mkdir(parents=True, exist_ok=True)
        return run(["lean", "-R", root, "-DwarningAsError=true", "-o", target, source], root, **env)

    for module in ["TopKProof.Select", "TopKProof.Run", "TopKProof.Refused"]:
        visit(module)
    for module in order:
        name = module.replace(".", "/")
        done = compile(ROOT / f"{name}.lean", build / f"{name}.olean", ROOT)
        if done.returncode:
            fail(f"{module} does not compile\n{done.stdout}")
    (tmp / "Runner.lean").write_text(RUNNER)
    done = run(["lean", "--run", tmp / "Runner.lean"], tmp, stdin=encode(items), **env)
    got = done.stdout.split("\n")[:-1]
    if done.returncode or len(got) != len(items):
        fail(f"the parsed run does not run\n{done.stdout[:3000]}")
    for (q, posts), line, good in zip(items, got, want):
        if line != good.rsplit("|", 1)[0]:
            fail(f"the parsed run differs from the theorems\n{q}\n{len(posts)} posts\ngot  {line}\nwant {good}")
    text, spans = edited(up)
    (tmp / "Edited.lean").write_text(text)
    done = compile(tmp / "Edited.lean", build / "Edited.olean", tmp)
    errors = [int(n) for n in re.findall(r"^\S*Edited\.lean:(\d+):\d+: error", done.stdout, re.M)]
    for old, new, start, middle, end in spans:
        if any(start <= n < middle for n in errors):
            fail(f"the edit {old!r} to {new!r} no longer parses, so it tests nothing")
        if any(middle <= n < end for n in errors) != bool(old):
            fail(f"a proof still compiles after the edit {old!r} to {new!r}" if old
                 else f"an unedited copy does not compile\n{done.stdout[:2000]}")
    if any(not spans[0][2] <= n < spans[-1][4] for n in errors):
        fail("an error outside the edited proofs")
    return [f"ok    {len(order)} modules compile and the parser refuses what it must",
            f"ok    the parsed run, run by Lean on f64, gives the same results on {len(items)} requests",
            f"ok    each of {len(EDITS)} edits breaks its proof, and {len(PROOFS)} unedited copies compile"]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    if problems := compare(up, ROOT):
        fail("; ".join(problems))
    items = cases()
    want = []
    for q, posts in items:
        a, b = pick(q, posts)
        want.append(show([a, b]) + "|" + ",".join(calls(len(posts), len(a), len(b))))
    with TemporaryDirectory() as folder:
        tmp = Path(folder).resolve()
        (tmp / "drift").mkdir()
        print(f"ok    {len(ITEMS)} embedded items match upstream, {test_compare(up, tmp / 'drift')} altered copies do not")
        with ThreadPoolExecutor(2) as pool:
            for part in [pool.submit(check_rust, up, tmp, items, want), pool.submit(check_lean, up, tmp, items, want)]:
                print("\n".join(part.result()), flush=True)


if __name__ == "__main__":
    main()
