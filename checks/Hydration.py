#!/usr/bin/env python3
"""Check Hydration.lean against an upstream checkout.

    python3 -B checks/Hydration.py /path/to/x-algorithm

1. Every embedded Rust function must equal upstream byte for byte. Altered copies must fail.
2. The list of published hydrators must be complete, and no implementor may replace a method that the
   proof takes from candidate-pipeline.
3. The whole candidate-pipeline crate is compiled unchanged, with stand-ins for its dependencies. Its stages
   run on random hydrators, sources and query hydrators: wrong lengths, errors, panics, reversed slices,
   cancelled tasks, any finish order, any cache. The parsed functions run by Lean must give the same results.
   The counterexamples of Hydration.lean must happen in Rust too.
4. Edits to the Rust must change the compiled result. Lean must give the same new result for the edited text,
   so the theorem about the original result is false for it.
5. The published apply, update and merge functions are compiled unchanged with upstream's own candidate type.
   The fields they change must be the fields that Fields.lean reads off. Texts that move candidates or write
   the tweet ID must be refused.
6. Programs that the parser refuses are compiled. Rust must give another result than the evaluator would.

Hydration.lean itself is compiled by VerifyAll.py. This script compiles only the definitions that it runs.
The stand-ins come from checks/Delivery.py. Standard library only, plus `lean` and `rustc`.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Delivery import MACROS, PIPELINE, RUSTC, STUBS, build_engine, externs  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
HYDRATOR = "candidate-pipeline/hydrator.rs"
STAGES = "candidate-pipeline/candidate_pipeline.rs"
PUBLISHED = "home-mixer/candidate_hydrators"
CANDIDATE = "home-mixer/models/candidate.rs"
PLAIN, TWO = "pub trait Hydrator<Q, C>", "pub trait TwoPhaseHydrator<Q, C>"
BLANKET, CACHED = "impl<Q, C, T> Hydrator<Q, C> for T", "impl<Q, C, T> TwoPhaseHydrator<Q, C> for T"
PIPE = "pub trait CandidatePipeline<Q, C>"
# lean name, file, the block that holds the function, function
ITEMS = [
    ("checkedLen", HYDRATOR, None, "checked_len"),
    ("hydrateForStage", HYDRATOR, PLAIN, "hydrate_for_stage"),
    ("run", HYDRATOR, PLAIN, "run"),
    ("updateAll", HYDRATOR, PLAIN, "update_all"),
    ("fetchOutput", HYDRATOR, PLAIN, "fetch_output"),
    ("applyOutput", HYDRATOR, PLAIN, "apply_output"),
    ("runFetch", HYDRATOR, TWO, "run_fetch"),
    ("implFetchOutput", HYDRATOR, BLANKET, "fetch_output"),
    ("implApplyOutput", HYDRATOR, BLANKET, "apply_output"),
    ("fetchCached", HYDRATOR, "pub trait CachedFetch<Q, C>", "fetch_cached"),
    ("runCached", HYDRATOR, "pub trait CachedHydrator<Q, C>", "run_cached"),
    ("cachedApply", HYDRATOR, CACHED, "apply"),
    ("cachedRunFetch", HYDRATOR, CACHED, "run_fetch"),
    ("hydrateQuery", STAGES, PIPE, "hydrate_query"),
    ("hydrateDependentQuery", STAGES, PIPE, "hydrate_dependent_query"),
    ("fetchCandidates", STAGES, PIPE, "fetch_candidates"),
    ("hydrate", STAGES, PIPE, "hydrate"),
    ("hydratePostSelection", STAGES, PIPE, "hydrate_post_selection"),
    ("runHydrators", STAGES, PIPE, "run_hydrators"),
    ("runSpawnedHydrators", STAGES, PIPE, "run_spawned_hydrators"),
    ("queryRun", "candidate-pipeline/query_hydrator.rs", "pub trait QueryHydrator<Q>", "run"),
    ("sourceRun", "candidate-pipeline/source.rs", "pub trait Source<Q, C>", "run"),
]
# What an implementor may write. Everything else must stay the default that the proof reads.
MAY_WRITE = {
    "Hydrator": {"enable", "hydrate", "hydrate_for_stage", "update", "name"},
    "TwoPhaseHydrator": {"enable", "fetch", "fetch_for_stage", "apply", "merge", "name"},
    "CachedFetch": {"cache_store", "cache_key", "existing_value", "fetch_values"},
    "QueryHydrator": {"enable", "hydrate", "update", "name"},
    "Source": {"enable", "source", "name"},
    "CandidatePipeline": {"query_hydrators", "dependent_query_hydrators", "sources", "hydrators", "spawned_hydrators",
                          "filters", "scorers", "selector", "post_selection_hydrators", "post_selection_filters",
                          "side_effects", "result_size", "result_size_for", "finalize", "retain_retrieved_candidates", "name"},
}


def fail(text):
    raise SystemExit(f"FAIL  {text}")


def need(ok, text):
    if not ok:
        fail(text)


def read(path):
    """The exact text. `read_text` would hide a change of line endings."""
    return Path(path).read_bytes().decode()


def run(args, cwd, stdin=None, **env):
    r = subprocess.run([str(a) for a in args], cwd=cwd, input=stdin, text=True, timeout=600, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env={**os.environ, "LEAN_NUM_THREADS": "2", **env})
    need(r.returncode == 0, f"{' '.join(map(str, args))[:300]}\n{r.stdout[-3000:]}")
    return r.stdout


# --- Source text ------------------------------------------------------------------

def block(text, head):
    hits = [m.start() for m in re.finditer("^" + re.escape(head) + r"(?=[:\s])", text, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{head!r} occurs {len(hits)} times")
    return text[hits[0]:text.index("\n}\n", hits[0]) + 2]


def cut(text, fn):
    """The function `fn` with a body, from its first line to the brace that closes it."""
    hits = [m.start() for m in re.finditer(rf"^ *(?:async )?fn {fn}\b", text, re.M)
            if re.search(r"[{;](?=\n)", text[m.start():])[0] == "{"]
    if len(hits) != 1:
        raise ValueError(f"fn {fn} occurs {len(hits)} times")
    depth, start = 0, re.compile(r"\{(?=\n)").search(text, hits[0]).start()
    for i in range(start, len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[hits[0]:i + 1] + "\n"
    raise ValueError(f"fn {fn} does not end")


def shipped(path):
    return read(path).split("#[cfg(test)]")[0]


def impls(text):
    """[(trait, type, body)] of every implementation of a pipeline trait."""
    traits = "|".join([*MAY_WRITE, "CachedHydrator"])
    return [(m[2], m[3].split()[0], m[4]) for m in re.finditer(
        rf"^( *)(?:unsafe )?impl\b[^{{;]*?\b({traits})<[^{{;]*?>\s+for\s+([^{{]*?)\{{\n(.*?)^\1\}}", text, re.M | re.S)]


def camel(stem, fn):
    first, *rest = stem.replace("_candidate_hydrator", "").replace("_hydrator", "").split("_")
    return first + "".join(map(str.capitalize, rest)) + fn.capitalize()


def upstream_items(up):
    """[(lean file, lean name, upstream file, text)]"""
    out = [("Source", name, file, cut(block(shipped(up / file), head) if head else shipped(up / file), fn))
           for name, file, head, fn in ITEMS]
    for path in sorted((up / PUBLISHED).glob("*.rs")):
        for trait, _, body in impls(shipped(path)):
            for fn in {"Hydrator": ["update"], "TwoPhaseHydrator": ["apply", "merge"]}.get(trait, []):
                out.append(("PublishedSource", camel(path.stem, fn), path.relative_to(up).as_posix(), cut(body, fn)))
    return out


ENTRY = re.compile(r'^(?:read_item|rust_item) (\w+) r##"(.*?)"##$', re.M | re.S)
ANY_ITEM = re.compile(r"^\s*(?:read|rust|selector)_items?\s+(\w+)", re.M)


def compare(up, root):
    """Problems found when comparing the embedded text with upstream."""
    try:
        expected = upstream_items(up)
    except (OSError, ValueError) as e:
        return [str(e)]
    problems = []
    for path in [root / "Hydration.lean", *sorted((root / "HydrationProof").glob("*.lean"))]:
        want = [(name, text) for file, name, _, text in expected if file == path.stem]
        have = ENTRY.findall(read(path))
        if have != want or ANY_ITEM.findall(read(path)) != [name for name, _ in want]:
            wrong = [n for (n, a), (_, b) in zip(have, want) if a != b] or "the list of functions"
            problems.append(f"{path.name} differs from upstream: {wrong}")
    lists = read(root / "HydrationProof/PublishedSource.lean")
    named = {n: re.findall(r"\w+", re.search(rf"^def {n} : List Rs := \[(.*?)\]", lists, re.M | re.S)[1])
             for n in ["applies", "otherApplies", "updates", "merges"]}
    published = [name for file, name, _, _ in expected if file == "PublishedSource"]
    if sorted(sum(named.values(), [])) != sorted(published) or any(
            not n.endswith(suffix) for key, suffix in [("applies", "Apply"), ("otherApplies", "Apply"),
                                                       ("updates", "Update"), ("merges", "Merge")] for n in named[key]):
        problems.append("the lists of published functions are not complete")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be rejected. Returns how many there were."""
    root, src = tmp / "repo", tmp / "upstream"
    tmp.mkdir()
    shutil.copytree(ROOT / "HydrationProof", root / "HydrationProof")
    shutil.copy(ROOT / "Hydration.lean", root / "Hydration.lean")
    items = upstream_items(up)
    for file in {file for _, _, file, _ in items}:
        (src / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(up / file, src / file)
    if problems := compare(src, root):
        fail("; ".join(problems))
    published = "HydrationProof/PublishedSource.lean"
    some = "impl Hydrator<ScoredPostsQuery, PostCandidate> for AncestorVideoHydrator {"
    changes = [
        (root / "Hydration.lean", "\nnamespace Hydration\n", '\nnamespace Hydration\nrust_item own r##"fn f() {}"##\n'),
        (root / published, "vfUpdate]", "vfUpdate, vfUpdate]"),
        (root / published, "  filteredTopicsApply, videoEmbeddingApply]", "  videoEmbeddingApply]"),
        (src / PUBLISHED / "ancestor_video_hydrator.rs", some,
         some.replace("AncestorVideoHydrator", "Extra") + "\n    fn update(&self, a: &mut C, b: C) {\n    }\n}\n\n" + some)]
    for index, (file, name, path, text) in enumerate(items):
        middle = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        other = text[:middle] + text[middle].swapcase() + text[middle + 1:]
        changes.append((root / f"HydrationProof/{file}.lean", text, other))
        changes.append((src / path, text, other))
        if index % 10 == 0:
            changes.append((root / f"HydrationProof/{file}.lean", text, text.replace("\n", "\r\n")))
    for path, old, new in changes:
        before = path.read_bytes()
        at = before.decode().find(old)
        need(at >= 0, f"cannot alter {path.name}")
        path.write_bytes((before.decode()[:at] + new + before.decode()[at + len(old):]).encode())
        need(compare(src, root), f"a change to {path.name} is not noticed: {old[:80]}")
        path.write_bytes(before)
    return len(changes)


def implementors(up):
    """Count the implementors. None may be missing from the proof or replace a parsed default."""
    count = dict.fromkeys(MAY_WRITE, 0)
    for path in sorted(up.rglob("*.rs")):
        text = path.read_bytes().decode(errors="replace")
        name = path.relative_to(up).as_posix()
        found = impls(text)
        heads = len(re.findall(rf"^ *(?:unsafe )?impl\b[^{{;]*?\b(?:{'|'.join([*MAY_WRITE, 'CachedHydrator'])})<[^{{;]*?>\s+for\s", text, re.M))
        need(heads == len(found), f"{name}: an implementation was not read")
        for trait, who, body in found:
            if name == HYDRATOR and who == "T":
                continue
            need(trait != "CachedHydrator", f"{name}: {who} is a CachedHydrator, which the proof does not cover")
            fns = set(re.findall(r"^    (?:async )?fn (\w+)", body, re.M))
            need(fns <= MAY_WRITE[trait], f"{name}: {who} replaces {fns - MAY_WRITE[trait]}")
            need(trait not in ("Hydrator", "TwoPhaseHydrator") or name.startswith(PUBLISHED), f"{name}: {who} is not in the proof")
            count[trait] += 1
    return count


# --- Cases ------------------------------------------------------------------------
# A case is a line of numbers. A post is an ID and a text. A mark `m` is the text of one letter.

def posts(rng, n):
    return [n, *(x for i in range(n) for x in (rng.choice([rng.randrange(20), 7]), rng.randrange(26)))]


def length(rng, n):
    """Mostly right, often off by a little."""
    return n if rng.random() < 0.6 else max(0, n + rng.choice([-2, -1, 1, 2]))


def replies(rng, n):
    """Results of `hydrate`: an error, or candidate `j` with its ID moved by `a` and a mark."""
    out = [length(rng, n)]
    for i in range(out[0]):
        out += [0] if rng.random() < 0.2 else [1, i if rng.random() < 0.7 else rng.randrange(n + 1), rng.choice([0, 0, 3]), rng.randrange(26)]
    return out


def cached(rng, n):
    """existing if id % 5 == e; key = id % k; keys in the cache; whether it forgets; fetch_values."""
    values = length(rng, rng.randrange(n + 1))
    warm = [x for x in range(9) if rng.random() < 0.3]
    # -1: one answer per miss. Otherwise so many answers.
    return [rng.randrange(8), rng.randrange(1, 9), len(warm), *warm, rng.randrange(2), int(rng.random() < 0.03),
            -1 if rng.random() < 0.7 else values, rng.randrange(1, 5)]


def hydrator(rng, n, panics=0.03):
    kind, head = rng.randrange(4), [int(rng.random() < 0.85), rng.randrange(3)]
    if kind == 0 or kind == 3:
        return [kind, *head, int(rng.random() < panics), *replies(rng, n), rng.randrange(4)]
    if kind == 1:
        tag = 1 if rng.random() < panics else 0 if rng.random() < 0.15 else 2
        k = length(rng, n)
        return [1, *head, tag, k, *(rng.randrange(26) for _ in range(k)), rng.randrange(5)]
    return [2, *head, *cached(rng, n)]


def cases():
    rng, out = random.Random(706805), []
    for _ in range(1500):
        n, h, mode = rng.choice([0, 1, 2, 3, 3, 4, 6]), rng.randrange(6), rng.randrange(3)
        lost = [k for k in range(h) if rng.random() < 0.15]
        out.append(["H", mode, h + 1, *(rng.randrange(9) for _ in range(h + 1)), len(lost), *lost,
                    h, *(x for _ in range(h) for x in hydrator(rng, n)), *posts(rng, n)])
    for _ in range(250):
        n = rng.randrange(8)
        out.append(["F", *cached(rng, n), *posts(rng, n)])
    for op, body in [("S", lambda: posts(rng, rng.randrange(4))),
                     ("Q", lambda: [rng.choice([0, 2]), rng.randrange(26)])]:
        for _ in range(250):
            k, line = rng.randrange(6), []
            for _ in range(k):
                tag = 1 if rng.random() < 0.03 else 0 if rng.random() < 0.2 else 2
                line += [int(rng.random() < 0.85), rng.randrange(3), tag, *(body() if tag == 2 else []),
                         *([rng.randrange(4)] if op == "Q" else [])]
            out.append([op, k, *line])
    return [" ".join(map(str, x)) for x in out]


CALM = "1 0 0"  # one pick, nothing cancelled
# The counterexamples of Hydration.lean, and what they say happens. Letters: a = 0, b = 1, x = 23.
EXAMPLES = [
    ("order_not_guaranteed", f"H 0 {CALM} 1 1 1 0 2 0 1 2 1 0 2 1", "2:b 1:a"),
    ("update_may_change_ids", f"H 0 {CALM} 1 0 1 0 0 2 1 0 10 26 1 1 10 26 1 2 1 0 2 1", "11:a 12:b"),
    ("ids_kept_positions_moved", f"H 0 {CALM} 1 1 1 0 2 0 1 2 7 0 7 1", "7:b 7:a"),
    ("misordered_answers_undetected", f"H 0 {CALM} 1 0 1 0 0 2 1 1 0 25 1 0 0 25 0 2 1 0 2 1", "1:bz 2:az"),
    ("short_fetch_is_applied", f"H 0 {CALM} 1 1 1 0 2 1 23 0 2 1 0 2 1", "1:x 2:b"),
    ("snapshot_not_chained", f"H 0 {CALM} 2 0 1 0 0 1 1 0 0 0 0 0 1 0 0 1 1 0 0 1 0 1 1 26", "1:b"),
    ("cancelled_is_dropped, spawned", "H 1 1 0 1 0 1 0 1 0 0 1 1 0 0 0 0 1 1 26", "1:"),
    ("cancelled_is_dropped, joined", "H 0 1 0 1 0 1 0 1 0 0 1 1 0 0 0 0 1 1 26", "1:a"),
    ("panic_stops_the_stage", f"H 1 {CALM} 1 0 1 0 1 0 0 1 1 0", "PANIC"),
    ("one_wrong_length", f"H 1 {CALM} 1 0 1 0 0 1 1 0 0 5 0 2 1 0 2 1", "1:a 2:b"),
    ("error_and_order_lost", f"H 0 {CALM} 1 0 1 0 0 3 0 1 2 0 26 1 1 0 26 1 3 1 0 2 1 3 2", "1:a 3:c 2:b"),
    ("error_and_order_lost, spawned", f"H 1 {CALM} 1 0 1 0 0 3 0 1 2 0 26 1 1 0 26 1 3 1 0 2 1 3 2", "1:a 3:c 2:b"),
    ("wrong_length_and_order_lost", f"H 0 {CALM} 1 1 1 0 2 1 23 1 2 1 0 2 1", "2:b 1:a"),
    ("wrong_length_and_order_lost, spawned", f"H 1 {CALM} 1 1 1 0 2 1 23 1 2 1 0 2 1", "2:b 1:a"),
    ("one_error, partly_failed_contributes", f"H 1 {CALM} 1 0 1 0 0 2 0 1 1 0 5 0 2 1 0 2 1", "1:a 2:bf"),
]

# partly_failed_contributes: what X's own trace says about it. The first post has an error, the second gets `f`.
TRACED = ("T 1 0 1 0 0 2 0 1 1 0 5 0 2 1 0 2 1", "1:a 2:bf | 1/2")

# --- Compiled Rust ----------------------------------------------------------------

# Replaces the JoinSet of checks/Delivery.py. The case decides who finishes next and which tasks are cancelled.
JOINSET = r'''
thread_local! { pub static PICKS: RefCell<(Vec<usize>, Vec<usize>)> = const { RefCell::new((vec![], vec![])) }; }
pub struct JoinError(Option<Box<dyn std::any::Any + Send>>);
impl JoinError { pub fn is_panic(&self) -> bool { self.0.is_some() }
    pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { self.0.expect("not a panic") } }
pub struct JoinSet<T>(Vec<(usize, Pin<Box<dyn Future<Output = T> + Send>>)>, usize);
impl<T: Send + 'static> JoinSet<T> { pub fn new() -> Self { Self(vec![], 0) }
    pub fn spawn(&mut self, f: impl Future<Output = T> + Send + 'static) { self.0.push((self.1, Box::pin(f))); self.1 += 1; }
    pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> {
        if self.0.is_empty() { return None; }
        let n = self.0.len();
        let (k, f) = self.0.remove(PICKS.with(|p| p.borrow().0.get(n).copied().unwrap_or(0)) % n);
        if PICKS.with(|p| p.borrow().1.contains(&k)) { return Some(Err(JoinError(None))); }
        Some(catch_unwind(AssertUnwindSafe(|| block_on(f))).map_err(|e| JoinError(Some(e))))
    } }
'''
HARNESS = r'''#![allow(unused)]
use xai_candidate_pipeline as cp;
use cp::{candidate_pipeline::*, filter::Filter, hydrator::*, query_hydrator::*, scorer::Scorer, selector::Selector, side_effect::SideEffect, source::*};
use std::{collections::HashMap, future::{poll_fn, Future}, io::BufRead, panic::{catch_unwind, AssertUnwindSafe}, sync::{Arc, Mutex}, task::Poll};
use tonic::async_trait;

#[derive(Clone, Default)] pub struct P { id: u64, text: String }
static PARAMS: std::sync::LazyLock<xai_feature_switches::Params> = std::sync::LazyLock::new(Default::default);
impl PipelineQuery for P { fn params(&self) -> &xai_feature_switches::Params { &PARAMS } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
fn mark(m: u64) -> String { if m == 26 { String::new() } else { ((b'a' + m as u8) as char).to_string() } }
fn update(kind: u64, c: &mut P, x: P) { match kind { 0 => c.text = x.text, 1 => *c = x, 2 => c.text += &x.text, _ => c.id += x.id } }
/// Pending so many times first.
fn wait(mut n: u64) -> impl Future<Output = ()> { poll_fn(move |_| if n == 0 { Poll::Ready(()) } else { n -= 1; Poll::Pending }) }

struct T(std::vec::IntoIter<i64>);
impl T {
    fn i(&mut self) -> i64 { self.0.next().expect("short case") }
    fn n(&mut self) -> u64 { self.i() as u64 }
    fn many<X>(&mut self, f: impl Fn(&mut T) -> X) -> Vec<X> { let n = self.n(); (0..n).map(|_| f(self)).collect() }
    fn post(&mut self) -> P { let id = self.n(); P { id, text: mark(self.n()) } }
}
#[derive(Clone)] struct Replies { panic: bool, all: Vec<Option<(u64, u64, u64)>>, upd: u64 }
impl Replies {
    fn read(t: &mut T) -> Self { Self { panic: t.n() == 1, all: t.many(|t| (t.n() == 1).then(|| (t.n(), t.n(), t.n()))), upd: t.n() } }
    fn give(&self, cs: &[P]) -> Vec<Result<P, String>> { if self.panic { panic!() }
        self.all.iter().map(|r| match r { None => Err("e".into()), Some((j, a, m)) => {
            let c = cs.get(*j as usize).cloned().unwrap_or_default(); Ok(P { id: c.id + a, text: c.text + &mark(*m) }) } }).collect() }
}
struct One(bool, u64, Replies);
#[async_trait] impl Hydrator<P, P> for One {
    fn enable(&self, _q: &P) -> bool { self.0 }
    async fn hydrate(&self, _q: &P, cs: &[P]) -> Vec<Result<P, String>> { wait(self.1).await; self.2.give(cs) }
    fn update(&self, c: &mut P, x: P) { update(self.2.upd, c, x) }
}
struct Two(bool, u64, u64, Vec<u64>, u64);
#[async_trait] impl TwoPhaseHydrator<P, P> for Two {
    type Fetched = Vec<String>;
    fn enable(&self, _q: &P) -> bool { self.0 }
    async fn fetch(&self, _q: &P, _cs: &[P]) -> Result<Vec<String>, String> { wait(self.1).await;
        match self.2 { 0 => Err("e".into()), 1 => panic!(), _ => Ok(self.3.iter().map(|m| mark(*m)).collect()) } }
    fn apply(&self, _q: &P, cs: &mut [P], v: Vec<String>) { let n = cs.len(); match self.4 {
        0 => for (c, x) in cs.iter_mut().zip(v) { c.text = x },
        1 => cs.reverse(),
        2 => { if n > 0 { cs.rotate_left(1) } for (c, x) in cs.iter_mut().zip(v) { c.text += &x } }
        3 => {}
        _ => if n > 0 { let id = cs[0].id; cs[0].id = cs[n - 1].id; cs[n - 1].id = id } } }
    fn merge(&self, _c: &mut P, _x: P) { unreachable!() }
}
struct Memory { map: Mutex<HashMap<u64, String>>, forgets: bool, log: Mutex<Vec<String>> }
#[async_trait] impl CacheStore<u64, String> for Memory {
    async fn get(&self, k: &u64) -> Option<String> { self.log.lock().unwrap().push(format!("get {k}")); self.map.lock().unwrap().get(k).cloned() }
    async fn insert(&self, k: u64, v: String) { self.log.lock().unwrap().push(format!("insert {k} {v}")); if !self.forgets { self.map.lock().unwrap().insert(k, v); } }
}
struct Fetch { on: bool, wait: u64, existing: u64, keys: u64, store: Memory, panic: bool, count: i64, gap: u64 }
impl Fetch { fn read(on: bool, wait: u64, t: &mut T) -> Self { let (existing, keys) = (t.n(), t.n());
    let map = Mutex::new(t.many(|t| t.n()).into_iter().map(|k| (k, format!("w{k}"))).collect());
    let store = Memory { map, forgets: t.n() == 1, log: Default::default() };
    Self { on, wait, existing, keys, store, panic: t.n() == 1, count: t.i(), gap: t.n() } } }
#[async_trait] impl TwoPhaseHydrator<P, P> for Fetch {
    type Fetched = Vec<Option<String>>;
    fn enable(&self, _q: &P) -> bool { self.on }
    async fn fetch(&self, _q: &P, _cs: &[P]) -> Result<Self::Fetched, String> { unreachable!() }
    async fn fetch_for_stage(&self, q: &P, cs: &[P], stage: PipelineStage) -> Result<Self::Fetched, String> { wait(self.wait).await; self.fetch_cached(q, cs, stage).await }
    fn apply(&self, _q: &P, cs: &mut [P], v: Self::Fetched) { for (c, x) in cs.iter_mut().zip(v) { if let Some(x) = x { c.text = x } } }
    fn merge(&self, _c: &mut P, _x: P) { unreachable!() }
}
#[async_trait] impl CachedFetch<P, P> for Fetch {
    type CacheKey = u64; type Value = String;
    fn cache_store(&self) -> &dyn CacheStore<u64, String> { &self.store }
    fn cache_key(&self, _q: &P, c: &P) -> u64 { c.id % self.keys }
    fn existing_value(&self, c: &P) -> Option<String> { (c.id % 5 == self.existing).then(|| format!("own{}", c.id)) }
    async fn fetch_values(&self, _q: &P, ms: &[&P]) -> Vec<Option<String>> { if self.panic { panic!() }
        let n = if self.count < 0 { ms.len() } else { self.count as usize };
        (0..n).map(|i| (i as u64 % self.gap != self.gap - 1 || self.gap == 1).then(|| format!("v{i}/{}", ms.get(i).map_or(0, |c| c.id)))).collect() }
}
struct Whole(bool, u64, Replies);
#[async_trait] impl CachedHydrator<P, P> for Whole {
    type CacheKey = u64; type CacheValue = String;
    fn enable(&self, _q: &P) -> bool { self.0 }
    fn cache_store(&self) -> &dyn CacheStore<u64, String> { unreachable!() }
    fn cache_key(&self, _c: &P) -> u64 { unreachable!() }
    fn cache_value(&self, _c: &P) -> String { unreachable!() }
    fn hydrate_from_cache(&self, _v: String) -> P { unreachable!() }
    async fn hydrate_from_client(&self, _q: &P, _cs: &[P]) -> Vec<Result<P, String>> { unreachable!() }
    async fn hydrate_cached(&self, _q: &P, cs: &[P], _s: PipelineStage) -> Vec<Result<P, String>> { wait(self.1).await; self.2.give(cs) }
    fn update(&self, c: &mut P, x: P) { update(self.2.upd, c, x) }
}
struct Src(bool, u64, u64, Vec<P>);
#[async_trait] impl Source<P, P> for Src {
    fn enable(&self, _q: &P) -> bool { self.0 }
    async fn source(&self, _q: &P) -> Result<Vec<P>, String> { wait(self.1).await; match self.2 { 0 => Err("e".into()), 1 => panic!(), _ => Ok(self.3.clone()) } }
}
struct Ask(bool, u64, u64, u64, u64, u64);
#[async_trait] impl QueryHydrator<P> for Ask {
    fn enable(&self, _q: &P) -> bool { self.0 }
    async fn hydrate(&self, q: &P) -> Result<P, String> { wait(self.1).await; match self.2 { 0 => Err("e".into()), 1 => panic!(), _ => Ok(P { id: q.id + self.3, text: q.text.clone() + &mark(self.4) }) } }
    fn update(&self, q: &mut P, x: P) { update(self.5, q, x) }
}
type H = Box<dyn Hydrator<P, P>>;
#[derive(Default)] struct Pipe { ask: Vec<Box<dyn QueryHydrator<P>>>, sources: Vec<Box<dyn Source<P, P>>>, hs: Vec<H>, post: Vec<H>, spawned: Option<SharedHydrators<P, P>> }
impl CandidatePipeline<P, P> for Pipe {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<P>>] { &self.ask }
    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<P>>] { &self.ask }
    fn sources(&self) -> &[Box<dyn Source<P, P>>] { &self.sources }
    fn hydrators(&self) -> &[H] { &self.hs }
    fn spawned_hydrators(&self, _q: &P) -> Option<SharedHydrators<P, P>> { self.spawned.clone() }
    fn filters(&self) -> &[Box<dyn Filter<P, P>>] { &[] }
    fn scorers(&self) -> &[Box<dyn Scorer<P, P>>] { &[] }
    fn selector(&self) -> &dyn Selector<P, P> { unreachable!() }
    fn post_selection_hydrators(&self) -> &[H] { &self.post }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<P, P>>] { &[] }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<P, P>>>> { Default::default() }
    fn result_size(&self) -> usize { 0 }
}
fn show(cs: &[P]) -> String { cs.iter().map(|c| format!("{}:{}", c.id, c.text)).collect::<Vec<_>>().join(" ") }
fn hydrator(t: &mut T) -> H { let kind = t.n(); let (on, wait) = (t.n() == 1, t.n()); match kind {
    0 => Box::new(One(on, wait, Replies::read(t))), 1 => Box::new(Two(on, wait, t.n(), t.many(T::n), t.n())),
    2 => Box::new(Fetch::read(on, wait, t)), _ => Box::new(Whole(on, wait, Replies::read(t))) } }
fn case(line: &str) -> String {
    let mut t = T(line[1..].split_whitespace().map(|x| x.parse().unwrap()).collect::<Vec<_>>().into_iter());
    let q = P { id: 50, text: "q".into() };
    match &line[..1] {
        "H" => { let mode = t.n(); let picks = t.many(|t| t.n() as usize); let lost = t.many(|t| t.n() as usize);
            tokio::PICKS.with(|p| *p.borrow_mut() = (picks, lost));
            let (hs, cs) = (t.many(hydrator), t.many(T::post)); let mut p = Pipe::default();
            match mode { 0 => p.hs = hs, 1 => p.spawned = Some(Arc::new(hs)), _ => p.post = hs }
            show(&tokio::block_on(async { if mode == 2 { p.hydrate_post_selection(&q, cs).await } else { p.hydrate(&q, cs).await } })) }
        "F" => { let f = Fetch::read(true, 0, &mut t); let cs = t.many(T::post);
            let r = tokio::block_on(f.fetch_cached(&q, &cs, PipelineStage::Hydrator));
            let shown = match r { Err(_) => "Err".into(), Ok(v) => v.into_iter().map(|x| x.unwrap_or("-".into())).collect::<Vec<_>>().join(" ") };
            format!("{shown} | {}", f.store.log.into_inner().unwrap().join(", ")) }
        "S" => { let mut p = Pipe::default();
            p.sources = t.many(|t| { let (on, wait, tag) = (t.n() == 1, t.n(), t.n()); Box::new(Src(on, wait, tag, if tag == 2 { t.many(T::post) } else { vec![] })) as _ });
            show(&tokio::block_on(p.fetch_candidates(&q))) }
        "T" => { let hs = t.many(hydrator); let cs = t.many(T::post); let p = Pipe { hs, ..Default::default() };
            let (cs, trace) = tokio::block_on(cp::pipeline_summary::scope("p", "t", p.hydrate(&q, cs)));
            let failed = trace.unwrap().failures().iter().map(|f| format!("{}/{}", f.errors, f.total)).collect::<Vec<_>>().join(" ");
            format!("{} | {failed}", show(&cs)) }
        _ => { let mut p = Pipe::default();
            p.ask = t.many(|t| { let (on, wait, tag) = (t.n() == 1, t.n(), t.n()); let (a, m) = if tag == 2 { (t.n(), t.n()) } else { (0, 0) }; Box::new(Ask(on, wait, tag, a, m, t.n())) as _ });
            let a = tokio::block_on(p.hydrate_query(q.clone())); show(&[a, tokio::block_on(p.hydrate_dependent_query(q))]) }
    }
}
fn main() { std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lock().lines() { let line = line.unwrap();
        println!("{}", catch_unwind(AssertUnwindSafe(|| case(&line))).unwrap_or("PANIC".into()).trim()); } }
'''


def build_base(tmp):
    base = tmp / "base"
    base.mkdir()
    start, end = STUBS.index("pub struct JoinError("), STUBS.index("pub struct LocalKey<")
    for name, text in (("macros", MACROS), ("stubs", STUBS[:start] + JOINSET + STUBS[end:]), ("pipeline", PIPELINE), ("main", HARNESS)):
        (base / f"{name}.rs").write_text(text)
    run([*RUSTC, "--crate-type", "proc-macro", "--crate-name", "macros", "macros.rs"], base)
    (macros,) = (p for p in base.glob("*macros.*") if p.suffix in (".so", ".dylib", ".dll"))
    run([*RUSTC, "--crate-type", "rlib", "--crate-name", "stubs", "--extern", f"macros={macros}", "stubs.rs"], base)
    return base


def build_harness(up, base, out):
    build_engine(up, base, out)
    run([*RUSTC, "-C", "debug-assertions", "--crate-name", "harness", *externs(base), "--extern",
         f"xai_candidate_pipeline={out}/libxai_candidate_pipeline.rlib", "-L", out, "-L", base, "-o", out / "harness",
         base / "main.rs"], out)
    return out / "harness"


# --- Lean -------------------------------------------------------------------------

DRIVER = r'''import HydrationProof.Link
open HydrationProof Hydration

abbrev P := Nat × String
abbrev V := Val P P
abbrev R := StateM (List Int)
def int : R Int := modifyGet fun | x :: xs => (x, xs) | [] => (0, [])
def nat : R Nat := return (← int).toNat
def flag : R Bool := return (← int) == 1
def many {α} (r : R α) : R (List α) := do (List.range (← nat)).mapM fun _ => r
def mark (m : Nat) : String := if m == 26 then "" else (Char.ofNat (97 + m)).toString
def post : R P := return (← nat, mark (← nat))
def update (kind : Nat) (c x : P) : P := match kind with
  | 0 => (c.1, x.2) | 1 => x | 2 => (c.1, c.2 ++ x.2) | _ => (c.1 + x.1, c.2)
def bad : V := .bad (.str "e")

structure Replies where
  give : List P → Option (List (Answer P))
  upd : Nat
def replies : R Replies := do
  let panic ← flag
  let all ← many do if ← flag then return some (← nat, ← nat, ← nat) else return none
  let upd ← nat
  let answer (cs : List P) : Option (Nat × Nat × Nat) → Answer P
    | none => .error "e"
    | some (j, a, m) => let c := cs.getD j (0, ""); .ok (c.1 + a, c.2 ++ mark m)
  return { upd, give := fun cs => if panic then none else some (all.map (answer cs)) }

/-- The future or the panic that a call gives. -/
def future : Res P P V → Except String (Option V × St P P)
  | .ok (.fut v) s => .ok (some v, s)
  | .ok .futPanic s => .ok (none, s)
  | .stuck w => .error s!"STUCK {w}"
  | _ => .error "STUCK result"

def cached : R (Cached P P) := do
  let existing ← nat
  let keys ← nat
  let warm ← many nat
  let forgets ← flag
  let panic ← flag
  let count ← int
  let gap ← nat
  return {
    existing := fun c => if c.1 % 5 == existing then some (.str s!"own{c.1}") else none
    key := fun _ c => .nat (c.1 % keys)
    lookup := fun log k => match k with
      | .ctor _ [.nat k] =>
        let written := if forgets then [] else log.filterMap fun
          | ("insert", [.ctor _ [.nat j], .ctor _ [v]]) => if j == k then some v else none
          | _ => none
        written.getLast? <|> if warm.contains k then some (.str s!"w{k}") else none
      | _ => none
    values := fun _ ms => if panic then none else
      let n := if count < 0 then ms.length else count.toNat
      some <| (List.range n).map fun i => if i % gap != gap - 1 || gap == 1 then some (.str s!"v{i}/{(ms.getD i (0, "")).1}") else none }

def fetchCached (h : Cached P P) (q : P) (cs : List P) : Except String (Option V × St P P) :=
  future (callFn h.ctx Src.fetchCached [.obj "self" 0, .qry q, cands cs, stage "PipelineStage::Hydrator"] {})

/-- A stuck call must not look like a hydrator that failed. -/
def fetched (r : Except String (Option V × St P P)) : Option (Except String V) := match r with
  | .ok (some (.good v), _) => some (.ok v)
  | .ok (some (.bad _), _) => some (.error "e")
  | .ok (none, _) => none
  | _ => some (.ok (.str "STUCK"))

def valueText : V → Option String
  | .some (.ctor _ [.str x]) => some x
  | _ => none

/-- Keeps the length, whatever `f` does. -/
def fit (cs ds : List P) : { l : List P // l.length = cs.length } :=
  if h : ds.length = cs.length then ⟨ds, h⟩ else ⟨cs, rfl⟩

def two (enable : P → Bool) (fetch : P → List P → Option (Except String V)) (apply : P → List P → V → List P) : Two P P where
  enable := enable
  fetch := fetch
  apply q cs v := fit cs (match v with | .str _ => cs.map fun _ => (0, "STUCK") | v => apply q cs v)
  len _ cs _ := (fit cs _).2

def setAll (f : P → V → P) (cs : List P) (v : V) : List P := match v with
  | .list vs => List.zipWith f cs vs ++ cs.drop vs.length
  | _ => cs

def hydrator : R (Part P P) := do
  let kind ← nat
  let on ← flag
  let _ ← nat
  let enable := fun _ : P => on
  match kind with
  | 0 => let r ← replies; return .one { enable, hydrate := fun _ cs => r.give cs, update := update r.upd }
  | 1 =>
    let tag ← nat
    let marks ← many nat
    let how ← nat
    return .two <| two enable
      (fun _ _ => match tag with | 0 => some (.error "e") | 1 => none | _ => some (.ok (.list (marks.map fun m => .str (mark m)))))
      fun _ cs v => match how with
        | 0 => setAll (fun c x => match x with | .str x => (c.1, x) | _ => c) cs v
        | 1 => cs.reverse
        | 2 => setAll (fun c x => match x with | .str x => (c.1, c.2 ++ x) | _ => c) (cs.drop 1 ++ cs.take 1) v
        | 3 => cs
        | _ => match cs.head?, cs.getLast? with
          | some a, some b => (cs.set 0 (b.1, a.2)).modify (cs.length - 1) fun c => (a.1, c.2)
          | _, _ => cs
  | 2 =>
    let h ← cached
    return .two <| two enable (fun q cs => fetched (fetchCached h q cs))
      fun _ cs v => setAll (fun c x => match valueText x with | some x => (c.1, x) | none => c) cs v
  | _ =>
    let r ← replies
    let G := cachedCtx (update r.upd) fun _ cs => r.give cs
    let G' : Ctx P P := { G with meth := fun k m =>
      if m = "run_cached" then some fun i vs s => callFn G Src.runCached (.obj "self" i :: vs) s else G.meth k m }
    return .two <| two enable
      (fun q cs => fetched (future (callFn G' Src.cachedRunFetch [.obj "self" 0, .qry q, cands cs, stage "PipelineStage::Hydrator"] {})))
      fun q cs v => match callFn G Src.cachedApply [.obj "self" 0, .qry q, .ref 0 none, v] { cells := [cands cs] } with
        | .ok _ s => match s.cells with
          | .list us :: _ => (uncands us).getD []
          | _ => []
        | _ => cs.map fun _ => (0, "STUCK apply")

def showPosts (cs : List P) : String := " ".intercalate (cs.map fun c => s!"{c.1}:{c.2}")
def outcome (show' : V → String) (r : Res P P V) : String := match future r with
  | .ok (some v, _) => show' v
  | .ok (none, _) => "PANIC"
  | .error w => w
def showCands : V → String
  | .list us => match uncands us with | some cs => showPosts cs | none => "STUCK candidates"
  | .qry q => showPosts [q]
  | _ => "STUCK value"

def case (op : Char) : R String := do
  let q : P := (50, "q")
  match op with
  | 'H' =>
    let mode ← nat
    let picks ← many nat
    let lost ← many nat
    let ps ← many hydrator
    let cs ← many post
    let S : Sched P P := { pick := fun l => picks.getD l.length 0, cancelled := lost.contains }
    return outcome showCands (if mode == 2 then hydratePost S ps q cs {} else hydrate S ps (mode == 1) q cs {})
  | 'F' =>
    let h ← cached
    let cs ← many post
    match fetchCached h q cs with
    | .error w => return w
    | .ok (none, _) => return "PANIC"
    | .ok (some v, s) =>
      let shown := match v with
        | .good (.list vs) => " ".intercalate (vs.map fun v => (valueText v).getD "-")
        | .bad _ => "Err"
        | _ => "STUCK value"
      let log := s.log.map fun
        | ("get", [.ctor _ [.nat k]]) => s!"get {k}"
        | ("insert", [.ctor _ [.nat k], .ctor _ [.str v]]) => s!"insert {k} {v}"
        | _ => "STUCK log"
      return s!"{shown} | {", ".intercalate log}"
  | 'S' =>
    let hs : List (SourceComp P P) ← many do
      let on ← flag
      let _ ← nat
      let tag ← nat
      let ps ← if tag == 2 then many post else pure []
      return { enable := fun _ => on, source := fun _ => match tag with | 0 => some (.error "e") | 1 => none | _ => some (.ok ps) }
    return outcome showCands (callFn (sourceCtx hs) Src.fetchCandidates [.obj "pipeline" 0, .qry q] {})
  | _ =>
    let hs : List (QueryComp P) ← many do
      let on ← flag
      let _ ← nat
      let tag ← nat
      let a ← if tag == 2 then nat else pure 0
      let m ← if tag == 2 then nat else pure 0
      let kind ← nat
      return { enable := fun _ => on, update := update kind
               hydrate := fun q => match tag with | 0 => some (.error "e") | 1 => none | _ => some (.ok (q.1 + a, q.2 ++ mark m)) }
    let a := outcome showCands (callFn (queryCtx P hs) Src.hydrateQuery [.obj "pipeline" 0, .qry q] {})
    let b := outcome showCands (callFn (queryCtx P hs) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] {})
    return if a == "PANIC" then a else s!"{a} {b}"

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let xs := (line.trimAscii.toString.splitOn " ").drop 1 |>.filterMap String.toInt?
  IO.println ((case (line.toList.headD ' ')).run xs).1.trimAscii.toString
  loop h
def main : IO Unit := do loop (← IO.getStdin)
'''
CORE = ["Bridge.Syntax", "Delivery", "HydrationProof.Syntax", "HydrationProof.Eval"]
LINKED = ["HydrationProof.Source", "HydrationProof.Model", "HydrationProof.Link"]
FIELDS = ["HydrationProof.Fields", "HydrationProof.PublishedSource"]


def compile_lean(out, modules, sources=ROOT, options=()):
    for module in modules:
        file = module.replace(".", "/")
        (out / file).parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", sources, "-DwarningAsError=true", *options, "-o", out / f"{file}.olean", sources / f"{file}.lean"], out,
            LEAN_PATH=str(out))


def lean(work, name, text, stdin=""):
    (work / f"{name}.lean").write_text(text)
    return run(["lean", "--run", f"{name}.lean"], work, stdin, LEAN_PATH=str(work)).splitlines()


# --- Edits to the Rust --------------------------------------------------------------

# lean name, text in it, replacement
EDITS = [
    ("checkedLen", "hydrated.len() == expected", "hydrated.len() == hydrated.len()"),
    ("run", "candidates.len(),\n        );", "0,\n        );"),
    ("updateAll", "self.update(candidate, hydrated);", "()"),
    ("runHydrators", "h.enable(query)", "!h.enable(query)"),
    ("runSpawnedHydrators", "results.sort_unstable_by_key(|(i, _, _)| *i);", ""),
    ("runSpawnedHydrators", "results.sort_unstable_by_key(|(i, _, _)| *i);", "results.sort_unstable_by_key(|(i, _, _)| 9 - *i);"),
    ("runSpawnedHydrators", "if error.is_panic()", "if !error.is_panic()"),
    ("fetchCached", "fetched.len() != miss_indices.len()", "fetched.len() != fetched.len()"),
    ("fetchCached", "values[index] = value;", ""),
    ("fetchCached", "self.cache_store().insert(key, value.clone()).await;", ""),
    ("cachedApply", "CachedHydrator::update(self, candidate, hydrated);", "()"),
    ("runCached", "candidates.len(),\n        );", "0,\n        );"),
    # Without any `extend` the parser cannot tell that `collected` is a `Vec`, and refuses the text.
    ("fetchCandidates", "collected.extend(candidates);", "if collected.is_empty() { collected.extend(candidates); }"),
    ("hydrateQuery", "hydrator.update(&mut hydrated_query, hydrated);", ""),
]


def edited(up, base, tmp, number, lines, answers):
    """Build the crate and the proof's definitions with one edit. Returns how many cases changed."""
    name, old, new = EDITS[number]
    file, text = next((f, t) for _, n, f, t in upstream_items(up) if n == name)
    need(text.count(old) == 1, f"edit {number}: the text occurs {text.count(old)} times")
    work = tmp / f"edit{number}"
    shutil.copytree(up / "candidate-pipeline", work / "x/candidate-pipeline")
    shutil.copytree(ROOT / "HydrationProof", work / "lean/HydrationProof")
    for path in (work / "x" / file, work / "lean/HydrationProof/Source.lean"):
        whole = read(path)
        need(whole.count(text) == 1, f"edit {number}: {name} is not unique in {path.name}")
        path.write_bytes(whole.replace(text, text.replace(old, new)).encode())
    rust = run([build_harness(work / "x", base, work)], work, lines).splitlines()
    # Compiled files of the edited definitions beside the unchanged ones.
    shutil.copytree(tmp / "lean", work / "build", ignore=lambda _, names: [
        n for n in names if n in ("Source.olean", "Model.olean", "Link.olean")], copy_function=os.link)
    # These copies are run, not trusted, so the kernel need not repeat the parser.
    compile_lean(work / "build", LINKED, work / "lean", options=["-Ddebug.skipKernelTC=true"])
    model = lean(work / "build", "Driver", DRIVER, lines)
    need(len(rust) == len(model) == len(answers), f"edit {number} lost answers")
    changed = sum(a != b for a, b in zip(rust, answers))
    need(changed, f"edit {number} to {name} changes nothing in Rust")
    for case, a, b in zip(lines.splitlines(), rust, model):
        need(a == b, f"edit {number} to {name}: Rust and Lean differ\n  case {case}\n  rust {a}\n  lean {b}")
    shutil.rmtree(work)
    return changed


# --- Programs that the rules refuse ---------------------------------------------------

# The theorem of HydrationProof/Refused.lean that shows such a text refused, and a program that Rust compiles.
MISREAD = [
    ("future_dropped", "async fn f(&self, mut v: Vec<usize>) -> Vec<usize> { self.insert(0usize, 0usize); v }"),
    ("iterator_unused", "fn f(&self, mut v: Vec<usize>) -> Vec<usize> { let mut n = 0usize; let a = self.three().into_iter().map(|x| { n += 1usize; x }); v.push(n); v }"),
    ("type_of_result", "fn f(&self, mut v: Vec<usize>) -> Vec<usize> { let s: HashSet<&usize> = v.iter().collect(); let n = s.len(); v.push(n); v }"),
    ("struct_fields", "fn f(&self, mut v: Vec<usize>) -> Vec<usize> { let c = CallContext { deadline: v.push(5usize) }; v }"),
    ("filled_once", "fn f(&self, mut v: Vec<usize>) -> Vec<usize> { let mut n = 0usize; v.resize_with(4usize, || { n += 1usize; n }); v }"),
]
MISREAD_RUST = r"""#![allow(warnings)]
use std::{cell::RefCell, collections::HashSet, future::Future, pin::pin, task::{Context, Poll, Waker}};
struct CallContext { deadline: () }
struct S(RefCell<usize>);
impl S { async fn insert(&self, _: usize, _: usize) { *self.0.borrow_mut() += 1; } fn three(&self) -> Vec<usize> { vec![1, 2, 3] } }
fn now<F: Future>(f: F) -> F::Output { match pin!(f).poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(x) => x, _ => panic!() } }
"""
MISREAD_LEAN = r"""import HydrationProof.Eval
open HydrationProof
abbrev W := Val Unit Unit
def G : Ctx Unit Unit where
  meth _ m := if m = "insert" then some fun _ _ s => .ok (.fut .unit) { s with log := s.log ++ [("insert", [])] }
    else if m = "three" then some fun _ _ s => .ok (.list [.nat 1, .nat 2, .nat 3]) s else none
def nats : List W → String
  | .nat n :: t => s!" {n}" ++ nats t
  | [] => ""
  | _ => " STUCK"
def tell (s : String) : IO Unit := do
  if (parseItem s).isSome then IO.println "accepted" else
  match readItem s with
  | none => IO.println "not read"
  | some f => match callFn G f [.obj "self" 0, .list [.nat 7, .nat 7]] {} with
    | .ok (.list vs) s | .ok (.fut (.list vs)) s => IO.println s!"{s.log.length} |{nats vs}"
    | .stuck w => IO.println s!"STUCK {w}"
    | _ => IO.println "other"
def main : IO Unit := do
"""


def misread(tmp):
    """The evaluator alone would be wrong about these texts. Returns both results of each."""
    work = tmp / "misread"
    shutil.copytree(tmp / "lean", work, copy_function=os.link)
    theirs = lean(work, "Misread", MISREAD_LEAN + "".join(f'  tell r##"{t}"##\n' for _, t in MISREAD))
    text = MISREAD_RUST
    for k, (_, t) in enumerate(MISREAD):
        text += f"trait T{k} {{ {t[:t.index(' {')].replace('mut v', 'v')}; }} impl T{k} for S {{ {t} }}\n"
    calls = "".join('{ let s = S(RefCell::new(0)); let v = %s; println!("{} |{}", s.0.borrow(), v.iter().map(|x| format!(" {x}")).collect::<String>()); }\n'
                    % (f"now(T{k}::f(&s, vec![7, 7]))" if t.startswith("async") else f"T{k}::f(&s, vec![7, 7])") for k, (_, t) in enumerate(MISREAD))
    (work / "misread.rs").write_text(text + "fn main() { " + calls + "}\n")
    run([*RUSTC, "--crate-name", "misread", "misread.rs"], work)
    ours = run([work / "misread"], work).splitlines()
    for (name, t), a, b in zip(MISREAD, ours, theirs, strict=True):
        need(re.fullmatch(r"\d+ \|[ \d]*", b), f"{name}: {b}\n{t}")
        need(a != b, f"{name}: Rust and the evaluator agree on {a}\n{t}")
    return [f"{n} {a.strip()} / {b.strip()}" for (n, _), a, b in zip(MISREAD, ours, theirs)]


# --- The published functions --------------------------------------------------------

# Types that upstream takes from other crates or that do not matter here.
OPAQUE = """PhoenixScores SlateContext RankerVmRank RetrievalSource BrandSafetyVerdict SafetyLabelInfo VideoQualityLabels
PostEngagementCounts PostEngagers ImmersivePostCounts EngagementCounts Action FilteredReason ServedType""".split()
PUBLISHED_MAIN = r'''#![allow(unused, non_snake_case)]
use std::{collections::{BTreeSet, HashMap}, fmt::Debug, sync::Arc};
pub mod pb { pub use super::ServedType; } pub mod vf { pub use super::{Action, FilteredReason}; } pub mod xai_recsys_proto { pub use super::EngagementCounts; }
/// Small random values, so that conditions such as `author_id == 0` go both ways.
pub trait Gen { fn make(r: &mut u64) -> Self; }
fn next(r: &mut u64, n: u64) -> u64 { *r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (*r >> 33) % n }
macro_rules! number { ($($t:ty)*) => { $(impl Gen for $t { fn make(r: &mut u64) -> Self { next(r, 4) as $t } })* } }
number!(u64 i64 u32 i32 u8 usize f64 f32);
impl Gen for bool { fn make(r: &mut u64) -> Self { next(r, 2) == 1 } }
impl Gen for String { fn make(r: &mut u64) -> Self { format!("t{}", next(r, 9)) } }
impl<T: Gen> Gen for Option<T> { fn make(r: &mut u64) -> Self { (next(r, 3) > 0).then(|| T::make(r)) } }
impl<T: Gen> Gen for Vec<T> { fn make(r: &mut u64) -> Self { (0..next(r, 6)).map(|_| T::make(r)).collect() } }
impl<T: Gen> Gen for Arc<T> { fn make(r: &mut u64) -> Self { Arc::new(T::make(r)) } }
impl<T: Gen> Gen for Box<T> { fn make(r: &mut u64) -> Self { Box::new(T::make(r)) } }
impl<A: Gen, B: Gen> Gen for (A, B) { fn make(r: &mut u64) -> Self { (A::make(r), B::make(r)) } }
impl<A: Gen, B: Gen, C: Gen> Gen for (A, B, C) { fn make(r: &mut u64) -> Self { (A::make(r), B::make(r), C::make(r)) } }
impl<K: Gen + Eq + std::hash::Hash, T: Gen> Gen for HashMap<K, T> { fn make(r: &mut u64) -> Self { (0..next(r, 6)).map(|_| (K::make(r), T::make(r))).collect() } }

// Stand-ins for what the texts read from the query.
pub struct Switches; pub struct EnableQuotedVqvDurationCheck;
impl Switches { fn get(&self, _: EnableQuotedVqvDurationCheck) -> bool { true } }
pub struct ScoredPostsQuery { pub params: Switches, pub experiment: TopicFilteringExperiment }
fn experiment(q: &ScoredPostsQuery) -> TopicFilteringExperiment { q.experiment }
#[derive(Clone, Copy, PartialEq)] pub enum TopicFilteringExperiment { Unfiltered, CuratedV0 }
#[derive(Clone, Debug)] pub struct FilteredTopicsByExperiment(Option<Vec<i64>>, Option<Vec<i64>>);
impl FilteredTopicsByExperiment { fn topic_ids_for_experiment(&self, e: TopicFilteringExperiment) -> Option<&Vec<i64>> { if e == TopicFilteringExperiment::Unfiltered { self.0.as_ref() } else { self.1.as_ref() } } }
impl Gen for FilteredTopicsByExperiment { fn make(r: &mut u64) -> Self { Self(Gen::make(r), Gen::make(r)) } }

pub trait Plain { fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate); }
pub trait TwoPhase { type Fetched: Gen;
    fn apply(&self, query: &ScoredPostsQuery, candidates: &mut [PostCandidate], fetched: Self::Fetched);
    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate); }

fn report(name: &str, mut f: impl FnMut(&mut u64, &mut Vec<PostCandidate>)) {
    let (mut r, mut seen) = (7u64, BTreeSet::new());
    for _ in 0..400 { let mut cs: Vec<PostCandidate> = Gen::make(&mut r); let before = cs.clone(); f(&mut r, &mut cs);
        for (a, b) in before.iter().zip(&cs) { a.changed(b, &mut seen); } }
    println!("{name}: {}", seen.into_iter().collect::<Vec<_>>().join(" ")); }
fn plain(name: &str, f: impl Fn(&mut PostCandidate, PostCandidate)) { report(name, |r, cs| for c in cs { f(c, Gen::make(r)) }); }
fn whole<H: TwoPhase>(name: &str, h: H) { report(name, |r, cs| {
    let q = ScoredPostsQuery { params: Switches, experiment: if next(r, 2) == 0 { TopicFilteringExperiment::Unfiltered } else { TopicFilteringExperiment::CuratedV0 } };
    h.apply(&q, cs, Gen::make(r)) }); }
'''


def struct(text, name):
    """The fields of a published struct, without its attributes."""
    body = re.search(rf"^pub struct {name} \{{\n(.*?)^\}}", text, re.M | re.S)[1]
    body = re.sub(r"^    #\[(?:.*\]|\(?\w+\(\n(?:.*\n)*?    \)\])\n", "", body, flags=re.M)
    fields = re.findall(r"^    (?:pub )?(\w+): (.*),$", body, re.M)
    need(len(fields) == len(body.splitlines()), f"cannot read struct {name}: {body}")
    return fields


def define(name, fields):
    return (f"#[derive(Clone, Debug)] pub struct {name} {{ {', '.join(f'pub {f}: {t}' for f, t in fields)} }}\n"
            f"impl Gen for {name} {{ fn make(r: &mut u64) -> Self {{ Self {{ {', '.join(f'{f}: Gen::make(r)' for f, _ in fields)} }} }} }}\n")


def published_rust(up, tmp):
    """Compile the published functions unchanged and report which fields each one changes."""
    text = read(up / CANDIDATE)
    fields = struct(text, "PostCandidate")
    out = [PUBLISHED_MAIN, *(define(n, [("id", "u64")]) for n in OPAQUE)]
    out += [define(n, struct(text, n)) for n in ("ContentMedia", "PostCandidate")]
    out.append("impl PostCandidate { fn changed(&self, o: &Self, seen: &mut BTreeSet<&'static str>) {\n")
    out += [f'if format!("{{:?}}", self.{f}) != format!("{{:?}}", o.{f}) {{ seen.insert("{f}"); }}\n' for f, _ in fields]
    out.append("} }\n")
    calls = []
    for path in sorted((up / PUBLISHED).glob("*.rs")):
        text = shipped(path)
        for trait, _, body in impls(text):
            if trait == "Hydrator":
                name = camel(path.stem, "update")
                out.append(f"mod {name} {{ use super::*; pub struct H; impl Plain for H {{\n{cut(body, 'update')}}} }}\n")
                calls.append(f'plain("{name}", |c, x| {name}::H.update(c, x));')
            elif trait == "TwoPhaseHydrator":
                name, fetched = camel(path.stem, "apply"), re.search(r"^    type Fetched = .*;$", body, re.M)[0]
                need_types, seen = [fetched], []
                while need_types:  # the value types of this file
                    for t in re.findall(r"\b[A-Z]\w+", need_types.pop()):
                        if t not in seen and re.search(rf"^pub struct {t} \{{", text, re.M):
                            seen.append(t)
                            need_types.append(" ".join(x for _, x in struct(text, t)))
                alias = "".join(re.findall(r"^type Topics = .*;$", text, re.M))
                out.append(f"mod {name} {{ use super::*; {alias}\n{''.join(define(t, struct(text, t)) for t in seen)}"
                           f"pub struct H; impl TwoPhase for H {{\n{fetched}\n{cut(body, 'apply')}{cut(body, 'merge')}}} }}\n")
                calls.append(f'whole("{name}", {name}::H); plain("{camel(path.stem, "merge")}", |c, x| {name}::H.merge(c, x));')
    out.append("fn main() { " + "\n".join(calls) + " }\n")
    (tmp / "published.rs").write_text("".join(out))
    run([*RUSTC, "--crate-name", "published", "published.rs"], tmp)
    return {name: set(fields.split()) for name, fields in (line.split(":") for line in run([tmp / "published"], tmp).splitlines())}


# Texts that break the order or the ID. The words between marks are the change.
APPLY = """    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<bool>>,
    ) {
        BEFORE
        for (candidate, value) in candidates.iter_mut().zip(values) {
            INSIDE
        }
    }
"""
UPDATE = "    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {\n        INSIDE\n    }\n"
USUAL = "candidate.in_network = value;"
HARMLESS = [APPLY.replace("BEFORE", "").replace("INSIDE", USUAL), UPDATE.replace("INSIDE", "candidate.in_network = hydrated.in_network;")]
HARMFUL = [
    *(APPLY.replace("BEFORE", b).replace("INSIDE", USUAL) for b in [
        "candidates.reverse();", "candidates.swap(0, 1);", "candidates.rotate_left(1);", "candidates[0].tweet_id = 1;",
        "let all = candidates;", "shuffle(candidates);", "std::mem::swap(&mut candidates[0], &mut other);"]),
    *(APPLY.replace("BEFORE", "").replace("INSIDE", i) for i in [
        "candidate.tweet_id = 1;", "*candidate = value;", "std::mem::swap(candidate, &mut other);", "candidate.clone_from(&value);",
        "candidate.set_id(1);", "if value.is_some() { candidate.tweet_id += 1; }", "let c = candidate; c.tweet_id = 1;",
        "let Some(value) = value else { candidate.tweet_id = 0; continue; };"]),
    APPLY.replace("BEFORE", "").replace("INSIDE", USUAL).replace("candidates.iter_mut()", "candidates.iter_mut().rev()"),
    *(UPDATE.replace("INSIDE", i) for i in [
        "*candidate = hydrated;", "candidate.tweet_id = hydrated.tweet_id;", "std::mem::swap(candidate, &mut hydrated);",
        "candidate.in_network = take(candidate);", "candidate.merge_from(hydrated);"]),
]


def fields_driver(names):
    texts = [f'r##"{t}"##' for t in HARMLESS + HARMFUL]
    return ("import HydrationProof.PublishedSource\nopen Bridge HydrationProof Fields Published\n"
            "def tell (n : String) : Option (List String) → IO Unit\n"
            "  | some ws => IO.println s!\"{n}: {\" \".intercalate ws}\"\n  | none => IO.println s!\"{n}: ?\"\n"
            "def judge (s : String) : IO Unit := match Bridge.parseItem s <|> HydrationProof.readItem s with\n"
            "  | none => IO.println \"not read: ?\"\n"
            "  | some f => tell \"read\" (match f with | .fn \"apply\" .. => applyWrites f | _ => updateWrites f)\n"
            "def main : IO Unit := do\n"
            + "".join(f'  tell "{n}" ({"apply" if n.endswith("Apply") else "update"}Writes {n})\n' for n in names)
            + "".join(f"  judge {t}\n" for t in texts))


def check_published(up, tmp, names):
    with ThreadPoolExecutor(1) as pool:
        compiled = pool.submit(published_rust, up, tmp)
        shutil.copytree(tmp / "lean", tmp / "fields", copy_function=os.link)
        compile_lean(tmp / "fields", FIELDS)
        lines = lean(tmp / "fields", "Fields", fields_driver(names))
        compiled = compiled.result()
    read_off = {n: set(ws.split()) for n, ws in (line.split(":") for line in lines[:len(names)])}
    need(set(compiled) == set(names), f"not compiled: {set(names) ^ set(compiled)}")
    for n in names:
        need(compiled[n] == read_off[n], f"{n}: Rust changes {sorted(compiled[n])}, Lean reads {sorted(read_off[n])}")
        need(not read_off[n] & {"tweet_id", "score"}, f"{n} writes the ID or the score")
    verdicts = [line.split(": ", 1)[-1].split() for line in lines[len(names):]]
    need(len(verdicts) == len(HARMLESS + HARMFUL), "a text was not judged")
    need(all(v == ["in_network"] for v in verdicts[:len(HARMLESS)]), f"a harmless text is refused: {verdicts[:2]}")
    need([v == ["?"] for v in verdicts].count(True) >= 15, "the reader of fields refuses too little")
    for text, v in zip(HARMFUL, verdicts[len(HARMLESS):]):
        need(v == ["?"] or "tweet_id" in v, f"a harmful text passes: {v}\n{text}")
    return sum(line.startswith("not read") for line in lines[-len(HARMFUL):])


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, began = Path(sys.argv[1]).resolve(), time.time()
    if problems := compare(up, ROOT):
        fail("\n      ".join(problems))
    items = upstream_items(up)
    print(f"ok    {len(items)} embedded functions equal upstream")
    count = implementors(up)
    print("ok    no implementor replaces a parsed method: " + ", ".join(f"{n} {t}" for t, n in count.items()))
    with TemporaryDirectory() as t:
        tmp = Path(t).resolve()
        print(f"ok    {test_compare(up, tmp / 'altered')} altered copies are rejected")
        lines = "\n".join([case for _, case, _ in EXAMPLES] + cases()) + "\n"
        (tmp / "lean").mkdir()
        with ThreadPoolExecutor(2) as pool:
            def rust():
                base = build_base(tmp)
                return base, run([build_harness(up, base, base)], base, lines).splitlines()

            building = pool.submit(rust)
            compile_lean(tmp / "lean", CORE + LINKED)
            model = lean(tmp / "lean", "Driver", DRIVER, lines)
            base, answers = building.result()
            all_cases = lines.splitlines()
            need(len(all_cases) == len(answers) == len(model), f"{len(all_cases)} cases, {len(answers)} Rust, {len(model)} Lean")
            for case, a, b in zip(all_cases, answers, model):
                need(a == b, f"Rust and Lean differ\n  case {case}\n  rust {a}\n  lean {b}")
            for (name, _, says), a in zip(EXAMPLES, answers):
                need(a == says, f"{name} says {says}, Rust gives {a}")
            kinds = {k: sum(c[0] == k for c in all_cases) for k in "HFSQ"}
            print(f"ok    compiled Rust and parsed Rust agree: {kinds['H']} hydration stages, {kinds['F']} cached fetches, "
                  f"{kinds['S']} source stages, {kinds['Q']} query stages; {answers.count('PANIC')} panic")
            print(f"ok    {len(EXAMPLES)} statements of Hydration.lean happen in compiled Rust")
            traced = run([base / "harness"], base, TRACED[0] + "\n").strip()
            need(traced == TRACED[1], f"X's trace says {traced}")
            print(f"ok    X's trace lists a hydrator with one error for two posts among the failures, and it still changes the other: {traced}")
            print("ok    the evaluator alone would misread five texts that the parser refuses. Rust / evaluator: " + "; ".join(misread(tmp)))
            published = pool.submit(check_published, up, tmp, [n for file, n, _, _ in items if file == "PublishedSource"])
            changed = list(pool.map(lambda k: edited(up, base, tmp, k, lines, answers), range(len(EDITS))))
            print(f"ok    {len(EDITS)} edits change the compiled result and the parsed result alike: {changed} cases")
            unread = published.result()
            print(f"ok    {len(items) - len(ITEMS)} published functions change exactly the fields that Lean reads off")
            print(f"ok    {len(HARMFUL)} harmful texts are refused, {unread} of them by the parser")
    print(f"PASS  {time.time() - began:.0f} s")


if __name__ == "__main__":
    main()
