#!/usr/bin/env python3
"""Check RunnerComposition.lean against an upstream checkout.

    python3 -B checks/RunnerComposition.py /path/to/x-algorithm

1. The text that the theorems run must equal upstream byte for byte. It is embedded in StageProof/Source.lean and
   HydrationProof/Source.lean, so the comparisons of those two checks are run. The new modules embed no text.
2. `spawned_hydrators` must be what `Team.spawned` says: `None`, or the list `hydrators`. No published pipeline may
   replace a parsed stage, and no component a default whose meaning is taken from Delivery.lean. The comparison must
   notice each of a list of altered copies.
3. X's candidate-pipeline crate is compiled with an unchanged candidate_pipeline.rs. A pipeline with components of
   every kind handles random requests through `execute_stages`, with hydrators that are off, fail, return the wrong
   length, panic or never finish, tasks that finish in any order, and cancelled tasks. Lean runs `composed`, the
   term of the theorems, on the same requests. Responses, visible calls and their order must agree.
4. The same with 14 edits of the text. Each must change what compiled Rust does, and Lean must follow it. The
   theorems fix the results of the unedited text, so they are false for each edited one. Four edits make a hydration
   stage ask for the wrong list. Contexts that hold one list only cannot see those.

No proof is checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms.
This script compiles the same definitions with their proofs left out, because it only runs them. Standard library
only, plus `lean` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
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
import Hydration  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CRATE = "candidate-pipeline/"
RUNNER = CRATE + "candidate_pipeline.rs"
PHOENIX = "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"
TOP = "RunnerProof.Link"  # defines `composed`
STAGES = ["hydrateQuery", "hydrateDependentQuery", "hydrate", "hydratePostSelection"]
HYDRATION = [*STAGES, "runHydrators", "runSpawnedHydrators"]  # run by HydrationProof, the others by StageProof
STAGE_MARKS = ["~hydrate_query", "~hydrate_dependent_query", "~hydrate", "~hydrate_post_selection"]
# Lean name of the function, text in it, replacement.
EDITS = [
    ("hydrateQuery", "self.query_hydrators()", "self.dependent_query_hydrators()"),
    ("hydrateDependentQuery", "self.dependent_query_hydrators()", "self.query_hydrators()"),
    ("hydrate", "self.hydrators()", "self.post_selection_hydrators()"),
    ("hydratePostSelection", "self.post_selection_hydrators()", "self.hydrators()"),
    ("hydrateQuery", "hydrator.update(&mut hydrated_query, hydrated);", ""),
    ("hydrateDependentQuery", "h.enable(&query)", "!h.enable(&query)"),
    ("runHydrators", "h.enable(query)", "!h.enable(query)"),
    ("runHydrators", "hydrator.apply_output(query, &mut candidates, output);", ""),
    ("runSpawnedHydrators", "results.sort_unstable_by_key(|(i, _, _)| *i);", ""),
    ("runSpawnedHydrators", "if error.is_panic()", "if !error.is_panic()"),
    ("executeStages", "self.hydrate_query(query).await", "query"),
    ("executeStages", "        let hydrated_query = self.hydrate_dependent_query(hydrated_query).await;\n", ""),
    ("executeStages", ".hydrate_post_selection(", ".hydrate("),
    ("executeStages", "self.hydrate(&hydrated_query, candidates).await", "candidates"),
]


def fail(text):
    raise SystemExit(f"FAIL  {text}")


def need(ok, text):
    if not ok:
        fail(text)


def read(path):
    """The exact text. `read_text` would hide a change of line endings."""
    return Path(path).read_bytes().decode()


def run(args, cwd, stdin=None, **env):
    done = subprocess.run([str(a) for a in args], cwd=cwd, input=stdin, text=True, timeout=600, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env={**os.environ, "LEAN_NUM_THREADS": "1", **env})
    need(done.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{done.stdout[-3000:]}")
    return done.stdout


# --- Source text ------------------------------------------------------------------

SPAWNED = "        Some(Arc::clone(&self.hydrators))\n"
OWN_LIST = """    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.hydrators
    }
"""
# Methods whose default `ModelsOuter` takes from Delivery.lean. No component may replace them.
DEFAULTS = {"Filter": {"run"}, "Scorer": {"run", "update_all"}, "Selector": {"run"}}

# A component that would replace one of them: file, head of its implementation, method.
REPLACED = [
    ("home-mixer/filters/age_filter.rs", "impl Filter<ScoredPostsQuery, PostCandidate> for AgeFilter {\n", "fn run"),
    ("home-mixer/scorers/phoenix_scorer.rs", "impl Scorer<ScoredPostsQuery, PostCandidate> for PhoenixScorer {\n", "async fn run"),
    ("home-mixer/scorers/phoenix_scorer.rs", "impl Scorer<ScoredPostsQuery, PostCandidate> for PhoenixScorer {\n", "fn update_all"),
    ("home-mixer/selectors/blender_selector.rs", "impl Selector<ScoredPostsQuery, FeedItem> for BlenderSelector {\n", "fn run"),
]


def problems_of(check, *args):
    """What a function of the other two checks complains about."""
    try:
        check(*args)
    except SystemExit as e:
        return [str(e)]
    return []


def compare(up, root=ROOT):
    """Problems found when comparing the text that `composed` runs, and what it assumes around it, with upstream."""
    problems = StageRunner.compare(up, root) + Hydration.compare(up, root)
    for path in [root / "RunnerComposition.lean", *sorted((root / "RunnerProof").glob("*.lean"))]:
        if re.search(r"^\s*(read|stage|rust|selector)_items?\b", read(path), re.M):
            problems.append(f"{path.name} embeds text")
    # No pipeline replaces a stage or `run_hydrators`, and no hydrator or source replaces a parsed default.
    problems += problems_of(StageRunner.pipelines, up) + problems_of(Hydration.implementors, up)
    # What a pipeline may answer when it is asked for hydrators to spawn.
    default = "    fn spawned_hydrators(&self, _query: &Q) -> Option<SharedHydrators<Q, C>> {\n        None\n    }\n"
    if read(up / RUNNER).count(default) != 1:
        problems.append("spawned_hydrators has another default")
    found = {}
    for path in sorted(up.rglob("*.rs")):
        text, name = path.read_bytes().decode(errors="replace"), path.relative_to(up).as_posix()
        for m in re.finditer(r"^    fn spawned_hydrators\([^)]*\)[^{]*\{\n(.*?)\n    \}", text, re.M | re.S):
            found[name] = m[1].strip()
        for m in re.finditer(r"^( *)impl\b[^{;]*?\b(Filter|Scorer|Selector)<[^{;]*?>\s+for\s+([^{]*?)\{\n(.*?)^\1\}", text, re.M | re.S):
            if bad := DEFAULTS[m[2]] & set(re.findall(r"^\s*(?:async )?fn (\w+)", m[4], re.M)):
                problems.append(f"{name}: {m[3].strip()} replaces {sorted(bad)}")
    if found != {RUNNER: "None", PHOENIX: SPAWNED.strip()}:
        problems.append(f"spawned_hydrators: {found}")
    # `Team.spawned` spawns the list that `hydrators()` gives.
    if read(up / PHOENIX).count(OWN_LIST) != 1:
        problems.append("the spawned hydrators are not the list of hydrators()")
    return problems


def test_compare(up, tmp):
    """Every altered copy must be noticed. Returns how many there were."""
    root, src = tmp / "repo", tmp / "upstream"
    for folder in ("StageProof", "HydrationProof", "RunnerProof"):
        shutil.copytree(ROOT / folder, root / folder)
    for name in ("StageRunner", "Hydration", "RunnerComposition"):
        shutil.copy(ROOT / f"{name}.lean", root)
    for folder in (CRATE, "home-mixer/"):
        shutil.copytree(up / folder, src / folder)
    need(not (problems := compare(src, root)), "\n".join(problems))
    changes = []
    for name, text in texts(up).items():
        at = next(i for i in range(len(text) // 2, len(text)) if text[i].isalpha())
        other = text[:at] + text[at].swapcase() + text[at + 1:]
        lean = "HydrationProof" if name in HYDRATION else "StageProof"
        changes += [(src / RUNNER, text, other), (root / lean / "Source.lean", text, other)]
    pipe = "impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for PhoenixCandidatePipeline {\n"
    changes += [
        (root / "RunnerProof/Link.lean", "namespace RunnerProof\n", 'namespace RunnerProof\nread_item f r##"fn f() {}"##\n'),
        (src / RUNNER, "Option<SharedHydrators<Q, C>> {\n        None\n", "Option<SharedHydrators<Q, C>> {\n        Some(Arc::new(vec![]))\n"),
        (src / PHOENIX, SPAWNED, SPAWNED.replace("self.hydrators", "self.other_hydrators")),
        (src / PHOENIX, OWN_LIST, OWN_LIST.replace("&self.hydrators", "&self.post_selection_hydrators")),
        *((src / PHOENIX, pipe, pipe + f"    {fn}() {{\n    }}\n") for fn in ("async fn run_hydrators", "async fn run_spawned_hydrators",
          "async fn hydrate", "async fn hydrate_query", "async fn hydrate_dependent_query", "async fn hydrate_post_selection", "async fn execute_stages")),
        *((src / file, head, head + f"    {fn}() {{\n    }}\n") for file, head, fn in REPLACED)]
    for path, old, new in changes:
        before = path.read_bytes()
        need(old != new and before.decode().count(old) == 1, f"cannot alter {path.name}: {old[:60]!r}")
        path.write_bytes(before.decode().replace(old, new).encode())
        need(compare(src, root), f"a change to {path.name} is not noticed: {old[:60]!r} -> {new[:80]!r}")
        path.write_bytes(before)
    return len(changes)


def texts(up):
    """{Lean name: text} of the parsed functions that the composed program runs and an edit may change."""
    whole = read(up / RUNNER)
    out = {name: StageRunner.cut(whole, first) for name, first in StageRunner.ITEMS.items()}
    out |= {name: text for _, name, file, text in Hydration.upstream_items(up)
            if file == RUNNER and name in HYDRATION}
    return out


# --- Requests -----------------------------------------------------------------------

def requests(count, seed, hangs=True):
    """The call that fails (0: none), whether it never returns, query, size, selector, who is spawned, whether
    `join_all` works backwards, then lists: finish order, cancelled tasks, and nine lists of components.

    Component `k` behaves by its number. From 100 on it panics, and from 200 on it never finishes. At most one in a
    list does either, because the outcome with both depends on the order in which futures are polled."""
    r = random.Random(seed)
    out = []
    for _ in range(count):
        lists = [[r.randrange(1, 60) for _ in range(r.randrange(5))] for _ in range(9)]
        for i in (0, 1, 3, 6):  # hydrators
            if lists[i] and r.random() < .12:
                lists[i][r.randrange(len(lists[i]))] += r.choice([100, 200] if hangs else [100])
        head = [r.randrange(1, 60) if r.random() < .25 else 0, r.randrange(2), r.randrange(97), r.choice([0, 1, 2, 3, 5, 50]),
                r.randrange(1, 60), r.randrange(4), r.randrange(2)]
        picks = [r.randrange(9) for _ in range(6)]
        lost = [k for k in range(5) if r.random() < .15]
        out.append(head + [x for ks in [picks, lost, *lists] for x in [len(ks), *ks]])
    return "".join(" ".join(map(str, x)) + "\n" for x in out)


def drop_lost(c):
    """The request `c` with no cancelled task."""
    at = 7 + 1 + int(c[7])
    return c[:at] + ["0"] + c[at + 1 + int(c[at]):]


# --- Compiled Rust ------------------------------------------------------------------

# Replaces the JoinSet of checks/StageRunner.py, which no pipeline there uses. The request decides who finishes next
# and which tasks are cancelled. A task that never finishes keeps the caller waiting.
JOINSET = r'''
thread_local! { pub static PICKS: RefCell<(Vec<u64>, Vec<u64>)> = const { RefCell::new((vec![], vec![])) }; }
pub struct JoinError(Option<Box<dyn std::any::Any + Send>>);
impl JoinError { pub fn is_panic(&self) -> bool { self.0.is_some() }
    pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { self.0.expect("not a panic") } }
impl std::fmt::Display for JoinError { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { Ok(()) } }
pub struct JoinSet<T>(Vec<(u64, Pin<Box<dyn Future<Output = T> + Send>>)>, u64);
impl<T: Send + 'static> JoinSet<T> { pub fn new() -> Self { Self(vec![], 0) }
    pub fn spawn(&mut self, f: impl Future<Output = T> + Send + 'static) { self.0.push((self.1, Box::pin(f))); self.1 += 1; }
    pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> {
        if self.0.is_empty() { return None; }
        let n = self.0.len();
        let (k, mut f) = self.0.remove(PICKS.with(|p| p.borrow().0.get(n).copied().unwrap_or(0)) as usize % n);
        if PICKS.with(|p| p.borrow().1.contains(&k)) { return Some(Err(JoinError(None))); }
        Some(std::future::poll_fn(move |cx| match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f.as_mut().poll(cx))) {
            Ok(Poll::Pending) => Poll::Pending, Ok(Poll::Ready(x)) => Poll::Ready(Ok(x)), Err(e) => Poll::Ready(Err(JoinError(Some(e)))) }).await)
    } }
'''
MAIN = r'''#![allow(warnings)]
pub const SPAN_LEVEL: tracing::Level = tracing::Level::INFO;
#[path = "@RUNNER@"] pub mod candidate_pipeline;
#[path = "@UP@filter.rs"] pub mod filter;
#[path = "@UP@hydrator.rs"] pub mod hydrator;
#[path = "@UP@pipeline_summary.rs"] pub mod pipeline_summary;
#[path = "@UP@query_hydrator.rs"] pub mod query_hydrator;
#[path = "@UP@scorer.rs"] pub mod scorer;
#[path = "@UP@selector.rs"] pub mod selector;
#[path = "@UP@side_effect.rs"] pub mod side_effect;
#[path = "@UP@source.rs"] pub mod source;
#[path = "@UP@util.rs"] pub mod util;
use candidate_pipeline::*; use filter::*; use hydrator::*; use query_hydrator::*; use scorer::*; use selector::*; use side_effect::*; use source::*;
use std::{cell::Cell, future::Future, sync::Arc, task::{Context, Poll, Waker}};
use tokio::{LOG, PICKS, REVERSED, SPAWNED};
#[derive(Clone)] pub struct Q(u64, xai_feature_switches::Params);
impl PipelineQuery for Q { fn params(&self) -> &xai_feature_switches::Params { &self.1 } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
type C = u64;
thread_local! { static FAIL: Cell<(usize, bool)> = Cell::new((0, false)); }
fn show(cs: &[C]) -> String { format!("[{}]", cs.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(",")) }
/// A hydration stage asked for its list. This is no call that can fail here.
fn stage(s: &str) { LOG.with(|l| l.borrow_mut().push(format!("~{s}"))) }
/// Whether this call must never return. It panics here if it has to.
fn log(s: String) -> bool { let n = LOG.with(|l| { l.borrow_mut().push(s); l.borrow().iter().filter(|s| !s.starts_with('~')).count() });
    let (at, never) = FAIL.get(); if n != at { return false; } if never { return true; } panic!() }
/// The same for a call that is not async and therefore always panics.
fn sync(s: String) { if log(s) { panic!() } }
async fn wait(s: String) { if log(s) { std::future::pending::<()>().await } }
/// What every hydrator does first: wait for a while or for ever, or panic.
async fn begin(k: u64) { let mut n = k % 3; std::future::poll_fn(move |_| if n == 0 { Poll::Ready(()) } else { n -= 1; Poll::Pending }).await;
    if k >= 200 { std::future::pending::<()>().await } if k >= 100 { panic!() } }
/// Polls until the future is ready, or cannot be. A request has at most 16 hydrators, and each waits twice at most.
fn go<T>(f: impl Future<Output = T>) -> Option<T> { let mut f = std::pin::pin!(f);
    for _ in 0..200 { if let Poll::Ready(x) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { return Some(x) } } None }
struct Comp(u64); struct Two(u64);
#[tonic::async_trait] impl QueryHydrator<Q> for Comp {
    fn enable(&self, q: &Q) -> bool { (self.0 + q.0) % 3 != 1 }
    async fn hydrate(&self, q: &Q) -> Result<Q, String> { begin(self.0).await; if self.0 % 5 == 0 { return Err("down".into()) } Ok(Q((q.0 * self.0 + 1) % 50, q.1.clone())) }
    fn update(&self, q: &mut Q, x: Q) { q.0 = (q.0 * 10 + x.0) % 97 } }
#[tonic::async_trait] impl Hydrator<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { (self.0 + q.0) % 4 != 0 }
    async fn hydrate(&self, q: &Q, cs: &[C]) -> Vec<Result<C, String>> { begin(self.0).await;
        let mut out: Vec<_> = cs.iter().map(|c| if (c + self.0) % 5 == 0 { Err("none".to_string()) } else { Ok((c * self.0 + q.0) % 50) }).collect();
        if self.0 % 7 == 3 { out.push(Ok(1)) } if self.0 % 7 == 5 { out.pop(); } out }
    fn update(&self, c: &mut C, x: C) { *c = (*c * 10 + x) % 97 } }
#[tonic::async_trait] impl TwoPhaseHydrator<Q, C> for Two { type Fetched = Vec<C>;
    fn enable(&self, q: &Q) -> bool { (self.0 + q.0) % 4 != 0 }
    async fn fetch(&self, q: &Q, cs: &[C]) -> Result<Vec<C>, String> { begin(self.0).await; if self.0 % 5 == 0 { return Err("down".into()) }
        let mut out: Vec<_> = cs.iter().map(|c| (c * self.0 + q.0) % 50).collect(); if self.0 % 7 == 3 { out.pop(); } Ok(out) }
    fn apply(&self, q: &Q, cs: &mut [C], v: Vec<C>) { cs.reverse(); for (c, x) in cs.iter_mut().zip(v) { *c = (*c * 10 + x + q.0) % 97 } }
    fn merge(&self, _: &mut C, _: C) { unreachable!() } }
fn hydrator(k: u64) -> Box<dyn Hydrator<Q, C>> { if k % 3 == 1 { Box::new(Two(k)) } else { Box::new(Comp(k)) } }
impl Filter<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("filter{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 0 }
    fn filter(&self, q: &Q, cs: Vec<C>) -> FilterResult<C> { sync(format!("filter{}.run {} {}", self.0, q.0, show(&cs)));
        FilterResult::partition(cs, |c| (c + self.0) % 6 != 1) } }
#[tonic::async_trait] impl Scorer<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("scorer{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 1 }
    async fn score(&self, q: &Q, cs: &[C]) -> Vec<Result<C, String>> { wait(format!("scorer{}.run {} {}", self.0, q.0, show(cs))).await;
        let mut out: Vec<_> = cs.iter().map(|c| if (c * self.0) % 5 == 0 { Err("no score".to_string()) } else { Ok((c * 2 + self.0) % 37) }).collect();
        if self.0 % 7 == 3 { out.push(Ok(1)) } out }
    fn update(&self, c: &mut C, s: C) { *c = (*c * 10 + s) % 97 } }
impl Selector<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("selector{}.enable {}", self.0, q.0)); (self.0 + q.0) % 4 != 0 }
    fn select(&self, q: &Q, mut cs: Vec<C>) -> SelectResult<C> { sync(format!("selector{}.run {} {}", self.0, q.0, show(&cs)));
        cs.reverse(); let non_selected = cs.split_off(((self.0 % 7) as usize).min(cs.len())); SelectResult { selected: cs, non_selected } }
    fn score(&self, _: &C) -> f64 { 0.0 } }
#[tonic::async_trait] impl Source<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("source{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 2 }
    async fn source(&self, q: &Q) -> Result<Vec<C>, String> { wait(format!("source{}.run {}", self.0, q.0)).await;
        if self.0 % 5 == 0 { return Err("down".into()) } Ok((0..self.0 % 4).map(|i| (self.0 * 3 + i + q.0) % 97).collect()) } }
#[tonic::async_trait] impl SideEffect<Q, C> for Comp {
    fn enable(&self, q: Arc<Q>) -> bool { sync(format!("effect{}.enable {}", self.0, q.0)); (self.0 + q.0) % 2 == 1 }
    async fn side_effect(&self, i: Arc<SideEffectInput<Q, C>>) -> Result<(), String> {
        wait(format!("effect{}.run {} {} {}", self.0, i.query.0, show(&i.selected_candidates), show(&i.non_selected_candidates))).await; Err("ignored".into()) } }
struct Pipe { size: usize, spawned: u64, query: Vec<Box<dyn QueryHydrator<Q>>>, dependent: Vec<Box<dyn QueryHydrator<Q>>>, sources: Vec<Box<dyn Source<Q, C>>>,
    hydrators: SharedHydrators<Q, C>, filters: Vec<Box<dyn Filter<Q, C>>>, scorers: Vec<Box<dyn Scorer<Q, C>>>, selector: Comp,
    post: Vec<Box<dyn Hydrator<Q, C>>>, late: Vec<Box<dyn Filter<Q, C>>>, effects: Arc<Vec<Box<dyn SideEffect<Q, C>>>> }
impl CandidatePipeline<Q, C> for Pipe {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { stage("hydrate_query"); &self.query }
    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { stage("hydrate_dependent_query"); &self.dependent }
    fn sources(&self) -> &[Box<dyn Source<Q, C>>] { sync("sources".into()); &self.sources }
    fn spawned_hydrators(&self, q: &Q) -> Option<SharedHydrators<Q, C>> { stage("hydrate");
        match self.spawned { 0 => false, 1 => q.0 % 2 == 0, _ => true }.then(|| self.hydrators.clone()) }
    fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.hydrators }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { stage("hydrate_post_selection"); &self.post }
    fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { sync("filters".into()); &self.filters }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { sync("post_selection_filters".into()); &self.late }
    fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { sync("scorers".into()); &self.scorers }
    fn selector(&self) -> &dyn Selector<Q, C> { sync("selector".into()); &self.selector }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { sync("side_effects".into()); self.effects.clone() }
    fn result_size(&self) -> usize { unreachable!() }
    fn stat_result_size(&self, cs: &[C]) { sync(format!("stat_result_size {}", show(cs))) }
    fn result_size_for(&self, q: &Q) -> usize { sync(format!("result_size_for {}", q.0)); self.size }
    fn retain_retrieved_candidates(&self, q: &Q) -> bool { sync(format!("retain_retrieved_candidates {}", q.0)); q.0 % 3 != 0 }
    fn finalize(&self, q: &Q, cs: &mut Vec<C>) { sync(format!("finalize {} {}", q.0, show(cs))); if q.0 % 2 == 0 { cs.reverse() } }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap(); let mut v = line.split(' ').map(|x| x.parse::<u64>().unwrap());
        let mut next = || v.next().unwrap();
        let (at, never, q, size, sel, spawned, reversed) = (next(), next(), next(), next(), next(), next(), next());
        let mut list = || { let k = next(); (0..k).map(|_| next()).collect::<Vec<u64>>() };
        PICKS.set((list(), list()));
        macro_rules! comps { () => { list().into_iter().map(|k| Box::new(Comp(k)) as _).collect() } }
        let (query, dependent, sources) = (comps!(), comps!(), comps!());
        let hydrators = Arc::new(list().into_iter().map(hydrator).collect());
        let (filters, scorers) = (comps!(), comps!());
        let post = list().into_iter().map(hydrator).collect();
        let p = Pipe { size: size as usize, spawned, query, dependent, sources, hydrators, filters, scorers, selector: Comp(sel), post,
            late: comps!(), effects: Arc::new(comps!()) };
        LOG.with(|l| l.borrow_mut().clear()); SPAWNED.with(|s| s.borrow_mut().clear()); FAIL.set((at as usize, never == 1)); REVERSED.set(reversed == 1);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| go(p.execute_stages(Q(q, Default::default())))));
        let mut out = match r { Err(_) => "panic".to_string(), Ok(None) => "never".to_string(),
            Ok(Some(r)) => format!("ok {} {} {} {}", r.query.0, show(&r.retrieved_candidates), show(&r.filtered_candidates), show(&r.selected_candidates)) };
        out += &format!(" | {}", LOG.with(|l| l.borrow().join("; ")));
        FAIL.set((0, false));
        for task in SPAWNED.take() { LOG.with(|l| l.borrow_mut().clear()); go(task).unwrap(); let ran = LOG.with(|l| l.borrow().clone());
            let (on, mut ran): (Vec<_>, Vec<_>) = ran.into_iter().partition(|s| s.contains(".enable"));
            ran.sort(); out += &format!(" | {} | {}", on.join("; "), ran.join("; ")); }
        println!("{out}");
    }
}
'''


def build_stubs(tmp):
    """The stand-ins of checks/StageRunner.py with a JoinSet that runs tasks."""
    stubs = StageRunner.STUBS
    start, end = stubs.index("pub struct JoinError;"), stubs.index("pub struct LocalKey<")
    base = tmp / "stubs"
    base.mkdir()
    (base / "macros.rs").write_text(StageRunner.MACROS)
    (base / "stubs.rs").write_text(stubs[:start] + JOINSET + stubs[end:])
    rustc = ["rustc", "--edition", "2024", "-A", "warnings"]
    run([*rustc, "--crate-type", "proc-macro", "macros.rs"], base)
    macros = next(p for p in base.iterdir() if p.name.startswith("libmacros") and p.suffix in (".so", ".dylib"))
    run([*rustc, "--crate-type", "rlib", "--extern", f"macros={macros}", "stubs.rs"], base)
    return base


def build(up, base, out, text):
    """Compile X's crate, with `text` as candidate_pipeline.rs unless it is None. The other files are upstream's."""
    out.mkdir()
    runner = up / RUNNER
    if text is not None:
        runner = out / "candidate_pipeline.rs"
        runner.write_bytes(text.encode())
    (out / "main.rs").write_text(MAIN.replace("@RUNNER@", runner.as_posix()).replace("@UP@", (up / CRATE).as_posix() + "/"))
    externs = [x for c in StageRunner.CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]
    run(["rustc", "--edition", "2024", "-A", "warnings", "-L", base, *externs, "main.rs"], out)
    return out / "main"


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import RunnerProof.Link
open StageProof StageRunner RunnerProof
abbrev Ev := Event Nat Nat Nat
abbrev Mm := M Nat Nat Nat
abbrev HV := HydrationProof.Val Nat Nat

def showCs (cs : List Nat) : String := "[" ++ ",".intercalate (cs.map toString) ++ "]"
def kindName : Kind → String | .filter => "filter" | .scorer => "scorer" | .selector => "selector" | .effect => "effect" | .source => "source"
def showArg : Val Nat Nat Nat → List String
  | .query q | .arc (.query q) => [toString q]
  | .cands cs => [showCs cs]
  | .arc (.struct _ fs) => fs.map fun | (_, .cands cs) => showCs cs | (_, .arc (.query q)) => toString q | _ => "?"
  | _ => []
/-- What the compiled pipeline can see of a call. Calls of parsed functions, the statistics and the default `name`
do not show. A hydration stage shows when it asks for its list. -/
def visible (e : Ev) : Option String :=
  let args := " ".intercalate (e.args.flatMap showArg)
  let line := fun n => some (if args = "" then n else n ++ " " ++ args)
  match e.who with
  | .self =>
    if e.name ∈ stageNames then some s!"~{e.name}"
    else if e.name ∈ ["fetch_candidates", "filter", "filter_post_selection", "score", "select", "run_side_effects", "run_filters", "name"]
    then none else line e.name
  | .comp k n => if e.name = "update_all" then none else line s!"{kindName k}{n}.{e.name}"
  | .unit => if e.name = "tokio::spawn" then some "spawn" else none
  | _ => none
/-- The calls that may fail. -/
def counted (e : Ev) : Bool := (visible e).any fun s => s.front != '~'

structure Case where
  failAt : Nat
  never : Bool
  q : Nat
  size : Nat
  selector : Nat
  spawned : Nat
  reversed : Bool
  picks : List Nat
  lost : List Nat
  query : List Nat
  dependent : List Nat
  sources : List Nat
  hydrators : List Nat
  filters : List Nat
  scorers : List Nat
  post : List Nat
  late : List Nat
  effects : List Nat

/-- Answer a call, or fail if it is the one that has to. The history shows which call this is. -/
def Case.answer {α : Type} (c : Case) (async : Bool) (a : α) : Mm α := fun h =>
  if h.getLast?.any counted ∧ (h.filter counted).length = c.failAt then
    if async && c.never then .never [] else .panic []
  else .ok a []

def Case.leaves (c : Case) : Leaves Nat Nat Nat where
  hydrateQuery _ := stuck
  hydrateDependentQuery _ := stuck
  fetchCandidates _ := stuck
  hydrate _ _ := stuck
  hydratePost _ _ := stuck
  retain q := c.answer false (q % 3 != 0)
  resultSize _ := c.answer false c.size
  finalize q cs := c.answer false (if q % 2 = 0 then cs.reverse else cs)
  filters := c.answer false c.filters
  postFilters := c.answer false c.late
  scorers := c.answer false c.scorers
  selector := c.answer false c.selector
  effects := c.answer false c.effects
  filterOn k q := c.answer false ((k + q) % 3 != 0)
  filterRun k _ cs _ := c.answer false (cs.partition fun x => (x + k) % 6 != 1)
  scorerOn k q := c.answer false ((k + q) % 3 != 1)
  scorerRun k _ cs := c.answer true <| Delivery.checkedLen
    (cs.map (fun x => if x * k % 5 = 0 then none else some ((x * 2 + k) % 37)) ++ if k % 7 = 3 then [some 1] else []) cs.length
  scorerApply _ cs rs := pure (Delivery.updateAll (fun x r => (x * 10 + r) % 97) cs rs)
  selectorOn k q := c.answer false ((k + q) % 4 != 0)
  selectorRun k _ cs := c.answer false (cs.reverse.splitAt (k % 7))
  effectOn k q := c.answer false ((k + q) % 2 == 1)
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := c.answer false ()

def Case.fetches (c : Case) : Fetches Nat Nat Nat where
  sources := c.answer false c.sources
  sourceOn k q := c.answer false ((k + q) % 3 != 2)
  join := inTurn (fun v => match v with
    | .fut (.comp .source k) n [.query q, t] => call ⟨.comp .source k, n, [.query q, t]⟩ <| c.answer true <|
      if k % 5 = 0 then none else some ((List.range (k % 4)).map fun i => (k * 3 + i + q) % 97)
    | _ => stuck) c.reversed

def queryOn (k q : Nat) : Bool := (k + q) % 3 != 1
def hydratorOn (k q : Nat) : Bool := (k + q) % 4 != 0
/-- A component that never finishes is `dropped`, so it does not matter what it returns. -/
def ask (k : Nat) : HydrationProof.QueryComp Nat where
  enable := queryOn k
  hydrate q := if k ≥ 100 then none else some (if k % 5 = 0 then .error "e" else .ok ((q * k + 1) % 50))
  update q x := (q * 10 + x) % 97
def one (k : Nat) : HydrationProof.Hyd Nat Nat where
  enable := hydratorOn k
  hydrate q cs := if k ≥ 100 then none else
    let out := cs.map fun c => if (c + k) % 5 = 0 then .error "e" else .ok ((c * k + q) % 50)
    some (if k % 7 = 3 then out ++ [.ok 1] else if k % 7 = 5 then out.dropLast else out)
  update c x := (c * 10 + x) % 97
def two (k : Nat) : HydrationProof.Two Nat Nat where
  enable := hydratorOn k
  fetch q cs := if k ≥ 100 then none else if k % 5 = 0 then some (.error "e") else
    let out := cs.map fun c => (c * k + q) % 50
    some (.ok (HydrationProof.cands (if k % 7 = 3 then out.dropLast else out)))
  apply q cs v := match v with
    | .list us => Delivery.updateAll (fun c x => (c * 10 + x + q) % 97) cs.reverse (((HydrationProof.uncands us).getD []).map some)
    | _ => cs
  len q cs v := by split <;> simp [Delivery.updateAll_length]
def hydrator (k : Nat) : Hydration.Part Nat Nat := if k % 3 = 1 then .two (two k) else .one (one k)

def Case.spawns (c : Case) (q : Nat) : Bool := match c.spawned with | 0 => false | 1 => q % 2 == 0 | _ => true
def Case.crew (c : Case) : Crew Nat Nat Nat where
  team _ := { query := c.query.map ask, dependent := c.dependent.map ask, hydrators := c.hydrators.map hydrator
              post := c.post.map hydrator, spawned := c.spawns }
  sched _ := { pick := fun l => c.picks.getD l.length 0, cancelled := c.lost.contains }
  -- A component of the stage is on, is not cancelled and never finishes.
  dropped h := match h.getLast? with
    | some ⟨.self, n, .query q :: _⟩ =>
      let slow := fun (on : Nat → Nat → Bool) (ks : List Nat) (lost : List Nat) =>
        (ks.filter (on · q)).zipIdx.any fun (k, i) => k ≥ 200 && !lost.contains i
      if n = "hydrate_query" then slow queryOn c.query []
      else if n = "hydrate_dependent_query" then slow queryOn c.dependent []
      else if n = "hydrate" then slow hydratorOn c.hydrators (if c.spawns q then c.lost else [])
      else n = "hydrate_post_selection" && slow hydratorOn c.post []
    | _ => false

/-! With other text. `composed` and `Team.pipeline` again, except that the text is looked up. -/

abbrev Program := List (String × Bridge.Rs)
def published : Program := [("executeStages", Src.executeStages), ("hydrateQuery", HydrationProof.Src.hydrateQuery),
  ("hydrateDependentQuery", HydrationProof.Src.hydrateDependentQuery), ("hydrate", HydrationProof.Src.hydrate),
  ("hydratePostSelection", HydrationProof.Src.hydratePostSelection), ("runHydrators", HydrationProof.Src.runHydrators),
  ("runSpawnedHydrators", HydrationProof.Src.runSpawnedHydrators)]
def Program.fn (p : Program) (n : String) : Bridge.Rs := (p.lookup n).getD .nil
def Program.pipeline (p : Program) (T : Team Nat Nat) (S : HydrationProof.Sched Nat Nat) : HydrationProof.Ctx Nat Nat :=
  { T.pipeline S with
    meth := fun k m =>
      if k = "pipeline" ∧ m = "run_hydrators" then
        some fun i vs s => HydrationProof.callFn (T.parts S) (p.fn "runHydrators") (.obj "pipeline" i :: vs) s
      else if k = "pipeline" ∧ m = "run_spawned_hydrators" then
        some fun i vs s => HydrationProof.callFn (T.parts S) (p.fn "runSpawnedHydrators") (.obj "pipeline" i :: vs) s
      else (T.pipeline S).meth k m }
def Program.link (p : Program) (H : Crew Nat Nat Nat) (outer : World Nat Nat Nat) : World Nat Nat Nat := fun e =>
  let go := fun (f : String) (h : Trace Nat Nat Nat) => if H.dropped h then .never [] else match e.args.mapM encode with
    | some vs => awaited (HydrationProof.callFn (p.pipeline (H.team h) (H.sched h)) (p.fn f) (.obj "pipeline" 0 :: vs) {}) h
    | none => .stuck
  match e.name with
  | "hydrate_query" => go "hydrateQuery"
  | "hydrate_dependent_query" => go "hydrateDependentQuery"
  | "hydrate" => go "hydrate"
  | "hydrate_post_selection" => go "hydratePostSelection"
  | _ => outer e

def showResult : Val Nat Nat Nat → String
  | .struct "PipelineResult" [(_, .cands a), (_, .cands b), (_, .cands c), (_, .arc (.query q))] =>
    s!"ok {q} {showCs a} {showCs b} {showCs c}"
  | _ => "?"
def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: r => if x < y then x :: y :: r else y :: insertSorted x r
/-- The spawned task: who was asked, and who was started, sorted because their order is not defined. -/
def showTask (G : World Nat Nat Nat) (h : Trace Nat Nat Nat) (v : Val Nat Nat Nat) : String :=
  match runTask G v h with
  | .ok _ t =>
    let started := (t.flatMap fun e => if e.name = "join_all" then e.args else []).flatMap fun
      | .list fs => fs.filterMap fun | .fut w n as => visible ⟨w, n, as⟩ | _ => some "?"
      | _ => ["?"]
    s!" | {"; ".intercalate (t.filterMap visible)} | {"; ".intercalate (started.foldr insertSorted [])}"
  | _ => " | stuck"

def Case.show (c : Case) (p : Option Program) : String :=
  -- Without a program this is the very term that the theorems are about.
  let world := fun (c : Case) => match p with
    | none => composed c.leaves c.fetches c.crew
    | some p => p.link c.crew (c.leaves.withSources c.fetches)
  let main := match p with | none => Src.executeStages | some p => p.fn "executeStages"
  let calls := fun (t : Trace Nat Nat Nat) =>
    let tasks := t.flatMap fun e => if e.name = "tokio::spawn" then e.args else []
    " | " ++ "; ".intercalate (t.filterMap visible) ++ String.join (tasks.map (showTask (world { c with failAt := 0 }) t))
  match run (world c) main [.self, .query c.q] [] with
  | .ok (v, _) t => showResult v ++ calls t
  | .panic t => "panic" ++ calls t
  | .never t => "never" ++ calls t
  | .stuck => "stuck"

def nat : StateM (List Nat) Nat := modifyGet fun | x :: r => (x, r) | [] => (0, [])
def list : StateM (List Nat) (List Nat) := do (List.range (← nat)).mapM fun _ => nat
def readCase : StateM (List Nat) Case := do
  return ⟨← nat, (← nat) == 1, ← nat, ← nat, ← nat, ← nat, (← nat) == 1, ← list, ← list, ← list, ← list, ← list, ← list, ← list,
    ← list, ← list, ← list, ← list⟩

/-- Arguments: a file with requests, then programs as `name` and a file with the edited function. -/
partial def go (cases : List Case) : List String → IO Unit
  | f :: path :: r => do
    let text ← IO.FS.readFile path
    match if f = "executeStages" then parseItem text else HydrationProof.parseItem text with
    | none => IO.println "refused"
    | some t => cases.forM fun c => IO.println (c.show (some ((f, t) :: published)))
    IO.println "end"
    go cases r
  | _ => pure ()

def main (args : List String) : IO Unit := do
  let path :: rest := args | return
  let text ← IO.FS.readFile path
  let cases := ((text.splitOn "\n").filter (· ≠ "")).map fun l => (readCase.run ((l.splitOn " ").map (·.toNat!))).1
  if rest.isEmpty then cases.forM fun c => IO.println (c.show none) else go cases rest
"""


def modules():
    """{module: what it imports} for TOP and everything below it."""
    found, left = {}, [TOP]
    while left:
        m = left.pop()
        if m in found:
            continue
        found[m] = [i for i in re.findall(r"^import (\S+)", read(ROOT / f"{m.replace('.', '/')}.lean"), re.M)
                    if (ROOT / f"{i.replace('.', '/')}.lean").exists()]
        left += found[m]
    return found


def compile_all(pool, lib):
    """Compile each module once its imports are there. Every `by` that proves something becomes `sorry`."""
    todo, done, running = modules(), set(), {}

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


def lean_run(lib, *args):
    return run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()


def agree(what, cases, rust, lean):
    need(len(cases) == len(rust) == len(lean), f"{what}: {len(cases)} requests, {len(rust)} from Rust, {len(lean)} from Lean {lean[-1:]}")
    for case, a, b in zip(cases, rust, lean):
        need(a == b, f"{what}: Rust and Lean differ\n  request {case}\n  rust {a}\n  lean {b}")


def unmarked(lines):
    """Without the marks of the hydration stages. An edited stage may ask for its list elsewhere."""
    return [" | ".join("; ".join(s for s in part.split("; ") if not s.startswith("~")) for part in x.split(" | ")) for x in lines]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    need(not (problems := compare(up)), "\n".join(problems))
    whole, text = read(up / RUNNER), texts(up)
    with TemporaryDirectory(prefix="runner-composition-") as folder:
        tmp = Path(folder)
        lib = tmp / "lean"
        altered = test_compare(up, tmp / "altered")
        print("ok    the parsed text equals upstream, spawned_hydrators is None or the list hydrators, and nobody replaces a "
              f"parsed stage or a default that the model takes over. {altered} altered copies are noticed")
        many, few = requests(4000, 706805), requests(200, 1, hangs=False)
        (tmp / "many").write_text(many)
        (tmp / "few").write_text(few)
        changed = []
        for i, (name, old, new) in enumerate(EDITS):
            need(text[name].count(old) == 1 and whole.count(text[name]) == 1, f"cannot edit {name}: {old!r}")
            edited = text[name].replace(old, new)
            (tmp / f"edit{i}").write_bytes(edited.encode())
            changed.append(whole.replace(text[name], edited))
        # Four processes at most, one thread each. This thread only waits.
        with ThreadPoolExecutor(4) as pool:
            base = pool.submit(build_stubs, tmp)
            with ThreadPoolExecutor(1) as other:
                compiled = other.submit(compile_all, pool, lib)
                base = base.result()
                binaries = [pool.submit(build, up, base, tmp / f"rust{i}", t) for i, t in enumerate([None, *changed])]
                binaries = [b.result() for b in binaries]
                compiled.result()
            (lib / "Driver.lean").write_text(DRIVER)
            cases = many.splitlines()
            half = len(cases) // 2
            for i in (0, 1):
                (tmp / f"many{i}").write_text("\n".join(cases[i * half:(i + 1) * half]) + "\n")
            plain = [pool.submit(lean_run, lib, tmp / f"many{i}") for i in (0, 1)]
            # The published text once more, through the copy of `composed` that looks its text up.
            (tmp / "same").write_bytes(text["executeStages"].encode())
            programs = [("executeStages", tmp / "same")] + [(e[0], tmp / f"edit{i}") for i, e in enumerate(EDITS)]
            groups = [pool.submit(lean_run, lib, tmp / "few", *[x for p in programs[k::2] for x in p]) for k in (0, 1)]
            plain, groups = plain[0].result() + plain[1].result(), [g.result() for g in groups]

        rust = run([binaries[0]], tmp, many).splitlines()
        agree("published", cases, rust, plain)
        ends = {k: sum(r.startswith(k) for r in rust) for k in ("ok", "panic", "never")}
        last = {k: {s for s in STAGE_MARKS if any(r.startswith(k) and r.split(" | ")[1].endswith(s) for r in rust)} for k in ("panic", "never")}
        need(last["panic"] == last["never"] == set(STAGE_MARKS), f"the requests miss a hydration stage that fails: {last}")
        need(not any("; spawn" in r for r in rust if not r.startswith("ok")), "a failed request dispatched side effects")
        need(all([s for s in r.split(" | ")[1].split("; ") if s.startswith("~")] == STAGE_MARKS for r in rust if r.startswith("ok")),
             "a finished request did not run the four hydration stages once each, in order")
        # How often the scheduler mattered: the same requests without cancelled tasks.
        calm = "".join(" ".join(drop_lost(c.split())) + "\n" for c in cases)
        lost = sum(a != b for a, b in zip(rust, run([binaries[0]], tmp, calm).splitlines()))
        need(lost, "no cancelled task changed a response")
        print(f"ok    {len(rust)} requests agree: {ends['ok']} finished, {ends['panic']} panicked, {ends['never']} never returned. "
              f"Each hydration stage failed in both ways. Cancelled tasks changed {lost}")

        cases, before = few.splitlines(), run([binaries[0]], tmp, few).splitlines()
        for k, lines in enumerate(groups):
            for i in list(range(len(programs)))[k::2]:
                need("end" in lines and lines[0] != "refused", f"{programs[i][0]}: Lean refuses edit {i}")
                end = lines.index("end")
                mine, lines = lines[:end], lines[end + 1:]
                if i == 0:
                    agree("published, looked up", cases, before, mine)
                    continue
                rust = unmarked(run([binaries[i]], tmp, few).splitlines())
                agree(f"edit {i} of {programs[i][0]}", cases, rust, unmarked(mine))
                need(rust != unmarked(before), f"edit {i} of {programs[i][0]} changes nothing")
        print(f"ok    {len(EDITS)} edits change compiled Rust, and Lean agrees with each on {len(cases)} requests")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
