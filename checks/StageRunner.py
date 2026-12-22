#!/usr/bin/env python3
"""Check StageRunner.lean against an upstream checkout.

    python3 -B checks/StageRunner.py /path/to/x-algorithm

1. The embedded functions must equal upstream byte for byte. Altered copies must be noticed.
2. What the Lean model assumes about the text around them must hold: which methods are `async`, their
   signatures, the fields of four structs, the imports, and that no pipeline replaces a parsed function.
3. Lean compiles all modules with warnings as errors. Only its three standard axioms may be used.
4. X's candidate-pipeline crate is compiled with an unchanged candidate_pipeline.rs. A small pipeline in it
   writes down every call it receives. The parsed functions run in Lean on the same requests. Results,
   calls, their order and arguments must agree, also when a call panics or never returns.
5. The same with 23 edits of the runner. Each must change what compiled Rust does, and Lean must follow it.
   The theorems fix the results of the unedited text, so they are false for each edited one.
6. Text that Lean would misread must be refused or stuck.
7. A forged proof that altered text parses to the published tree must fail when the kernel replays it.

Standard library only, plus `lean`, `leanchecker` and `rustc`. Work happens in a temporary folder.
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

from Delivery import MACROS  # stand-ins for async-trait and three attribute macros

ROOT = Path(__file__).resolve().parent.parent
CRATE = "candidate-pipeline/"
RUNNER = CRATE + "candidate_pipeline.rs"
MODULES = ["Bridge/Syntax", "Delivery", "StageProof/Syntax", "StageProof/Semantics", "StageProof/Source",
           "StageProof/Laws", "StageProof/Order", "StageProof/Parts", "StageProof/Fetch", "StageRunner"]
ITEMS = {  # Lean name: how the function starts
    "resultSizeFor": "fn result_size_for(", "finalize": "fn finalize(",
    "retainRetrieved": "fn retain_retrieved_candidates(", "executeStages": "async fn execute_stages(",
    "fetchCandidates": "async fn fetch_candidates(",
    "filter": "fn filter(", "filterPostSelection": "fn filter_post_selection(", "runFilters": "fn run_filters(",
    "score": "async fn score(", "select": "fn select(", "runSideEffects": "fn run_side_effects("}
# Text that must occur exactly once in the file.
AROUND = {
    RUNNER: [
        "use futures::future::join_all;\n", "use std::sync::Arc;\n", "use std::time::Instant;\n",
        "use crate::selector::SelectResult;\n", "use crate::side_effect::{SideEffect, SideEffectInput};\n",
        "use crate::pipeline_summary::{self, PipelineTrace, StageStats};\n",
        "pub trait PipelineQuery: Clone + Send + Sync + 'static {\n",
        "pub trait PipelineCandidate: Clone + Send + Sync + 'static {}\n",
        "    pub retrieved_candidates: Vec<C>,\n    pub filtered_candidates: Vec<C>,\n"
        "    pub selected_candidates: Vec<C>,\n    pub query: Arc<Q>,\n}\n",
        "    async fn hydrate_query(&self, query: Q) -> Q {\n",
        "    async fn hydrate_dependent_query(&self, query: Q) -> Q {\n",
        "use crate::source::Source;\n", "use tracing::{field::Empty, warn, Instrument, Span};\n",
        "    fn sources(&self) -> &[Box<dyn Source<Q, C>>];\n",
        "    async fn hydrate(&self, query: &Q, candidates: Vec<C>) -> Vec<C> {\n",
        "    async fn hydrate_post_selection(&self, query: &Q, candidates: Vec<C>) -> Vec<C> {\n",
        "    fn stat_result_size(&self, final_candidates: &[C]) {\n", "    fn name(&self) -> &'static str {\n",
        "    fn filters(&self) -> &[Box<dyn Filter<Q, C>>];\n", "    fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>];\n",
        "    fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>];\n",
        "    fn selector(&self) -> &dyn Selector<Q, C>;\n",
        "    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>>;\n",
        "    fn result_size(&self) -> usize;\n", "        self.execute_stages(query).await\n"],
    CRATE + "filter.rs": [
        "pub struct FilterResult<C> {\n    pub kept: Vec<C>,\n    pub removed: Vec<C>,\n}\n",
        "    fn enable(&self, _query: &Q) -> bool {\n",
        "    fn run(&self, query: &Q, candidates: Vec<C>, stage: PipelineStage) -> FilterResult<C> {\n"],
    CRATE + "scorer.rs": [
        "    fn enable(&self, _query: &Q) -> bool {\n",
        "    async fn run(\n        &self,\n        query: &Q,\n        candidates: &[C],\n        stage: PipelineStage,\n"
        "    ) -> Vec<Result<C, String>> {\n",
        "    fn update_all(&self, candidates: &mut [C], scored: Vec<Result<C, String>>) {\n"],
    CRATE + "selector.rs": [
        "pub struct SelectResult<C> {\n    pub selected: Vec<C>,\n    pub non_selected: Vec<C>,\n}\n",
        "    fn run(&self, query: &Q, candidates: Vec<C>, stage: PipelineStage) -> SelectResult<C> {\n"],
    CRATE + "source.rs": [
        "    fn enable(&self, _query: &Q) -> bool {\n",
        "    async fn run(&self, query: &Q, stage: PipelineStage) -> Result<Vec<C>, String> {\n"],
    CRATE + "side_effect.rs": [
        "    pub query: Arc<Q>,\n    pub selected_candidates: Vec<C>,\n    pub non_selected_candidates: Vec<C>,\n}\n",
        "    fn enable(&self, _query: Arc<Q>) -> bool {\n",
        "    async fn run(\n        &self,\n        input: Arc<SideEffectInput<Q, C>>,\n        _stage: PipelineStage,\n"
        "    ) -> Result<(), String> {\n"],
    CRATE + "pipeline_summary.rs": [
        "pub fn emit(pipeline: &str, start: Instant, result_size: usize) {\n",
        "    pub fn begin(stage: PipelineStage) -> Self {\n",
        "    pub fn record_components(&self, total: usize, enabled: usize) {\n",
        "    pub fn finish_with_size(self, size: usize) {\n",
        "    pub fn finish_filters(self, kept: usize, removed: usize) {\n"],
}
# No pipeline may define these. A pipeline may define `retain_retrieved_candidates`, `result_size_for` and
# `finalize`, which the theorems leave open. The check reports who does.
FIXED = """execute execute_traced execute_instrumented execute_stages hydrate_query hydrate_dependent_query fetch_candidates
hydrate hydrate_post_selection filter filter_post_selection run_filters score select run_side_effects stat_result_size
name""".split()
HOOKS = ["result_size_for", "finalize", "retain_retrieved_candidates"]
# What a pipeline can see of a request before its side effects are dispatched.
ASYNC = set("""hydrate_query hydrate_dependent_query fetch_candidates hydrate score scorer.run
hydrate_post_selection source.run""".split())
SYNC = set("""retain_retrieved_candidates filter select filter_post_selection result_size_for finalize stat_result_size name
run_side_effects filters post_selection_filters scorers selector side_effects filter.enable filter.run scorer.enable
selector.enable selector.run sources source.enable""".split())

FINALIZE = "        self.finalize(&hydrated_query, &mut final_candidates);\n"
CUT = "        let truncated_candidates = final_candidates.split_off(\n"
EMIT = "        pipeline_summary::emit(self.name(), start, final_candidates.len());\n"
# name: (function, [(old, new)])
EDITS = {
    "finalize before the size limit": ("executeStages", [(FINALIZE, ""), (CUT, FINALIZE + CUT)]),
    "finalize after the statistics": ("executeStages", [(FINALIZE, ""), (EMIT, EMIT + FINALIZE)]),
    "no bound on split_off": ("executeStages", [("\n                .min(final_candidates.len())", "")]),
    "cut candidates forgotten": ("executeStages", [("        non_selected_candidates.extend(truncated_candidates);\n", "")]),
    "late removals forgotten": (
        "executeStages", [("        filtered_candidates.extend(post_selection_filtered_candidates);\n", "")]),
    "side effects see no selection": (
        "executeStages", [("selected_candidates: final_candidates.clone()", "selected_candidates: Vec::new()")]),
    "side effects dispatched twice": (
        "executeStages", [("self.run_side_effects(input)", "self.run_side_effects(input.clone());\n        self.run_side_effects(input)")]),
    "retained list inverted": ("executeStages", [
        ("            hydrated_candidates.clone()\n", "            @\n"), ("            Vec::new()\n", "            hydrated_candidates.clone()\n"),
        ("            @\n", "            Vec::new()\n")]),
    "dependent query hydration skipped": (
        "executeStages", [("        let hydrated_query = self.hydrate_dependent_query(hydrated_query).await;\n", "")]),
    "scoring skipped": ("executeStages", [("self.score(&hydrated_query, kept_candidates).await", "kept_candidates")]),
    "late hydration skipped": ("executeStages", [
        ("self\n            .hydrate_post_selection(&hydrated_query, selected_candidates)\n            .await", "selected_candidates")]),
    "disabled sources run": ("fetchCandidates", [("all.iter().filter(|s| s.enable(query)).collect()", "all.iter().collect()")]),
    "first list forgotten": ("fetchCandidates", [
        ("let mut collected = sources.next().unwrap_or_default();", "sources.next(); let mut collected = Vec::new();")]),
    "only the first list": ("fetchCandidates", [("            collected.extend(candidates);\n", "")]),
    "lists in reverse order": ("fetchCandidates", [
        ("            collected.extend(candidates);\n",
         "            let mut batch = candidates;\n            batch.extend(collected);\n            collected = batch;\n")]),
    "sources not asked": ("fetchCandidates", [
        ("        collected\n    }", "        Vec::new()\n    }")]),
    "wrong filter list": ("filter", [("self.filters()", "self.post_selection_filters()")]),
    "removed candidates in reverse order": ("runFilters", [
        ("            all_removed.extend(result.removed);\n",
         "            let mut removed = result.removed;\n            removed.extend(all_removed);\n            all_removed = removed;\n")]),
    "disabled filters run": ("runFilters", [("filters.iter().filter(|f| f.enable(query)).collect()", "filters.iter().collect()")]),
    "scores not written back": ("score", [("            scorer.update_all(&mut candidates, scored);\n", "")]),
    "disabled selector drops all": ("select", [
        ("                selected: candidates,\n                non_selected: vec![],\n",
         "                selected: vec![],\n                non_selected: candidates,\n")]),
    "disabled side effects run": ("runSideEffects", [("\n                    .filter(|se| se.enable(input.query.clone()))", "")]),
    "late filters are the early ones": ("filterPostSelection", [("self.post_selection_filters()", "self.filters()")]),
}
# Text that Lean must not accept or must not misread. (function, old, new, what Lean must say.)
# `rustc` must reject what is called stuck. It accepts what is unsupported, which Lean refuses, and what has no
# meaning here, where Lean is stuck.
REFUSED = [
    ("executeStages", "self.fetch_candidates(&hydrated_query).await", "self.fetch_candidates(&hydrated_query)", "stuck"),
    ("executeStages", "self.score(&hydrated_query, kept_candidates).await", "self.score(&hydrated_query, kept_candidates)", "stuck"),
    ("executeStages", "            selected: selected_candidates,\n", "", "stuck"),
    ("executeStages", "let start = Instant::now();", "let start = Instant::now(); let join_all = start;", "same"),
    ("runFilters", "let enabled: Vec<_> = filters.iter().filter(|f| f.enable(query)).collect();",
     "let lazy = filters.iter().filter(|f| f.enable(query)); let enabled: Vec<_> = lazy.collect();", "refused"),
    ("runSideEffects", "                let _ = join_all(futures).await;",
     "                let other = 1; let _ = join_all(futures).await;", "refused"),
    ("runSideEffects", ".await", "", "unsupported"),  # valid Rust that runs nothing
    ("select", "if enabled {", "if enabled? {", "stuck"),
    # Rust alternates between the two closures. An evaluator that runs one after the other gets the calls wrong.
    ("runFilters", ".filter(|f| f.enable(query))", ".filter(|f| f.enable(query)).filter(|f| f.enable(query))", "unsupported"),
    # A closure that changes a variable.
    ("runFilters", "let enabled: Vec<_> = filters.iter().filter(|f| f.enable(query)).collect();",
     "let mut seen: Vec<C> = Vec::new(); let enabled: Vec<_> = filters.iter()"
     ".filter(|f| { seen.extend(candidates.clone()); f.enable(query) }).collect();", "unsupported"),
    # A stored iterator whose closure calls something.
    ("fetchCandidates", "!candidates.is_empty()", "!candidates.is_empty() && !self.name().is_empty()", "unsupported"),
    ("fetchCandidates", "join_all(source_futures).await", "join_all(source_futures)", "refused"),
    # Below zero, which panics or wraps.
    ("fetchCandidates", "total - collected.len()", "collected.len() - total", "no meaning"),
]


def fail(text):
    raise SystemExit(f"FAIL  {text}")


def read(path):
    """The exact text. `read_text` would hide a change of line endings."""
    return Path(path).read_bytes().decode()


def run(args, cwd, stdin=None, timeout=600, ok=True, **env):
    done = subprocess.run([str(a) for a in args], cwd=cwd, input=stdin, text=True, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env={**os.environ, **env})
    if ok and done.returncode:
        fail(f"{' '.join(map(str, args))[:200]}\n{done.stdout[-3000:]}")
    return done


# --- Source text ------------------------------------------------------------------

def cut(text, first):
    """One method of the trait, without its attributes."""
    hits = [m.start() for m in re.finditer("^    " + re.escape(first), text, re.M)]
    if len(hits) != 1:
        raise ValueError(f"{first!r} occurs {len(hits)} times")
    line = text[hits[0]:text.index("\n", hits[0])]
    return line if line.endswith("{}") else text[hits[0]:text.index("\n    }\n", hits[0]) + 6]


ENTRY = re.compile(r'^stage_item (\w+) r##"(.*?)"##$', re.M | re.S)


def compare(up, root):
    """Problems found when comparing the embedded text and its surroundings with upstream."""
    problems = []
    entries = ENTRY.findall(read(root / "StageProof/Source.lean"))
    if [n for n, _ in entries] != list(ITEMS):
        problems.append(f"Source.lean embeds {[n for n, _ in entries]}")
    text = read(up / RUNNER)
    for name, embedded in entries:
        try:
            if name in ITEMS and embedded != cut(text, ITEMS[name]):
                problems.append(f"{name} differs from upstream")
        except ValueError as e:
            problems.append(str(e))
    for path in [root / "StageRunner.lean", *sorted((root / "StageProof").glob("*.lean"))]:
        if path.name != "Source.lean" and re.search(r"^\s*(stage|rust|selector)_items? ", read(path), re.M):
            problems.append(f"{path.name} embeds text")
    for path, texts in AROUND.items():
        text = read(up / path).split("#[cfg(test)]")[0]
        problems += [f"{path}: {t.strip()[:60]!r} occurs {text.count(t)} times" for t in texts if text.count(t) != 1]
    return problems


def test_compare(up, tmp):
    """Every altered copy must be noticed. Returns how many there were."""
    root, src, count = tmp / "repo", tmp / "upstream", 0
    shutil.copytree(ROOT / "StageProof", root / "StageProof")
    shutil.copy(ROOT / "StageRunner.lean", root)
    (src / CRATE).mkdir(parents=True)
    for path in AROUND:
        shutil.copy(up / path, src / path)
    if problems := compare(src, root):
        fail("\n".join(problems))
    changes = [(root / "StageRunner.lean", "namespace StageRunner\n", 'namespace StageRunner\nstage_item f r##"fn f() {}"##\n')]
    text = read(up / RUNNER)
    for first in ITEMS.values():
        item = cut(text, first)
        at = next(i for i in range(len(item) // 2, len(item)) if item[i].isalpha())
        other = item[:at] + item[at].swapcase() + item[at + 1:]
        changes += [(root / "StageProof/Source.lean", item, other), (src / RUNNER, item, other)]
        if "\n" in item:
            changes.append((src / RUNNER, item, item.replace("\n", "\r\n")))
    for path, texts in AROUND.items():
        for t in texts:
            at = next(i for i, c in enumerate(t) if c.isalpha())
            changes.append((src / path, t, t[:at] + t[at].swapcase() + t[at + 1:]))
    for path, old, new in changes:
        before = path.read_bytes()
        if old == new or before.decode().count(old) != 1:
            fail(f"cannot alter {path.name}: {old[:60]!r}")
        path.write_bytes(before.decode().replace(old, new).encode())
        if not compare(src, root):
            fail(f"a change to {path.name} is not noticed: {old[:60]!r}")
        path.write_bytes(before)
        count += 1
    return count


def pipelines(up):
    """{pipeline: hooks it replaces}. Fails if one replaces a function that the theorems run or name."""
    found = {}
    for path in sorted(up.rglob("*.rs")):
        text = path.read_bytes().decode(errors="replace")
        for m in re.finditer(r"^impl\b[^{;]*\bCandidatePipeline<[^{;]*\bfor (\w+)[^{;]*\{\n(.*?)^\}", text, re.M | re.S):
            methods = re.findall(r"^    (?:async )?fn (\w+)", m[2], re.M)
            if bad := set(methods) & set(FIXED):
                fail(f"{path.relative_to(up)}: {m[1]} replaces {sorted(bad)}")
            found[m[1]] = [h for h in HOOKS if h in methods]
    if len(found) < 6:
        fail(f"only {len(found)} pipelines found")
    return found


# --- Requests -----------------------------------------------------------------------

def requests(count, seed):
    """mode, failing call (0 for none), panic or not, query, posts, salt, size, hook, and five component lists.

    The modes: 0 has its own stages, 1 runs the parsed ones except `fetch_candidates`, 2 runs that too, and in
    3 `join_all` also works from the last future to the first."""
    r = random.Random(seed)
    out = []
    for i in range(count):
        lists = [[r.randrange(1, 40) for _ in range(r.randrange(5))] for _ in range(5)]
        fail_at = r.randrange(1, 55) if r.random() < .55 else 0
        out.append([i % 4, fail_at, r.randrange(2), r.randrange(1000), r.choice([0, 1, 3, 6, 9]), r.randrange(100),
                    r.choice([0, 1, 2, 3, 5, 50]), r.randrange(3)] + [x for ks in lists for x in [len(ks), *ks]])
    # One request of each kind, failing at every call in turn.
    for mode in range(4):
        for how in (0, 1):
            for at in range([16, 60, 70, 70][mode]):
                out.append([mode, at, how, 6, 9, 1, 2, 1, 3, 2, 3, 5, 2, 1, 4, 3, 2, 4, 3, 2, 3, 5, 5, 6, 7, 5, 4, 3])
    return "".join(" ".join(str(int(x)) for x in c) + "\n" for c in out)


# --- Compiled Rust ------------------------------------------------------------------

STUBS = r'''
pub use macros::{async_trait, instrument, receive_stats, IntoStaticStr};
use std::{cell::RefCell, future::Future, pin::Pin, task::{Context, Poll, Waker}};
pub enum HistogramBuckets { Bucket0To50 }
pub struct Receiver;
impl Receiver {
    pub fn observe(&self, _: &str, _: &[(&'static str, &'static str)], _: f64, _: HistogramBuckets) {}
    pub fn incr(&self, _: &str, _: &[(&'static str, &'static str)], _: u64) {}
}
pub fn global_stats_receiver() -> Option<Receiver> { None }
pub fn with_scoped_metric_labels<F>(_: Vec<(String, String)>, f: F) -> F { f }
#[derive(Clone, Default)] pub struct Params;
pub struct Decider;
pub mod field { pub struct Empty; }
#[derive(Clone, Copy)] pub struct Level;
impl Level { pub const INFO: Level = Level; pub const DEBUG: Level = Level; }
#[macro_export] macro_rules! warn_ { ($($t:tt)*) => {{ }}; }
pub use warn_ as warn; pub use warn_ as info; pub use warn_ as error;
pub struct Span;
impl Span { pub fn current() -> Span { Span } pub fn record<T>(&self, _: &str, _: T) {} }
pub trait Instrument: Sized { fn instrument(self, _: Span) -> Self { self } }
impl<F: Future> Instrument for F {}
pub mod future { pub use super::join_all; }
pub struct JoinAll<F: Future>(Vec<(Option<Pin<Box<F>>>, Option<F::Output>)>);
impl<F: Future> Unpin for JoinAll<F> {}
/// Runs them one after the other, or from the last to the first. The results keep the order of the futures.
impl<F: Future> Future for JoinAll<F> { type Output = Vec<F::Output>;
    fn poll(self: Pin<&mut Self>, cx: &mut Context) -> Poll<Self::Output> { let me = self.get_mut();
        let n = me.0.len();
        for i in 0..n { let (f, out) = &mut me.0[if REVERSED.get() { n - 1 - i } else { i }];
            if let Some(g) = f { match g.as_mut().poll(cx) { Poll::Ready(x) => { *out = Some(x); *f = None; } _ => return Poll::Pending } } }
        Poll::Ready(me.0.drain(..).map(|(_, x)| x.unwrap()).collect()) } }
pub fn join_all<I: IntoIterator<Item: Future>>(i: I) -> JoinAll<I::Item> { JoinAll(i.into_iter().map(|f| (Some(Box::pin(f)), None)).collect()) }
/// Polls once. `None` if the future is still waiting, and it is then dropped.
pub fn once<T>(f: impl Future<Output = T>) -> Option<T> {
    match std::pin::pin!(f).as_mut().poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(x) => Some(x), _ => None } }
thread_local! { pub static SPAWNED: RefCell<Vec<Pin<Box<dyn Future<Output = ()> + Send>>>> = RefCell::new(vec![]);
    pub static REVERSED: std::cell::Cell<bool> = std::cell::Cell::new(false);
    pub static LOG: RefCell<Vec<String>> = RefCell::new(vec![]); }
/// Keeps the task for later, so a caller that waited for it would never return.
pub fn spawn<F: Future<Output = ()> + Send + 'static>(f: F) {
    LOG.with(|l| l.borrow_mut().push("spawn".into())); SPAWNED.with(|s| s.borrow_mut().push(Box::pin(f))); }
pub mod task { pub use super::JoinSet; }
pub struct JoinError;
impl JoinError { pub fn is_panic(&self) -> bool { false } pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { Box::new(()) } }
impl std::fmt::Display for JoinError { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { Ok(()) } }
/// Only `run_spawned_hydrators` uses this, and no pipeline here gets there.
pub struct JoinSet<T>(Option<T>);
impl<T> JoinSet<T> { pub fn new() -> Self { Self(None) } pub fn spawn(&mut self, _: impl Future<Output = T>) { unreachable!() }
    pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> { None } }
pub struct LocalKey<T: 'static>(pub &'static std::thread::LocalKey<RefCell<Option<T>>>);
impl<T> LocalKey<T> {
    pub fn try_with<R>(&'static self, f: impl FnOnce(&T) -> R) -> Result<R, ()> { self.0.with(|c| c.borrow().as_ref().map(f).ok_or(())) }
    pub fn with<R>(&'static self, f: impl FnOnce(&T) -> R) -> R { self.try_with(f).unwrap() }
    pub async fn scope<F: Future>(&'static self, _: T, f: F) -> F::Output { f.await } }
#[macro_export] macro_rules! task_local { ($(#[$m:meta])* static $n:ident: $t:ty;) => {
    static $n: tokio::LocalKey<$t> = { std::thread_local! { static CELL: std::cell::RefCell<Option<$t>> = const { std::cell::RefCell::new(None) }; } tokio::LocalKey(&CELL) }; }; }
pub fn current_deadline() -> Option<std::time::Instant> { None }
#[derive(Clone, Copy)] pub struct CallContext { pub deadline: Option<std::time::Instant> }
impl CallContext { pub fn scope<F>(self, f: F) -> F { f } }
'''
CRATES = "xai_stats_macro xai_stats_receiver xai_feature_switches xai_decider tracing futures tokio tonic xai_x_rpc strum".split()
# X's crate, a pipeline that logs its calls, and a loop over requests. `stub` is a macro, so that the three
# pipelines share everything except the stages that two of them replace.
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
use std::{cell::Cell, sync::Arc};
use tokio::{LOG, REVERSED, SPAWNED};
#[derive(Clone)] pub struct Q(u64, xai_feature_switches::Params);
impl PipelineQuery for Q { fn params(&self) -> &xai_feature_switches::Params { &self.1 } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
type C = u64;
thread_local! { static FAIL: Cell<(usize, bool)> = Cell::new((0, false)); }
fn show(cs: &[C]) -> String { format!("[{}]", cs.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(",")) }
/// Whether this call must never return. It panics here if it has to.
fn log(s: String) -> bool { let n = LOG.with(|l| { l.borrow_mut().push(s); l.borrow().len() }); let (at, never) = FAIL.get();
    if n != at { return false; } if never { return true; } panic!() }
/// The same for a call that is not async and therefore always panics.
fn sync(s: String) { if log(s) { panic!() } }
async fn wait(s: String) { if log(s) { std::future::pending::<()>().await } }
struct Comp(u64);
impl Filter<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("filter{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 0 }
    fn filter(&self, q: &Q, cs: Vec<C>) -> FilterResult<C> { sync(format!("filter{}.run {} {}", self.0, q.0, show(&cs)));
        FilterResult::partition(cs, |c| (c + self.0) % 4 != 1) } }
#[tonic::async_trait] impl Scorer<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("scorer{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 1 }
    async fn score(&self, q: &Q, cs: &[C]) -> Vec<Result<C, String>> { wait(format!("scorer{}.run {} {}", self.0, q.0, show(cs))).await;
        let mut out: Vec<_> = cs.iter().map(|c| if (c * self.0) % 5 == 0 { Err("no score".to_string()) } else { Ok((c * 2 + self.0) % 37) }).collect();
        if self.0 % 7 == 3 { out.push(Ok(1)) } out }
    fn update(&self, c: &mut C, s: C) { *c = (*c * 10 + s) % 41 } }
impl Selector<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("selector{}.enable {}", self.0, q.0)); (self.0 + q.0) % 4 != 0 }
    fn select(&self, q: &Q, mut cs: Vec<C>) -> SelectResult<C> { sync(format!("selector{}.run {} {}", self.0, q.0, show(&cs)));
        cs.reverse(); let non_selected = cs.split_off(((self.0 % 6) as usize).min(cs.len())); SelectResult { selected: cs, non_selected } }
    fn score(&self, _: &C) -> f64 { 0.0 } }
#[tonic::async_trait] impl Source<Q, C> for Comp {
    fn enable(&self, q: &Q) -> bool { sync(format!("source{}.enable {}", self.0, q.0)); (self.0 + q.0) % 3 != 2 }
    async fn source(&self, q: &Q) -> Result<Vec<C>, String> { wait(format!("source{}.run {}", self.0, q.0)).await;
        if self.0 % 5 == 0 { return Err("down".into()) } Ok((0..self.0 % 4).map(|i| (self.0 * 3 + i + q.0) % 29).collect()) } }
#[tonic::async_trait] impl SideEffect<Q, C> for Comp {
    fn enable(&self, q: Arc<Q>) -> bool { sync(format!("effect{}.enable {}", self.0, q.0)); (self.0 + q.0) % 2 == 1 }
    async fn side_effect(&self, i: Arc<SideEffectInput<Q, C>>) -> Result<(), String> {
        wait(format!("effect{}.run {}", self.0, input(&i))).await; Err("ignored".into()) } }
fn input(i: &SideEffectInput<Q, C>) -> String { format!("{} {} {}", i.query.0, show(&i.selected_candidates), show(&i.non_selected_candidates)) }
struct Data { n: u64, s: u64, size: usize, hook: u64, filters: Vec<Box<dyn Filter<Q, C>>>, post: Vec<Box<dyn Filter<Q, C>>>,
    scorers: Vec<Box<dyn Scorer<Q, C>>>, selector: Comp, effects: Arc<Vec<Box<dyn SideEffect<Q, C>>>>, sources: Vec<Box<dyn Source<Q, C>>> }
struct Linked(Data); struct Stages(Data); struct Sourced(Data);
macro_rules! pipeline { ($t:ident, $($own:tt)*) => { #[tonic::async_trait] impl CandidatePipeline<Q, C> for $t {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { unreachable!() }
    fn sources(&self) -> &[Box<dyn Source<Q, C>>] { sync("sources".into()); &self.0.sources }
    fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { unreachable!() }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { unreachable!() }
    fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { sync("filters".into()); &self.0.filters }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { sync("post_selection_filters".into()); &self.0.post }
    fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { sync("scorers".into()); &self.0.scorers }
    fn selector(&self) -> &dyn Selector<Q, C> { sync("selector".into()); &self.0.selector }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { sync("side_effects".into()); self.0.effects.clone() }
    fn result_size(&self) -> usize { unreachable!() }
    fn name(&self) -> &'static str { sync("name".into()); "toy" }
    fn stat_result_size(&self, cs: &[C]) { sync(format!("stat_result_size {}", show(cs))) }
    fn result_size_for(&self, q: &Q) -> usize { sync(format!("result_size_for {}", q.0)); self.0.size }
    fn retain_retrieved_candidates(&self, q: &Q) -> bool { sync(format!("retain_retrieved_candidates {}", q.0)); q.0 % 2 == 0 }
    fn finalize(&self, q: &Q, cs: &mut Vec<C>) { sync(format!("finalize {} {}", q.0, show(cs)));
        match self.0.hook { 1 => cs.push(99), 2 => cs.reverse(), _ => {} } }
    async fn hydrate_query(&self, q: Q) -> Q { wait(format!("hydrate_query {}", q.0)).await; Q(q.0 * 3 + 1, q.1) }
    async fn hydrate_dependent_query(&self, q: Q) -> Q { wait(format!("hydrate_dependent_query {}", q.0)).await; Q(q.0 + self.0.s, q.1) }
    async fn hydrate(&self, q: &Q, cs: Vec<C>) -> Vec<C> { wait(format!("hydrate {} {}", q.0, show(&cs))).await;
        cs.into_iter().map(|c| (c + q.0) % 29).collect() }
    async fn hydrate_post_selection(&self, q: &Q, cs: Vec<C>) -> Vec<C> { wait(format!("hydrate_post_selection {} {}", q.0, show(&cs))).await;
        cs.into_iter().map(|c| (c * 2 + q.0) % 31).collect() }
    $($own)* } } }
pipeline!(Sourced,);
pipeline!(Linked,
    async fn fetch_candidates(&self, q: &Q) -> Vec<C> { wait(format!("fetch_candidates {}", q.0)).await; self.0.fetch(q) });
impl Data { fn fetch(&self, q: &Q) -> Vec<C> { (0..self.n).map(|i| (q.0 * 7 + i * 5 + self.s) % 23).collect() } }
pipeline!(Stages,
    async fn fetch_candidates(&self, q: &Q) -> Vec<C> { wait(format!("fetch_candidates {}", q.0)).await; self.0.fetch(q) }
    fn filter(&self, q: &Q, cs: Vec<C>) -> (Vec<C>, Vec<C>) { sync(format!("filter {} {}", q.0, show(&cs))); cs.into_iter().partition(|c| c % 3 != 0) }
    fn filter_post_selection(&self, q: &Q, cs: Vec<C>) -> (Vec<C>, Vec<C>) { sync(format!("filter_post_selection {} {}", q.0, show(&cs)));
        cs.into_iter().partition(|c| c % 4 != 0) }
    async fn score(&self, q: &Q, cs: Vec<C>) -> Vec<C> { wait(format!("score {} {}", q.0, show(&cs))).await; cs.into_iter().rev().map(|c| c + 1).collect() }
    fn select(&self, q: &Q, mut cs: Vec<C>) -> SelectResult<C> { sync(format!("select {} {}", q.0, show(&cs)));
        let non_selected = cs.split_off(4.min(cs.len())); SelectResult { selected: cs, non_selected } }
    fn run_side_effects(&self, i: Arc<SideEffectInput<Q, C>>) { sync(format!("run_side_effects {}", input(&i))) });
fn log_from(n: usize) -> Vec<String> { LOG.with(|l| l.borrow()[n..].to_vec()) }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap(); let mut v = line.split(' ').map(|x| x.parse::<u64>().unwrap());
        let mut next = || v.next().unwrap();
        let (mode, at, never, q, n, s, size, hook) = (next(), next(), next(), next(), next(), next(), next(), next());
        let mut list = || { let k = next(); (0..k).map(|_| next()).collect::<Vec<u64>>() };
        let (f, p, c, e, o) = (list(), list(), list(), list(), list());
        let data = Data { n, s, size: size as usize, hook, filters: f.into_iter().map(|k| Box::new(Comp(k)) as _).collect(),
            post: p.into_iter().map(|k| Box::new(Comp(k)) as _).collect(), scorers: c.into_iter().map(|k| Box::new(Comp(k)) as _).collect(),
            selector: Comp(s), effects: Arc::new(e.into_iter().map(|k| Box::new(Comp(k)) as _).collect()),
            sources: o.into_iter().map(|k| Box::new(Comp(k)) as _).collect() };
        LOG.with(|l| l.borrow_mut().clear()); SPAWNED.with(|s| s.borrow_mut().clear()); FAIL.set((at as usize, never == 1)); REVERSED.set(mode == 3);
        let q = Q(q, Default::default());
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| if mode >= 2 { let p = Sourced(data); tokio::once(p.execute_stages(q)) }
            else if mode == 1 { let p = Linked(data); tokio::once(p.execute_stages(q)) } else { let p = Stages(data); tokio::once(p.execute_stages(q)) }));
        let mut out = match r { Err(_) => "panic".to_string(), Ok(None) => "never".to_string(),
            Ok(Some(r)) => format!("ok {} {} {} {}", r.query.0, show(&r.retrieved_candidates), show(&r.filtered_candidates), show(&r.selected_candidates)) };
        out += &format!(" | {}", log_from(0).join("; "));
        FAIL.set((0, false));
        for task in SPAWNED.take() { let from = LOG.with(|l| l.borrow().len()); tokio::once(task).unwrap();
            let (on, mut ran): (Vec<_>, Vec<_>) = log_from(from).into_iter().partition(|s| s.contains(".enable"));
            ran.sort(); out += &format!(" | {} | {}", on.join("; "), ran.join("; ")); }
        println!("{out}");
    }
}
'''


def build_stubs(tmp):
    base = tmp / "stubs"
    base.mkdir()
    (base / "macros.rs").write_text(MACROS)
    (base / "stubs.rs").write_text(STUBS)
    rustc = ["rustc", "--edition", "2024", "-A", "warnings"]
    run([*rustc, "--crate-type", "proc-macro", "macros.rs"], base)
    macros = next(p for p in base.iterdir() if p.name.startswith("libmacros") and p.suffix in (".so", ".dylib"))
    run([*rustc, "--crate-type", "rlib", "--extern", f"macros={macros}", "stubs.rs"], base)
    return base


def build(up, base, out, text, ok=True):
    """Compile X's crate with this text of candidate_pipeline.rs. The other files are read from upstream."""
    out.mkdir()
    runner = out / "candidate_pipeline.rs"
    if text is None:
        runner = up / RUNNER
    else:
        runner.write_bytes(text.encode())
    (out / "main.rs").write_text(MAIN.replace("@RUNNER@", runner.as_posix()).replace("@UP@", (up / CRATE).as_posix() + "/"))
    externs = [x for c in CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]
    done = run(["rustc", "--edition", "2024", "-A", "warnings", "-L", base, *externs, "main.rs"], out, ok=ok)
    return out / "main", done


def edited(text, edits):
    for old, new in edits:
        if text.count(old) != 1:
            fail(f"cannot edit: {old!r} occurs {text.count(old)} times")
        text = text.replace(old, new)
    return text


# --- Lean ---------------------------------------------------------------------------

AUDIT = """import StageRunner
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (c, i) in env.constants.toList do
    let some m := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[m.toNat]!
    unless (`StageProof).isPrefixOf m || m == `StageRunner do continue
    if i matches .axiomInfo _ then throwError "{c} is an axiom"
    unless i matches .thmInfo _ do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{c} uses {a}"
  logInfo m!"theorems {n}"
"""
DRIVER = r"""import StageRunner
open StageProof StageRunner
abbrev Ev := Event Nat Nat Nat
abbrev Mm := M Nat Nat Nat

def showCs (cs : List Nat) : String := "[" ++ ",".intercalate (cs.map toString) ++ "]"
def kindName : Kind → String | .filter => "filter" | .scorer => "scorer" | .selector => "selector" | .effect => "effect" | .source => "source"
def showArg : Val Nat Nat Nat → List String
  | .query q | .arc (.query q) => [toString q]
  | .cands cs => [showCs cs]
  | .arc (.struct _ fs) => fs.map fun | (_, .cands cs) => showCs cs | (_, .arc (.query q)) => toString q | _ => "?"
  | _ => []
/-- What the compiled pipeline can see of a call. It does not see the statistics, `run_filters`, `update_all` or,
when they are linked, the calls of the parsed functions. -/
def visible (mode : Nat) (e : Ev) : Option String :=
  let args := " ".intercalate (e.args.flatMap showArg)
  let line := fun n => some (if args = "" then n else n ++ " " ++ args)
  match e.who with
  | .self =>
    if e.name = "run_filters" ∨ mode > 1 ∧ e.name = "fetch_candidates" ∨ mode > 0 ∧ e.name ∈ ["filter", "filter_post_selection", "score", "select", "run_side_effects"]
    then none else line e.name
  | .comp k n => if e.name = "update_all" then none else line s!"{kindName k}{n}.{e.name}"
  | .unit => if e.name = "tokio::spawn" then some "spawn" else none
  | _ => none

structure Case where
  mode : Nat
  failAt : Nat
  never : Bool
  q : Nat
  n : Nat
  s : Nat
  size : Nat
  hook : Nat
  filters : List Nat
  post : List Nat
  scorers : List Nat
  effects : List Nat
  sources : List Nat

/-- Answer a call, or fail if it is the one that has to. The history shows which call this is. -/
def Case.answer {α : Type} (c : Case) (async : Bool) (a : α) : Mm α := fun h =>
  if (h.getLast?.bind (visible c.mode)).isSome ∧ (h.filterMap (visible c.mode)).length = c.failAt then
    if async && c.never then .never [] else .panic []
  else .ok a []

def Case.leaves (c : Case) : Leaves Nat Nat Nat where
  hydrateQuery q := c.answer true (q * 3 + 1)
  hydrateDependentQuery q := c.answer true (q + c.s)
  fetchCandidates q := c.answer true ((List.range c.n).map fun i => (q * 7 + i * 5 + c.s) % 23)
  hydrate q cs := c.answer true (cs.map fun x => (x + q) % 29)
  hydratePost q cs := c.answer true (cs.map fun x => (x * 2 + q) % 31)
  retain q := c.answer false (q % 2 == 0)
  resultSize _ := c.answer false c.size
  finalize _ cs := c.answer false (if c.hook = 1 then cs ++ [99] else if c.hook = 2 then cs.reverse else cs)
  filters := c.answer false c.filters
  postFilters := c.answer false c.post
  scorers := c.answer false c.scorers
  selector := c.answer false c.s
  effects := c.answer false c.effects
  filterOn k q := c.answer false ((k + q) % 3 != 0)
  filterRun k _ cs _ := c.answer false (cs.partition fun x => (x + k) % 4 != 1)
  scorerOn k q := c.answer false ((k + q) % 3 != 1)
  scorerRun k _ cs := c.answer true <| Delivery.checkedLen
    (cs.map (fun x => if x * k % 5 = 0 then none else some ((x * 2 + k) % 37)) ++ if k % 7 = 3 then [some 1] else []) cs.length
  scorerApply _ cs rs := pure (Delivery.updateAll (fun x r => (x * 10 + r) % 41) cs rs)
  selectorOn k q := c.answer false ((k + q) % 4 != 0)
  selectorRun k _ cs := c.answer false (cs.reverse.splitAt (k % 6))
  effectOn k q := c.answer false ((k + q) % 2 == 1)
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := c.answer false ()

def Case.fetches (c : Case) : Fetches Nat Nat Nat where
  sources := c.answer false c.sources
  sourceOn k q := c.answer false ((k + q) % 3 != 2)
  join := inTurn (fun v => match v with
    | .fut (.comp .source k) n [.query q, t] => call ⟨.comp .source k, n, [.query q, t]⟩ <| c.answer true <|
      if k % 5 = 0 then none else some ((List.range (k % 4)).map fun i => (k * 3 + i + q) % 29)
    | _ => stuck) (c.mode == 3)

/-- The stages of the first pipeline, which has its own. -/
def Case.stages (c : Case) : World Nat Nat Nat := fun e => match e with
  | ⟨.self, "filter", [.query _, .cands cs]⟩ => gives PairV (c.answer false (cs.partition (· % 3 != 0)))
  | ⟨.self, "filter_post_selection", [.query _, .cands cs]⟩ => gives PairV (c.answer false (cs.partition (· % 4 != 0)))
  | ⟨.self, "score", [.query _, .cands cs]⟩ => gives .cands (c.answer true (cs.reverse.map (· + 1)))
  | ⟨.self, "select", [.query _, .cands cs]⟩ => gives SelectV (c.answer false (cs.splitAt 4))
  | ⟨.self, "run_side_effects", [_]⟩ => gone (c.answer false ())
  | e => c.leaves.world e

abbrev Program := List (String × Bridge.Rs)
def published : Program := [("executeStages", Src.executeStages), ("fetchCandidates", Src.fetchCandidates), ("filter", Src.filter),
  ("filterPostSelection", Src.filterPostSelection), ("runFilters", Src.runFilters), ("score", Src.score),
  ("select", Src.select), ("runSideEffects", Src.runSideEffects)]
def Program.fn (p : Program) (n : String) : Bridge.Rs := (p.lookup n).getD .nil

/-- `Leaves.linked` with other text. -/
def Program.linked (p : Program) (L : Leaves Nat Nat Nat) : World Nat Nat Nat :=
  let base := link "run_filters" (p.fn "runFilters") L.world L.world
  link "filter" (p.fn "filter") base <| link "filter_post_selection" (p.fn "filterPostSelection") base <|
  link "score" (p.fn "score") base <| link "select" (p.fn "select") base <|
  link "run_side_effects" (p.fn "runSideEffects") base L.world

/-- `Leaves.withSources` with other text. -/
def Program.withSources (p : Program) (L : Leaves Nat Nat Nat) (F : Fetches Nat Nat Nat) : World Nat Nat Nat :=
  link "fetch_candidates" (p.fn "fetchCandidates") (F.world L.telemetry) (p.linked L)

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
      | .list fs => fs.filterMap fun | .fut w n as => visible 1 ⟨w, n, as⟩ | _ => some "?"
      | _ => ["?"]
    s!" | {"; ".intercalate (t.filterMap (visible 1))} | {"; ".intercalate (started.foldr insertSorted [])}"
  | _ => " | stuck"

def Case.show (c : Case) (p : Option Program) : String :=
  -- Without a program this is the very term that the theorems are about.
  let world := fun (c : Case) => match c.mode, p with
    | 0, _ => c.stages
    | 1, none => c.leaves.linked
    | 1, some p => p.linked c.leaves
    | _, none => c.leaves.withSources c.fetches
    | _, some p => p.withSources c.leaves c.fetches
  let main := match p with | none => Src.executeStages | some p => p.fn "executeStages"
  let calls := fun (t : Trace Nat Nat Nat) =>
    let tasks := t.flatMap fun e => if e.name = "tokio::spawn" then e.args else []
    " | " ++ "; ".intercalate (t.filterMap (visible c.mode))
      ++ String.join (tasks.map (showTask (world { c with failAt := 0 }) t))
  match run (world c) main [.self, .query c.q] [] with
  | .ok (v, _) t => showResult v ++ calls t
  | .panic t => "panic" ++ calls t
  | .never t => "never" ++ calls t
  | .stuck => "stuck"

def readList : List Nat → List Nat × List Nat
  | n :: r => (r.take n, r.drop n)
  | [] => ([], [])

def readCase (line : String) : Case :=
  match (line.splitOn " ").map (·.toNat!) with
  | l :: a :: v :: q :: n :: s :: z :: k :: r =>
    let (f, r) := readList r
    let (p, r) := readList r
    let (c, r) := readList r
    let (e, r) := readList r
    let (o, _) := readList r
    ⟨l, a, v == 1, q, n, s, z, k, f, p, c, e, o⟩
  | _ => ⟨0, 0, false, 0, 0, 0, 0, 0, [], [], [], [], []⟩

/-- Arguments: a file with requests, then programs as `name` and a file with the edited function. -/
partial def go (cases : List Case) : List String → IO Unit
  | f :: path :: r => do
    match parseItem (← IO.FS.readFile path) with
    | none => IO.println "refused"
    | some t => cases.forM fun c => IO.println (c.show (some ((f, t) :: published)))
    IO.println "end"
    go cases r
  | _ => pure ()

def main (args : List String) : IO Unit := do
  let path :: rest := args | return
  let text ← IO.FS.readFile path
  let cases := ((text.splitOn "\n").filter (· ≠ "")).map readCase
  if rest.isEmpty then cases.forM fun c => IO.println (c.show none) else go cases rest
"""


# A proof that goes around the kernel, once about altered text and once about the real one.
FORGED = '''import StageProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text.src : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) (mkConst ``StageProof.Src.fetchCandidates)
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl {
    name := `Forged.text.parses, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``StageProof.parseItem) (mkConst ``text.src)) some'
    value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
'''


def replay_forged(lib, text):
    """The kernel must reject the proof about altered text, and accept the same proof about the real text."""
    for name, body, ok in [("ForgedReal", text, True), ("ForgedOther", text.replace("s.enable(query)", "!s.enable(query)"), False)]:
        (lib / f"{name}.lean").write_text(FORGED.replace("@TEXT@", 'r##"' + body + '"##'))
        run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], lib, LEAN_PATH=lib)
        done = run(["leanchecker", name], lib, ok=False, LEAN_PATH=lib)
        if (done.returncode == 0) != ok or not ok and "Forged.text.parses" not in done.stdout:
            fail(f"kernel replay of {name}: exit {done.returncode}\n{done.stdout[-2000:]}")


def build_lean(tmp):
    """Compile the modules. Returns the folder."""
    lib = tmp / "lean"
    for name in MODULES:
        (lib / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / f"{name}.lean", lib / f"{name}.lean")

    def lean(name):
        run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], lib, LEAN_PATH=lib)

    with ThreadPoolExecutor(2) as pool:  # Neither of the first two needs the other, and so on.
        for step in [MODULES[:2], [MODULES[2]], MODULES[3:5], *[[m] for m in MODULES[5:]]]:
            list(pool.map(lean, step))
    (lib / "Audit.lean").write_text(AUDIT)
    (lib / "Driver.lean").write_text(DRIVER)
    return lib


def lean_run(lib, *args):
    return run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=lib).stdout.splitlines()


def agree(what, cases, rust, lean):
    if not len(cases) == len(rust) == len(lean):
        fail(f"{what}: {len(cases)} requests, {len(rust)} from Rust, {len(lean)} from Lean\n{lean[-1:]}")
    for case, a, b in zip(cases, rust, lean):
        if a != b:
            fail(f"{what}: Rust and Lean differ\n  request {case}\n  rust {a}\n  lean {b}")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    text = read(up / RUNNER)
    with TemporaryDirectory(prefix="stage-runner-") as folder:
        tmp = Path(folder)
        if problems := compare(up, ROOT):
            fail("\n".join(problems))
        print(f"ok    {len(ITEMS)} functions equal upstream, {test_compare(up, tmp)} altered copies noticed")
        hooks = pipelines(up)
        print(f"ok    {len(hooks)} pipelines, none replaces a parsed stage. Hooks replaced: "
              + ", ".join(f"{p} {' '.join(h)}" for p, h in hooks.items() if h))

        programs = tmp / "programs"
        programs.mkdir()
        original = {name: cut(text, first) for name, first in ITEMS.items()}
        texts = {}
        for i, (name, (item, edits)) in enumerate(EDITS.items()):
            new = edited(original[item], edits)
            (programs / f"{i}").write_bytes(new.encode())
            texts[name] = (item, programs / f"{i}", text.replace(original[item], new))
        with ThreadPoolExecutor(3) as pool:
            lib = pool.submit(build_lean, tmp)
            base = build_stubs(tmp)
            builds = {name: pool.submit(build, up, base, tmp / f"rust{i}", t)
                      for i, (name, t) in enumerate([("published", None)] + [(n, t[2]) for n, t in texts.items()])}
            rejected = {(f, a, want): pool.submit(build, up, base, tmp / f"bad{i}",
                                                  text.replace(original[f], original[f].replace(a, b)), False)
                        for i, (f, a, b, want) in enumerate(REFUSED) if want != "same" and want != "refused"}
            binaries = {name: b.result()[0] for name, b in builds.items()}
            for (f, a, want), b in rejected.items():
                if (b.result()[1].returncode == 0) == (want == "stuck"):
                    fail(f"rustc decides otherwise about {f} without {a!r}")
            lib = lib.result()

        audit = run(["lean", "Audit.lean"], lib, LEAN_PATH=lib).stdout
        count = re.search(r"theorems (\d+)", audit)
        if not count:
            fail(audit)
        print(f"ok    {count[1]} theorems, counting those that Lean generates, use standard axioms only")

        many, few = requests(3000, 706805), requests(150, 1)
        (tmp / "many").write_text(many)
        (tmp / "few").write_text(few)
        cases = many.splitlines()
        rust = run([binaries["published"]], tmp, many).stdout.splitlines()
        half = list(texts.values())

        def group(k):
            """Every third edited program, in one Lean process."""
            return lean_run(lib, tmp / "few", *[x for item, path, _ in half[k::3] for x in (item, path)])

        bad = programs / "bad"
        bad.mkdir()
        for i, (f, a, b, _) in enumerate(REFUSED):
            if original[f].count(a) != 1:
                fail(f"cannot edit {f}: {a!r}")
            (bad / f"{i}").write_bytes(original[f].replace(a, b).encode())
        (tmp / "one").write_text("2 0 0 6 9 1 2 1 3 2 3 5 2 1 4 3 2 4 3 2 3 5 5 6 7 5 4 1\n")
        with ThreadPoolExecutor(3) as pool:
            plain = pool.submit(lean_run, lib, tmp / "many")
            groups = [pool.submit(group, k) for k in range(3)]
            refused = pool.submit(lean_run, lib, tmp / "one", *[x for i, r in enumerate(REFUSED) for x in (r[0], bad / f"{i}")])
            forged = pool.submit(replay_forged, lib, original["fetchCandidates"])
            forged.result()
            plain, groups, refused = plain.result(), [g.result() for g in groups], refused.result()

        agree("published", cases, rust, plain)
        kinds = {k: sum(r.startswith(k) for r in rust) for k in ("ok", "panic", "never")}
        failed = {how: {re.sub(r"\d+\.", ".", r.split(" | ")[1].split("; ")[-1].split(" ")[0]) for r in rust if r.startswith(how)}
                  for how in ("panic", "never")}
        if failed != {"panic": ASYNC | SYNC, "never": ASYNC}:
            fail(f"the requests miss a failing call: {failed}")
        if any("spawn" in r for r in rust if not r.startswith("ok")):
            fail("a failed request dispatched side effects")
        print(f"ok    {len(rust)} requests agree: {kinds['ok']} finished, {kinds['panic']} panicked, {kinds['never']} never "
              f"returned. All {len(ASYNC | SYNC)} visible calls failed at least once")

        cases, before = few.splitlines(), run([binaries["published"]], tmp, few).stdout.splitlines()
        for k, lines in enumerate(groups):
            for name in list(texts)[k::3]:
                end = lines.index("end")
                mine, lines = lines[:end], lines[end + 1:]
                rust = run([binaries[name]], tmp, few).stdout.splitlines()
                agree(name, cases, rust, mine)
                if rust == before:
                    fail(f"{name}: the edit changes nothing")
        print(f"ok    {len(texts)} edited runners change compiled Rust, and Lean agrees with each on {len(cases)} requests")

        one = run([binaries["published"]], tmp, (tmp / "one").read_text()).stdout.splitlines()[0]
        found = [x for x in refused if x != "end"]
        for (f, a, _, want), got in zip(REFUSED, found, strict=True):
            want = {"same": one, "unsupported": "refused", "no meaning": "stuck"}.get(want, want)
            if want != got and not (want == "stuck" and got.endswith("| stuck")):
                fail(f"{f} without {a!r}: expected {want}, got {got[:300]}")
        print(f"ok    {len(REFUSED)} misleading texts: refused, stuck, or read as Rust does")
        print("ok    kernel replay rejects a forged proof about altered text, and accepts the same proof about the real one")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
