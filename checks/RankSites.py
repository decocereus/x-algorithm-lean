#!/usr/bin/env python3
"""Compare the calls of the five stages in compiled Rust with the log of RankSitesProof.

    python3 -B checks/RankSites.py UPSTREAM_ROOT [--built DIR]
    python3 -B checks/RankSites.py UPSTREAM_ROOT --rust-only

Needs rustc on PATH, and without --rust-only also lean and leanchecker. The harness is the one of checks/RankReplyPath.py.
DIR is a folder with compiled modules of this repository. With it only RankSites and RankSitesProof are compiled here.

1. Four texts of `rank` are compiled: the pinned one, the two swaps of RankOrderProof/Edited.lean, and `again` of RankSitesProof/Edited.lean,
   which calls the value model once more and throws the value away. The edits are read from the Lean files.
2. Each text is compiled twice. In one build the first statement of each stage writes an entry: the name of the stage, whether it runs in the
   blocking task, and the scores it got, or for the value model whether it is wanted. `rank` itself gets no statement in either build. Entries are
   written only during one call of `rank`, so the other calls of the harness do not count.
3. Both builds must give the same rows, errors and panics, except where the check itself makes a stage panic that is entered. There the build without
   the statements must give rows. Without the statements there is no entry.
4. The entries must be in the order that `expected` says. It is written by hand from the inputs of a case. A stage that is switched off is entered
   and hands on its scores as they were. `again` must have the results of the pinned text, and one entry more on the path without DPP.
   On some requests the pinned code panics before any stage, while it resolves the parameters. They are for rustc only: in Lean this step cannot panic.
5. Without --rust-only: Lean evaluates the same four texts on the same requests. The result and the entries of `runLog` must be those of rustc, in the
   same order and with the same scores. Lean gets no result of `rank`, no entry and nothing from `expected`.
   It does get what the bodies of three stages do to many lists of scores, and what debias prepares. Both are outside of the parsed text.

This is agreement on samples. It proves nothing about other requests, and it closes no target. notes/RankSitesRust.md has the stand-ins and limits.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple
import os
import random
import re
import sys
import time

sys.dont_write_bytecode = True
import RankReplyPath as R
import Scoring as S
import ScoringInputs as I

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261225
OWN = ["RankSites"] + ["RankSitesProof." + p.stem for p in sorted((ROOT / "RankSitesProof").glob("*.lean"))]
need, patched = R.need, R.patched
MODEL, DEMOTE, DEDUP, CRITIC, DPP = STAGES = ["value_model::compute", "negativity_demotion::apply", "content_dedup::apply", "critic::apply", "dpp_model::rank_with_memo"]
SWAPPED = [MODEL, DEMOTE, CRITIC, DEDUP]
# The stages of each text without and with DPP, by hand. Only the Rust side is compared with this.
ORDER = {"rank": (STAGES[:4], STAGES), "plainSwapped": (SWAPPED, STAGES), "dppSwapped": (STAGES[:4], [*SWAPPED, DPP]), "again": ([*STAGES[:4], MODEL], STAGES)}
EDITED = {"RankOrderProof/Edited.lean": ["plainSwapped", "dppSwapped"], "RankSitesProof/Edited.lean": ["again"]}
NONE = "none"  # No stage is made to panic.


def edited_texts(rank):
    """The four texts of `rank`. The edits come from the Lean files, and the runner checks that Lean has the same texts."""
    out = {"rank": rank}
    for path, names in EDITED.items():
        text = (ROOT / path).read_text()
        found = re.findall(r'^edited_rank (\w+) of ReplyPathProof\.Src\.rank, "([^"\\]*)" => "([^"\\]*)"', text, re.M)
        need([f[0] for f in found] == names and len(re.findall(r"^edited_rank ", text, re.M)) == len(names), f"{path} has other edits")
        out.update({name: patched(rank, (old, new)) for name, old, new in found})
    need(list(out) == list(ORDER), "a text has no expected order")
    return out


# ---------------------------------------------------------------- Rust

# An entry is written only between `start` and `stop`. `halt` is a stage that is made to panic when it is entered.
TRACE = """
pub mod trace { use std::sync::Mutex;
  pub enum Got { Wanted(bool), Scores(Vec<Option<f64>>) }
  pub struct Entry { pub stage: &'static str, pub task: bool, pub got: Got }
  struct State { on: bool, halt: String, seen: Vec<Entry> }
  static STATE: Mutex<State> = Mutex::new(State { on: false, halt: String::new(), seen: Vec::new() });
  pub fn start(halt: &str) { let mut s = STATE.lock().unwrap(); s.on = true; s.halt = halt.to_string(); s.seen.clear(); }
  pub fn stop() -> Vec<Entry> { let mut s = STATE.lock().unwrap(); s.on = false; std::mem::take(&mut s.seen) }
  pub fn enter(stage: &'static str, got: Got) {
    let mut s = STATE.lock().unwrap();
    if !s.on { return; }
    s.seen.push(Entry { stage, task: tokio::task::INSIDE.get(), got });
    let halts = s.halt == stage;
    drop(s);
    if halts { panic!("made to panic") } } }
"""
# The end of `case` in RankReplyPath.CASE, from the parameters on. Columns: the result of `rank`, what the evaluator needs for the parts outside of the
# parsed text, three switches as Rust sees them, and the entries.
TAIL = """
  let _: usize = permits;
  if apart { if let Some(v) = req.viewer.as_mut() { v.user_id = 0; } }
  let p = quiet(|| scoring::probe_params(&req, config.as_deref())).flatten();
  let used = dpp.is_some() && scoring::probe_enabled(&req, p.as_ref());
  vm_ranker::trace::start(halt);
  let whole = guard(|| match finish(scoring::rank(req.clone(), RankContext { dpp: dpp.clone(), debias: debias.clone(), config: config.clone() })) { Ok(r) => r.show(), Err(_) => "err".into() });
  let seen = vm_ranker::trace::stop();
  let rules = config.as_deref().map(|c| c.author_rules());
  let re = quiet(|| p.as_ref().and_then(|p| m::probe::recentered(&req, p, rules, &debias))).flatten();
  let wants = req.compute_value_model || p.as_ref().is_some_and(|p| p.get(ps::ComputeValueModel));
  let stages: Vec<String> = [wants, !wants].iter().map(|&w| quiet(|| {
    let vm = m::compute(&req, p.as_ref(), rules, w, &debias);
    let s = scoring::probe_served(&req, vm.as_ref());
    scoring::probe_stages(&req, p.as_ref(), s).iter().map(|k| k.iter().map(|(a, b)| format!("{} {}", a.show(), b.show())).fold(k.len().to_string(), |x, y| x + " " + &y)).collect::<Vec<_>>().join(" ")
  }).unwrap_or("0 0 0".into())).collect();
  let seen: Vec<String> = seen.iter().map(|e| e.show()).collect();
  format!("{}\\t{} {}\\t{} {} {}\\t{}", whole, re.show(), stages.join(" "), used.show(), p.is_some().show(), wants.show(), seen.join(" ; "))
}
fn quiet<X>(f: impl FnOnce() -> X) -> Option<X> { catch_unwind(AssertUnwindSafe(f)).ok() }
impl Show for vm_ranker::trace::Entry { fn show(&self) -> String {
  let got = match &self.got { vm_ranker::trace::Got::Wanted(w) => w.show(), vm_ranker::trace::Got::Scores(s) => s.show() };
  format!("{} {} {}", self.stage, if self.task { "task" } else { "plain" }, got) } }
impl Show for String { fn show(&self) -> String { self.clone() } }
"""


def driver():
    """The driver of RankReplyPath up to the inputs of a case, with two inputs more, and then `TAIL`."""
    at = "  let p = scoring::probe_params("
    need(R.CASE.count(at) == 1, "the driver of RankReplyPath has another form")
    return patched(R.CASE[:R.CASE.index(at)], ("  let debias = DebiasModels {", "  let halt = t.s(); let apart = t.b();\n  let debias = DebiasModels {")) + TAIL


def entering(stage, got):
    return f'    crate::trace::enter("{stage}", crate::trace::Got::{got});\n'


def instrumented(files):
    """The four pinned files of the stages with one statement more at the start of each stage. `mod.rs`, which has `rank`, stays as it is."""
    apply = "pub(crate) fn apply(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) {\n"
    out, wanted = dict(files), "    if !compute_value_model {\n"
    out[I.VALUE_MODEL] = patched(files[I.VALUE_MODEL], (") -> Option<ValueModelOutput> {\n" + wanted, ") -> Option<ValueModelOutput> {\n" + entering(MODEL, "Wanted(compute_value_model)") + wanted))
    for path, stage in ((R.DEMOTE, DEMOTE), (R.DEDUP, DEDUP), (R.CRITIC, CRITIC)):
        out[path] = patched(files[path], (apply, apply + entering(stage, "Scores(scores.to_vec())")))
    need([p for p in files if files[p] != out[p]] == [p for p in files if p in (I.VALUE_MODEL, R.DEMOTE, R.DEDUP, R.CRITIC)], "another file was changed")
    return out


@contextmanager
def harness(**texts):
    """RankReplyPath builds its programs from these texts. They are put back afterwards."""
    old = {k: getattr(R, k) for k in texts}
    try:
        for k, v in texts.items():
            setattr(R, k, v)
        yield
    finally:
        for k, v in old.items():
            setattr(R, k, v)


def programs(tmp, files, items, texts):
    """Both builds of each text: {(text, traced): binary}."""
    head = "_: &mut EmbeddingMemo) -> Vec<f64> {\n"
    dpp = patched(R.DPP_STAND_IN, (head, head + entering(DPP, "Scores(scores.to_vec())")))
    tokio = patched(R.TOKIO, ("pub static DROPPED: Cell<bool> = Cell::new(false);", "pub static DROPPED: Cell<bool> = Cell::new(false); pub static INSIDE: Cell<bool> = Cell::new(false);"),
                    ('    catch_unwind(AssertUnwindSafe(f)).map_err(|_| "panicked".into()) }',
                     '    INSIDE.set(true); let out: Result<T, String> = catch_unwind(AssertUnwindSafe(f)).map_err(|_| "panicked".into()); INSIDE.set(false); out }'))
    out, traced = {}, instrumented(files)
    with harness(TOKIO=tokio, LIB=R.LIB + TRACE, CASE=driver()):
        libs = R.base_program(tmp, files)
        for name, text in texts.items():
            edit = None if name == "rank" else (R.MOD, texts["rank"], text)
            out[name, False] = R.program(tmp, libs, files, items, name, edit)
            with harness(DPP_STAND_IN=dpp):
                out[name, True] = R.program(tmp, libs, traced, items, f"{name}-traced", edit)
    return out


# ---------------------------------------------------------------- Lean

# After the reader of a case in the runner of RankReplyPath.
RUNNER = r'''  let C := ReplyPathProof.rankCtx G O
  -- A stage that the case makes panic. With `none` these are the functions of the theorems.
  let C := { C with fns := C.fns.map fun f => (f.1, if f.1 == halt then (fun _ => .panic : ScoringInputs.Fn Float) else f.2) }
  let given := [q.enc, v.enc (ReplyPathProof.debiasV A)]
  return reply (ReplyPathProof.callFn C "Self" ranker given) ++ " | " ++ entries (RankSitesProof.runLog C ranker given)

def runLine (ranker : Rs) (line : String) : String :=
  let (out, rest) := (whole ranker).run ((line.splitOn " ").filter (· != ""))
  if rest.isEmpty then out else "leftover input"

/-- The texts of the theorems, each with the Rust that it was parsed from. -/
def texts : List (String × String × Rs) := [
  ("rank", ReplyPathProof.Src.rank.src, ReplyPathProof.Src.rank),
  ("plainSwapped", RankOrderProof.Edited.plainSwapped.src, RankOrderProof.Edited.plainSwapped),
  ("dppSwapped", RankOrderProof.Edited.dppSwapped.src, RankOrderProof.Edited.dppSwapped),
  ("again", RankSitesProof.Edited.again.src, RankSitesProof.Edited.again)]

/-- For each name the cases in `name.txt`. The text that rustc compiled is in `name.rs`, and must be the one of the theorems. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  for a in args do
    let some (_, src, ranker) := texts.find? (·.1 == a) | throw (.userError s!"{a}: no such text")
    let compiled ← IO.FS.readFile s!"{a}.rs"
    if compiled != src then throw (.userError s!"{a}: rustc compiled another text")
    for l in (← IO.FS.readFile s!"{a}.txt").splitOn "\n" |>.filter (· != "") do stdout.putStrLn (runLine ranker l)
    stdout.putStrLn "end"
'''
ENTRIES = r'''/-- The calls of the stages in a log, written like the entries of the compiled Rust. -/
def entries (l : List (RankSitesProof.Entry Float)) : String :=
  " ; ".intercalate ((l.filter fun e => RankSitesProof.stages.contains e.site.name).map fun e =>
    let place := match e.site.within with
      | [] => "plain"
      | [.yes, .task] => "task"
      | _ => "another place"
    let got := match e.args with
      | [_, _, _, .bool w, _] => show' (.bool w)
      | [_, s, _, _, _] => show' s
      | [_, _, s] => show' s
      | _ => "other arguments"
    " ".intercalate [e.site.name, place, got])

'''
SORT = '''  let sort ← do match ← tok with
    | "panic" => pure none
    | n => do
      let mut l := []
      for _ in [0:n.toNat!] do l := (← nat) :: l
      pure (some l.reverse)
'''


def runner(files):
    """The runner of RankReplyPath up to the inputs of a case. It evaluates a text of the theorems and prints its log."""
    text, end = R.runner(files), "  -- The end of the DPP model."
    need(text.count(end) == 1, "the runner of RankReplyPath has another form")
    recorded = "  -- From rustc: what debias prepares"
    # A warning would be printed among the results. After the cut two inputs are read and not used. The last one read here is for rustc: Lean has no `user_id`.
    return patched(text[:text.index(end)], ("import RankReplyPath\n", "import RankReplyPath\nimport RankSites\n"),
                   ("let alone ← vec num", "let _alone ← vec num"),
                   ("let made ← opt (do return", "let _made ← opt (do return"),
                   ("def whole (J : Items) : R String := do\n", ENTRIES + "def whole (ranker : Rs) : R String := do\n"),
                   (recorded, "  let halt ← tok; let _ ← flag\n" + recorded), (SORT, "  let sort : Option (List Nat) := none\n")) + RUNNER


AUDIT = I.AUDIT.replace("import ScoringInputs", "import RankSites").replace("`ScoringInputs)", "`RankSites)").replace("`ScoringInputProof)", "`RankSitesProof)")


def lean_modules():
    """Every module that RankSites needs, in an order in which they compile."""
    texts, order = {}, []

    def visit(name):
        path = ROOT / (name.replace(".", "/") + ".lean")
        if name in texts or not path.is_file():
            return
        texts[name] = path.read_text()
        for d in re.findall(r"^(?:public )?import (\S+)", texts[name], re.M):
            visit(d)
        order.append(name)
    visit("RankSites")
    for name in OWN:
        need(name in texts, f"{name} is not imported")
        code = re.sub(r'/-.*?-/|--[^\n]*|r##".*?"##', "", texts[name], flags=re.S)
        need(not re.search(I.FORBIDDEN, code), f"{name} uses a construct this check forbids")
    return [(n, texts[n]) for n in order]


def build_lean(lean, env, modules, built, job):
    """One module after the other. Those of `built` are taken from there if they are not of this proof."""
    count = 0
    for name, text in modules:
        if job.done():
            job.result()  # Rust has failed or is ready.
        path = lean / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if built and name not in OWN:
            ready = built / (name.replace(".", "/") + ".olean")
            need(ready.is_file(), f"{built} has no {name}")
            path.with_suffix(".olean").symlink_to(ready.resolve())
            continue
        path.write_text(text)
        S.run(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path], lean, env)
        count += 1
    (lean / "Audit.lean").write_text(AUDIT)
    n = re.search(r"AXIOMS (\d+)", S.run(["lean", "Audit.lean"], lean, env))
    need(n and int(n.group(1)) > 0, "the axiom audit saw no theorem")
    print(f"proofs: {count} modules compiled, {len(modules) - count} taken as they were. The {n.group(1)} theorems of RankSites use only the standard axioms", flush=True)


# ---------------------------------------------------------------- cases

class Case(NamedTuple):
    line: str
    used: bool             # The request goes through DPP.
    off: tuple = ()        # Stages that are switched off.
    panics: bool = False   # The stand-in for DPP panics.
    dropped: bool = False  # The runtime gives up the task.
    overflow: bool = False  # The value model overflows and panics, in the pinned code.
    halt: str = NONE       # This check makes the stage panic when it is entered.
    config: bool = True    # The server has a config.
    early: bool = False    # The pinned code overflows and panics while it resolves the parameters, before any stage. Not for Lean.


ON = {"ComputeValueModel": True, "DppEnabled": True, "TopicDppEnabled": True, "NegativityDemotionEnabled": True, "NegativityDemotionRepostLikeRatio": 0.001, "NegativityDemotionMinLikes": 1,
      "NegativityDemotionRequireBoth": False, "ContentDedupEnabled": True, "CriticWeight": 0.5, "CriticPoolTopK": 10}
OFF = {DEMOTE: {"NegativityDemotionEnabled": False}, DEDUP: {"ContentDedupEnabled": False}, CRITIC: {"CriticWeight": 0.0}}


class Gen(R.Gen):
    """Requests of RankReplyPath, with the switches set that decide which stages run."""

    def __init__(self, files):
        super().__init__(files)
        self.r, self.out, self.topic, self.overflow = random.Random(SEED), [], None, False

    def flag(self, p=0.5):
        # `case` asks twice with its argument `fails`: whether DPP panics, and whether the task is dropped.
        return str(int(p.pop(0))) if isinstance(p, list) else super().flag(p)

    def request(self, n, wild, cached=0.0, top=None, clean=False):
        out = super().request(n, wild, cached, top, clean)
        at = 4 if out[1] == "+" else 3  # viewer, its time or none, following, topic
        if self.overflow:  # The age of the account does not fit into an i64. `add` says where that is noticed.
            out[:at], at = [str(I.FIRST + 5), "+", str(-2 ** 63), out[at - 1]], 4
        if self.topic is not None:
            out[at] = str(int(self.topic))
        return out

    def add(self, n, config, dpp, used, off=(), topic=None, overflow=False, early=False, panics=False, dropped=False, halt=NONE, **force):
        # `resolve_params` takes the age of `viewer.user_id`, and the value model that of `viewer_id`. With one id for both, the first one panics.
        # With `overflow` the driver sets `user_id` to 0, which has no age, so that the value model is reached.
        self.topic, self.overflow, lost = topic, overflow or early, [panics, dropped]
        force = {**ON, **{k: v for s in off for k, v in OFF[s].items()}, **force}
        line = self.case(n, config, dpp, fails=lost, force=force)
        need(not lost, "the generator of RankReplyPath has another form")
        self.out.append(Case(f"{line} {halt} {int(overflow)}", used, tuple(off) if config else tuple(OFF), panics, dropped, overflow, halt, config, early))

    def cases(self):
        both = (False, True)
        for dpp, model, n in product(both, both, (5, 14)):  # Each set of stages that are off.
            for chosen in product(both, repeat=3):
                self.add(n, True, dpp, dpp, off=[s for s, x in zip(OFF, chosen) if x], ComputeValueModel=model)
        for _ in range(3):  # What sends a request around DPP, or not.
            self.add(9, True, True, False, DppEnabled=False)
            self.add(9, True, True, False, topic=True, TopicDppEnabled=False)
            self.add(9, True, True, True, topic=True)
            self.add(9, True, True, True, topic=False, TopicDppEnabled=False)
        for dpp in both:
            for _ in range(4):  # A server without a config.
                self.add(9, False, dpp, dpp)
            for n in (0, 1, 32):
                self.add(n, True, dpp, dpp)
            for lost in ({"panics": True}, {"dropped": True}, {"panics": True, "dropped": True}):  # Without DPP these change nothing.
                for _ in range(2):
                    self.add(5, True, dpp, dpp, **lost)
            for n in (1, 5, 14):
                self.add(n, True, dpp, dpp, topic=False, overflow=True)
            for stage in STAGES:
                for n in (5, 14):
                    self.add(n, True, dpp, dpp, halt=stage)
        for dpp in both:
            for n in (1, 5, 14):
                self.add(n, True, dpp, dpp, topic=False, early=True)
        return self.out


def expected(case, text):
    """The stages that must be entered, and the kind of result. By hand, from the inputs. Lean never gets this."""
    if case.early:  # Before the task, so this is no error on the path with DPP either.
        return [], "panic"
    if case.used and case.dropped:
        return [], "err"
    order = ORDER[text][case.used]
    ends = [i for i, s in enumerate(order) if s == case.halt or s == DPP and case.panics or s == MODEL and case.overflow]
    return (order[:ends[0] + 1], "err" if case.used else "panic") if ends else (order, "rows")


# ---------------------------------------------------------------- comparison

def names(trace):
    return [e.split(" ", 1)[0] for e in trace]


def in_entry(entry):
    """The scores in an entry, with 0.0 for a post without one, as `rank` fills them in at the end."""
    t = iter(entry.split(" ")[3:])
    return [next(t) if x == "+" else "0" for x in t]


def in_rows(result):
    """The scores in the rows that `rank` returns."""
    t, out = iter(result.split(" ")), []
    for _ in range(int(next(t))):
        next(t)  # the post
        out.append(next(t))
        if next(t) == "+":  # the weighted score
            next(t)
        for _ in range(3 * int(next(t))):  # the reported heads
            next(t)
    need(next(t, None) is None, "a result has another form")
    return out


def check_rust(cases, runs):
    """`runs` has rows of result, record, switches and entries for each text and build. Returns the traced ones."""
    for name in ORDER:
        for case, bare, seen in zip(cases, runs[name, False], runs[name, True]):
            where = f"{name}: {case._replace(line=case.line[:300])}"
            need(bare[3] == [], f"{where}\nthere is an entry without the statements")
            need(bare[1:3] == seen[1:3], f"{where}\nthe statements change what the harness records")
            order, kind = expected(case, name)
            # Only where the check makes a stage panic that is entered may the results differ. Without the statements there must be rows then.
            need(bare[0] not in ("err", "panic") if case.halt in order else bare[0] == seen[0], f"{where}\nthe statements change the result\n{bare[0][:600]}\n{seen[0][:600]}")
            need(names(seen[3]) == order, f"{where}\nexpected {order}\nrustc {names(seen[3])}")
            need((seen[0] if seen[0] in ("err", "panic") else "rows") == kind, f"{where}\nexpected {kind}, got {seen[0][:300]}")
            need(all(e.split(" ")[1] == ("task" if case.used else "plain") for e in seen[3]), f"{where}\na stage ran in another place")
            need(seen[2].split(" ")[0] == str(int(case.used)), f"{where}\nthe request takes the other path")
            need(seen[2].split(" ")[1] == str(int(case.config and not case.early)), f"{where}\nthe parameters are there or not, against the inputs")
            need(all(e.split(" ")[2:] == [seen[2].split(" ")[2]] for e in seen[3] if names([e]) == [MODEL]), f"{where}\nthe value model got another switch")
    traced = {name: runs[name, True] for name in ORDER}
    halted = {sum(c.halt in expected(c, name)[0] for c in cases) for name in ORDER}
    print(f"rust: {len(ORDER)} texts, {len(cases)} requests each. With and without the statements the results are the same. "
          f"Left out of that in each text: {' or '.join(map(str, sorted(halted)))} requests where the check makes a stage panic. Without the statements they give rows", flush=True)
    print(f"early: on {sum(c.early for c in cases)} of the requests rustc panics while it resolves the parameters, and enters no stage", flush=True)

    # Switched off, a stage hands on what it got. Switched on, count how often it changes something.
    quiet, acts = dict.fromkeys(OFF, 0), dict.fromkeys(OFF, 0)
    for case, row in zip(cases, traced["rank"]):
        steps = [(names([a])[0], a.split(" ", 2)[2] == b.split(" ", 2)[2]) for a, b in zip(row[3][1:], row[3][2:])]
        if row[0] not in ("err", "panic") and not case.used:  # No entry follows the critic without DPP. The rows have its scores.
            need(names(row[3])[-1] == CRITIC, "the critic is not the last stage without DPP")
            steps.append((CRITIC, in_entry(row[3][-1]) == in_rows(row[0])))
        for stage, same in steps:
            need(same or stage not in case.off, f"{stage} is switched off and changes a score")
            quiet[stage], acts[stage] = quiet[stage] + (stage in case.off), acts[stage] + (not same)
    need(all(quiet.values()) and all(acts.values()), f"a stage was never switched off, or never changed a score: {quiet} {acts}")
    result = lambda c, r: r[0] if r[0] in ("err", "panic") else "rows"
    seen = {f"{'DPP' if used else 'plain'} {what}": sum(f(c, r) for c, r in zip(cases, traced["rank"]) if c.used == used and not c.early) for used in (False, True) for what, f in {
        "with rows": lambda c, r: result(c, r) == "rows", "with a panic": lambda c, r: result(c, r) != "rows", "panic of the pinned code": lambda c, r: c.overflow,
        "without a config": lambda c, r: not c.config, "value model wanted": lambda c, r: r[2].split(" ")[2] == "1", "not wanted": lambda c, r: r[2].split(" ")[2] == "0"}.items()}
    seen["dropped tasks"] = sum(c.used and c.dropped for c in cases)
    need(all(seen.values()), f"a path was not taken: {seen}")
    print(f"paths: {seen}", flush=True)
    print(f"switches: entered while switched off, with the scores handed on as they were: {quiet}. Scores changed by a stage: {acts}", flush=True)

    # The edits.
    for name in list(ORDER)[1:]:
        moved = [i for i, (a, b) in enumerate(zip(traced["rank"], traced[name])) if a[3] != b[3]]
        other = sum(a[0] != b[0] for a, b in zip(traced["rank"], traced[name]))
        path = name == "dppSwapped"
        need(moved and all(cases[i].used == path for i in moved), f"{name}: no trace changes, or one on the other path")
        need(all(a[0] == b[0] for c, a, b in zip(cases, traced["rank"], traced[name]) if c.used != path), f"{name}: a result changes on the other path")
        print(f"{name}: {len(moved)} traces change, all {'with' if path else 'without'} DPP, and {other} results", flush=True)
        if name == "again":
            need(other == 0, "the extra call changes a result")
            need(all(traced[name][i][3] == [*traced["rank"][i][3], traced["rank"][i][3][0]] for i in moved), "the extra call is not the only change")
            i = next(i for i in moved if cases[i].halt == NONE and traced["rank"][i][0] not in ("err", "panic", "0"))
            print(f"  request {i} has the same rows in both: {traced[name][i][0][:120]}..\n  pinned  {names(traced['rank'][i][3])}\n  again   {names(traced[name][i][3])}", flush=True)
    return traced


def check_lean(lean, env, cases, texts, traced):
    # What `RankingConfig::resolve` returns is an input of the model, so it cannot panic there. Lean would enter the value model on these requests.
    traced = {name: [r for c, r in zip(cases, rows) if not c.early] for name, rows in traced.items()}
    print(f"lean: {sum(c.early for c in cases)} requests are not compared, because rustc panics there while it resolves the parameters. The model has no such panic", flush=True)
    cases = [c for c in cases if not c.early]
    for name, text in texts.items():
        (lean / f"{name}.rs").write_text(text)
        (lean / f"{name}.txt").write_text("".join(f"{c.line} {r[1]}\n" for c, r in zip(cases, traced[name])))
    blocks = S.run(["lean", "--run", "Runner.lean", *texts], lean, {**env, "LEAN_NUM_THREADS": "1"}).split("end\n")
    need(len(blocks) == len(texts) + 1, "a run is missing")
    squeeze = lambda l: " ".join(l.split())
    for name, block in zip(texts, blocks):
        want = [squeeze(f"{r[0]} | {' ; '.join(r[3])}") for r in traced[name]]
        I.compare(want, [squeeze(l) for l in block.splitlines()], [c.line for c in cases], name)
    print(f"lean: runLog has the entries of rustc, in order and with their scores, and the result is the same. {len(texts)} texts, "
          f"{len(cases)} requests each, {sum(len(r[3]) for rows in traced.values() for r in rows)} entries", flush=True)


def main():
    parser = ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("upstream", type=Path, help="the pinned source of xai-org/x-algorithm")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--built", type=Path, help="folder with compiled modules of this repository")
    mode.add_argument("--rust-only", action="store_true", help="compare the Rust builds with each other, without Lean")
    args = parser.parse_args()
    start = time.time()
    files, items = R.load(args.upstream), R.embedded()
    R.check_source(files, items)
    texts, cases = edited_texts(items["rank"][1]), Gen(files).cases()
    modules = [] if args.rust_only else lean_modules()
    with TemporaryDirectory() as folder:
        tmp = Path(folder).resolve()

        def rust():
            (tmp / "cases.txt").write_text("".join(c.line + "\n" for c in cases))
            runs = {}
            for key, binary in programs(tmp, files, items, texts).items():
                rows = [l.split("\t") for l in S.run([binary, tmp / "cases.txt"], tmp).splitlines()]
                need(len(rows) == len(cases) and all(len(r) == 4 for r in rows), f"{key}: the Rust program did not finish a case: {[c for c, r in zip(cases, rows) if len(r) != 4][:1]}")
                runs[key] = [[*r[:3], r[3].split(" ; ") if r[3] else []] for r in rows]
            return check_rust(cases, runs)

        if args.rust_only:
            rust()
            print("lean: not run, because of --rust-only. Nothing was compared with RankSitesProof", flush=True)
        else:
            lean = tmp / "lean"
            lean.mkdir()
            env = {**os.environ, "LEAN_NUM_THREADS": "2", "LEAN_PATH": str(lean)}
            with ThreadPoolExecutor(1) as pool:
                job = pool.submit(rust)
                build_lean(lean, env, modules, args.built, job)
                traced = job.result()
            (lean / "Runner.lean").write_text(runner(files))
            check_lean(lean, env, cases, texts, traced)
            for name in OWN:
                S.run(["leanchecker", name], lean, env)
            print(f"kernel: leanchecker replayed the {len(OWN)} modules of this proof", flush=True)
    print(f"done in {time.time() - start:.0f}s")


if __name__ == "__main__":
    main()
