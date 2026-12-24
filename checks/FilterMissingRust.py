#!/usr/bin/env python3
"""Run posts with missing data through X's compiled filters and through Lean.

    python3 -B checks/FilterMissingRust.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

Visibility. A post enters `VFCandidateHydrator` (For You) or `VFFollowingCandidateHydrator` (Following)
with an old action and an old flag, and then goes through `VFFilter` and `AncillaryVFFilter`.
1. All combinations of: feed, answer for the post (failed, no entry, seven actions), old action (none or
   seven), old flag (none, false, true), network (yes, no, missing), and quoted post (none, failed,
   allowed, dropped).
2. Random pages with a scripted client, where the two safety levels can answer differently.
3. Random pages with X's own `XaiVfClient`, where whole RPCs fail.
Three things must agree with the compiled Rust: the parsed text of the hydrators and filters
("visibility text", needs no module of FilterMissingProof), and the slots and the decision that the
theorems of FilterMissingProof/Lookup.lean are about ("visibility statements"). For 1 there is also an
expectation written in this file.

Six more filters, one part for each module of FilterMissingProof. Posts with and without the fields that
the filter reads. The compiled filter, its parsed text, and the condition in its theorem must agree.

Controls. Edited copies of the Rust are compiled as well. Each edit is about missing data. It must change
the result, and only for the posts that it is about.

The parts are independent. If one fails, the others still run and are printed, and the exit code is 1.

Stand-ins replace what X does not publish. They come from checks/VisibilityFlow.py and checks/Filters.py.
notes/FilterMissingRust.md lists them, and says what is not compared.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Filters as filters
import TimelineRules as timeline
import VisibilityFlow as flow
from TimelineRules import need, run

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261224
SCRIPTED, RPC = 900, 1500
FRAMEWORK = "candidate-pipeline/hydrator.rs"
DIGESTS = flow.DIGESTS | filters.DIGESTS | {
    FRAMEWORK: "5eef7ea22d1c1a48a6818213663dca0d459064a1b3104762cb91b5da76331b2f"}
FOR_YOU = "home-mixer/candidate_hydrators/vf_candidate_hydrator.rs"
FOLLOWING = "home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs"
FILTER = "home-mixer/filters/"


def between(text, start, end):
    """The part of a fixture from `start` up to `end`. Each must be there once."""
    need(text.count(start) == 1 and text.count(end) == 1, f"a fixture no longer has one {start!r} and one {end!r}")
    need(text.index(start) < text.index(end), f"{start!r} is after {end!r} in a fixture")
    return text[text.index(start):text.index(end)]


def replaced(text, old, new):
    need(text.count(old) == 1, f"{text.count(old)} copies of {old!r}")
    return text.replace(old, new)


# --- Visibility: cases --------------------------------------------------------------

ACTIONS = ["NotEvaluated", "Allow", "Drop", "Interstitial", "Downrank", "Tombstone", "Avoid"]
DROPS = {"NotEvaluated", "Drop", "Tombstone"}
FLAGS = [None, False, True]
FAILED, ABSENT = 0, 1  # Codes of an answer. Code 2 + k is an answer with action k.
QUOTED = {None: None, "failed": FAILED, "allowed": 2 + 1, "dropped": 2 + 2}


def post(id, net=0, up=(), dead=(), quoted=0, reposted=0, act=0, why=0, flag=0):
    """`act` is 0 for no action, or 1 + k. `flag` counts in FLAGS."""
    return [id, net, len(up), *up, len(dead), *dead, quoted, reposted, act, why, flag]


def grid():
    """[(case, input line)] for post 1, which may quote post 2."""
    out = []
    for feed, own, act, flag, net, quoted in product((1, 2), range(9), range(8), range(3), range(3), QUOTED):
        answers = [x for level in (1, 2) for i, code in ((1, own), (2, QUOTED[quoted])) if code is not None for x in (level, i, code)]
        line = [feed, 0, 0, len(answers) // 3, *answers, 1, *post(1, net, quoted=2 if quoted else 0, act=act, why=int(act > 0), flag=flag)]
        case = {"feed": feed, "own": own, "act": ACTIONS[act - 1] if act else None, "flag": FLAGS[flag], "x": quoted == "dropped"}
        out.append((case, line))
    return out


def after(c):
    """The action and the flag after the lookup, from reading the Rust. Not taken from Lean."""
    if c["own"] == FAILED:
        return c["act"], c["flag"]
    return (None if c["own"] == ABSENT else ACTIONS[c["own"] - 2]), c["x"]


def kept(act, flag):
    return act not in DROPS and flag is not True


def compact(act, flag):
    data = {"Drop": "Drop(DropReason)"}
    return f"{'None' if act is None else f'Some({data.get(act, act)})'}:{'None' if flag is None else f'Some({str(flag).lower()})'}:{str(kept(act, flag)).lower()}"


def pages():
    """Small IDs, so that a page names one post in several roles. [(old values, input line)]"""
    r = random.Random(SEED)
    out = []
    for n in range(SCRIPTED + RPC):
        rpc = n >= SCRIPTED
        ids = range(1, 10 if rpc else 7)
        answers = [] if rpc else [x for level in (1, 2) for i in ids for x in (level, i, r.choice([FAILED] * 4 + [ABSENT] * 2 + [*range(2, 9)]))]
        size = r.randint(1, 8)
        posts, old = [], []
        for _ in range(size):
            up = [r.choice(ids) for _ in range(r.choice([0, 0, 1, 2]))]
            dead = [i for i in up if r.random() < .3]
            act, flag = r.choice([0, 0, *range(1, 8)]), r.choice([0, 1, 1, 2])
            posts += post(r.choice(ids), r.randrange(3), up, dead, r.choice([0, 0, r.choice(ids)]), r.choice([0, 0, r.choice(ids)]), act, r.randrange(2), flag)
            old.append((ACTIONS[act - 1] if act else None, FLAGS[flag]))
        out.append(((1 + n % 2, rpc, old), [1 + n % 2, int(rpc), r.randrange(10**6), len(answers) // 3, *answers, size, *posts]))
    return out


# --- Visibility: Rust ---------------------------------------------------------------

# What each edit is, the file, the text, its replacement, and the cases of the grid that it must change.
moved = lambda c: (c["act"], c["flag"]) != (None, c["x"])  # The old values are not what an absent entry leaves.
EDITS = [
    ("For You takes a failed lookup for an absent entry", FOR_YOU, "Some(Err(err)) => Err(err.to_string()),", "Some(Err(_)) if false => Err(String::new()),",
     lambda c: c["feed"] == 1 and c["own"] == FAILED and moved(c)),
    ("Following takes a failed lookup for an absent entry", FOLLOWING, "if let Some(Err(_)) = primary_result {", "if false {",
     lambda c: c["feed"] == 2 and c["own"] == FAILED and moved(c)),
    ("For You takes an absent entry for a failed lookup", FOR_YOU, "                _ => Ok(PostCandidate {\n",
     "                None => Err(\"absent\".to_string()),\n                _ => Ok(PostCandidate {\n",
     lambda c: c["feed"] == 1 and c["own"] == ABSENT and moved(c)),
    ("Following takes an absent entry for a failed lookup", FOLLOWING, "if let Some(Err(_)) = primary_result {", "if !matches!(primary_result, Some(Ok(_))) {",
     lambda c: c["feed"] == 2 and c["own"] == ABSENT and moved(c)),
    ("For You does not write the flag", FOR_YOU, "        candidate.drop_ancillary_posts = hydrated.drop_ancillary_posts;\n", "",
     lambda c: c["feed"] == 1 and c["own"] != FAILED and c["flag"] is not c["x"]),
    ("VFFilter drops a post without an action", FILTER + "vf_filter.rs", "is_some_and(should_drop_action)", "is_none_or(should_drop_action)",
     lambda c: after(c)[0] is None and after(c)[1] is not True),
    ("VFFilter keeps NotEvaluated", FILTER + "vf_filter.rs", "Action::Drop(_) | Action::Tombstone | Action::NotEvaluated => true,",
     "Action::Drop(_) | Action::Tombstone => true,\n        Action::NotEvaluated => false,",
     lambda c: after(c)[0] == "NotEvaluated" and after(c)[1] is not True),
    ("AncillaryVFFilter drops a post without a flag", FILTER + "ancillary_vf_filter.rs", "unwrap_or(false)", "unwrap_or(true)",
     lambda c: after(c)[1] is None and after(c)[0] not in DROPS),
]

FLOW_MAIN = r"""
use std::{cell::RefCell, collections::HashMap, io::Read, pin::Pin, rc::Rc, sync::Arc};
use xai_visibility_filtering::{models::*, vf_client::*};
use xai_visibility_filtering_proto as vf_pb;
use models::{candidate::PostCandidate, query::*};
use xai_candidate_pipeline::{filter::Filter, hydrator::*};
use xai_twittercontext_proto::TwitterContextViewer;

type Answers = HashMap<u64, anyhow::Result<TweetVisibility>>;
fn action(n: u64) -> Action {
    match n { 0 => Action::NotEvaluated, 1 => Action::Allow, 2 => Action::Drop(DropReason {}), 3 => Action::Interstitial,
        4 => Action::Downrank, 5 => Action::Tombstone, _ => Action::Avoid }
}
/// Answers by level and post. A post without a line gets no entry.
struct Script(HashMap<(u64, u64), u64>);
impl VfClient for Script {
    fn get_result(&self, ids: Vec<u64>, level: SafetyLevel, _: u64, _: Option<TwitterContextViewer>) -> Pin<Box<dyn Future<Output = Answers> + '_>> {
        let l = match level { SafetyLevel::TimelineHome => 1, SafetyLevel::TimelineHomeRecommendations => 2, _ => panic!("another level") };
        let mut out: Answers = HashMap::new();
        for i in ids {
            match self.0.get(&(l, i)).copied().unwrap_or(1) {
                0 => { out.insert(i, Err(anyhow::Error("down".into()))); }
                1 => {}
                n => { out.insert(i, Ok(TweetVisibility { action: action(n - 2), reason: (i % 2 == 1).then_some(FilteredReason::ContainNsfwMedia) })); }
            }
        }
        Box::pin(std::future::ready(out))
    }
}
struct Never;
impl VfClient for Never {
    fn get_result(&self, _: Vec<u64>, _: SafetyLevel, _: u64, _: Option<TwitterContextViewer>) -> Pin<Box<dyn Future<Output = Answers> + '_>> {
        panic!("the Strato client was asked")
    }
}
/// Both filters, in the order of both pipelines: what is left, and what each removed.
fn late(q: &ScoredPostsQuery, cs: Vec<PostCandidate>) -> (Vec<PostCandidate>, Vec<PostCandidate>) {
    let a = filters::vf_filter::VFFilter.filter(q, cs);
    let b = filters::ancillary_vf_filter::AncillaryVFFilter.filter(q, a.kept);
    (b.kept, a.removed.into_iter().chain(b.removed).collect())
}
@SHOW@
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    for line in text.lines() {
        let mut i = In(line.split(' ').map(|t| t.parse().unwrap()).collect::<Vec<u64>>().into_iter());
        let (feed, rpc, seed, n) = (i.n(), i.n() == 1, i.n(), i.n());
        let answers: HashMap<(u64, u64), u64> = (0..n).map(|_| { let key = (i.n(), i.n()); (key, i.n()) }).collect();
        let n = i.n();
        let mut cs: Vec<PostCandidate> = (0..n).map(|_| PostCandidate {
            tweet_id: i.n(), in_network: [Some(false), Some(true), None][i.n() as usize], ancestors: i.list(), tombstone_ancestor_ids: i.list(),
            quoted_tweet_id: i.opt(), retweeted_tweet_id: i.opt(), visibility_action: i.opt().map(|n| action(n - 1)),
            visibility_reason: i.opt().map(|_| FilteredReason::ContainNsfwMedia), drop_ancillary_posts: [None, Some(false), Some(true)][i.n() as usize] }).collect();
        let q = ScoredPostsQuery { user_id: 9, params: Params };
        let xai = || XaiVfClient { client: vf_pb::Service { seed, calls: Rc::new(RefCell::new(Default::default())) }, config: client_rpc::CallConfig };
        if rpc {
            // X's client has an entry for every post that it is asked for, also after a failed RPC.
            let ids: Vec<u64> = cs.iter().map(|c| c.tweet_id).collect();
            let all = block_on(xai().get_result(ids.clone(), SafetyLevel::TimelineHome, 9, None));
            assert!(ids.iter().all(|i| all.contains_key(i)), "no entry for a post");
        }
        let client: Arc<dyn VfClient + Send + Sync> = if rpc { Arc::new(xai()) } else { Arc::new(Script(answers)) };
        let failed: Vec<bool> = if feed == 1 {
            let hy = block_on(candidate_hydrators::vf_candidate_hydrator::VFCandidateHydrator::new(Arc::new(Never), client));
            let out = block_on(hy.hydrate(&q, &cs));
            let failed = out.iter().map(|o| o.is_err()).collect();
            hy.update_all(&mut cs, out);
            failed
        } else {
            let hy = candidate_hydrators::vf_following_candidate_hydrator::VFFollowingCandidateHydrator::new(Arc::new(Never), client);
            let out = block_on(hy.fetch(&q, &cs)).unwrap();
            let failed = out.iter().map(|o| o.is_none()).collect();
            hy.apply(&q, &mut cs, out);
            failed
        };
        assert_eq!(failed.len(), cs.len());
        let status: String = failed.iter().map(|&f| if f { 'F' } else { '.' }).collect();
        let each: Vec<String> = cs.iter().map(|c| format!("{:?}:{:?}:{}", c.visibility_action, c.drop_ancillary_posts, late(&q, vec![c.clone()]).0.len() == 1)).collect();
        let (left, gone) = late(&q, cs.clone());
        println!("{status} | {} | {} | {} # {}", rows(&cs), rows(&left), rows(&gone), each.join(" "));
    }
}
"""


def build_flow(folder, src, edit=None):
    if edit:
        src = src | {edit[0]: replaced(src[edit[0]], *edit[1:])}
    text = flow.rust(src).removesuffix(flow.DRIVER)
    # The stand-in for the framework's trait gets the upstream text of `update_all`.
    slot = "            fn update(&self, c: &mut C, h: C);\n"
    text = replaced(text, slot, slot + flow.item(src[FRAMEWORK], "fn update_all(") + "\n")
    folder.mkdir(parents=True)
    (folder / "main.rs").write_text(text + FLOW_MAIN.replace("@SHOW@", between(timeline.FLOW_MAIN, "fn row(c: &PostCandidate)", "fn main() {")))
    run(["rustc", "--edition", "2024", "-o", folder / "program", folder / "main.rs"])
    return folder / "program"


# --- Visibility: Lean ---------------------------------------------------------------

BASE = ["TimelineProof.Hydrators", "Bridge.Filters2"]
import_lines = lambda modules: "\n".join(f"import {m}" for m in modules)

UNIT = r"""
def fm : Bridge.FloatModel Unit where
  lit _ _ := ()
  add _ _ := ()
  sub _ _ := ()
  mul _ _ := ()
  div _ _ := ()
  neg _ := ()
  lt _ _ := false
  le _ _ := true
  eq _ _ := true
  max _ _ := ()
  min _ _ := ()
  powf _ _ := ()
  finite _ := true
  nan _ := false
  negInf := ()
  ofInt _ := ()
  total _ _ := .eq
  sum0 := ()
abbrev BV := Bridge.Val Unit
"""

FLOW_RUNNER = r"""
@IMPORTS@
namespace Check
/-! The scripted service of `checks/VisibilityFlow.py`. -/
namespace Rpc
open Visibility VisibilityFlow
@SERVICE@
end Rpc
open TimelineProof
open Visibility (Act)
@HELPERS@
@UNIT@
/-! ## Input -/

/-- What the client of `VisibilityFlow` gives as a reason, as a value. -/
def reasonV : Option Visibility.FilteredReason → Val
  | none => .none
  | some (.SafetyResult _ a) => .some (safety (encAct a))
  | some (.TweetMatchesViewerMutedKeyword w) => .some (.ctor "TweetMatchesViewerMutedKeyword" [.struct "KeywordMatch" [("keyword", .str w)]])
  | some r => .some (.ctor ((reprStr r).splitOn ".").getLast! [])
def nsfw : Val := .some (.ctor "ContainNsfwMedia" [])

def scripted (t : List (Nat × Nat × Nat)) (l i : Nat) : Option Answer :=
  match ((t.find? fun e => e.1 == l && e.2.1 == i).map (·.2.2)).getD 1 with
  | 0 => some (.err (.str "down"))
  | 1 => none
  | n + 2 => some (.ok (acts.getD n .Avoid) (if i % 2 == 1 then nsfw else .none))

def world (rpc : Bool) (seed : Nat) (t : List (Nat × Nat × Nat)) : World where
  ask _ is lv _ _ :=
    let first := lv == "SafetyLevel::TimelineHome"
    if rpc then
      let a := Rpc.table (Rpc.levels seed (if first then .TimelineHome else .TimelineHomeRecommendations)) is
      is.map fun i => (i, match Rpc.look a is i with
        | some (some v) => Answer.ok v.action (reasonV v.reason)
        | _ => Answer.err (.str "down"))
    else is.filterMap fun i => (scripted t (if first then 1 else 2) i).map fun a => (i, a)
  viewer := id
  reason := reason
  text := id
  blank := []

/-- A post, and the action and flag that it has before the lookup. -/
structure Entry where
  c : Cand
  act : Option Act
  flag : Option Bool
def entry : In Entry := do
  let i ← next
  let net ← next
  let up ← many next
  let dead ← many next
  let quoted ← opt
  let reposted ← opt
  let act := (← opt).map fun n => acts.getD (n - 1) .Avoid
  let why ← opt
  let flag := (#[none, some false, some true] : Array (Option Bool))[← next]!
  let rest : List (String × Val) := [("visibility_action", optAct act), ("visibility_reason", if why.isSome then nsfw else .none), ("drop_ancillary_posts", optBool flag)]
  return ⟨{ id := i, inNetwork := (#[some false, some true, none] : Array (Option Bool))[net]!, ancestors := up, tombstones := dead,
            quoted := quoted, retweeted := reposted, rest := rest }, act, flag⟩
def triple : In (Nat × Nat × Nat) := do return (← next, ← next, ← next)

structure Page where
  forYou : Bool
  W : World
  es : List Entry
def page : In Page := do
  let feed ← next
  let rpc ← next
  let seed ← next
  let t ← many triple
  return ⟨feed == 1, world (rpc == 1) seed t, ← many entry⟩
def Page.cs (p : Page) : List Cand := p.es.map (·.c)
def strato : Val := .ctor "Strato" []
def xai : Val := .ctor "Xai" []
def self : Val := selfV strato xai
def query : Val := queryV 9 true [] []

/-! ## The two filters, from their text. `toBridge` is the join that the theorems call `Same`. -/

/-- By `reprStr`, which shows the whole value. `dbg` leaves out the name of an enum, so it would accept more than `Same` does. -/
def actRows : List (String × Option Act) := (none :: acts.toList.map some).map fun a => (reprStr (optAct a), a)
def flagRows : List (String × Option Bool) := [none, some false, some true].map fun b => (reprStr (optBool b), b)
def actOf (v : Val) : Option (Option Act) := actRows.lookup (reprStr v)
def flagOf (v : Val) : Option (Option Bool) := flagRows.lookup (reprStr v)
def actB : Act → String × List BV
  | .Drop => ("Action::Drop", [.struct "DropReason" []])
  | a => match encAct a with
    | .ctor n _ => (n, [])
    | _ => ("?", [])
def toBridge : Val → Option (Bridge.Cand Unit)
  | .struct n fs => do
    let a ← actOf (← fs.lookup "visibility_action")
    let d ← flagOf (← fs.lookup "drop_ancillary_posts")
    some { tweet_id := 0, author_id := 0, visibility_action := a.map actB, drop_ancillary_posts := d, rest := [("row", .str (row (.struct n fs)))] }
  | _ => none
def result : Option BV → Option (List BV × List BV)
  | some (.struct "FilterResult" [("kept", .list k), ("removed", .list r)]) => some (k, r)
  | _ => none
def viewer : BV := (({ user_id := 9 } : Bridge.Query Unit)).enc
def late (vs : List Val) : Option (List BV × List BV) := do
  let bs ← vs.mapM toBridge
  let (k, r) ← result (Bridge.run (Bridge.pctx fm [("should_drop_action", Bridge.shouldDropFn fm)]) Bridge.Src.vfFilter
    [.ctor "Self" [], viewer, .list (bs.map Bridge.Cand.enc)])
  let (k, s) ← result (Bridge.run (Bridge.pctx fm) Bridge.Src.ancillaryVfFilter [.ctor "Self" [], viewer, .list k])
  some (k, r ++ s)
def tag : BV → String
  | .struct _ fs => match fs.lookup "row" with
    | some (.str s) => s
    | _ => "?"
  | _ => "?"
def tags (vs : List BV) : String := " ".intercalate (vs.map tag)

/-- One line, as the Rust program prints it. `each` is what it says about each post alone. -/
def report (failed : List Bool) (vs : List Val) (each : List String) : String :=
  match late vs with
  | some (k, r) => String.ofList (failed.map fun f => if f then 'F' else '.') ++ " | " ++ rows vs ++ " | " ++ tags k ++ " | " ++ tags r ++ " # " ++ " ".intercalate each
  | none => "stuck in a filter"

@ANSWER@
def line (l : String) : String :=
  let (p, _) := (page : In Page).run ((l.splitOn " ").map String.toNat!)
  answer p
end Check

def main (args : List String) : IO Unit := do
  let lines := ((← IO.FS.readFile args.head!).splitOn "\n").filter (· != "")
  IO.FS.writeFile args.getLast! ("\n".intercalate (lines.map Check.line))
"""

# The published text, run by the two evaluators. Nothing here is from FilterMissingProof.
TEXT = r"""
def lookedUp (p : Page) : Option (List Bool × List Val) :=
  let G := hydrateCtx p.W
  let vs := p.cs.map Cand.enc
  if p.forYou then match asyncOf G Src.hydrate [self, query, .list vs] with
    | some (.fut (.list out) _) => do
      let new ← (vs.zip out).mapM fun
        | (v, .ctor "Ok" [x]) => (run G Src.update [self, v, x]).bind (·.2.2.lookup "candidate")
        | (v, .ctor "Err" [_]) => some v
        | _ => none
      if out.length == vs.length then some (out.map (fun | .ctor "Err" _ => true | _ => false), new) else none
    | _ => none
  else match asyncOf G Src.followingFetch [self, query, .list vs] with
    | some (.fut (.ctor "Ok" [.list out]) _) => match (run G Src.followingApply [self, query, .list vs, .list out]).bind (·.2.2.lookup "candidates") with
      | some (.list new) => some (out.map (fun | .ctor "None" _ => true | _ => false), new)
      | _ => none
    | _ => none
def alone (v : Val) : String := match v, late [v] with
  | .struct _ fs, some (k, _) =>
    dbg ((fs.lookup "visibility_action").getD (.str "?")) ++ ":" ++ dbg ((fs.lookup "drop_ancillary_posts").getD (.str "?")) ++ ":" ++ toString (k.length == 1)
  | _, _ => "stuck"
def answer (p : Page) : String := match lookedUp p with
  | some (failed, new) => report failed new (new.map alone)
  | none => "stuck in a hydrator"
"""

# What the theorems of Lookup.lean speak about: the slots, and `newAct`, `newDrop` and `stays`.
STATEMENTS = r"""
/-- `toBridge` writes an action as `Same` asks for it. -/
example (a : Act) : actB a = FilterMissing.actV a := by cases a <;> rfl

def answer (p : Page) : String :=
  let m : Reply := if p.forYou then FilterMissing.forYouReply p.W strato xai 9 true [] [] p.cs else FilterMissing.followingReply p.W strato xai 9 true [] [] p.cs
  let vs := p.cs.map Cand.enc
  let new : List Val := if p.forYou then p.cs.zipIdx.map fun (c, i) => FilterMissing.forYouSlot p.W dbg strato xai (fun _ => true) 9 true [] [] p.cs i c.enc
    else
      let h := FilterMissing.following p.W dbg self fun _ => true
      match h.fetch query vs with
      | some (.ok v) => h.apply query vs v
      | _ => []
  let failed := p.cs.map fun c => match m.get c.id with
    | some (.err _) => true
    | _ => false
  report failed new <| p.es.map fun e =>
    let a := FilterMissing.newAct e.act (m.get e.c.id)
    let d := FilterMissing.newDrop e.flag (ancillary m e.c) (m.get e.c.id)
    dbg (optAct a) ++ ":" ++ dbg (optBool d) ++ ":" ++ toString (FilterMissing.stays a d)
"""


def flow_runner(imports, answer):
    lean = timeline.RUNNER
    helpers = [between(lean, "/-- A value as Rust's derived `Debug` prints it. -/", "/-! The published items, some of them replaced. -/"),
               between(lean, "def acts : Array Act", "def ask (seed : Nat)"), between(lean, "/-- `to_visibility_reason`, which", "def world (seed : Nat)"),
               between(lean, "def row : Val → String", "def cand : In Cand := do")]
    text = FLOW_RUNNER
    for key, value in {"IMPORTS": import_lines(imports), "SERVICE": between(flow.RUNNER, "def h (a b c d : Nat) : Nat :=", "theorem shown_rows"), "HELPERS": "".join(helpers),
                       "UNIT": UNIT, "ANSWER": answer}.items():
        text = replaced(text, f"@{key}@", value)
    return text


# --- The six filters: cases ---------------------------------------------------------
# A case is (query, posts). A field that is missing is not in the dict.

SEEN, FAVS, INVENTORY, REPOSTS, MUTED, FOLLOWING_MUTED = (
    "PreviouslySeenPostsFilter", "FavHoldoutFilter", "InventoryHoldoutFilter", "FollowingRetweetDeduplicationFilter",
    "ViewerMutedKeywordFilter", "FollowingViewerMutedKeywordFilter")
some = lambda **fields: {k: v for k, v in fields.items() if v is not None}
listed = lambda values: "".join(f";{v}" for v in values)


def seen_cases():
    out = []
    lists = {"seenIds": lambda ids: listed(ids), "ownBloom": lambda ids: "|;998|" + listed(ids), "crossBloom": lambda ids: "|;998|" + listed(ids)}
    first = {"id": 100, "retweetOf": 200, "replyTo": 300, "nothing": 900}
    for where, hit, exemption in product(lists, first, ("all", "original_posts", "none")):
        query = {"user": 9, "where": where, "hit": hit, where: lists[where](range(first[hit], first[hit] + 12)),
                 "p.CrossAccountSeenInNetworkExemption": exemption}
        kinds = product((False, True), (False, True), (None, "true", "false"))
        out.append((query, [some(id=100 + i, retweetOf=200 + i if a else None, replyTo=300 + i if b else None, inNetwork=n)
                            for i, (a, b, n) in enumerate(kinds)]))
    return out


def fav_cases():
    counts = (None, -5, 0, 1, 2, 3, 10, 11, 101, 501, 1001, 5000, 20000)
    return [({"user": user, "p.EnableFavHoldout": "true"}, [some(id=1000 + n if n % 2 else 7000 + n, retweetOf=None if n % 2 else 1000 + n, favs=f) for f in counts])
            for user in (9, 987654321) for n in range(60)]


def inventory_cases():
    names = [f"p.InventoryHoldout{k}Percent" for k in ("Originals", "Replies", "Retweets")]
    percents = [(100, 0, 0), (0, 100, 0), (0, 0, 100), (50, 50, 50), (30, 0, 70), (0, 60, 0), (250, 0, 0)]
    return [({"user": user, "p.EnableInventoryHoldout": "true", **dict(zip(names, p))},
             [some(id=n + i, retweetOf=n + 40 + i if a else None, replyTo=n + 80 + i if b else None) for i in range(3) for a in (0, 1) for b in (0, 1)])
            for user in (9, 12345) for n in (1000, 2000, 1 << 60) for p in percents]


def repost_cases():
    r = random.Random(SEED)
    pages = [[some(id=1), some(id=2, retweetOf=1), some(id=3)], [some(id=2, retweetOf=1), some(id=3, retweetOf=1), some(id=4)],
             [some(id=2, retweetOf=1), some(id=3), some(id=1)], [some(id=2), some(id=2, retweetOf=5)], []]
    pages += [[some(id=r.randint(1, 9), retweetOf=r.choice([None, r.randint(1, 9)])) for _ in range(r.randint(1, 12))] for _ in range(300)]
    ids = [[p["id"] for p in posts] for posts in pages]
    return [({"user": 9, "natives": listed(p["id"] for p in posts if "retweetOf" not in p), "repeated": listed(sorted({i for i in all_ if all_.count(i) > 1}))}, posts)
            for posts, all_ in zip(pages, ids)]


def muted_cases():
    posts = [some(id=1 + i, text=own, quotedText=q, ancestorTexts=None if up is None else listed(up)) for i, (own, q, up) in enumerate(
        product(("", "w1", "w2 x", "w2 xx"), (None, "", "w2"), (None, ["w1"], ["", "w3"])))]
    return [({"user": 9, "mutedKeywords": listed(words)}, posts[i:i + 12])
            for words in ([], ["w1"], ["w2"], ["~"], ["w1 w3"], ["~", "w1"], ["w2", "~"]) for i in range(0, len(posts), 12)]


has = lambda q, key, n: str(n) in q[key].split(";")[1:]
no_texts = lambda c: c["text"] == "" and not c.get("quotedText") and not c.get("ancestorTexts")
# For each filter: what is compared, when it applies, and if the post is kept. None: both must happen.
FACTS = {
    SEEN: [
        ("a missing repost ID is not looked up", lambda q, c: q["hit"] == "retweetOf" and "retweetOf" not in c, True),
        ("a repost ID that was seen removes the post", lambda q, c: q["hit"] == "retweetOf" and "retweetOf" in c and q["where"] != "crossBloom", False),
        ("a missing parent ID is not looked up", lambda q, c: q["hit"] == "replyTo" and "replyTo" not in c, True),
        ("without a network, no exemption helps", lambda q, c: q["hit"] == "id" and q["where"] == "crossBloom" and "inNetwork" not in c, False),
        ("in the network, `all` does", lambda q, c: (q["where"], c.get("inNetwork"), q["p.CrossAccountSeenInNetworkExemption"]) == ("crossBloom", "true", "all"), True)],
    FAVS: [
        ("without a like count the post is kept", lambda q, c: "favs" not in c, True),
        ("with 20,000 likes some are removed", lambda q, c: c.get("favs") == 20000, None)],
    INVENTORY: [
        ("without both IDs the setting for originals counts", lambda q, c: q["p.InventoryHoldoutOriginalsPercent"] >= 100 and not {"retweetOf", "replyTo"} & set(c), False),
        ("with a repost ID it does not", lambda q, c: q["p.InventoryHoldoutOriginalsPercent"] >= 100 and "retweetOf" in c, True)],
    REPOSTS: [
        ("without a repost ID the post is kept", lambda q, c: "retweetOf" not in c, True),
        ("a repost of a post on the page is removed", lambda q, c: has(q, "natives", c.get("retweetOf")) and not has(q, "natives", c["id"]) and not has(q, "repeated", c["id"]), False)],
    MUTED: [
        ("without keywords every post is kept", lambda q, c: q["mutedKeywords"] == "", True),
        ("an empty text goes to the matcher, and can match", lambda q, c: q["mutedKeywords"] == ";~" and c["text"] == "", False)],
    FOLLOWING_MUTED: [
        ("without keywords every post is kept", lambda q, c: q["mutedKeywords"] == "", True),
        ("a post without any text is kept", lambda q, c: no_texts(c), True),
        ("a missing quoted text is not looked at", lambda q, c: q["mutedKeywords"] == ";w2" and c["text"] == "w1" and "quotedText" not in c, True),
        ("a quoted text that is there is", lambda q, c: q["mutedKeywords"] == ";w2" and c["text"] == "w1" and c.get("quotedText") == "w2", False)],
}
# For each filter: what the edit is, the file, the text, its replacement, and the only posts that it may change.
FILTER_EDITS = {
    SEEN: ("a missing network counts as in the network", "previously_seen_posts_filter.rs", "candidate.in_network == Some(true)", "candidate.in_network != Some(false)",
           lambda q, c: "inNetwork" not in c),
    FAVS: ("a missing like count counts as 5,000", "fav_holdout_filter.rs", "fav_count.unwrap_or(0)", "fav_count.unwrap_or(5000)", lambda q, c: "favs" not in c),
    INVENTORY: ("a post without both IDs counts as an answer", "inventory_holdout_filter.rs", "        } else {\n            PostKind::Original\n",
                "        } else {\n            PostKind::Reply\n", lambda q, c: not {"retweetOf", "replyTo"} & set(c)),
    REPOSTS: ("a post without a repost ID is not kept for that", "following_retweet_deduplication_filter.rs", "            kept_ids.insert(native.tweet_id);\n", "",
              lambda q, c: has(q, "natives", c["id"])),  # A repost with the ID of such a post was kept with it.
    MUTED: ("an empty text is skipped", "viewer_muted_keyword_filter.rs", "                let text = candidate.tweet_text.as_str();\n",
            "                let text = candidate.tweet_text.as_str();\n                if text.is_empty() {\n                    return true;\n                }\n",
            lambda q, c: c["text"] == ""),
    FOLLOWING_MUTED: ("an empty text is not skipped", "following_viewer_muted_keyword_filter.rs", "        .filter(|text| !text.is_empty())\n", "",
                      lambda q, c: "" in (c["text"], c.get("quotedText"), *c.get("ancestorTexts", "").split(";")[1:])),
}


def encode(name, cases):
    """The input of the program of checks/Filters.py. The place of a post goes into `sources`, which these filters do not read and the program prints."""
    line = lambda word, fields: "\t".join([word, *(f"{k}={v}" for k, v in fields.items())])
    for _, posts in cases:
        need(len(posts) <= len(filters.SERVED), "more posts than places")
        for c in posts:
            c.setdefault("text", "p")
    return "".join("\n".join([f"post\t{name}", line("query", q), *(line("post", {**c, "sources": f";{i}"}) for i, c in enumerate(posts))]) + "\n\n" for q, posts in cases)


def places(answer):
    """({places kept}, {places removed}) of one answer `kept|removed`."""
    return tuple({int(x.rsplit(".", 1)[1]) for x in side.split(" ") if x} for side in answer.split("|"))


# --- The six filters: Lean ----------------------------------------------------------

FILTER_RUNNER = r"""
@IMPORTS@
namespace Check
/-! The reader of rows of `checks/Filters.py`. -/
@ROWS@
@UNIT@
abbrev C := Bridge.Cand Unit
def nats (r : Row) (k : String) : List Nat := (words r k).map String.toNat!
def param (r : Row) (k : String) : Nat := (nat? r ("p." ++ k)).getD 0
def post (r : Row) : C where
  tweet_id := (nat? r "id").getD 0
  author_id := 0
  in_reply_to_tweet_id := nat? r "replyTo"
  retweeted_tweet_id := nat? r "retweetOf"
  in_network := bool? r "inNetwork"
  rest := [("fav_count", Bridge.optV Bridge.i64V (int? r "favs")), ("tweet_text", .str ((r.lookup "text").getD "")),
    ("quoted_tweet_text", Bridge.optV .str (r.lookup "quotedText")),
    ("ancestor_texts", .map ((words r "ancestorTexts").zipIdx.map fun (t, i) => (Bridge.u64 i, .str t))),
    ("tag", .str ((((r.lookup "text").getD "").splitOn " ").head! ++ "." ++ ".".intercalate (words r "sources")))]
def tag : BV → String
  | .struct _ fs => match fs.lookup "tag" with
    | some (.str s) => s
    | _ => "?"
  | _ => "?"
def show_ : Option BV → String
  | some (.struct "FilterResult" [("kept", .list k), ("removed", .list r)]) => " ".intercalate (k.map tag) ++ "|" ++ " ".intercalate (r.map tag)
  | _ => "stuck"

@FILTER@
/-- The parsed text, then the condition of the theorem. -/
def answer (text : String) : String := match text.splitOn "\n" with
  | head :: q :: posts =>
    let cs := (posts.filter (· != "")).map fun l => post (row l)
    let (text, keep) := filter ((head.splitOn "\t").getLast!) (row q) cs
    show_ text ++ "#" ++ show_ (some (Bridge.keeps keep cs))
  | _ => "no case"
end Check

def main (args : List String) : IO Unit := do
  let cases := ((← IO.FS.readFile args.head!).splitOn "\n\n").filter (· != "")
  IO.FS.writeFile args.getLast! ("\n".intercalate (cases.map Check.answer))
"""

SEEN_LEAN = r"""
def inBits : BV → Nat → Bool
  | .struct _ [_, _, ("bits", .list vs)], n => vs.any (fun | .int _ m => m == (n : Int) | _ => false)
  | _, _ => false
def blooms (q : Row) (k : String) : List (FilterMissing.Bloom Unit) :=
  ((((q.lookup k).getD "").splitOn "|").drop 1).map fun s => ⟨.int .i32 1, .flt (), .list (((s.splitOn ";").drop 1).map fun x => Bridge.u64 x.toNat!)⟩
def filter (_ : String) (q : Row) (cs : List C) : Option BV × (C → Bool) :=
  let seen := nats q "seenIds"
  let own := blooms q "ownBloom"
  let cross := blooms q "crossBloom"
  let ex := (q.lookup "p.CrossAccountSeenInNetworkExemption").getD ""
  let rest : List (String × BV) := [("bloom_filter_entries", .list (own.map (·.enc))), ("cross_account_bloom_filter_entries", .list (cross.map (·.enc))),
    ("seen_ids", .list (seen.map Bridge.u64))]
  let query : Bridge.Query Unit := { user_id := (nat? q "user").getD 0, params := [("CrossAccountSeenInNetworkExemption", .str ex)], rest := rest }
  (Bridge.runFilter (FilterMissing.seenCtx fm inBits) FilterMissing.Src.previouslySeenFilter query cs, FilterMissing.unseen inBits seen own cross ex)
"""

HOLDOUT_LEAN = r"""
/-- `holdout_bucket` as Filters.lean writes it. The theorems hold for any function here. -/
def bucket (a b : Nat) : Nat := (XFilters.bucket (UInt64.ofNat a) (UInt64.ofNat b)).toNat
def favs (c : C) : Option Int := match c.rest.lookup "fav_count" with
  | some (.some (.int _ n)) => some n
  | _ => none
def filter (name : String) (q : Row) (cs : List C) : Option BV × (C → Bool) :=
  let user := (nat? q "user").getD 0
  let o := param q "InventoryHoldoutOriginalsPercent"
  let r := param q "InventoryHoldoutRepliesPercent"
  let t := param q "InventoryHoldoutRetweetsPercent"
  if name == "FavHoldoutFilter" then
    (Bridge.runFilter (FilterMissing.favCtx fm bucket) FilterMissing.Src.favHoldoutFilter { user_id := user } cs, FilterMissing.favKept bucket user favs)
  else
    let query : Bridge.Query Unit := { user_id := user, params := [("InventoryHoldoutOriginalsPercent", FilterMissing.u32V o),
      ("InventoryHoldoutRepliesPercent", FilterMissing.u32V r), ("InventoryHoldoutRetweetsPercent", FilterMissing.u32V t)] }
    (Bridge.runFilter (FilterMissing.inventoryCtx fm bucket) FilterMissing.Src.inventoryHoldoutFilter query cs, FilterMissing.inventoryKept bucket user o r t)
"""

REPOSTS_LEAN = r"""
def filter (_ : String) (q : Row) (cs : List C) : Option BV × (C → Bool) :=
  let ids := FilterMissing.keptIds cs
  (Bridge.runFilter (FilterMissing.retweetCtx fm) FilterMissing.Src.followingRetweetFilter { user_id := (nat? q "user").getD 0 } cs, fun c => ids.contains c.tweet_id)
"""

MUTED_LEAN = r"""
def textOf : BV → List String
  | .str s => [s]
  | _ => []
def wordsOf : BV → List String
  | .list ws => ws.flatMap textOf
  | _ => []
/-- The stand-in for `xai_post_text` in `checks/Filters.py`. The theorems hold for any matcher. -/
def M : FilterMissing.Matcher Unit where
  tokens t := .list (((t.splitOn " ").filter (· != "")).map .str)
  prefilter ts := !(ts.flatMap wordsOf).contains "w1"
  may _ t := t.utf8ByteSize % 2 == 0
  hits ts v := ((wordsOf v).isEmpty && (ts.flatMap wordsOf).contains "~") || (wordsOf v).any (ts.flatMap wordsOf).contains
def T : FilterMissing.Texts Unit where
  own c := match c.rest.lookup "tweet_text" with
    | some (.str s) => s
    | _ => "?"
  quoted c := match c.rest.lookup "quoted_tweet_text" with
    | some (.some (.str s)) => some s
    | _ => none
  ancestors c := match c.rest.lookup "ancestor_texts" with
    | some (.map es) => es.flatMap fun e => (textOf e.2).map fun s => (0, s)
    | _ => []
def filter (name : String) (q : Row) (cs : List C) : Option BV × (C → Bool) :=
  let ks := words q "mutedKeywords"
  let args : List BV := [FilterMissing.selfTok name, FilterMissing.mutedQuery ks [] [], .list (cs.map Bridge.Cand.enc)]
  if name == "ViewerMutedKeywordFilter" then
    (Bridge.run (FilterMissing.viewerCtx fm M) FilterMissing.Src.viewerMutedFilter args, FilterMissing.mutedKept M ks fun c => [T.own c])
  else (Bridge.run (FilterMissing.followingMutedCtx fm M) FilterMissing.Src.followingMutedFilter args, FilterMissing.mutedKept M ks T.all)
"""

# The module, more imports, the code of `filter`, and the cases of each filter.
FILTER_PARTS = {
    "seen posts": ("Seen", [], SEEN_LEAN, {SEEN: seen_cases}),
    "holdouts": ("Holdout", ["Filters"], HOLDOUT_LEAN, {FAVS: fav_cases, INVENTORY: inventory_cases}),
    "reposts in Following": ("Retweets", [], REPOSTS_LEAN, {REPOSTS: repost_cases}),
    "muted keywords": ("Muted", [], MUTED_LEAN, {MUTED: muted_cases, FOLLOWING_MUTED: muted_cases}),
}


# --- Running ------------------------------------------------------------------------

class Modules:
    """Compiles modules of this repository in a folder, each one once and after those that it imports."""

    def __init__(self, folder, pool):
        self.folder, self.pool, self.jobs = folder, pool, {}
        folder.mkdir()

    def want(self, name):
        if name not in self.jobs:
            path = ROOT / (name.replace(".", "/") + ".lean")
            need(path.exists(), f"no module {name}")
            text = re.sub(r"/-.*?-/|--[^\n]*", " ", path.read_text(), flags=re.S)
            needs = [m for m in re.findall(r"^import (\S+)", text, re.M) if (ROOT / (m.replace(".", "/") + ".lean")).exists()]
            # What it imports is in the queue already, so a waiting worker always waits for a running one.
            needs = [self.want(m) for m in needs]
            self.jobs[name] = self.pool.submit(self.build, name, path, needs)
        return self.jobs[name]

    def build(self, name, path, needs):
        for job in needs:
            job.result()
        out = self.folder / (name.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", out, path], LEAN_PATH=self.folder, LEAN_NUM_THREADS=1)

    def program(self, folder, text, modules, cases):
        """The lines that a runner writes for the cases."""
        for job in [self.want(m) for m in modules]:
            job.result()
        folder.mkdir()
        (folder / "Runner.lean").write_text(text)
        (folder / "cases.txt").write_text(cases)
        run(["lean", "--run", folder / "Runner.lean", folder / "cases.txt", folder / "answers.txt"], LEAN_PATH=self.folder, LEAN_NUM_THREADS=1)
        return (folder / "answers.txt").read_text().split("\n")


def differ(what, cases, rust, lean):
    need(len(rust) == len(lean) == len(cases), f"{what}: {len(rust)} answers from Rust and {len(lean)} from Lean for {len(cases)} cases")
    for case, a, b in zip(cases, rust, lean):
        need(a == b, f"{what}, case {str(case)[:600]}\n  Rust {a[:900]}\n  Lean {b[:900]}")


class Visibility:
    """The compiled Rust side, once for both Lean sides."""

    def __init__(self, work, src, pool):
        self.grid, self.pages = grid(), pages()
        self.all = self.text([x for _, x in self.grid + self.pages])
        self.program = pool.submit(build_flow, work / "flow", src)
        self.edited = [pool.submit(build_flow, work / f"flow{i}", src, e[1:4]) for i, e in enumerate(EDITS)]

    @staticmethod
    def text(lines):
        return "\n".join(" ".join(map(str, line)) for line in lines) + "\n"

    def rust(self):
        lines = run([self.program.result()], self.all).splitlines()
        need(len(lines) == len(self.grid) + len(self.pages), "the Rust program did not finish")
        return lines

    def check_rust(self):
        """The compiled Rust against the expectation in this file, and what the random pages reach."""
        lines = self.rust()
        failed = {True: 0, False: 0}
        for (c, _), line in zip(self.grid, lines):
            want = compact(*after(c))
            need(line.split(" # ")[1] == want and line.startswith("F" if c["own"] == FAILED else "."), f"{c}: expected {want}, Rust {line}")
            if c["own"] == FAILED:
                failed[kept(c["act"], c["flag"])] += 1
        need(min(failed.values()) > 0, f"failed lookups, kept or not: {failed}")
        reached = {}
        for ((feed, rpc, old), _), line in zip(self.pages, lines[len(self.grid):]):
            status, each = line.split(" | ")[0], line.split(" # ")[1].split(" ")
            need(len(status) == len(each) == len(old), f"cannot read {line}")
            for f, e, (act, flag) in zip(status, each, old):
                if f == "F":
                    need(e == compact(act, flag), f"a failed lookup changed {act}, {flag} to {e}")
                    reached[feed, rpc, act, flag] = reached.get((feed, rpc, act, flag), 0) + 1
        missing = [k for k in product((1, 2), (False, True), (None, *ACTIONS), FLAGS) if k not in reached]
        need(not missing, f"no failed lookup in a page for feed, RPC, old action, old flag = {missing}")
        mixed = sum("F" in (s := line.split(" | ")[0]) and "." in s for line in lines[len(self.grid):])
        need(mixed > 50, f"only {mixed} pages have both failed and other lookups")
        return (f"{len(self.grid)} single posts as expected. Of {sum(failed.values())} with a failed lookup, {failed[True]} are kept and {failed[False]} removed, by the old values only. "
                f"{len(self.pages)} pages hold {sum(reached.values())} failed lookups, {sum(n for k, n in reached.items() if k[1])} of them from failed RPCs of X's client, with every old pair in both feeds")

    def check_edits(self):
        # Without the mark of a failure, which an edit of the hydrator changes by itself. The posts count.
        posts = lambda lines: [line.split(" | ", 1)[1] for line in lines]
        base = posts(self.rust()[:len(self.grid)])
        text = self.text([x for _, x in self.grid])
        lines = []
        for (name, *_, changes), job in zip(EDITS, self.edited):
            new = posts(run([job.result()], text).splitlines())
            need(len(new) == len(base), f"{name}: the edited program did not finish")
            for (c, _), a, b in zip(self.grid, base, new):
                need((a != b) == changes(c), f"{name}: {c} {'changed' if a != b else 'did not change'}\n  published {a}\n  edited    {b}")
            count = sum(a != b for a, b in zip(base, new))
            kept_ = sum(a.rsplit(":", 1)[1] != b.rsplit(":", 1)[1] for a, b in zip(base, new))
            after_failure = sum(a.rsplit(":", 1)[1] != b.rsplit(":", 1)[1] and c["own"] == FAILED for (c, _), a, b in zip(self.grid, base, new))
            need(kept_ > 0, f"{name}: no post is kept or removed differently")
            lines.append(f"{name}: {count} posts change, {kept_} are kept or removed differently, {after_failure} of those after a failed lookup")
        return "each edit changes exactly the posts that it is about\n      " + "\n      ".join(lines)

    def check_lean(self, work, modules, name, imports, answer):
        lean = modules.program(work / name, flow_runner(imports, answer), imports, self.all)
        differ(name, [line for _, line in self.grid + self.pages], self.rust(), lean)
        return f"Rust and Lean agree on {len(self.grid)} single posts and {len(self.pages)} pages: failures, all nine fields, both filters"


def check_filter(name, cases, published, edited):
    """The facts about missing data in the compiled Rust, and the edit."""
    counts = []
    for what, applies, want in FACTS[name]:
        outcomes = [i in places(a)[0] for (q, posts), a in zip(cases, published) for i, c in enumerate(posts) if applies(q, c)]
        need(outcomes and (set(outcomes) == {want} if want is not None else len(set(outcomes)) == 2), f"{name}, {what}: kept {sum(outcomes)} of {len(outcomes)}")
        counts.append(f"{what} ({len(outcomes)})")
    what, *_, only = FILTER_EDITS[name]
    changed = [(q, posts[i]) for (q, posts), a, b in zip(cases, published, edited) for i in sorted(places(a)[0] ^ places(b)[0])]
    need(changed, f"{name}: the edit `{what}` changes nothing")
    wrong = [x for x in changed if not only(*x)]
    need(not wrong, f"{name}: the edit `{what}` also changes {wrong[:3]}")
    return f"{name}: " + ". ".join(counts) + f". Edit: {what}, {len(changed)} posts are kept or removed differently, all of them ones that it is about"


def rust_filters(program, name, text, folder):
    folder.mkdir(exist_ok=True)
    (folder / f"{name}.txt").write_text(text)
    out = []
    for line in run([program, folder / f"{name}.txt"]).splitlines():
        on, left, gone, _ = line.split("|")
        need(on == "1", f"{name} is off")
        out.append(f"{left}|{gone}")
    return out


def filter_part(work, modules, programs, part):
    module, more, code, tests = FILTER_PARTS[part]
    folder = work / module
    folder.mkdir()
    published, edited = (p.result() for p in programs)
    facts, total, texts, cases_, rust = [], 0, [], [], []
    for name, make in tests.items():
        cases = make()
        text = encode(name, cases)
        base, new = rust_filters(published, name, text, folder / "published"), rust_filters(edited, name, text, folder / "edited")
        need(len(base) == len(new) == len(cases), f"{name}: {len(base)} and {len(new)} answers for {len(cases)} cases")
        for (_, posts), a in zip(cases, base):
            left, gone = places(a)
            need(not left & gone and left | gone == set(range(len(posts))), f"{name} lost or repeated a post: {a}")
        facts.append(check_filter(name, cases, base, new))
        total += sum(len(posts) for _, posts in cases)
        texts.append(text)
        cases_ += [(name, *c) for c in cases]
        rust += base
    imports = [f"FilterMissingProof.{module}", *more]
    runner = FILTER_RUNNER
    for key, value in {"IMPORTS": import_lines(imports), "ROWS": between(filters.LEAN_MAIN, "abbrev Row := List", "def ids (r : Row)"), "UNIT": UNIT, "FILTER": code}.items():
        runner = replaced(runner, f"@{key}@", value)
    print(f"  {part}, compiled Rust alone:\n      " + "\n      ".join(facts), flush=True)
    lean = modules.program(folder / "lean", runner, imports, "".join(texts))
    differ(f"{part}, text and condition", cases_, [f"{a}#{a}" for a in rust], lean)
    return f"Rust, its parsed text and the condition of the theorem agree on {len(cases_)} lists with {total} posts"


def main():
    need(len(sys.argv) == 2, "usage: checks/FilterMissingRust.py UPSTREAM_ROOT")
    for tool in ("lean", "rustc"):
        need(shutil.which(tool), f"{tool} is not on PATH")
    root, src = Path(sys.argv[1]).resolve(), {}
    for path, digest in DIGESTS.items():
        data = (root / path).read_bytes()
        need(sha256(data).hexdigest() == digest, f"{path} is not the pinned file")
        src[path] = data.decode()
    flow.check_text(src)  # Also where both pipelines run the hydrators and the two filters.
    print(f"{len(src)} upstream files match their pinned digests")

    failures = []
    with TemporaryDirectory(prefix="filter-missing-") as temp, ThreadPoolExecutor(3) as pool:
        work = Path(temp)
        for name in ("published", "edited"):
            (work / name).mkdir()
        visibility = Visibility(work, src, pool)
        other = src | {FILTER + file: replaced(src[FILTER + file], old, new) for _, file, old, new, _ in FILTER_EDITS.values()}
        programs = pool.submit(filters.build_rust, work / "published", src), pool.submit(filters.build_rust, work / "edited", other)
        modules = Modules(work / "modules", pool)
        for name in (*BASE, *(f"FilterMissingProof.{m}" for m in ("Lookup", *(x[0] for x in FILTER_PARTS.values())))):
            if (ROOT / (name.replace(".", "/") + ".lean")).exists():
                modules.want(name)  # Starts it. Errors come out in the part that needs it.
        parts = {
            "visibility, compiled Rust alone": visibility.check_rust,
            "visibility, edited Rust": visibility.check_edits,
            "visibility text": lambda: visibility.check_lean(work, modules, "text", BASE, TEXT),
            "visibility statements": lambda: visibility.check_lean(work, modules, "statements", ["FilterMissingProof.Lookup", *BASE], STATEMENTS),
            **{part: (lambda part=part: filter_part(work, modules, programs, part)) for part in FILTER_PARTS},
        }
        for name, check in parts.items():
            try:
                print(f"ok    {name}: {check()}", flush=True)
            except (SystemExit, subprocess.TimeoutExpired) as error:
                failures.append(name)
                print(f"FAIL  {name}\n{error}", flush=True)
    if failures:
        raise SystemExit(f"FAILED: {len(failures)} of {len(parts)} parts: {', '.join(failures)}. The parts marked ok hold without them.")
    print("PASS  samples only. This proves nothing about other posts, and the Lean modules are audited by VerifyAll.py.")


if __name__ == "__main__":
    main()
