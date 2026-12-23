#!/usr/bin/env python3
"""Check AdLoadPath.lean and LoadProof/ against an upstream checkout.

    python3 -B checks/AdLoadPath.py UPSTREAM_ROOT [COMPILED] [--only text|load|path|lean]

Needs lean, leanchecker and rustc on PATH, plus the Python standard library. COMPILED is a folder with compiled modules of this repository. `lean` needs it, and is left out without it: `VerifyAll.py`
compiles, audits and replays all modules itself. The other parts then compile the few modules that they need, without their proofs.

text  Each text in LoadProof/Source.lean is upstream's, byte for byte, and so are the declarations of its 18 switches. A change of one letter in any of them must show. `for_request` has the callers and the struct
      the fields that the theorems speak of. What the note reads in the source and no theorem has is pinned too: which pipelines use this selector, the filter of Phoenix for served posts, and what `frames::plan` can answer. The four short functions of our own are compared with the standard library in rustc.
load  X's whole `user_load.rs`, its `params` and its `is_ads_only_timeline` are compiled. Random viewers with random switches get the same load from Rust, from the text in Lean (`loadOf`) and from the function of the
      theorem (`Asking.load`), with real floats and page tiers among them. Where no switch is set, `params.get` in Rust must give what Lean reads from the declaration. Eight edits of the Rust must be noticed.
path  Whole requests run in compiled Rust: X's eight sources, both early filters, `BlenderSelector` with `for_request`, the third filter and the cut, through `execute_stages`. The program counts posts and ads at the
      selector. Each request must have every line of `Account`, and what follows from it. The pages of `room`, `cut_too` and `unseen_ad` must give the numbers of the theorems, modules included. Four edits must break the count.
lean  LoadProof/ and AdLoadPath.lean compile without warnings, have no forbidden word, use only the standard axioms, name every theorem of the claims, and pass the kernel again in leanchecker.

This tests the reading of Rust and does not prove it. `xai_feature_switches` is not published. Here is a stand-in whose `get` gives the declared default unless a value was set. The other stand-ins are those of
checks/OuterComposition.py: clients, generated types, Phoenix and Tokio.
"""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import shutil
import sys
import threading
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import BlenderPath  # noqa: E402
import Delivery  # noqa: E402
import OuterComposition  # noqa: E402

ROOT, run, LOCK = Delivery.ROOT, Delivery.run, threading.Lock()
LOADS, REQUESTS, WORKERS, SEED = 4000, 6000, 3, 20261226
LOAD, PARAM, QUERY, CONFIG = "home-mixer/ads/user_load.rs", "home-mixer/params/param.rs", "home-mixer/models/query.rs", "home-mixer/params/config.rs"
ADJACENT = "home-mixer/filters/ad_adjacent_served_filter.rs"
SWITCHES = "AdsBlenderType ValueModelMode AdsUserStateKeepPct AdsUserStateSpacing AdsUserStateFirstAdAfterPosts AdsPageScoreKeepPct AdsPageScoreSpacing AdsPageScoreLowThreshold AdsPageScoreHighThreshold AdsPageScoreTopK " \
    "AdsUserLoadEvenSpread AdsTopFirstAdAfterPosts AdsLaterKeepPct EnableAdsOnlyTimeline AdsOnlyTimelineViewerIds EnableAdAdjacentServedFilter AdsTimeGapMinOrganicGap VideoCarouselPosition".split()
# The texts: the name in Lean, the file and how it starts there. A function ends at the brace under its first letter.
TEXTS = [("forRequest", LOAD, "    pub(crate) fn for_request("), ("defaultLoad", LOAD, "    fn default() -> Self {"), ("fromQuery", LOAD, "    fn from_query("), ("isEnabled", LOAD, "pub(crate) fn is_enabled("),
         ("laterKeepPct", LOAD, "fn later_keep_pct("), ("topFirstSlot", LOAD, "fn top_first_slot("), ("topPageSlot", LOAD, "fn top_page_slot("), ("stateName", LOAD, "fn state_name("),
         ("isAdsOnly", QUERY, "    pub fn is_ads_only_timeline("), ("prodValueModel", LOAD, "const PROD_VALUE_MODEL: ")]
OWN = {"arrayFromFn", "usizeTryFrom", "u64From", "usizeMax"}


def need(ok, text):
    if not ok:
        raise SystemExit(f"AdLoadPath: {text}")


# --- text ---------------------------------------------------------------------------

def published(read):
    """The texts of the release, by their names in Lean."""
    out = {}
    for name, file, start in TEXTS:
        text = read(file).split("#[cfg(test)]")[0]
        need(text.count("\n" + start) == 1, f"{start.strip()!r} is not in {file} once")
        a = text.index("\n" + start) + 1
        indent = len(start) - len(start.lstrip())
        end = text.index(";", a) + 1 if start.startswith("const") else text.index("\n" + " " * indent + "}", a) + indent + 2
        out[name] = text[a:end].strip()
    params = read(PARAM)
    for name in SWITCHES:
        found = re.findall(rf"^param!\(\s*{name},[^;]*\);", params, re.M)
        need(len(found) == 1, f"{name} is declared {len(found)} times")
        out[name] = found[0]
    return out


def check_text(up):
    read = lambda file: (up / file).read_text()
    lean = (ROOT / "LoadProof/Source.lean").read_text()
    have = {name: text for _, name, text in re.findall(r'^(blender_item|rust_items) (\w+) r##"(.*?)"##$', lean, re.M | re.S)}
    want = published(read)
    need(set(have) == set(want) | OWN, f"other texts than expected: {set(have) ^ (set(want) | OWN)}")
    bad = [n for n in want if have[n] != want[n]]
    need(not bad, f"not the published text: {bad}")
    for name, text in want.items():
        file = PARAM if name in SWITCHES else next(f for n, f, _ in TEXTS if n == name)
        at = text.rindex(")" if name in SWITCHES else "}" if "}" in text else ";") - 2
        spoiled = lambda f: read(f).replace(text, text[:at] + text[at + 1:], 1) if f == file else read(f)
        try:
            shown = published(spoiled) != want
        except (SystemExit, ValueError):
            shown = True
        need(shown, f"a change in {name} went unnoticed")
    load = re.sub(r"\s+", " ", read(LOAD).split("#[cfg(test)]")[0])
    # Two constants come from BlenderProof, whose check compares them. The order of the fields is that of `fieldNames`.
    need("const MIN_KEEP_PCT: u64 = 50;" in load and "pub(crate) const MIN_REQUESTED_GAP: usize = 3;" in read("home-mixer/ads/util.rs"), "another MIN_KEEP_PCT or MIN_REQUESTED_GAP")
    fields = re.findall(r"(\w+):", re.search(r"struct UserAdLoad \{(.*?)\}", load).group(1))
    names = re.search(r"def fieldNames : List String := \[(.*?)\]", (ROOT / "LoadProof/Eval.lean").read_text()).group(1)
    need(fields == [x.strip().strip('"') for x in names.split(",")], f"UserAdLoad has the fields {fields}")
    # Both answers go into the selector and nowhere else in a request of For You.
    calls = {what: sorted({p.relative_to(up).as_posix() for p in (up / "home-mixer").rglob("*.rs") if what in p.read_text().split("#[cfg(test)]")[0]}) for what in ("UserAdLoad::for_request(", ".is_ads_only_timeline()")}
    need(calls["UserAdLoad::for_request("] == ["home-mixer/selectors/blender_selector.rs"], f"for_request is called in {calls['UserAdLoad::for_request(']}")
    need("home-mixer/selectors/blender_selector.rs" in calls[".is_ads_only_timeline()"], "the selector does not ask is_ads_only_timeline")
    # Every switch that the texts read is declared here.
    asked = set(re.findall(r"\.get\((\w+)\)", " ".join(re.sub(r"\s+", "", t) for n, t in want.items() if n not in SWITCHES))) - {"index", "tier"}
    need(asked <= set(SWITCHES) and len(asked) == 14, f"the texts read the switches {sorted(asked)}")
    read_in_source(read)
    print(f"ok    text: {len(TEXTS)} texts and {len(SWITCHES)} declarations are upstream's, and a letter less in any shows. {len(calls['.is_ads_only_timeline()'])} files ask is_ads_only_timeline", flush=True)


def read_in_source(read):
    """What notes/AdLoadPath.md says of the release and no theorem has."""
    flat = lambda file: re.sub(r"\s+", " ", read(file).split("#[cfg(test)]")[0])
    pipe, params = "home-mixer/candidate_pipeline/{}_candidate_pipeline.rs".format, flat(PARAM)
    for name, selector in (("for_you", "BlenderSelector"), ("ranked_following", "BlenderSelector"), ("following", "FollowingBlenderSelector")):
        need(f"let selector = {selector}::new();" in flat(pipe(name)), f"{name} has another selector")
    for name, value in (("EnableServedFilterAllRequests", "true"), ("EnableJetfuelFrames", "false"), ("EnableFeedSurvey", "false"), ("EnableOrganicSameAuthorAdFilter", "true")):
        need(re.search(rf'param!\( ?{name}, bool, "\w+", {value},? ?\);', params), f"{name} is not declared {value}")
    # Phoenix takes out posts that `served_ids` has, in every request at the defaults, and gets these with the query of For You.
    served = flat("home-mixer/filters/previously_served_posts_filter.rs")
    need("enable_all || (" in served and "query.params.get(EnableServedFilterAllRequests)" in served and "!related_post_ids_iter(c).any(|id| served_ids.contains(&id))" in served, "another PreviouslyServedPostsFilter")
    need("std::iter::once(candidate.tweet_id)" in flat("home-mixer/util/candidates_util.rs"), "related_post_ids_iter does not start with the post itself")
    phoenix = flat(pipe("phoenix"))
    need("Box::new(PreviouslyServedPostsFilter)" in phoenix and "ServedHistoryQueryHydrator" not in phoenix, "Phoenix has other parts for served posts")
    need(".run_pipeline(query.clone())" in flat("home-mixer/sources/scored_posts_source.rs"), "Phoenix gets another query")
    # `Page.fits`: at most eight frames, and no slot after the end of the list.
    plan, placement = flat("home-mixer/frames/plan.rs"), flat("home-mixer/frames/placement.rs")
    need("planned.truncate(MAX_JETFUEL_FRAMES_PER_RESPONSE);" in plan and "pinned.into_iter().map(|(_, frame)| (0, frame))" in plan and "placement.slots(feed_len)" in plan, "another frames::plan")
    need("(slot <= feed_len).then_some(slot)" in placement and "(first_slot..=feed_len).step_by(interval)" in placement, "another Placement::slots")
    # The ad server is asked by the ID of the viewer. The subscription is not in the request.
    need("subscription_level" not in flat("home-mixer/sources/ads_source.rs"), "AdsSource sends the subscription")


# --- load ---------------------------------------------------------------------------

LOAD_MAIN = r'''
#[path = "@T@/home-mixer/params/mod.rs"] mod params;
mod models { pub mod query { use crate::params::{EnableAdsOnlyTimeline, AdsOnlyTimelineViewerIds}; #[derive(Clone, Copy, PartialEq, Debug)] pub enum RequestType { ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
    pub struct Demographics { pub user_state: i32 } pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub request_type: RequestType, pub is_bottom_request: bool, pub request_id: u64, pub user_id: u64,
        pub subscription_level: Option<xai_core_entities::entities::SubscriptionLevel>, pub user_demographics: Option<Demographics> }
    impl ScoredPostsQuery { @ADS_ONLY@ } } }
mod ads { pub mod util { @GAP@ } #[path = "@T@/home-mixer/ads/user_load.rs"] pub mod user_load; }
use models::query::*; use params::*; use xai_core_entities::entities::SubscriptionLevel as L;
fn from_fn(f: impl Fn(usize) -> u64) -> [u64; 3] { [f(0), f(1), f(2)] }
fn try_from(n: i32) -> Option<usize> { if n < 0 { None } else { Some(n as usize) } }
fn from(n: u32) -> u64 { n as u64 }
const MAX: usize = 18446744073709551615;
fn main() { assert_eq!(MAX, usize::MAX); for n in [i32::MIN, -7, -1, 0, 1, 9, i32::MAX] { assert_eq!(try_from(n), usize::try_from(n).ok()); assert_eq!(from(n as u32), u64::from(n as u32)); assert_eq!(from_fn(|i| i as u64 * 3 + 1), std::array::from_fn(|i| i as u64 * 3 + 1)); }
    let mut s = String::new(); std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap();
    for l in s.lines() { let mut w = l.split(' '); let mut i = || w.next().unwrap().parse::<i128>().unwrap(); let mut p = xai_feature_switches::Params::default();
        let request_type = [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][i() as usize]; let is_bottom_request = i() != 0; let (request_id, user_id) = (i() as u64, i() as u64);
        let subscription_level = [None, Some(L::Basic), Some(L::Premium), Some(L::PremiumPlus)][i() as usize]; let user_demographics = if i() != 0 { Some(Demographics { user_state: i() as i32 }) } else { i(); None };
        macro_rules! lists { ($($n:ident)*) => { $( if i() != 0 { let k = i(); p.set($n, (0..k).map(|_| i() as u64).collect::<Vec<_>>()); } )* } } lists!(AdsUserStateKeepPct AdsUserStateSpacing AdsUserStateFirstAdAfterPosts AdsPageScoreKeepPct AdsPageScoreSpacing AdsOnlyTimelineViewerIds);
        if i() != 0 { p.set(ValueModelMode, ["weighted", "other"][i() as usize].to_string()); } if i() != 0 { p.set(AdsPageScoreLowThreshold, f64::from_bits(i() as u64)); } if i() != 0 { p.set(AdsPageScoreHighThreshold, f64::from_bits(i() as u64)); }
        if i() != 0 { p.set(AdsPageScoreTopK, i() as _); } if i() != 0 { p.set(AdsUserLoadEvenSpread, i() != 0); } if i() != 0 { p.set(AdsTopFirstAdAfterPosts, i() as u32); } if i() != 0 { p.set(AdsLaterKeepPct, i() as u64); } if i() != 0 { p.set(EnableAdsOnlyTimeline, i() != 0); }
        let told = format!("{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}", @GETS@);
        let q = ScoredPostsQuery { params: p, request_type, is_bottom_request, request_id, user_id, subscription_level, user_demographics };
        println!("{} # {} # {}", format!("{:?}", ads::user_load::UserAdLoad::for_request(&q)).replace(' ', ""), q.is_ads_only_timeline(), told.replace(' ', "")); } }
'''

DRIVER = r"""import LoadProof.Load
import OuterFilterProof.Model
open ForYou BlenderProof LoadProof
open ServerProof (Query)
abbrev Value := Val Unit
abbrev R := StateM (List String)
def int : R Int := modifyGet fun | x :: xs => (x.toInt!, xs) | [] => (0, [])
def natural : R Nat := return (← int).toNat
def flag : R Bool := return (← int) != 0
def maybeOf {α} (r : R α) : R (Option α) := do if ← flag then return some (← r) else return none
def many {α} (r : R α) : R (List α) := do (List.range (← natural)).mapM fun _ => r
@FLOATS@
partial def text : Value → String
  | .int n _ => toString n | .flt n _ => s!"f{n}" | .bool b => toString b | .str s => s!"\"{s}\"" | .none => "None" | .some v => s!"Some({text v})" | .list vs => s!"[{",".intercalate (vs.map text)}]"
  | .struct n fs => s!"{n}\{{",".intercalate (fs.map fun (f, v) => s!"{f}:{text v}")}}" | _ => "?"
def show_ : Res Value → String | .ok v => text v | .error e => s!"no answer: {repr e}"

def literal (m e : Nat) : Nat := f64 (Float.ofScientific m true e)
/-- A world with these fields and switches. A switch that is not set answers its declaration, read in Lean. -/
def reads (fields sets : List (String × Value)) : Reads Unit :=
  let plain : Reads Unit := { kind := fun _ => "", field := fun _ f => (fields.lookup f).getD .unit, method := fun _ _ _ => .unit, function := fun _ _ => .unit, literal
                              float := fun op d a b => if d then f64 (arith Float.floor Float.ofNat of64 op a b) else 0, floatOrder := fun _ a b => ordered (of64 a) (of64 b), convert := fun _ a => a, finite := fun _ a => (of64 a).isFinite
                              truncate := fun _ a => (of64 a).toUInt64.toNat }
  { plain with method := fun m _ as => match m, as with
    | "get", [.tag p] => (sets.lookup p).getD (match declared plain p with | .ok v => v | .error _ => .str "NOT DECLARED")
    | _, _ => .unit }

def types : List Entry.RequestType := [.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores]
def levels : List (Option String) := [none, some "SubscriptionLevel::Basic", some "SubscriptionLevel::Premium", some "SubscriptionLevel::PremiumPlus"]
def answer (line : String) : String := Id.run do
  let ((fields, sets, type, bottom, id, level, state), _) := (do
    let type := types.getD (← natural) .forYou
    let bottom ← flag; let id ← natural; let user ← natural
    let level := levels.getD (← natural) none
    let has ← flag; let u ← int
    let state := if has then some u else none
    let mut sets : List (String × Value) := []
    for p in ["AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts", "AdsPageScoreKeepPct", "AdsPageScoreSpacing", "AdsOnlyTimelineViewerIds"] do
      if let some l ← maybeOf (many natural) then sets := (p, nats l) :: sets
    if let some k ← maybeOf natural then sets := ("ValueModelMode", .str (["weighted", "other"].getD k "")) :: sets
    if let some k ← maybeOf natural then sets := ("AdsPageScoreLowThreshold", .flt k true) :: sets
    if let some k ← maybeOf natural then sets := ("AdsPageScoreHighThreshold", .flt k true) :: sets
    if let some k ← maybeOf natural then sets := ("AdsPageScoreTopK", nat k) :: sets
    if let some k ← maybeOf flag then sets := ("AdsUserLoadEvenSpread", .bool k) :: sets
    if let some k ← maybeOf natural then sets := ("AdsTopFirstAdAfterPosts", nat k) :: sets
    if let some k ← maybeOf natural then sets := ("AdsLaterKeepPct", nat k) :: sets
    if let some k ← maybeOf flag then sets := ("EnableAdsOnlyTimeline", .bool k) :: sets
    let fields : List (String × Value) := [("params", .struct "Params" []), ("request_type", .tag (ServerProof.typeTag type)), ("is_bottom_request", .bool bottom), ("request_id", nat id), ("user_id", nat user),
      ("subscription_level", opt (level.map .tag)), ("user_demographics", opt (state.map fun n => .struct "UserDemographics" [("user_state", .int n true)]))]
    return (fields, sets, type, bottom, id, level, state) : R _).run (line.splitOn " ")
  let R := reads fields sets
  let q : Query Unit := OuterFilter.Small.queryOf () []
  let get := fun p => asks R [] p
  let ns := fun p => match get p with | .list vs => vs.filterMap (fun | .int n _ => some n.toNat | _ => none) | _ => []
  let n := fun p => match get p with | .int n _ => n.toNat | .flt n _ => n | _ => 0
  let a : Asking := { type, bottom, id, level, state, pageKeep := ns "AdsPageScoreKeepPct", pageSpacing := ns "AdsPageScoreSpacing", mode := match get "ValueModelMode" with | .str s => s | _ => "", low := n "AdsPageScoreLowThreshold"
                      high := n "AdsPageScoreHighThreshold", topK := n "AdsPageScoreTopK", stateKeep := ns "AdsUserStateKeepPct", stateSpacing := ns "AdsUserStateSpacing", stateFirst := ns "AdsUserStateFirstAdAfterPosts"
                      even := get "AdsUserLoadEvenSpread" matches .bool true, topFirst := n "AdsTopFirstAdAfterPosts", laterKeep := n "AdsLaterKeepPct" }
  let load := show_ (loadOf R q)
  let tiers := !(type != .forYou || (a.pageKeep.isEmpty && a.pageSpacing.isEmpty) || a.mode != "weighted")
  let spec := if tiers || load == text (inOrder (a.load R).val) then "" else s!" THE FUNCTION OF THE THEOREM DIFFERS: {text (a.load R).val}"
  return s!"{load}{spec} # {show_ (adsOnlyOf R q)} # {"|".intercalate ([@NAMES@].map fun p => text (get p))} # {if tiers then "tiers" else ""}"

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  for l in ← IO.FS.lines args[0]! do out.putStrLn (answer l)
"""

# Edits that the comparison with Lean must notice: file, old, new.
LOAD_EDITS = {
    "a later page is thinned by default": (PARAM, '"rust_home_mixer_ads_later_keep_pct",\n    100', '"rust_home_mixer_ads_later_keep_pct",\n    90'),
    "the default keeps half of the ads": (LOAD, "keep_rate: 1.0,", "keep_rate: 0.5,"),
    "Premium does not matter": (LOAD, "Some(SubscriptionLevel::Premium | SubscriptionLevel::PremiumPlus)", "Some(SubscriptionLevel::Basic)"),
    "Following is thinned too": (LOAD, "    if query.request_type != RequestType::ForYou {\n        return 100;\n    }\n", ""),
    "one post more before the first ad": (LOAD, "(posts_before_first_ad as usize).saturating_sub(1)", "posts_before_first_ad as usize"),
    "less than half of the ads": (LOAD, "const MIN_KEEP_PCT: u64 = 50;", "const MIN_KEEP_PCT: u64 = 40;"),
    "an unknown state is the first": (LOAD, "unwrap_or(usize::MAX)", "unwrap_or(0)"),
    "ads only for everybody": (QUERY, "self.params.get(EnableAdsOnlyTimeline)\n            && self", "!self.params.get(EnableAdsOnlyTimeline)\n            || self"),
}


def edited(up, out, edit):
    """`home-mixer/` with one change."""
    file, old, new = edit
    shutil.copytree(up / "home-mixer", out / "home-mixer")
    path = out / file
    text = path.read_text()
    need(text.split("#[cfg(test)]")[0].count(old) == 1, f"{file} does not have {old[:60]!r} once")
    path.chmod(0o644)
    path.write_text(text.replace(old, new, 1))
    return out


def build_load(up, base, out, edit=None):
    out.mkdir()
    tree = edited(up, out / "tree", edit) if edit else up
    only = published(lambda f: (tree / f).read_text())["isAdsOnly"]
    gap = re.search(r"pub\(crate\) const MIN_REQUESTED_GAP: usize = \d+;", (tree / "home-mixer/ads/util.rs").read_text()).group(0)
    main = LOAD_MAIN.replace("@T@", tree.as_posix()).replace("@ADS_ONLY@", only).replace("@GAP@", gap).replace("@GETS@", ", ".join(f"p.get({n})" for n in SWITCHES))
    (out / "main.rs").write_text(main)
    run([*Delivery.RUSTC, "--crate-name", "harness", *Delivery.externs(base), "-L", base, "main.rs"], out)
    return out / "harness"


def load_cases(r):
    """Viewers and switches. The first 600 have no switch set."""
    odds = lambda p: int(r.random() < p)
    for k in range(LOADS):
        rare = lambda f, p=.4: [1, *f()] if k >= 600 and odds(p) else [0]
        some = lambda *xs: lambda: (lambda l: [len(l), *l])([r.choice(xs) for _ in range(r.randint(0, 9))])
        one = lambda *xs: lambda: [r.choice(xs)]
        state = r.choice([-2**31, -1, 2**31 - 1, *range(10), *range(10)])
        user = r.randint(0, 4)
        yield " ".join(map(str, [r.choice([0, 0, 0, 0, 1, 2, 3, 4]), odds(.5), r.getrandbits(64), user, r.choice([0, 0, 0, 1, 2, 3]), odds(.8), state,
                                 *rare(some(0, 30, 49, 50, 51, 73, 100, 120)), *rare(some(0, 1, 2, 3, 4, 7, 2**64 - 1)), *rare(some(0, 1, 2, 5, 30, 2**64 - 1)), *rare(some(0, 50, 73, 100), .15), *rare(some(0, 1, 4, 6), .15), *rare(some(0, 1, 2, 3)),
                                 *rare(one(0, 0, 1)), *rare(one(*map(BlenderPath.f64, (-1, .5, 2)))), *rare(one(*map(BlenderPath.f64, (.1, 3)))), *rare(one(0, 1, 20)), *rare(one(0, 1)), *rare(one(0, 1, 2, 3, 9, 2**32 - 1)),
                                 *rare(one(0, 40, 50, 73, 99, 100, 101, 150)), *rare(one(0, 1))]))


def bits(told):
    """Rust's floats as Lean prints them."""
    return re.sub(r"(?<![\w.\"])-?\d+\.\d+(?:e-?\d+)?", lambda m: f"f{BlenderPath.f64(m.group(0))}", told)


def quick(modules, lib, pool):
    """Compile these modules and what they import, without the proofs."""
    deps = {m: ds for top in modules for m, ds in closure(top).items()}
    def one(m):
        out = lib / (m.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", ROOT, "-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true", "-o", out, ROOT / (m.replace(".", "/") + ".lean")], ROOT, 600, env={**os.environ, "LEAN_PATH": str(lib), "LEAN_NUM_THREADS": "1"})
    in_order(deps, one, pool)


def closure(top):
    deps = {}
    def visit(m):
        file = ROOT / (m.replace(".", "/") + ".lean")
        if m not in deps and file.exists():
            deps[m] = [d for d in re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", file.read_text(), re.M) if (ROOT / (d.replace(".", "/") + ".lean")).exists()]
            for d in deps[m]:
                visit(d)
    visit(top)
    return deps


def in_order(deps, one, pool):
    left, running = dict(deps), {}
    while left or running:
        for m in [m for m, ds in left.items() if not any(d in left or d in running.values() for d in ds)]:
            running[pool.submit(one, m)] = m
            del left[m]
        for job in wait(running, return_when=FIRST_COMPLETED).done:
            job.result()
            del running[job]


def check_load(up, tmp, base, compiled, pool):
    programs = [pool.submit(build_load, up, base, tmp / f"load{i}", e) for i, e in enumerate([None, *LOAD_EDITS.values()])]
    lib = compiled
    if not lib:
        lib = tmp / "quick"
        quick(("LoadProof.Load", "OuterFilterProof.Model"), lib, pool)
    r = random.Random(SEED)
    cases = list(load_cases(r))
    floats = OuterComposition.slice_(BlenderPath.DRIVER, "def f64 (x : Float)", "def verdict : Int")
    (tmp / "LoadDriver.lean").write_text(DRIVER.replace("@FLOATS@", floats).replace("@NAMES@", ", ".join(f'"{n}"' for n in SWITCHES)))
    def lean(k):
        (tmp / f"load{k}.cases").write_text("\n".join(cases[k::WORKERS]))
        return run(["lean", "--run", "LoadDriver.lean", f"load{k}.cases"], tmp, 300, env={**os.environ, "LEAN_PATH": str(lib), "LEAN_NUM_THREADS": "1"}).splitlines()
    ours = [None] * len(cases)
    jobs = [pool.submit(lean, k) for k in range(WORKERS)]
    for k, job in enumerate(jobs):
        ours[k::WORKERS] = job.result()
    ask = lambda program: [bits(x) for x in run([program], tmp, input="\n".join(cases) + "\n").splitlines()]
    real = ask(programs[0].result())
    need(len(real) == len(cases), "a viewer without an answer")
    seen = Counter()
    default = real[0].split(" # ")[0]
    for case, a, b in zip(cases, real, ours):
        b, tiers = b.rsplit(" # ", 1)
        need(a == b, f"Rust and Lean differ\n  viewer {case}\n  rust {a}\n  lean {b}")
        load, only, _ = a.split(" # ")
        words = case.split(" ")
        premium = words[4] in ("2", "3")
        seen.update({"the default load": load == default, "another load": load != default, "page tiers": bool(tiers), "Premium with a switch set": premium and case.count(" 1 ") > 3, "a state of the user": "state:Some" in load and "later_thin" not in load,
                     "a later page thinned": "later_thin" in load, "a wait before the first ad": "first_slot:0" not in load, "ads only": only == "true"})
        need(not premium or load == default, f"a Premium viewer with another load: {case}")
        need(words[0] == "0" or load == default, f"another timeline with another load: {case}")
    need(all(x.split(" # ")[0] == default and x.split(" # ")[1] == "false" for x in real[:600]), "another load with no switch set")
    need(default == f"UserAdLoad{{keep_rate:f{BlenderPath.f64(1)},spacing:None,even_spread:false,first_slot:0,protect_first:false,seed:0,state:None,page:None}}", f"another default load: {default}")
    need(all(n >= 20 for n in seen.values()), f"too few viewers of a kind: {dict(seen)}")
    print(f"ok    load: {len(cases)} viewers have the same load, ads-only answer and 18 switch values in compiled Rust and in Lean. The 600 with no switch set have the default. Reached: " + ", ".join(f"{k} {n}" for k, n in seen.items()), flush=True)
    noticed = {what: sum(a != b for a, b in zip(ask(job.result()), real)) for what, job in zip(LOAD_EDITS, programs[1:])}
    need(all(noticed.values()), f"an edit went unnoticed: {noticed}")
    print(f"ok    load: {len(noticed)} edits of the Rust are noticed, by so many viewers: " + ", ".join(f"{k} {n}" for k, n in noticed.items()), flush=True)


# --- path ---------------------------------------------------------------------------

PATH_EDITS = {
    "34 places in the selector": (CONFIG, "pub const RESULT_SIZE: usize = 35;", "pub const RESULT_SIZE: usize = 34;"),
    "a cut at 40": (CONFIG, "    RESULT_SIZE + FEED_MODULE_SLOTS + MAX_JETFUEL_FRAMES_PER_RESPONSE;", "    40;"),
    "the default keeps half of the ads": (LOAD, "keep_rate: 1.0,", "keep_rate: 0.5,"),
    "the third filter takes every post for a served one": (ADJACENT, "let served: HashSet<u64> = query.served_ids.iter().copied().collect();", "let served: HashSet<u64> = query.served_ids.iter().copied().chain(candidates.iter().filter_map(post_tweet_id)).collect();"),
}
DEFAULT = "UserAdLoad{keep_rate:1.0,spacing:None,even_spread:false,first_slot:0,protect_first:false,seed:0,state:None,page:None}"
TAIL = OuterComposition.TAIL


def build_path(up, base, out, edit=None):
    """The program of checks/OuterComposition.py. Its selector also says how many posts and ads came to it and how many it chose."""
    def put(text, old, new):
        need(text.count(old) == 1, f"checks/OuterComposition.py has another {old!r}")
        return text.replace(old, new)
    out.mkdir()
    tree = edited(up, out / "tree", edit) if edit else up
    tail = put(TAIL, "let out = self.0.select(q, xs);", """let tally = |xs: &[FeedItem]| (xs.iter().filter(|x| matches!(x.item, Some(Item::Post(_)))).count(), xs.iter().filter(|x| matches!(x.item, Some(Item::Ad(_)))).count());
        let came = tally(&xs); let out = self.0.select(q, xs); let chosen = tally(&out.selected); let size = out.selected.len();""")
    tail = put(tail, 'format!("{} {len} {}{}", format!("{:?}"', 'format!("{} {} {} {} {size} {} {len} {}{}", came.0, came.1, chosen.0, chosen.1, format!("{:?}"')
    with LOCK:
        OuterComposition.TAIL = tail
        try:
            main, mods = OuterComposition.program(tree)
        finally:
            OuterComposition.TAIL = TAIL
    (out / "main.rs").write_text(main)
    (out / "selectors.rs").write_text(mods)
    own = [x for c in ("xai_account_recommendations_mixer_proto", "xai_prompts_thrift", "xai_candidate_pipeline", "stubs") for x in ("--extern", f"{c}={base}/lib{c}.rlib")]
    run([*Delivery.RUSTC, "--crate-name", "harness", *Delivery.externs(base), "--extern", f"xai_twittercontext_proto={base}/libstubs.rlib", *own, "-L", base, "main.rs"], out)
    return out / "harness"


case, ad = OuterComposition.case, OuterComposition.ad
PLAIN = OuterComposition.PLAIN
TWELVE = [ad(100 + i, 900 + i, 1 + 3 * i) for i in range(12)]
prompts = lambda n: [[i, 0] for i in range(n)]
SEEN = list(range(1, 36))
# The pages of `room`, `cut_too` and `unseen_ad`, with the modules of the choice, and posts and ads at the four steps.
NAMED = {
    "26 posts": (case(**PLAIN, count=26, ads=TWELVE), 1, ((26, 12), (26, 9), (26, 9), (26, 9))),
    "35 posts": (case(**PLAIN, count=35, ads=TWELVE), 1, ((35, 12), (26, 9), (26, 9), (26, 9))),
    "35 posts and 14 prompts": (case(**PLAIN, count=35, ads=TWELVE, prompts=prompts(14)), 14, ((35, 12), (26, 9), (26, 9), (25, 9))),
    "35 posts and 13 prompts": (case(**PLAIN, count=35, ads=TWELVE, prompts=prompts(13)), 13, ((35, 12), (26, 9), (26, 9), (26, 9))),
    "all served before": (case(**PLAIN, count=35, ads=[ad(100, 900, 1)], adjacent=1, served=SEEN), 1, ((35, 1), (34, 1), (34, 0), (34, 0))),
    "all served before, filter off": (case(**PLAIN, count=35, ads=[ad(100, 900, 1)], served=SEEN), 1, ((35, 1), (34, 1), (34, 1), (34, 1))),
    "none served before, filter on": (case(**PLAIN, count=35, ads=[ad(100, 900, 1)], adjacent=1, served=[99]), 1, ((35, 1), (34, 1), (34, 1), (34, 1))),
}


def path_cases(r):
    """Requests with X's blender, half of them with no switch of the load set."""
    for k in range(REQUESTS):
        step, first = r.choice([0, 3, 3, 4, 5]), r.choice([0, 1, 1, 2])
        ads = [[100 + i, r.randint(1, 40) if r.random() < .2 else 900 + i, 500 + i, first + step * i, r.choice([3, 3, 3, 1, 2, 4]), 0, 0] for i in range(r.choice([0, 1, 1, 2, 4, 7, 9, 12]))]
        load = [0, 0, 100, 0, 0, 0] if k % 2 else [r.choice([0, 4, 7]), r.choice([0, 1, 3]), r.choice([100, 50, 73]), 0, r.randint(0, 1), r.getrandbits(62)]
        served = {"served": [r.randint(100, 200)]} if r.random() < .3 else {}  # No post of Phoenix, as at the published defaults.
        yield case(r, blender=0, load=load, ads=ads, prompts=prompts(r.choice([0, 1, 2, 8, 12, 13, 14, 16, 20])), ads_only=0, **served)


def account(line, row):
    """The numbers of one request, and the first line of `Account` that is false. `None` if the request did not come back."""
    told, answer = row.split(" | ")[1:]
    if " > " not in answer:
        return None
    response, filtered, lost = ([x.split(":", 1)[1] for x in part.split()] for part in answer.split(" > "))
    posts, ads = (lambda xs: sum(x[0] == "P" for x in xs)), (lambda xs: sum(x[0] == "A" for x in xs))
    a, b, c, k, size, load, *_ = told.split(" ")
    a, b, c, k, size = map(int, (a, b, c, k, size))
    phoenix = len(OuterComposition.given(line) or [])
    numbers = [int(x) for x in line.split(" ")]
    at = 12 + 1  # after `pushed`
    served = set(numbers[at + 1:at + 1 + numbers[at]])
    fresh = not any(int(p[1:].split(",")[0]) in served for p in OuterComposition.given(line) or [])
    at += 1 + numbers[at] + 6  # what was served, the topic and the switches
    at += 1 + numbers[at]  # what the clients do
    sent = numbers[at]
    blank = sum(x == "P0,0,0,0,0,,," for x in lost)
    cut_posts, cut_ads = posts(lost) - blank, ads(lost) - (b - k)
    modules, pushed = size - c - k, posts(filtered)
    taken = k - ads(response) - cut_ads
    law = {
        "page": phoenix <= 35 and phoenix == a + pushed,
        "posts": phoenix == posts(response) + pushed + max(a + k - 35, 0) + cut_posts and blank == a - c,
        # The ads that the early filter took are those that the client sent and the selector did not get. If the source was off or failed, there are none.
        "ads": taken >= 0 and cut_ads >= 0 and (ads(filtered) == sent - b + taken or b == ads(filtered) == 0),
        "offered": k <= b <= sent,
        "late_idle": not fresh or taken == 0,
        "nine": k <= 9,
        "cut": cut_posts + cut_ads <= max(modules - 13, 0) and len(response) <= 48,
        "all_shown": pushed > 0 or modules > 13 or phoenix + k > 35 or posts(response) == phoenix,
        "quiet_page": pushed > 0 or modules > 13 or taken > 0 or phoenix - posts(response) == max(phoenix + ads(response) - 35, 0),
        "at_least": phoenix <= posts(response) + pushed + 9 + max(modules - 13, 0),
        "default_load": any(x != y for x, y in zip(numbers[1:7], [0, 0, 100, 0, 0, 0])) or load == DEFAULT,
    }
    return ((a, b), (c, k), (posts(response) + cut_posts, ads(response) + cut_ads), (posts(response), ads(response))), next((n for n, ok in law.items() if not ok), None), (phoenix, pushed, taken, cut_posts, cut_ads, modules, sent, fresh and numbers[7] == 1 and bool(served))


def check_path(up, tmp, base, pool):
    programs = [pool.submit(build_path, up, base, tmp / f"path{i}", e) for i, e in enumerate([None, *PATH_EDITS.values()])]
    r = random.Random(SEED + 1)
    cases = [c for c, _, _ in NAMED.values()] + list(path_cases(r))
    ask = lambda program: run([program], tmp, timeout=120, input="\n".join(cases) + "\n").splitlines()
    real = ask(programs[0].result())
    need(len(real) == len(cases), "a request without an answer")
    seen, done = Counter(), 0
    for (name, (_, modules, want)), c, row in zip(NAMED.items(), cases, real):
        got = account(c, row)
        need((got[2][5], got[0]) == (modules, want), f"{name}: Rust has {got[2][5]} modules and {got[0]}, and the theorem {modules} and {want}")
    for c, row in zip(cases, real):
        got = account(c, row)
        if not got:
            continue
        (came, chosen, _, shown), bad, (phoenix, pushed, taken, cut_posts, cut_ads, modules, sent, idle) = got
        need(not bad, f"{bad} fails\n  request {c}\n  Rust {row[:3000]}")
        done += 1
        seen.update({"nine ads cost nine posts": chosen[1] == 9 and phoenix - pushed == 35, "the pushed post is taken": pushed > 0, "the third filter takes an ad": taken > 0, "the cut takes a post": cut_posts > 0, "the cut takes an ad": cut_ads > 0,
                     "more posts lost than ads shown": phoenix - shown[0] > shown[1], "14 modules or more": modules > 13, "an ad taken before the selector": came[1] < sent and came[1] > 0, "an ad left out by the selector": chosen[1] < came[1], "the third filter on and no post of Phoenix served before": idle and chosen[1] > 0, "all posts and an ad shown": shown[1] > 0 and shown[0] == phoenix})
    need(all(n >= 5 for n in seen.values()), f"too few requests of a kind: {dict(seen)}")
    print(f"ok    path: {len(NAMED)} pages of the theorems have the same posts and ads at all four steps in compiled Rust, and {done} finished requests have every line of the count. Reached: " + ", ".join(f"{k} {n}" for k, n in seen.items()), flush=True)
    broken = {}
    for what, job in zip(PATH_EDITS, programs[1:]):
        broken[what] = Counter(got[1] for c, row in zip(cases, ask(job.result())) if (got := account(c, row)) and got[1])
        need(broken[what], f"the count does not notice the edit {what!r}")
    print(f"ok    path: {len(broken)} edits break the count: " + ", ".join(f"{k} ({', '.join(f'{n} {c}' for n, c in v.items())})" for k, v in broken.items()), flush=True)


# --- lean ---------------------------------------------------------------------------

def check_lean(tmp, compiled, pool):
    lib = tmp / "proofs"
    lib.mkdir()
    env = {**os.environ, "LEAN_PATH": f"{lib}:{compiled}", "LEAN_NUM_THREADS": "1"}
    deps = closure("AdLoadPath")
    own = {m: ds for m, ds in deps.items() if m.split(".")[0] in ("AdLoadPath", "LoadProof")}
    need({f"LoadProof.{p.stem}" for p in (ROOT / "LoadProof").glob("*.lean")} == set(own) - {"AdLoadPath"}, "AdLoadPath.lean does not import every module of LoadProof/")
    for m in own:
        plain = re.sub(r'r##".*?"##|/-.*?-/|--[^\n]*', " ", (ROOT / (m.replace(".", "/") + ".lean")).read_text(), flags=re.S)
        need(not re.search(Delivery.FORBIDDEN, plain), f"{m} uses a forbidden word")
    def one(m):
        out = lib / (m.replace(".", "/") + ".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", out, ROOT / (m.replace(".", "/") + ".lean")], ROOT, 600, env=env)
        replays.append(pool.submit(run, ["leanchecker", m], tmp, 600, env=env))
    replays = []
    in_order(own, one, pool)
    # The audit reports on the first module that it gets, so each one has its turn.
    audits = list(pool.map(lambda m: json.loads(run(["lean", "--run", ROOT / "Inventory/Audit.lean", m, *(x for x in own if x != m)], ROOT, 600, env=env)), own))
    for m, audit in zip(own, audits):
        need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= Delivery.ALLOWED_AXIOMS, f"{m}: axioms {audit['axioms']}, forbidden {audit['forbidden']}, swapped {audit['swapped']}")
    theorems = {t for audit in audits for t in audit["theorems"]}
    named = {t for c in json.loads((ROOT / "Inventory/claims/AdLoadPath.json").read_text()) for t in c["theorems"]}
    need(named and named <= theorems, f"the audit does not list {sorted(named - theorems)}")
    for job in replays:
        job.result()
    print(f"ok    lean: {len(own)} modules compile without warnings and pass the kernel again. {len(theorems)} theorems use no axiom but {', '.join(sorted(Delivery.ALLOWED_AXIOMS))}, and {len(named)} are in the claims", flush=True)


def main():
    args, only = sys.argv[1:], None
    if "--only" in args:
        at = args.index("--only")
        only = args[at + 1] if at + 1 < len(args) else ""
        del args[at:at + 2]
    if len(args) not in (1, 2) or only not in (None, "text", "load", "path", "lean") or only == "lean" and len(args) != 2:
        raise SystemExit(__doc__)
    up, compiled, start = Path(args[0]).resolve(), Path(args[1]).resolve() if len(args) == 2 else None, time.monotonic()
    wants = lambda part: only in (None, part)
    if wants("text"):
        check_text(up)
    with TemporaryDirectory(prefix="ad-load-path-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        if wants("load") or wants("path"):
            base = OuterComposition.build_base(up, tmp)
        if wants("load"):
            check_load(up, tmp, base, compiled, pool)
        if wants("path"):
            check_path(up, tmp, base, pool)
        if wants("lean") and compiled:
            check_lean(tmp, compiled, pool)
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
