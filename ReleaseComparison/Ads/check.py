#!/usr/bin/env python3
"""Compare UserAdLoad::for_request at the declared defaults of two releases of xai-org/x-algorithm.

    python3 -B ReleaseComparison/Ads/check.py OLD_ROOT NEW_ROOT [--compiled DIR]

OLD_ROOT is a copy of 706805eb64838b32149655d53aad106794f71122 and NEW_ROOT one of 7e15606a396122627075f34345461fa9090c8ac2. Needs rustc on PATH and the Python standard library.
With --compiled it also needs lean, and DIR has to hold the compiled modules that ReleaseComparison.Ads.Example imports, and that module. Without it the last part is left out, and the output says so.

files     Each upstream file that is used has its known digest in both releases. Those that should be the same in both are.
text      The Lean texts are the published ones. LoadProof/Source.lean has the texts and the 18 declarations of the older release. The newer one has the same but for the three declarations in Source.lean.
rust      Both user_load.rs are compiled with their own params/. Each request of a grid must get the load that the theorems give for its release.
controls  The three defaults are swapped between the releases, together and one at a time. Then single lines are edited. Each program must change on exactly the requests that are predicted.
lean      The same requests in Lean: the text of for_request (`loadOf`) at both sets of defaults, and the function of the theorem (`Case.load`), against the compiled Rust.

What it does not show: which values X has set, which state a viewer has, or how many ads are on a page. xai_feature_switches and the types of the request are stand-ins, and `get` of the stand-in answers the declared
default. The grid is finite. Outside the values that the code compares with, one value stands for the others.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LOAD, UTIL, QUERY = "home-mixer/ads/user_load.rs", "home-mixer/ads/util.rs", "home-mixer/models/query.rs"
PARAMS = {name: f"home-mixer/params/{name}" for name in ("mod.rs", "param.rs", "config.rs")}
PARAM = PARAMS["param.rs"]
SAME = {
    LOAD: "66ac49bae9f23e7555f4f3537de734e8ee2a0330081b3c98bf31b3182e324c62",
    UTIL: "42c85b271fa78136f99fa7f862fb386b6997fd20433d0cbf7d423bcf641f89a1",
    PARAMS["mod.rs"]: "67931dbdf90c1636e371c8f1da13e2e454954c88e89135aa287663a9d16a2096",
    "home-mixer/selectors/blender_selector.rs": "24598a805da18b8a44a2ea0ff9679327aa553d728062410696ea30fe5e4abfe5",
    "home-mixer/query_hydrators/ads_user_state_query_hydrator.rs": "5b1d0d4a701ea3e7803144624869422b8315851dfbb1da098fda9e9162007fb5",
}
CHANGED = {
    PARAM: ("688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0", "8582d39d2ef3bef434fd95766fc5f4b81af92f6a7f55b037334374abf37faffb"),
    PARAMS["config.rs"]: ("0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1", "8689e9f9e06d1ac56fe7a668d55ecac00cd750c46524a95bb286426f3a553e94"),
    QUERY: ("63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611", "ce03cb8d74500ddf24a1547363c42246a01a9ace8230eb87cbfe26e55d1fbda1"),
}
KEEP, SPACING, FIRST = STATES = ("AdsUserStateKeepPct", "AdsUserStateSpacing", "AdsUserStateFirstAdAfterPosts")
SWITCHES = ("AdsBlenderType ValueModelMode AdsUserStateKeepPct AdsUserStateSpacing AdsUserStateFirstAdAfterPosts AdsPageScoreKeepPct AdsPageScoreSpacing AdsPageScoreLowThreshold AdsPageScoreHighThreshold "
            "AdsPageScoreTopK AdsUserLoadEvenSpread AdsTopFirstAdAfterPosts AdsLaterKeepPct EnableAdsOnlyTimeline AdsOnlyTimelineViewerIds EnableAdAdjacentServedFilter AdsTimeGapMinOrganicGap VideoCarouselPosition").split()
# Name in Lean, file, and how the text starts there. A function ends at the brace under its first letter.
TEXTS = [("forRequest", LOAD, "    pub(crate) fn for_request("), ("defaultLoad", LOAD, "    fn default() -> Self {"), ("fromQuery", LOAD, "    fn from_query("), ("isEnabled", LOAD, "pub(crate) fn is_enabled("),
         ("laterKeepPct", LOAD, "fn later_keep_pct("), ("topFirstSlot", LOAD, "fn top_first_slot("), ("topPageSlot", LOAD, "fn top_page_slot("), ("stateName", LOAD, "fn state_name("),
         ("isAdsOnly", QUERY, "    pub fn is_ads_only_timeline("), ("prodValueModel", LOAD, "const PROD_VALUE_MODEL: ")]


def need(ok, text):
    if not ok:
        raise SystemExit(f"FAIL  {text}")


def run(args, cwd, timeout=600, **more):
    done = subprocess.run([str(a) for a in args], cwd=cwd, text=True, capture_output=True, timeout=timeout, **more)
    need(done.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{(done.stdout + done.stderr)[:6000]}")
    return done.stdout


def once(text, old, new):
    need(text.count(old) == 1, f"the source does not have {old[:80]!r} once")
    return text.replace(old, new)


# --- files and text -----------------------------------------------------------------

def check_files(old, new):
    digest = lambda root, file: sha256((root / file).read_bytes()).hexdigest()
    for file, want in SAME.items():
        need(digest(old, file) == digest(new, file) == want, f"{file} is not the file of both releases")
    for file, wants in CHANGED.items():
        need((digest(old, file), digest(new, file)) == wants, f"{file} is not the file of its release")
    print(f"ok    files: {len(SAME)} files are the same in both releases, among them user_load.rs and the selector, and {len(CHANGED)} are those of their release", flush=True)


def declaration(params, name):
    found = re.findall(rf"^param!\(\s*{name},[^;]*\);", params, re.M)
    need(len(found) == 1, f"{name} is declared {len(found)} times")
    return found[0]


def published(root):
    """The texts of a release, by their names in Lean."""
    out = {}
    for name, file, start in TEXTS:
        text = (root / file).read_text().split("#[cfg(test)]")[0]
        need(text.count("\n" + start) == 1, f"{start.strip()!r} is not in {file} once")
        at, indent = text.index("\n" + start) + 1, len(start) - len(start.lstrip())
        end = text.index(";", at) + 1 if start.startswith("const") else text.index("\n" + " " * indent + "}", at) + indent + 2
        out[name] = text[at:end].strip()
    params = (root / PARAM).read_text()
    return out | {name: declaration(params, name) for name in SWITCHES}


def in_lean(file):
    return {name: text for _, name, text in re.findall(r'^(blender_item|rust_items) (\w+) r##"(.*?)"##$', (ROOT / file).read_text(), re.M | re.S)}


def check_text(old, new):
    before, after = published(old), published(new)
    base, own = in_lean("LoadProof/Source.lean"), in_lean("ReleaseComparison/Ads/Source.lean")
    need(set(own) == set(STATES), f"Source.lean has the texts {sorted(own)}")
    need(all(base.get(n) == t for n, t in before.items()), "LoadProof/Source.lean is not the older release")
    need({n for n in before if before[n] != after[n]} == set(STATES), "other texts than the three declarations differ between the releases")
    need(all((own.get(n) or base.get(n)) == t for n, t in after.items()), "the Lean texts are not the newer release")
    listed = re.search(r"def declarations .*?\[(.*?)\]", (ROOT / "ReleaseComparison/Ads/Source.lean").read_text(), re.S).group(1)
    want = [n if n in STATES else f"LoadProof.Src.{n}" for n in SWITCHES]
    need(re.sub(r"\s+", " ", listed).split(", ") == want, "Source.lean lists other declarations")
    for file, line in ((LOAD, "const MIN_KEEP_PCT: u64 = 50;"), (UTIL, "pub(crate) const MIN_REQUESTED_GAP: usize = 3;")):
        need((new / file).read_text().count(line) == 1, f"{file} does not have {line!r} once")
    # The stand-in for the query has these fields, with these types and variants.
    for root in (old, new):
        flat = re.sub(r"\s+", " ", (root / QUERY).read_text())
        need("pub enum RequestType { #[default] ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores, }" in flat, "RequestType has other variants")
        for field in ("request_type: RequestType", "is_bottom_request: bool", "params: Params", "request_id: u64", "user_demographics: Option<UserDemographics>", "subscription_level: Option<SubscriptionLevel>"):
            need(f"pub {field}," in flat, f"ScoredPostsQuery does not have {field}")
    print(f"ok    text: {len(TEXTS)} texts and {len(SWITCHES) - 3} declarations are the same in both releases and in Lean. The other 3 are the declarations of each", flush=True)


# --- rust ---------------------------------------------------------------------------

STUBS = r'''
pub mod entities { #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum SubscriptionLevel { Basic, Premium, PremiumPlus } }
#[derive(Clone, Default)] pub struct ScoredPost { pub score: f32 }
pub struct Receiver;
impl Receiver { pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {} pub fn observe_vm(&self, _: &str, _: &[(&str, &str)], _: f64) {} }
pub fn global_stats_receiver() -> Option<&'static Receiver> { None }
pub trait Param { type V; fn declared() -> Self::V; }
pub struct Params;
impl Params { pub fn get<P: Param>(&self, _: P) -> P::V { P::declared() } }
#[macro_export] macro_rules! param {
    ($n:ident, String, $k:literal, $d:expr) => { #[derive(Clone, Copy)] pub struct $n; impl $crate::Param for $n { type V = String; fn declared() -> String { String::from($d) } } };
    ($n:ident, $t:ty, $k:literal, $d:expr) => { #[derive(Clone, Copy)] pub struct $n; impl $crate::Param for $n { type V = $t; fn declared() -> $t { $d } } };
}
'''
CRATES = ("xai_core_entities", "xai_home_mixer_proto", "xai_stats_receiver", "xai_feature_switches")
MAIN = r'''
mod params;
mod models { pub mod query {
    #[derive(Clone, Copy, PartialEq, Debug)] pub enum RequestType { ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
    pub struct UserDemographics { pub user_state: i32 }
    pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub request_type: RequestType, pub is_bottom_request: bool, pub request_id: u64,
        pub subscription_level: Option<xai_core_entities::entities::SubscriptionLevel>, pub user_demographics: Option<UserDemographics> }
} }
mod ads { pub mod util { @GAP@ } pub mod user_load; }
use ads::user_load::{is_enabled, UserAdLoad};
use models::query::*;
use xai_core_entities::entities::SubscriptionLevel as Level;
fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    for line in text.lines() {
        let w: Vec<&str> = line.split(' ').collect();
        let q = ScoredPostsQuery {
            params: xai_feature_switches::Params,
            request_type: [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][w[0].parse::<usize>().unwrap()],
            is_bottom_request: w[1] == "1",
            subscription_level: [None, Some(Level::Basic), Some(Level::Premium), Some(Level::PremiumPlus)][w[2].parse::<usize>().unwrap()],
            user_demographics: if w[3] == "-" { None } else { Some(UserDemographics { user_state: w[3].parse().unwrap() }) },
            request_id: w[4].parse().unwrap(),
        };
        let load = UserAdLoad::for_request(&q);
        let counts: Vec<String> = (0..=12).map(|n| load.kept_count(n).to_string()).collect();
        let slots: Vec<String> = load.thin((0..12).map(|k| 3 * k).collect()).iter().map(|s| s.to_string()).collect();
        println!("{load:?}#{}#{}#{}", is_enabled(&q), counts.join(","), slots.join(","));
    }
}
'''


def build(root, out, edits=()):
    """`for_request` of a release with its own params. Each edit is a file, an old text and a new one."""
    out.mkdir()
    files = {file: (root / file).read_text() for file in (LOAD, UTIL, *PARAMS.values())}
    for file, old, new in edits:
        files[file] = once(files[file], old, new)
    (out / "params").mkdir()
    (out / "ads").mkdir()
    for name, file in PARAMS.items():
        (out / "params" / name).write_text(files[file])
    (out / "ads/user_load.rs").write_text(files[LOAD])
    gap = re.findall(r"^pub\(crate\) const MIN_REQUESTED_GAP: usize = \d+;$", files[UTIL], re.M)
    need(len(gap) == 1, "util.rs has no single MIN_REQUESTED_GAP")
    (out / "main.rs").write_text(once(MAIN, "@GAP@", gap[0]))
    stubs = out.parent / "libstubs.rlib"
    run(["rustc", "--edition", "2024", "-A", "warnings", *(x for c in CRATES for x in ("--extern", f"{c}={stubs}")), "-o", "harness", "main.rs"], out)
    return out / "harness"


NO_SUBSCRIPTION, BASIC, PREMIUM, PLUS = range(4)
MISSING = None
UNKNOWN = (-2**31, -1, 8, 9, 2**31 - 1)
NAMES = ("new", "near_zero", "very_light", "light", "medium_tweeter", "medium_non_tweeter", "heavy_non_tweeter", "heavy_tweeter")


def grid():
    """(kind, bottom, level, state, id). All kinds and levels, a missing state, all named states and five others, and three IDs."""
    return list(product(range(5), (False, True), range(4), (MISSING, *range(8), *UNKNOWN), (0, 1, 2**64 - 1)))


def line(case):
    kind, bottom, level, state, number = case
    return f"{kind} {int(bottom)} {level} {'-' if state is MISSING else state} {number}"


def reached(case):
    """For You, and not one of the two Premium levels."""
    return case[0] == 0 and case[2] in (NO_SUBSCRIPTION, BASIC)


def expected(case, newer):
    """What the theorems say, as (keep in %, spacing, first slot, seed, label): `Case.load` in Load.lean, and the default for the older release."""
    kind, bottom, level, state, number = case
    if not newer or not reached(case):
        return 100, None, 0, 0, None
    if state is MISSING:
        return 100, None, 0, number, None
    label = NAMES[state] if 0 <= state <= 7 else "unknown"
    if state in (6, 7):
        return 86, 3, 0, number, label
    return 100, None, 4 if not bottom and 1 <= state <= 5 else 0, number, label


def shown(load):
    """That load as Rust prints it."""
    keep, spacing, first, seed, label = load
    option = lambda x, text: "None" if x is None else f"Some({text})"
    return (f"UserAdLoad {{ keep_rate: {keep / 100}, spacing: {option(spacing, spacing)}, even_spread: false, first_slot: {first}, protect_first: false, seed: {seed}, "
            f"state: {option(label, chr(34) + str(label) + chr(34))}, page: None }}")


def check_rows(rows, cases, newer):
    for case, row in zip(cases, rows, strict=True):
        load, enabled, counts, slots = row.split("#")
        want = expected(case, newer)
        need(load == shown(want), f"request {line(case)}\n  Rust  {load}\n  Lean  {shown(want)}")
        need(enabled == str(newer and case[0] == 0).lower(), f"request {line(case)}: is_enabled answers {enabled}")
        counts, slots, planned = [int(x) for x in counts.split(",")], [int(x) for x in slots.split(",") if x], [3 * k for k in range(12)]
        if want[0] == 100:
            need(counts == list(range(13)) and slots == planned, f"request {line(case)}: a slot is lost at keep rate 1")
        else:
            need(all(want[0] * n // 100 <= c <= min(n, want[0] * n // 100 + 1) for n, c in enumerate(counts)), f"request {line(case)}: kept_count gives {counts}")
            need(slots == [s for s in planned if s in slots], f"request {line(case)}: thin gives {slots}")


def default_of(root, name):
    return declaration((root / PARAM).read_text(), name)


def check_rust(old, new, tmp):
    (tmp / "stubs.rs").write_text(STUBS)
    run(["rustc", "--edition", "2024", "-A", "warnings", "--crate-type", "rlib", "--crate-name", "stubs", "stubs.rs"], tmp)
    cases = grid()
    ask = lambda program: run([program], tmp, input="".join(line(c) + "\n" for c in cases)).splitlines()
    before, after = ask(build(old, tmp / "old")), ask(build(new, tmp / "new"))
    check_rows(before, cases, False)
    check_rows(after, cases, True)
    slots = lambda case: expected(case, True)[:3] != (100, None, 0)
    differ = {c for c, a, b in zip(cases, before, after) if a.split("#")[0] != b.split("#")[0]}
    need(differ == {c for c in cases if reached(c) and (c[3] is not MISSING or c[4] != 0)}, "the loads differ on other requests than default_iff says")
    print(f"ok    rust: {len(cases)} requests get the loads of the theorems in both releases. The loads differ on {len(differ)}, and the slot settings on {sum(map(slots, cases))} of these", flush=True)
    check_controls(old, new, tmp, cases, ask, before, after)
    return cases, before, after


# --- controls -----------------------------------------------------------------------

def state_is(*states):
    return lambda c: reached(c) and c[3] in states


def on_page(bottom, *states):
    return lambda c: reached(c) and c[1] == bottom and c[3] in states


def labelled(case):
    """The load of a For You request without the Premium return is not the default."""
    return case[3] is not MISSING or case[4] != 0


LEVELS = "Some(SubscriptionLevel::Premium | SubscriptionLevel::PremiumPlus)"
# What is edited in the newer release, and the requests on which the program must then answer something else.
EDITS = {
    "the first slot is not one less than the posts": ([(LOAD, "(posts_before_first_ad as usize).saturating_sub(1)", "posts_before_first_ad as usize")], on_page(False, 1, 2, 3, 4, 5)),
    "a bottom request is like the first page": ([(LOAD, "query.request_type != RequestType::ForYou || query.is_bottom_request", "query.request_type != RequestType::ForYou")], on_page(True, 1, 2, 3, 4, 5)),
    "Basic returns early, and not Premium": ([(LOAD, LEVELS, "Some(SubscriptionLevel::Basic)")], lambda c: c[0] == 0 and c[2] != NO_SUBSCRIPTION and labelled(c)),
    "Premium+ does not return early": ([(LOAD, LEVELS, "Some(SubscriptionLevel::Premium)")], lambda c: c[0] == 0 and c[2] == PLUS and labelled(c)),
    "every kind of request is enabled": ([(LOAD, "query.request_type == RequestType::ForYou\n        && (!query.params.get(AdsUserStateKeepPct)", "(!query.params.get(AdsUserStateKeepPct)")], lambda c: c[0] != 0),
    "a negative state is state 6": ([(LOAD, "unwrap_or(usize::MAX)", "unwrap_or(6)")], state_is(-2**31, -1)),
    "a state past the end of the list keeps half": ([(LOAD, ".unwrap_or(100)", ".unwrap_or(50)")], state_is(*UNKNOWN)),
    "a missing state is state 6": ([(LOAD, "query.user_demographics.as_ref().map(|d| d.user_state)", "query.user_demographics.as_ref().map(|d| d.user_state).or(Some(6))")], state_is(MISSING)),
    "a larger smallest spacing": ([(UTIL, "pub(crate) const MIN_REQUESTED_GAP: usize = 3;", "pub(crate) const MIN_REQUESTED_GAP: usize = 4;")], state_is(6, 7)),
    "a larger smallest keep rate": ([(LOAD, "const MIN_KEEP_PCT: u64 = 50;", "const MIN_KEEP_PCT: u64 = 90;")], state_is(6, 7)),
    "state 7 keeps 87": ([(PARAM, "vec![100, 100, 100, 100, 100, 100, 86, 86]", "vec![100, 100, 100, 100, 100, 100, 86, 87]")], state_is(7)),
    "state 0 waits for 5 posts": ([(PARAM, "vec![0, 5, 5, 5, 5, 5, 0, 0]", "vec![5, 5, 5, 5, 5, 5, 0, 0]")], on_page(False, 0)),
}


def check_controls(old, new, tmp, cases, ask, before, after):
    swap = lambda source, target, names: [(PARAM, default_of(source, n), default_of(target, n)) for n in names]
    # The three defaults alone make the difference, in both directions.
    need(ask(build(new, tmp / "new-with-old", swap(new, old, STATES))) == before, "the newer release with the three older defaults is not the older one")
    need(ask(build(old, tmp / "old-with-new", swap(old, new, STATES))) == after, "the older release with the three newer defaults is not the newer one")
    print("ok    controls: the three defaults, put into the other release, give the loads of the release that they come from", flush=True)
    edits = {f"{name} is empty again": (swap(new, old, [name]), wants) for name, wants in ((KEEP, state_is(6, 7)), (SPACING, state_is(6, 7)), (FIRST, on_page(False, 1, 2, 3, 4, 5)))} | EDITS
    seen = []
    for number, (what, (edit, wants)) in enumerate(edits.items()):
        rows = ask(build(new, tmp / f"edit{number}", edit))
        got, want = {c for c, a, b in zip(cases, rows, after, strict=True) if a != b}, {c for c in cases if wants(c)}
        need(got, f"nobody notices the edit {what!r}")
        wrong = [line(c) for c in cases if c in got ^ want]
        need(not wrong, f"the edit {what!r} changes {len(got)} requests and not {len(want)}. Wrong on {wrong[:3]}")
        seen.append(f"{what} {len(got)}")
    print(f"ok    controls: {len(seen)} edits change exactly the predicted requests: {', '.join(seen)}", flush=True)


# --- lean ---------------------------------------------------------------------------

DRIVER = r'''import ReleaseComparison.Ads.Example
open ReleaseComparison.Ads
abbrev Value := BlenderProof.Val Unit
def value : Value → String
  | .int n _ => toString n | .flt n _ => toString n | .bool b => toString b | .none => "-"
  | .some (.int n _) => toString n | .some (.str s) => s | _ => "?"
def fields : Value → String
  | .struct "UserAdLoad" fs => ",".intercalate (fs.map fun f => s!"{f.1}={value f.2}")
  | _ => "?"
def answer : BlenderProof.Res Value → String | .ok v => fields v | .error e => s!"no answer: {repr e}"
def kinds : List ForYou.Entry.RequestType := [.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores]
def levels : List (Option String) := [none, some "SubscriptionLevel::Basic", some "SubscriptionLevel::Premium", some "SubscriptionLevel::PremiumPlus"]
def row (line : String) : String := match line.splitOn " " with
  | [kind, bottom, level, state, id] =>
    let c : Case := ⟨kinds.getD kind.toNat! .forYou, bottom == "1", id.toNat!, levels.getD level.toNat! none, if state == "-" then none else some state.toInt!⟩
    let W := world dec23 c
    "#".intercalate [answer (LoadProof.loadOf (world dec18 c) query), answer (LoadProof.loadOf W query), fields (c.load W).val]
  | _ => "a line that is not a request"
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  for l in ← IO.FS.lines args[0]! do out.putStrLn (row l)
'''


def as_lean(row):
    """A load that Rust printed, as the driver prints it: the keep rate in thousandths."""
    inside = re.fullmatch(r"UserAdLoad \{ (.*) \}", row.split("#")[0]).group(1)
    pairs = [x.split(": ") for x in inside.split(", ")]
    plain = lambda v: "-" if v == "None" else re.sub(r'^Some\("?(.*?)"?\)$', r"\1", v)
    return ",".join(f"{k}={round(float(v) * 1000) if k == 'keep_rate' else plain(v)}" for k, v in pairs)


def check_lean(tmp, compiled, cases, before, after):
    need((compiled / "ReleaseComparison/Ads/Example.olean").exists(), "the folder of --compiled has no ReleaseComparison/Ads/Example.olean")
    (tmp / "Driver.lean").write_text(DRIVER)
    (tmp / "cases").write_text("".join(line(c) + "\n" for c in cases))
    rows = run(["lean", "--run", "Driver.lean", "cases"], tmp, 1800, env={**os.environ, "LEAN_PATH": str(compiled)}).splitlines()
    for case, got, a, b in zip(cases, rows, before, after, strict=True):
        want = "#".join([as_lean(a), as_lean(b), as_lean(b)])
        need(got == want, f"request {line(case)}\n  Lean  {got}\n  Rust  {want}")
    print(f"ok    lean: {len(cases)} requests get the same load from the text in Lean as from compiled Rust, at both sets of defaults, and from Case.load at the newer one", flush=True)


def main():
    args, compiled = sys.argv[1:], None
    if "--compiled" in args:
        at = args.index("--compiled")
        need(at + 1 < len(args), "--compiled needs a folder")
        compiled = Path(args[at + 1]).resolve()
        del args[at:at + 2]
    if len(args) != 2 or any(a.startswith("-") for a in args):
        raise SystemExit(__doc__)
    old, new = (Path(a).resolve() for a in args)
    check_files(old, new)
    check_text(old, new)
    with TemporaryDirectory(prefix="release-ads-") as folder:
        tmp = Path(folder).resolve()
        cases, before, after = check_rust(old, new, tmp)
        if compiled:
            check_lean(tmp, compiled, cases, before, after)
        else:
            print("left out  lean: no --compiled folder was given", flush=True)


if __name__ == "__main__":
    main()
