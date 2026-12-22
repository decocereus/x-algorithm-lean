"""Check FeedComposition.lean, then compare its feed stage with the pinned Rust.

usage: python3 -B checks/FeedComposition.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The parts that
FeedComposition.lean joins have their own checks. This one covers the joins:

1. Every upstream file used here has the pinned digest, and the three positions
   and two defaults that the Lean file relies on are the published ones.
2. FeedComposition.lean and its imports compile without warnings and use only the
   standard axioms.
3. X's pipeline engine, two feed filters, `BlenderSelector` and the served-post
   filter run on random wire items. Lean's `select` must return the same items, in
   the same order, with the same `position` and payload.
4. Rules for positions, modules and brand-safety scores are changed one at a time
   in X's code, and the comparison must notice each change.

The Rust side reuses the stand-ins of checks/Delivery.py, which is not changed.
Everything is built in a private temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Delivery as base  # noqa: E402  the sibling check

ROOT = base.ROOT
need, run = base.need, base.run
IMPORTS = ["Entry", "Filters", "Retrieval", "FilterComposition", "Delivery", "RequestFlow"]
SEED, CHUNKS, CASES = 20261222, 2, 2000
SERVER_ROUTES = ["/cards/under_the_hood/heads", "/cards/under_the_hood/trace"]

# --- X's side: read wire items, run the For You stage lists in X's engine, print
# --- each item with its position. Added to the program that Delivery.py builds.

RUST = r'''
fn wire_item(r: &mut In) -> Item { let bits = |x: i64| (x >= 0).then(|| f32::from_bits(x as u32));
    match r.i() {
        0 => Item::Post(ScoredPost { tweet_id: r.u(), author_id: r.u(), retweeted_tweet_id: r.u(), retweeted_user_id: r.u(), quoted_user_id: r.u(), in_reply_to_tweet_id: r.u(),
            brand_safety_verdict: r.i() as i32, score: bits(r.i()).unwrap(), sfa_score: bits(r.i()), predicted_dwell_sec: bits(r.i()), ancestors: r.us(), ancestor_users: r.us(), tweet_text: words(r.list()).join(" ") }),
        1 => Item::Ad(AdIndexInfo { impression_id: r.i(), post_id: r.i(), author_id: r.i(), ad_adjacency_control: Some(AdAdjacencyControl { brand_safety_risk: r.i() as i32, ..Default::default() }), ..Default::default() }).finish(r),
        2 => Item::WhoToFollow(WhoToFollowModule { id: r.u() }), 3 => Item::Prompt(Prompt { id: r.u() }), 4 => Item::PushToHome(PushToHomePost { id: r.u() }),
        5 => Item::Frame(Frame { route: r.0.next().unwrap().to_string(), occurrence: r.u() as u32, payload: r.u().to_string(), ..Default::default() }),
        6 => Item::FeedSurvey(FeedSurvey::default()), _ => Item::VideoCarousel(VideoCarouselModule { ids: r.us() }) } }
fn wire_show(x: &FeedItem) -> String { format!("{}={}", x.position, match x.item.as_ref().unwrap() { Item::Post(p) => format!("post:{}", p.tweet_id), Item::Ad(a) => format!("ad:{}", a.impression_id),
    Item::WhoToFollow(m) => format!("follow:{}", m.id), Item::Prompt(m) => format!("prompt:{}", m.id), Item::PushToHome(m) => format!("push:{}", m.id), Item::Frame(f) => format!("frame:{}:{}:{}", f.route, f.occurrence, f.payload),
    Item::FeedSurvey(_) => "survey".into(), Item::VideoCarousel(m) => format!("carousel{}", m.ids.iter().map(|i| format!(":{i}")).collect::<String>()) }) }
fn wire(r: &mut In) -> String {
    let mut q = ScoredPostsQuery::default(); let blender = r.u() as usize;
    q.params.set(AdsBlenderType, ["slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "time_gap", "unknown"][blender].to_string());
    let (spacing, first, keep, even, protect, seed) = (r.u(), r.u(), r.u(), r.b(), r.b(), r.u());
    if spacing > 0 { q.params.set(AdsUserStateSpacing, vec![spacing]); } if first > 0 { q.params.set(AdsUserStateFirstAdAfterPosts, vec![first + 1]); }
    if keep < 100 { q.params.set(AdsUserStateKeepPct, vec![keep]); } q.params.set(AdsUserLoadEvenSpread, even); if protect { q.params.set(AdsLaterKeepPct, 99); }
    q.user_demographics = Some(Demographics { user_state: 0 }); q.request_id = seed;
    q.params.set(AdsTimeGapMinOrganicGap, r.u() as u32); q.params.set(VideoCarouselPosition, r.u() as u32);
    if r.b() { q.params.set(EnableAdsOnlyTimeline, true); q.params.set(AdsOnlyTimelineViewerIds, vec![0]); }
    q.params.set(EnableOrganicSameAuthorAdFilter, r.b()); q.params.set(EnableAdAdjacentServedFilter, r.b());
    q.push_to_home_post_id = if r.b() { Some(r.u()) } else { None }; q.served_ids = r.us();
    let n = r.i(); let xs: Vec<_> = (0..n).map(|_| FeedItem { position: 0, item: Some(wire_item(r)) }).collect();
    let slot = |x: &FeedItem| match x.item.as_ref().unwrap() { Item::Post(_) | Item::VideoCarousel(_) => 0, Item::Ad(_) => 1, Item::WhoToFollow(_) => 2, Item::Prompt(_) => 3, Item::PushToHome(_) => 4, Item::Frame(_) => 5, Item::FeedSurvey(_) => 7 };
    let sources = (0..8).map(|s| Box::new(Replay(xs.iter().filter(|x| slot(x) == s).cloned().collect(), s * 5 % 7)) as Box<dyn Source<_, _>>).collect();
    let filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![Box::new(filters::author::OrganicSameAuthorAdFilter), Box::new(filters::push::PushToHomeDedupFilter)];
    let line = Line { sources, filters, selector: Box::new(selectors::BlenderSelector::new()), post: vec![Box::new(filters::served::AdAdjacentServedFilter)], size: FOR_YOU_MAX_RESULT_SIZE, lost: Default::default() };
    now(line.execute(q)).selected_candidates.iter().map(wire_show).collect::<Vec<_>>().join(" ") }
'''

# Single rule changes in X's code. The comparison must notice each one.
SELECTOR, SERVED = "home-mixer/selectors/blender_selector.rs", "home-mixer/filters/ad_adjacent_served_filter.rs"
CHANGES = [
    (SELECTOR, "WHO_TO_FOLLOW_POSITION as i32", "insert_idx as i32"),
    (SELECTOR, "position as i32", "insert_idx as i32"),
    (SELECTOR, "FEED_SURVEY_POSITION as i32", "insert_idx as i32"),
    (SELECTOR, "(slot + already_inserted).max(next_index).min(blended.len())", "slot.max(next_index).min(blended.len())"),
    (SELECTOR, "wtf_modules.into_iter().next()", "wtf_modules.into_iter().last()"),
    (SELECTOR, "push_to_home = Some(pth)", "push_to_home = push_to_home.or(Some(pth))"),
    (SELECTOR, "video_carousel = Some(c)", "video_carousel = video_carousel.or(Some(c))"),
    ("home-mixer/selectors/mod.rs", "position as i32", "0"),
    ("home-mixer/ads/neighbours.rs", "i as i32", "0"),
    ("home-mixer/ads/partition_organic_blender.rs", "i as i32", "0"),
    ("home-mixer/ads/multi_risk_blender.rs", "i as i32", "0"),
    ("home-mixer/ads/time_gap_blender.rs", "i as i32", "0"),
    ("home-mixer/ads/util.rs", "score >= 1.0", "!(score < 1.0)"),
    (SERVED, "insert_count > 0 || !removed.is_empty()", "!removed.is_empty()"),
    (SERVED, "insert_count > 0 || !removed.is_empty()", "insert_count > 0"),
    (SERVED, "insert_count > 0 || !removed.is_empty()", "true"),
    ("home-mixer/filters/push_to_home_dedup_filter.rs", "post.retweeted_tweet_id != push_to_home_id", "true"),
    ("home-mixer/filters/organic_same_author_ad_filter.rs", "[post.author_id, post.retweeted_user_id]", "[post.author_id, 0]"),
]

# --- The same cases, answered by `select` in FeedComposition.lean.

DRIVER = r'''import FeedComposition
open ForYou FeedComposition

abbrev R := StateM (List String)
def word : R String := modifyGet fun | x :: xs => (x, xs) | [] => ("", [])
def int : R Int := return (← word).toInt!
def nat : R Nat := return (← int).toNat
def flag : R Bool := return (← int) != 0
/-- A `u64`, written as the `i64` with the same bits. -/
def id64 : R Nat := return ((← int) % 2 ^ 64).toNat
def many {α} (r : R α) : R (List α) := do (List.range (← nat)).mapM fun _ => r
def bits : R (Option Nat) := do let x ← int; return if x < 0 then none else some x.toNat

structure AdFacts where (name : String) (facts : XFilters.Ad) (pos : Int)

def item : R (Entry.Item × Option AdFacts) := do
  match ← nat with
  | 0 =>
    return (.post {
      tweetId := ← id64, authorId := ← id64, retweetedTweetId := ← id64, retweetedUserId := ← id64
      quotedUserId := ← id64, inReplyToTweetId := ← id64, brandSafetyVerdict := ← int
      score := (← bits).getD 0, sfaScore := ← bits, predictedDwellSec := ← bits, ancestors := ← many id64
      ancestorUsers := ← many id64, tweetText := " ".intercalate ((← many nat).map fun k => s!"w{k}") }, none)
  | 1 =>
    let name ← word; let post ← int; let author ← int; let risk ← nat; let pos ← int
    let handles ← many int; let keywords ← many nat
    return (.ad name, some { name, pos, facts := {
      postId := .ofInt post, author := .ofInt author, handles := handles.map .ofInt
      keywords := keywords.map fun k => s!"w{k}"
      risk := [XFilters.Risk.unknown, .low, .ias, .medium, .high].getD risk .unknown } })
  | 2 => return (.whoToFollow (← flag), none)
  | 3 => return (.prompt (.entry (← word)), none)
  | 4 => return (.pushToHome { tweetId := ← id64 }, none)
  | 5 =>
    let route ← word; let occurrence ← nat; let payload ← word
    return (.frame { payload, route, occurrence, fetchRoute := route }, none)
  | 6 => return (.survey, none)
  | _ => return (.carousel ((← many id64).map fun i => { tweetId := i }), none)

def shown (x : Entry.FeedItem) : String := s!"{x.position}=" ++ match x.item with
  | .post p => s!"post:{p.tweetId}" | .ad s => s!"ad:{s}" | .whoToFollow b => s!"follow:{b.toNat}"
  | .prompt (.entry i) => s!"prompt:{i}" | .prompt _ => "prompt" | .pushToHome p => s!"push:{p.tweetId}"
  | .frame f => s!"frame:{f.route}:{f.occurrence}:{f.payload}" | .survey => "survey" | .unset => "unset"
  | .carousel vs => "carousel" ++ String.join (vs.map fun v => s!":{v.tweetId}")

namespace Load
open Delivery
#LOAD#
end Load

def number (s : String) : Nat := (s.drop 1).toNat!

def answer : R String := do
  let kind ← nat; let spacing ← nat; let first ← nat; let keep ← nat; let even ← flag; let protect ← flag
  let seed ← nat; let minOrganic ← nat; let carousel ← nat; let adsOnly ← flag; let sameAuthor ← flag
  let avoidServed ← flag; let pushed ← flag; let push ← if pushed then some <$> id64 else pure none
  let served ← many id64; let items ← many item
  let ads := items.filterMap (·.2)
  let ad (s : String) : AdFacts := (ads.find? (·.name == s)).getD ⟨"", { postId := 0 }, 0⟩
  let blender : Delivery.Blender := match kind with
    | 0 => .slotSpread (Load.loadOf spacing first keep even protect seed)
    | 2 => .multiRisk | 3 => .safeGap | 4 => .timeGap { minOrganic } | _ => .partitionOrganic
  let filters : XFilters.Params := {
    enableOrganicSameAuthorAdFilter := sameAuthor, enableAdAdjacentServedFilter := avoidServed
    videoCarouselPosition := carousel }
  let w : Wiring := {
    base := { settings := fun _ => { adsOnly, filters }, ad := fun s => (ad s).facts }
    blender := fun _ _ => blender, impression := (·.toNat!), insertPosition := fun s => (ad s).pos
    keyword := number, found := fun t => ((t.splitOn " ").filter (· ≠ "")).map number }
  let q : Entry.Query := { queryOf false { viewerId := 9 } with pushToHomePostId := push, servedIds := served }
  return " ".intercalate ((select w q (items.map fun x => { item := x.1 })).map shown)

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line ≠ "" then IO.println (answer.run (line.splitOn " ")).1
'''


# --- Cases -----------------------------------------------------------------------

def f32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


# Scores around the threshold 1.0, plus infinities, NaN, negative zero and the smallest value.
SFA = [f32(0), f32(.5), f32(1), f32(1) - 1, f32(1) + 1, f32(3), f32(-2), 0x7F800000, 0xFF800000, 0x7FC00000, 0x80000000, 1]


def cases(routes, seed):
    r = random.Random(seed)
    odds = lambda p: int(r.random() < p)
    lst = lambda xs: [len(xs), *xs]
    def some(sizes, hi):
        return lst([r.randint(1, hi) for _ in range(r.choice(sizes))])
    def post(i, risky, hi):
        reply = r.random() < .2
        score = f32(r.randint(-8, 40) / 4) if odds(.8) else f32(r.uniform(-1e3, 1e3))
        return [0, i, r.choice([r.randint(1, hi)] * 9 + [-r.randint(1, 9)]), r.choice([0] * 6 + [r.randint(1, 60)]),
                r.choice([0] * 4 + [r.randint(1, hi)]), r.choice([0] * 4 + [r.randint(1, hi)]), r.randint(1, 60) * reply,
                r.choice(risky), score, r.choice([-1, r.choice(SFA)]), r.choice([-1, -1, *map(f32, (0, 1, 2, 4, 7.5, 22.5))]),
                *(some([1, 1, 2, 3], 60) if reply else [0]), *some([0, 0, 1, 2], hi), *some([0, 0, 1, 2], 9)]
    def ad(i):
        picky = odds(.4)
        return [1, i, 500 + i, r.choice([-3, 0, r.randint(1, 60), 900 + i]), r.choice([0, 1, 1, 2, 2, 3, 4]),
                r.choice([0, 3 * i, 5 * i, r.randint(-2, 30)]),
                *(lst([r.choice([r.randint(1, 12), -r.randint(1, 9)]) for _ in range(r.choice([0, 1, 3]))]) if picky else [0]),
                *(some([0, 1, 2], 9) if picky else [0])]
    for k in range(CASES):
        count = r.choice([0, 1, 3, 5, 6, 8, 12, 20, 30, 35, 35, 40])
        risky = r.choice([[1], [0, 1, 2], [1, 1, 2, 3, 4], [2], [3, 4], [1, 3], [1, 1, 1, 2], [1, 7, -1]])
        ids = r.sample(range(1, 200), count) if odds(.9) else [r.randint(1, 60) for _ in range(count)]
        ids = [i if odds(.97) else -i for i in ids]
        hi = r.choice([12, 40])
        some_of = lambda sizes: range(1, r.choice(sizes) + 1)
        # In the order of the feed sources, since the engine joins their answers in that order.
        items = [post(i, risky, hi) for i in ids] + [[7, 3, 40 + i, 50 + i, 60 + i] for i in some_of([0, 1, 1, 2])]
        items += [ad(i) for i in some_of([0, 1, 2, 3, 5, 9, 14])]
        items += [[2, odds(.5)] for _ in some_of([0, 0, 1, 2])] + [[3, i] for i in some_of([0, 0, 1, 2, 4])]
        items += [[4, i] for i in some_of([0, 0, 1, 2])]
        items += [[5, r.choice(routes), r.randint(0, 5), i] for i in some_of([0, 0, 1, 4, 12])]
        items += [[6] for _ in some_of([0, 1, 2])]
        tuned = [r.choice([0, 0, 1, 4, 7]), r.choice([0, 0, 1, 3, 9]), r.choice([100, 100, 50, 73, 90]), odds(.5), odds(.5),
                 r.getrandbits(62)] if odds(.4) else [0, 0, 100, 0, 0, 0]
        push = [1, r.choice(ids + [r.randint(1, 60)])] if odds(.6) else [0]
        served = [i for i in ids if odds(.3)] + [r.randint(1, 200)] if odds(.7) else []
        yield " ".join(map(str, [[0, 0, 1, 2, 3, 4, 5][k % 7], *tuned, r.choice([0, 1, 3, 5]), r.choice([0, 1, 6, 6, 9, 50]),
                                 odds(.04), odds(.6), odds(.6), *push, *lst(served), len(items), *(y for x in items for y in x)]))


# --- Steps -----------------------------------------------------------------------

def check_constants(up):
    config = (up / "home-mixer/params/config.rs").read_text()
    for name, value in ("WHO_TO_FOLLOW_POSITION: usize", 6), ("PROMPTS_POSITION: i32", 0), ("FEED_SURVEY_POSITION: usize", 12):
        need(f"pub const {name} = {value};" in config, f"{name} is not {value}")
    params = re.sub(r"\s+", "", (up / "home-mixer/params/param.rs").read_text())
    for text in ('param!(AdsBlenderType,String,"rust_home_mixer_ads_blender","slot_spread")',
                 'param!(VideoCarouselPosition,u32,"rust_home_mixer_video_carousel_position",6)'):
        need(text in params, f"a default changed: {text}")
    catalog = (up / "home-mixer/frames/catalog.rs").read_text().split("#[cfg(test)]")[0]
    routes = sorted(set(re.findall(r'"(/[^"]+)"', catalog)))
    need(len(routes) == 6 and not set(routes) & set(SERVER_ROUTES), f"catalog routes: {routes}")
    return routes


def build_lean(tmp):
    env = {**os.environ, "LEAN_PATH": str(tmp)}
    text = (ROOT / "FeedComposition.lean").read_text()
    need(not re.search(base.FORBIDDEN, re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)), "FeedComposition.lean uses a forbidden word")
    for module in [*IMPORTS, "FeedComposition"]:
        run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", tmp / f"{module}.olean", ROOT / f"{module}.lean"], tmp, 900, env=env)
    audit = json.loads(run(["lean", "--run", ROOT / "Inventory/Audit.lean", "FeedComposition", *IMPORTS], tmp, env=env))
    need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= base.ALLOWED_AXIOMS,
         f"axioms {audit['axioms']}, forbidden {audit['forbidden']}, swapped {audit['swapped']}")
    names = re.findall(r"^theorem (\S+)", text, re.M)
    missing = {f"ForYou.FeedComposition.{n}" for n in names} - set(audit["theorems"])
    need(names and not missing, f"the audit does not list {sorted(missing)}")
    # The ad load is a parameter in Lean. Delivery.py already states it in Lean for X's seeds.
    load = base.DRIVER[base.DRIVER.index("def unitHash"):base.DRIVER.index("def showCursor")]
    (tmp / "Driver.lean").write_text(DRIVER.replace("#LOAD#", load))
    return len(names)


def lean(tmp, batch):
    return run(["lean", "--run", "Driver.lean"], tmp, 900, input="\n".join(batch) + "\n", env={**os.environ, "LEAN_PATH": str(tmp)}).splitlines()


def rust(binary, batch, change=None):
    env = {**os.environ, **({} if change is None else {"CHANGE": str(change)})}
    return run([binary], binary.parent, input="".join(f"W {c}\n" for c in batch), env=env).splitlines()


def check_variety(answers):
    """The compared feeds must contain the cases that the Lean file is about."""
    feeds = [a.split() for a in answers]
    has = lambda kind: lambda f: any(x.split("=")[1].startswith(kind) for x in f)
    ads_only = lambda f: len(f) > 1 and all("=ad:" in x for x in f)
    pushed_twice = lambda f: any(f.count(x) for x in f if "=push:" in x) and has("carousel")(f)
    full = lambda f: len(f) == 48
    for name, test in {**{k: has(k) for k in ("post", "ad", "follow", "prompt", "push", "frame", "survey", "carousel")},
                       "only ads": ads_only, "push with carousel": pushed_twice, "48 items": full}.items():
        need(sum(map(test, feeds)) >= 20, f"too few compared feeds with {name}: {sum(map(test, feeds))}")
    need(not any(route in a for a in answers for route in SERVER_ROUTES), "X's blender placed a server route")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    files = base.check_source(up)
    routes = check_constants(up) + ["/unknown", *SERVER_ROUTES]
    print(f"source: {files} pinned files, positions, defaults and {len(routes) - 3} catalog routes as modelled")
    # Our command and our rule changes go into the program that the sibling builds.
    need('"T" => toy::run(r),' in base.MAIN, "checks/Delivery.py has changed its command table")
    base.MAIN = base.MAIN.replace('"T" => toy::run(r),', '"W" => wire(r), "T" => toy::run(r),') + RUST
    base.CHANGES = CHANGES
    with TemporaryDirectory(prefix="feed-composition-") as name, ThreadPoolExecutor(2) as pool:
        tmp = Path(name).resolve()
        proofs = pool.submit(build_lean, tmp)
        crates = base.build_base(up, tmp)
        changed = base.build_changed(up, crates, tmp)
        print(f"lean: {proofs.result()} theorems, standard axioms only")
        batches = [list(cases(routes, SEED + k)) for k in range(CHUNKS)]
        theirs = [rust(crates / "harness", b) for b in batches]
        ours = list(pool.map(lambda b: lean(tmp, b), batches))
        for batch, x, y in zip(batches, theirs, ours):
            need(len(batch) == len(x) == len(y), f"{len(batch)} cases, {len(x)} Rust answers, {len(y)} Lean answers")
            for case, a, b in zip(batch, x, y):
                need(a == b and a != "PANIC", f"Rust and Lean differ\n  case {case[:1500]}\n  rust {a[:1500]}\n  lean {b[:1500]}")
        check_variety(theirs[0] + theirs[1])
        print(f"rust: {CHUNKS * CASES} feeds agree, with positions and payloads")
        count = lambda change: sum(a != b for batch, x in zip(batches, theirs) for a, b in zip(rust(changed, batch, change), x))
        need(count(None) == 0, "the changeable program differs with nothing changed")
        noticed = [count(i) for i in range(len(CHANGES))]
        missed = [c for c, n in zip(CHANGES, noticed) if n == 0]
        need(not missed, f"the comparison did not notice these changes: {missed}")
        print(f"sensitivity: all {len(CHANGES)} single rule changes were noticed, the rarest in {min(noticed)} feeds")


if __name__ == "__main__":
    main()
