"""Check BlenderPath.lean, then compare the text of `BlenderSelector` in Lean with the pinned Rust.

usage: python3 -B checks/BlenderPath.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library.

1. Every function in BlenderProof/Source*.lean is the published text, byte for byte, and names mean what they mean upstream: the table of
   functions, methods and constants that the Lean evaluator looks in has the right file for each.
2. BlenderPath.lean and its imports compile without warnings and use only the standard axioms.
3. `BlenderSelector::new().run` in Rust and `runSelector` in Lean, which evaluates the text, answer random requests for each of the six
   settings, an unknown one, and the timeline for ads only. The answers must be equal: each item with its position and all of its payload,
   in order, and what was not selected.
4. The pages of `BlenderPath.ad_costs_a_post` and the theorems after it run in Rust with no switch set. Rust gives the feeds that the theorems state. Then random
   pages of up to 35 posts run with ads and without, for each setting: without ads every post stays and none moves.
5. X's rules are changed one at a time, and the comparison must notice each change. So must the comparison of texts.

The Rust side reuses the stand-ins of checks/Delivery.py, which is not changed. Rust also says what is outside the text in Lean: the load
of `UserAdLoad::for_request`, the switches of the time gap and the plan of `frames::plan`. Everything is built in a private temporary directory.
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
SEED, CHUNKS, CASES, PAGES = 20261223, 2, 640, 3000
ADS = "home-mixer/ads/"
SELECTOR, CONFIG = "home-mixer/selectors/blender_selector.rs", "home-mixer/params/config.rs"

# --- 1. The texts. For each Lean module and upstream file: the Rust function and its Lean name, or only a name if they agree. `name#k` is
# --- the function `name` after k others of that name in the file. `=NAME` is a constant.
TEXTS = [
    ("Selector", "candidate-pipeline/selector.rs", "run:selectorRun"),
    ("Selector", SELECTOR, "new:newBlender select insert_prompts insert_who_to_follow insert_video_carousel drop_carousel_if_who_to_follow_present "
                           "pin_push_to_home insert_frames insert_planned_frames insert_feed_survey partition_feed_items"),
    ("Selector", "home-mixer/selectors/mod.rs", "build_non_selected select_ads_only"),
    ("Selector", ADS + "mod.rs", "blend_inner blend_inner_with_drops blend:blendAds"),
    ("Selector", CONFIG, "=RESULT_SIZE =PROMPTS_POSITION =WHO_TO_FOLLOW_POSITION =FEED_SURVEY_POSITION"),
    ("Util", ADS + "util.rs", "has_avoid is_high_risk is_medium_risk find_safe_gaps compute_spacing is_bsr_low_ad is_bsr_high_ad is_bsr_ias_ad "
                              "low_risk_block handle_block keyword_block should_drop_bsr_low should_drop_handle posts_to_feed_items "
                              "interleave_and_finalize =MIN_POSTS_FOR_ADS =MIN_REQUESTED_GAP =DEFAULT_SPACING"),
    ("Util", ADS + "drops.rs", "truncate_recording_drops"),
    ("Util", ADS + "neighbours.rs", "new:newRules new#2:newChecker fit compatible class:classOf tweet_id of:postClass of#1:classCounts assemble "
                                    "page_capacity unplaceable_drop safe_slot_estimate"),
    ("Slots", ADS + "slot_spread_blender.rs", "blend_inner_with_drops:slotSpread blend_with_load blend spread_slots assign pick nearest unpaired_drop "
                                              "low_risk_shortage_drop"),
    ("Slots", ADS + "user_load.rs", "tier for_page kept_count thin =MIN_KEEP_PCT =PAGE_TIERS"),
    ("Others", ADS + "partition_organic_blender.rs", "blend_inner:partitionOrganic blend_impl:partitionBlend"),
    ("Others", ADS + "safe_gap_blender.rs", "default:newSafeGap blend_inner:safeGap blend_impl:safeGapBlend assign_ads_to_gaps find_best_gap"),
    ("Others", ADS + "multi_risk_blender.rs", "blend_inner_with_drops:multiRisk blend_with_drops:multiRiskBlend"),
    ("Others", ADS + "time_gap_blender.rs", "normalized_dwell need_sec blend_inner:timeGap blend_impl:timeGapBlend push_post push_ad assemble_time_gap"),
    ("Least", ADS + "least_movement_blender.rs", "blend_inner_with_drops:leastMovement blend_with_drops:leastBlendWithDrops blend:leastBlend "
                                                 "select:leastSelect new:newLayout match_pairs augment is_strict_subset run membership place_tight "
                                                 "best_choice choices choice movement candidate_pairs nearest_to =SLACK_WEIGHT =FIRST_AD_SLACK_WEIGHT"),
]
# Where the evaluator looks for a file of the blender.
FILES = {"selector": SELECTOR, "ads": ADS + "mod.rs", "util": ADS + "util.rs", "neighbours": ADS + "neighbours.rs", "drops": ADS + "drops.rs",
         "slot_spread": ADS + "slot_spread_blender.rs", "user_load": ADS + "user_load.rs", "partition_organic": ADS + "partition_organic_blender.rs",
         "safe_gap": ADS + "safe_gap_blender.rs", "multi_risk": ADS + "multi_risk_blender.rs", "time_gap": ADS + "time_gap_blender.rs",
         "least_movement": ADS + "least_movement_blender.rs"}


def camel(name):
    first, *rest = name.lower().split("_")
    return first + "".join(x.capitalize() for x in rest)


def published(text, name, k):
    """The text of a function without its attributes, or of a constant."""
    if name[0] == "=":
        return re.search(rf"^(?:pub(?:\([a-z]+\))? )?const {name[1:]}: [^\n]*? = .*?;", text, re.M | re.S).group(0)
    found = list(re.finditer(rf"^( *)(?:pub(?:\([a-z]+\))? )?fn {name}\b", text, re.M))[k]
    end = re.compile(rf"^{found.group(1)}\}}$", re.M).search(text, found.end())
    part = text[found.start():end.end()]
    need(part.count("{") == part.count("}"), f"{name}: unbalanced braces")
    return part


def sources(read):
    """Lean module, Lean name, upstream file and text, in the order of the Lean files."""
    for module, path, names in TEXTS:
        text = read(path)
        for entry in names.split():
            rust_name, _, lean_name = entry.partition(":")
            name, _, k = rust_name.partition("#")
            yield module, lean_name or camel(name.lstrip("=")), path, published(text, name, int(k or 0))


def compare_texts(read):
    """The texts that differ from the published ones."""
    want = {}
    for module, name, path, text in sources(read):
        want.setdefault(module, []).append((path, name, text))
    wrong = []
    for module, rows in want.items():
        got, path = [], None
        for part in re.finditer(r'^-- (\S+\.rs)$|^blender_item (\w+) r##"(.*?)"##$', (ROOT / f"BlenderProof/Source{module}.lean").read_text(), re.M | re.S):
            path = part.group(1) or path
            if part.group(2):
                got.append((path, part.group(2), part.group(3)))
        need([r[:2] for r in got] == [r[:2] for r in rows], f"Source{module}.lean has other functions than the check")
        wrong += [r[1] for r, w in zip(got, rows) if r != w]
    return wrong


def check_texts(up):
    read = lambda path: (up / path).read_text()
    need(not compare_texts(read), f"not the published text: {compare_texts(read)}")
    rows = list(sources(read))
    # One letter less in any text must show.
    for _, name, path, text in rows:
        at = text.index("(") if "(" in text else text.index("=")
        spoiled = lambda p: read(p).replace(text, text[:at] + text[at + 1:], 1) if p == path else read(p)
        try:
            shown = name in compare_texts(spoiled)
        except (SystemExit, AttributeError, IndexError):
            shown = True
        need(shown, f"a change in {name} went unnoticed")
    # The tables of the evaluator give each name the file in which that function is.
    at = {name: path for _, name, path, _ in rows}
    evaluator = (ROOT / "BlenderProof/Eval.lean").read_text()
    table = re.findall(r'some \("(\w+)", Src\.(\w+)\)', evaluator)
    table += re.findall(r'blender "(\w+)" "\w+" Src\.(\w+)', evaluator)
    need(len(table) > 60, "the tables of Eval.lean were not found")
    for file, name in table:
        # Functions that another module declares are found through a `use` of the calling file.
        need(at[name] == FILES[file] or name in ("buildNonSelected", "selectAdsOnly"), f"{name} is in {at[name]}, not in {file}")
    # And the name is the one that the function has there.
    called = {lean: entry.partition(":")[0].partition("#")[0].lstrip("=") for _, _, names in TEXTS for entry in names.split() for lean in [entry.partition(":")[2] or camel(entry.lstrip("="))]}
    for name, lean_name in re.findall(r'"([\w:]+)" (?:=>|then) some \("\w+", Src\.(\w+)\)', evaluator) + re.findall(r'"(\w+)" => some Src\.(\w+)', evaluator):
        need(called[lean_name] == name.split("::")[-1] or "file =" in evaluator.split(f"Src.{lean_name})")[0].splitlines()[-1], f"{name} is not the name of {lean_name}")
    unused = set(at) - {name for _, name in table} - set(re.findall(r"some Src\.(\w+)", evaluator)) - {"selectorRun", "newBlender"}
    need(not unused, f"texts that nothing calls: {sorted(unused)}")
    params = re.sub(r"\s+", "", (up / "home-mixer/params/param.rs").read_text())
    for text in ('param!(AdsBlenderType,String,"rust_home_mixer_ads_blender","slot_spread")',
                 'param!(VideoCarouselPosition,u32,"rust_home_mixer_video_carousel_position",6)'):
        need(text in params, f"a default changed: {text}")
    # A page has at most 35 posts: `result_size` of the pipeline that ScoredPostsSource runs. The cut of the outer pipeline is another one.
    phoenix = re.sub(r"\s+", " ", read("home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs"))
    need("fn result_size(&self) -> usize { params::RESULT_SIZE }" in phoenix, "PhoenixCandidatePipeline has another result size")
    config = read(CONFIG)
    size = lambda name: re.search(rf"const {name}: usize =\s*([^;]+);", config).group(1)
    need(size("RESULT_SIZE") == "35" and "RESULT_SIZE" in size("FOR_YOU_MAX_RESULT_SIZE"), "the sizes of the lists have changed")
    return len(rows)


# --- 3. X's side. Added to the program that Delivery.py builds.

RUST = r'''
fn blend_item(r: &mut In) -> Item { let bits = |x: i64| (x >= 0).then(|| f32::from_bits(x as u32));
    match r.i() {
        0 => Item::Post(ScoredPost { tweet_id: r.u(), author_id: r.u(), retweeted_tweet_id: r.u(), retweeted_user_id: r.u(), quoted_user_id: r.u(), in_reply_to_tweet_id: r.u(),
            brand_safety_verdict: r.i() as i32, score: bits(r.i()).unwrap(), sfa_score: bits(r.i()), predicted_dwell_sec: bits(r.i()), ancestors: r.us(), ancestor_users: r.us(), tweet_text: words(r.list()).join(" ") }),
        1 => { let (id, place, risk) = (r.i(), r.i() as i32, r.i() as i32); let (handles, keywords) = (r.list(), words(r.list()));
            Item::Ad(AdIndexInfo { impression_id: id, insert_position: place, ad_adjacency_control: (risk >= 0).then(|| AdAdjacencyControl { brand_safety_risk: risk, handles, keywords }), ..Default::default() }) }
        2 => Item::WhoToFollow(WhoToFollowModule { id: r.u() }), 3 => Item::Prompt(Prompt { id: r.u() }), 4 => Item::PushToHome(PushToHomePost { id: r.u() }),
        5 => Item::Frame(Frame { route: r.0.next().unwrap().to_string(), occurrence: r.u() as u32, payload: r.u().to_string(), ..Default::default() }),
        6 => Item::FeedSurvey(FeedSurvey { id: r.u() }), _ => Item::VideoCarousel(VideoCarouselModule { ids: vec![r.u()] }) } }
fn blend_show(x: &FeedItem) -> String { let ids = |x: &[u64]| x.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(","); let opt = |x: Option<f32>| x.map_or(-1, |x| x.to_bits() as i64);
    format!("{}={}", x.position, match x.item.as_ref() { None => "none".into(), Some(Item::Post(p)) => format!("post:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}", p.tweet_id, p.author_id, p.retweeted_tweet_id, p.retweeted_user_id,
        p.quoted_user_id, p.in_reply_to_tweet_id, p.brand_safety_verdict, p.score.to_bits(), opt(p.sfa_score), opt(p.predicted_dwell_sec), ids(&p.ancestors), ids(&p.ancestor_users), p.tweet_text.replace(' ', ",")),
        Some(Item::Ad(a)) => format!("Ad:{}", a.impression_id), Some(Item::WhoToFollow(m)) => format!("WhoToFollow:{}", m.id), Some(Item::Prompt(m)) => format!("Prompt:{}", m.id), Some(Item::PushToHome(m)) => format!("PushToHome:{}", m.id),
        Some(Item::Frame(f)) => format!("frame:{}:{}:{}", f.route, f.occurrence, f.payload), Some(Item::FeedSurvey(m)) => format!("FeedSurvey:{}", m.id), Some(Item::VideoCarousel(m)) => format!("VideoCarousel:{}", m.ids[0]) }) }
fn blend_run(r: &mut In) -> String {
    let mut q = ScoredPostsQuery::default(); q.params.set(AdsBlenderType, r.0.next().unwrap().to_string());
    if r.b() { q.params.set(EnableAdsOnlyTimeline, true); q.params.set(AdsOnlyTimelineViewerIds, vec![0]); }
    let (spacing, first, keep, even, protect, seed) = (r.u(), r.u(), r.u(), r.b(), r.b(), r.u());
    if spacing > 0 { q.params.set(AdsUserStateSpacing, vec![spacing]); } if first > 0 { q.params.set(AdsUserStateFirstAdAfterPosts, vec![first + 1]); }
    if keep < 100 { q.params.set(AdsUserStateKeepPct, vec![keep]); } q.params.set(AdsUserLoadEvenSpread, even); if protect { q.params.set(AdsLaterKeepPct, 99); }
    q.user_demographics = Some(Demographics { user_state: 0 }); q.request_id = seed;
    let (keeps, spaces) = (r.us(), r.us()); if !keeps.is_empty() { q.params.set(AdsPageScoreKeepPct, keeps); q.params.set(AdsPageScoreSpacing, spaces); }
    let (low, high) = (r.i() as f64 / 4.0, r.i() as f64 / 4.0); q.params.set(AdsPageScoreLowThreshold, low); q.params.set(AdsPageScoreHighThreshold, high);
    q.params.set(AdsTimeGapMinOrganicGap, r.u() as u32); q.params.set(VideoCarouselPosition, r.u() as u32);
    let n = r.i(); let xs: Vec<_> = (0..n).map(|_| FeedItem { position: r.i() as i32, item: (r.i() != 0).then(|| blend_item(r)) }).collect();
    let frames: Vec<_> = xs.iter().filter_map(|x| match &x.item { Some(Item::Frame(f)) => Some(f.clone()), _ => None }).collect();
    let surveys = xs.iter().any(|x| matches!(x.item, Some(Item::FeedSurvey(_)))) as usize;
    let out = selectors::BlenderSelector::new().run(&q, xs, PipelineStage::Selector);
    let placed = out.selected.iter().filter(|x| matches!(x.item, Some(Item::Frame(_)))).count();
    let len = out.selected.len().saturating_sub(placed + surveys); let plan = crate::frames::plan(frames, len);
    let list = |xs: &[FeedItem]| xs.iter().map(blend_show).collect::<Vec<_>>().join(" ");
    let load = format!("{:?}", ads::user_load::UserAdLoad::for_request(&q)).replace(' ', "");
    format!("{} | {} | {load} {} {} {} {} {len} {}{}", list(&out.selected), list(&out.non_selected), q.is_ads_only_timeline() as u8, q.params.get(AdsTimeGapTSec).to_bits(), q.params.get(AdsTimeGapClampLo).to_bits(),
        q.params.get(AdsTimeGapClampHi).to_bits(), plan.len(), plan.iter().map(|(s, f)| format!(" {s} {}", f.payload)).collect::<String>()) }
'''
# The same with no switch set, or with only the setting of the ads blender. The answer ends with that setting.
RUST += r'''
fn plain_run(r: &mut In) -> String { let name = r.0.next().unwrap().to_string(); let mut q = ScoredPostsQuery::default(); if name != "-" { q.params.set(AdsBlenderType, name); }
    let n = r.i(); let xs: Vec<_> = (0..n).map(|_| FeedItem { position: r.i() as i32, item: (r.i() != 0).then(|| blend_item(r)) }).collect();
    let out = selectors::BlenderSelector::new().run(&q, xs, PipelineStage::Selector); let list = |xs: &[FeedItem]| xs.iter().map(blend_show).collect::<Vec<_>>().join(" ");
    format!("{} | {} | {}", list(&out.selected), list(&out.non_selected), q.params.get(AdsBlenderType)) }
'''

UTIL, NEAR, SLOT = ADS + "util.rs", ADS + "neighbours.rs", ADS + "slot_spread_blender.rs"
LEAST, TIME, LOAD = ADS + "least_movement_blender.rs", ADS + "time_gap_blender.rs", ADS + "user_load.rs"
# Single rule changes in X's code. The comparison must notice each one.
CHANGES = [
    (SELECTOR, "query.is_ads_only_timeline()", "false"),
    (SELECTOR, "prompts.into_iter().enumerate()", "prompts.into_iter().rev().collect::<Vec<_>>().into_iter().enumerate()"),
    (SELECTOR, "WHO_TO_FOLLOW_POSITION.saturating_sub(1)", "WHO_TO_FOLLOW_POSITION"),
    (SELECTOR, "WHO_TO_FOLLOW_POSITION as i32", "insert_idx as i32"),
    (SELECTOR, "position.saturating_sub(1)", "position"),
    (SELECTOR, "position as i32", "insert_idx as i32"),
    (SELECTOR, "video_carousel.filter(|_| wtf_modules.is_empty())", "video_carousel"),
    (SELECTOR, "(slot + already_inserted)", "slot"),
    (SELECTOR, "FEED_SURVEY_POSITION as i32", "insert_idx as i32"),
    (SELECTOR, "FEED_SURVEY_POSITION.saturating_sub(1)", "blended.len()"),
    (SELECTOR, "wtf_modules.into_iter().next()", "wtf_modules.into_iter().last()"),
    (SELECTOR, "push_to_home = Some(pth)", "push_to_home = push_to_home.or(Some(pth))"),
    (SELECTOR, "video_carousel = Some(c)", "video_carousel = video_carousel.or(Some(c))"),
    (SELECTOR, "feed_survey = Some(s)", "feed_survey = feed_survey.or(Some(s))"),
    # The payload of a post, a second copy of it, and its loss.
    (SELECTOR, "posts.push(post)", "posts.push(ScoredPost { score: post.score + 1.0, ..post })"),
    (SELECTOR, "posts.push(post)", "posts.extend([post.clone(), post])"),
    (SELECTOR, "posts.push(post)", "posts.insert(0, post)"),
    (SELECTOR, "posts.push(post)", "if !posts.contains(&post) { posts.push(post) }"),
    (SELECTOR, "input_post_count.saturating_sub(output_post_count)", "0"),
    ("home-mixer/selectors/mod.rs", "position as i32", "0"),
    (NEAR, "i as i32", "0"),
    (ADS + "partition_organic_blender.rs", "i as i32", "0"),
    (ADS + "multi_risk_blender.rs", "i as i32", "0"),
    (TIME, "i as i32", "0"),
    (UTIL, "requested >= MIN_REQUESTED_GAP", "true"),
    (UTIL, "score >= 1.0", "score > 1.0"),
    (UTIL, "post.quoted_user_id", "0"),
    (NEAR, "(posts - 2) / spacing", "(posts - 1) / spacing"),
    (NEAR, "truncate_recording_drops(&mut items, result_size, drops)", "truncate_recording_drops(&mut items, result_size + 1, drops)"),
    (SLOT, "k >= slots - remainder", "k < remainder"),
    (SLOT, "safe_free + low_free < 2", "safe_free < 2"),
    (LOAD, "kept.max(planned.min(1))", "kept"),
    (LOAD, "mean < self.low", "mean <= self.low"),
    (ADS + "partition_organic_blender.rs", "safe_count / 2", "safe_count / 3"),
    (ADS + "multi_risk_blender.rs", "medium_count / 2", "medium_count / 3"),
    (ADS + "safe_gap_blender.rs", "ideal - below <= above - ideal", "ideal - below < above - ideal"),
    (TIME, "self.t_sec * spacing.requested as f64", "self.t_sec * spacing.min as f64"),
    (LEAST, "matches!(fit, Fit::Compatible)", "true"),
    (LEAST, "Layout::new(n, spacing, compatible)", "Layout::new(n, 1, compatible)"),
]

# --- The same requests, answered by the text in Lean.

DRIVER = r'''import BlenderPath
open BlenderProof ForYou ServerProof

abbrev R := StateM (List String)
def word : R String := modifyGet fun | x :: xs => (x, xs) | [] => ("", [])
def int : R Int := return (← word).toInt!
def natural : R Nat := return (← int).toNat
def flag : R Bool := return (← int) != 0
def many {α} (r : R α) : R (List α) := do (List.range (← natural)).mapM fun _ => r
def bits : R (Option Nat) := do let x ← int; return if x < 0 then none else some x.toNat

structure Thing where
  kind : String
  id : Int
  place : Int := 0
  /-- `none` is an ad without `ad_adjacency_control`. -/
  risk : Option Nat := none
  handles : List Int := []
  keywords : List String := []
abbrev Value := Val Thing

def f64 (x : Float) : Nat := x.toBits.toNat
def of64 (x : Nat) : Float := Float.ofBits x.toUInt64
def f32 (x : Float32) : Nat := x.toBits.toNat
def of32 (x : Nat) : Float32 := Float32.ofBits x.toUInt32
def arith {α} [Add α] [Sub α] [Mul α] [Div α] (floor : α → α) (whole : Nat → α) (read : Nat → α) (op : String) (a b : Nat) : α :=
  match op with | "+" => read a + read b | "-" => read a - read b | "*" => read a * read b | "/" => read a / read b | "of" => whole a | _ => floor (read a)
def ordered {α} [LT α] [BEq α] [DecidableRel (α := α) (· < ·)] (a b : α) : Option Ordering :=
  if a < b then some .lt else if b < a then some .gt else if a == b then some .eq else none

def verdict : Int → String | 1 => "Safe" | 2 => "LowRisk" | 3 => "MediumRisk" | 4 => "HighRisk" | _ => "Unspecified"
def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
/-- A `TokenSequence`. -/
def tokens (ws : List String) : Value := .struct "TokenSequence" [("words", .list (ws.map .str))]
def hits (text word : Value) : Bool := match text with | .struct _ [(_, .list ws)] => ws.any (same word) | _ => false

def field (v : Value) (f : String) : Value := match v with
  | .load t => match f with
    | "insert_position" => .int t.place true
    | "impression_id" => .int t.id true
    | "ad_adjacency_control" => match t.risk with
      | none => .none
      | some r => .some (.struct "Control" [("handles", .list (t.handles.map (.int · true))), ("keywords", .list (t.keywords.map .str)),
          ("risk", .tag s!"BrandSafetyRiskLevel::{["BsrUnknown", "BsrLow", "BsrIas", "BsrNormal", "BsrHigh"].getD r "BsrUnknown"}")])
    | _ => .unit
  | .query _ => if f = "params" then .struct "Params" [] else .unit
  | _ => .unit

/-- The switches and answers that Rust reports. -/
structure Outside where
  blender : String
  adsOnly : Bool
  minGap : Nat
  carousel : Nat
  gap : List Nat
  load : Value
  len : Nat
  plan : List (Nat × String)

def method (o : Outside) (m : String) (v : Value) (as : List Value) : Value := match m, v, as with
  | "brand_safety_verdict", .seen p, [] => .tag s!"BrandSafetyVerdict::{verdict p.brandSafetyVerdict}"
  | "brand_safety_risk", .struct _ fs, [] => (fieldOf "risk" fs).getD .unit
  | "get", .struct "Params" _, [.tag p] => match p with
    | "AdsBlenderType" => .str o.blender
    | "VideoCarouselPosition" => nat o.carousel
    | "AdsTimeGapMinOrganicGap" => nat o.minGap
    | "AdsTimeGapTSec" => .flt (o.gap.getD 0 0) true | "AdsTimeGapClampLo" => .flt (o.gap.getD 1 0) true | "AdsTimeGapClampHi" => .flt (o.gap.getD 2 0) true
    | _ => .unit
  | "is_ads_only_timeline", _, [] => .bool o.adsOnly
  | "keywords", .struct _ fs, [] => match fieldOf "ad" fs with
    | .some (.load t) => if t.keywords.isEmpty then .none else .some (.struct "KeywordIndex" [("keywords", .list (t.keywords.map .str))])
    | _ => .unit
  | "first_match", .struct _ fs, [text] => match fieldOf "keywords" fs with | .some (.list ks) => opt (ks.find? (hits text)) | _ => .unit
  | "contains_keyword_sequence", text, [k] => .bool (hits text k)
  | _, _, _ => .unit

/-- `unit_hash`, which user_load.rs publishes and this comparison takes as given. -/
def unitHash (seed slot : UInt64) : Float :=
  let z := seed ^^^ ((slot + 1) * 0x9E3779B97F4A7C15)
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z >>> 11).toFloat / ((1 : UInt64) <<< 53).toFloat

def function (o : Outside) (f : String) (as : List Value) : Value := match f, as with
  | "tokenize_tweet_text", [.str t] => tokens (words t)
  | "ad_keywords", [.load t] => if t.keywords.isEmpty then .none else .some (.list (t.keywords.map fun k => .tup [.str k, .str k]))
  | "tokenize_ad_keywords", [.load t] => if t.keywords.isEmpty then .none else .some (.list (t.keywords.map .str))
  | "tokens_match_any_keyword", [text, .list ks] => .bool (ks.any (hits text))
  | "UserAdLoad::for_request", _ => o.load
  | "frames::plan", [.list fs, .int n _] => if n = o.len then
      .list (o.plan.filterMap fun p => (fs.find? fun | .frame f => f.payload == p.2 | _ => false).map fun f => .tup [nat p.1, f]) else .str "another length"
  | "dropped_ad", _ | "adjacency_drop", _ => .tag "DroppedAd"
  | "serving_limitation", _ => .str ""
  | "unit_hash", [.int a _, .int b _] => .flt (f64 (unitHash (UInt64.ofNat a.toNat) (UInt64.ofNat b.toNat))) true
  | _, _ => .unit

def reads (o : Outside) : Reads Thing where
  kind t := s!"Item::{t.kind}"
  field := field
  method := method o
  function := function o
  literal m e := f64 (Float.ofScientific m true e)
  float op d a b := if d then f64 (arith Float.floor Float.ofNat of64 op a b) else f32 (arith Float32.floor Float32.ofNat of32 op a b)
  floatOrder d a b := if d then ordered (of64 a) (of64 b) else ordered (of32 a) (of32 b)
  convert up a := if up then f64 (of32 a).toFloat else f32 (of64 a).toFloat32
  finite d a := if d then (of64 a).isFinite else (of32 a).isFinite
  truncate d a := if d then (of64 a).toUInt64.toNat else (of32 a).toUInt64.toNat

def item : R (Item Thing) := do
  match ← natural with
  | 0 =>
    return .post { tweetId := ← natural, authorId := ← natural, retweetedTweetId := ← natural, retweetedUserId := ← natural, quotedUserId := ← natural, inReplyToTweetId := ← natural
                   brandSafetyVerdict := ← int, score := (← bits).getD 0, sfaScore := ← bits, predictedDwellSec := ← bits, ancestors := ← many natural, ancestorUsers := ← many natural
                   tweetText := " ".intercalate ((← many natural).map fun k => s!"w{k}") }
  | 1 =>
    let id ← int; let place ← int; let risk ← bits; let handles ← many int; let keywords ← many natural
    -- An ad without `ad_adjacency_control` has no handles and no keywords.
    return .other { kind := "Ad", id, place, risk, handles, keywords := if risk.isNone then [] else keywords.map fun k => s!"w{k}" }
  | 5 => let route ← word; let occurrence ← natural; let payload ← word; return .frame { payload, route, occurrence, fetchRoute := route }
  | k => return .other { kind := ["", "", "WhoToFollow", "Prompt", "PushToHome", "", "FeedSurvey", "VideoCarousel"].getD k "", id := ← int }

def shown (x : FeedItem Thing) : String := s!"{x.position}=" ++ match x.item with
  | .post p =>
    let ids (l : List Nat) := ",".intercalate (l.map toString); let opt (x : Option Nat) : Int := match x with | some n => n | none => -1
    s!"post:{p.tweetId}:{p.authorId}:{p.retweetedTweetId}:{p.retweetedUserId}:{p.quotedUserId}:{p.inReplyToTweetId}:{p.brandSafetyVerdict}:{p.score}:{opt p.sfaScore}:{opt p.predictedDwellSec}:{ids p.ancestors}:{ids p.ancestorUsers}:{p.tweetText.replace " " ","}"
  | .frame f => s!"frame:{f.route}:{f.occurrence}:{f.payload}" | .unset => "none" | .other t => s!"{t.kind}:{t.id}"
def leftOver : Left Thing → String | .post => "0=post:0:0:0:0:0:0:0:0:-1:-1:::" | .ad t => s!"0=Ad:{t.id}"

def request : Query Thing := Small.queryOf { kind := "", id := 0 } (by constructor <;> exact .none)

def answer : R String := do
  let blender ← word; let adsOnly ← flag; let minGap ← natural; let carousel ← natural
  let gap := [← natural, ← natural, ← natural]
  let keep ← natural; let spacing ← bits; let even ← flag; let first ← natural; let protect ← flag; let seed ← natural
  let page ← if ← flag then do
      let low ← natural; let high ← natural; let keeps ← many natural; let spaces ← many natural; let top ← natural
      pure (.some (.struct "PageScoreTiers" [("low", .flt low true), ("high", .flt high true), ("keep_pct", nats keeps), ("spacing", nats spaces), ("top_k", nat top)]))
    else pure .none
  let load : Value := .struct "UserAdLoad" [("keep_rate", .flt keep true), ("spacing", opt (spacing.map nat)), ("even_spread", .bool even), ("first_slot", nat first), ("protect_first", .bool protect),
    ("seed", nat seed), ("state", .none), ("page", page)]
  let len ← natural
  let plan ← many (do return (← natural, ← word))
  let items ← many (do let position ← int; if ← flag then return (⟨position, ← item⟩ : FeedItem Thing) else return ⟨position, .unset⟩)
  match runSelector published (reads { blender, adsOnly, minGap, carousel, gap, load, len, plan }) 100000 request items with
  | .ok r => return s!"{" ".intercalate (r.items.map shown)} | {" ".intercalate (r.left.map leftOver)}"
  | .error w => return s!"no answer: {repr w}"

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line ≠ "" then IO.println (answer.run (line.splitOn " ")).1
'''


# --- Requests --------------------------------------------------------------------

BLENDERS = ["slot_spread", "slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "time_gap", "least_movement", "slot-spread"]


def f32(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


# Scores around the threshold 1.0, plus infinities, NaN, negative zero and the smallest value.
NAN = 0x7FC00000
SFA = [f32(0), f32(.5), f32(1), f32(1) - 1, f32(1) + 1, f32(3), f32(-2), 0x7F800000, 0xFF800000, NAN, 0x80000000, 1]


def requests(routes, seed, wild=False):
    """Head, items, their number and the IDs of the posts. The items are in any order, which the sources of For You do not give, and each has a position of its own. No post has a
    NaN as its score unless `wild`. See `check_nan`."""
    r = random.Random(seed)
    odds = lambda p: int(r.random() < p)
    lst = lambda xs: [len(xs), *xs]
    some = lambda sizes, hi: lst([r.randint(1, hi) for _ in range(r.choice(sizes))])
    def post(i, risk, hi, level):
        reply = odds(.2)
        score = f32(3) if level else f32(r.randint(-8, 40) / 4) if odds(.9) else NAN if wild else r.choice([x for x in SFA if x != NAN])
        return [0, i, r.randint(1, hi), r.choice([0] * 6 + [r.randint(1, 60)]), r.choice([0] * 4 + [r.randint(1, hi)]), r.choice([0] * 4 + [r.randint(1, hi)]),
                r.randint(1, 60) * reply, risk, score, r.choice([-1, r.choice(SFA)]), r.choice([-1, -1, *map(f32, (0, 1, 2, 4, 7.5, 22.5))]),
                *(some([1, 1, 2, 3], 60) if reply else [0]), *some([0, 0, 1, 2], hi), *some([0, 0, 1, 2], 9)]
    def ad(i, risks):
        picky = odds(.4)
        return [1, i, r.choice([0, 3 * i, 5 * i, r.randint(-2, 30)]), r.choice(risks),
                *(some([0, 1, 3], 12) if picky else [0]), *(some([0, 1, 2], 9) if picky else [0])]
    for k in range(CASES):
        count = r.choice([0, 1, 4, 5, 6, 8, 12, 20, 33, 36])
        risky = r.choice([[1], [0, 1, 2], [1, 1, 2, 3, 4], [2], [3, 4], [1, 3], [1, 1, 1, 2], [1, 7, -1], [1, 3, 3], [1, 1, 1, 1, 1, 4]])
        level, risks = odds(.2), r.choice([[-1, 0, 1, 1, 2, 2, 3, 4]] * 3 + [[4], [3]])
        run, risks_of = r.choice([1, 1, 2]), [r.choice(risky) for _ in range(count)]
        hi = r.choice([12, 40])
        some_of = lambda sizes: range(1, r.choice(sizes) + 1)
        items = [post(r.randint(1, 60), risks_of[i // run], hi, level) for i in range(count)] + [ad(i if odds(.95) else 1, risks) for i in some_of([0, 1, 2, 3, 5, 9])]
        if odds(.1) and count:
            items.append(items[0])
        if odds(.5):
            r.shuffle(items)
        rest = [[2, i] for i in some_of([0, 0, 1, 2])] + [[3, i] for i in some_of([0, 0, 1, 2, 4])] + [[4, i] for i in some_of([0, 0, 1, 2])]
        rest += [[5, r.choice(routes), r.randint(0, 5), i] for i in some_of([0, 0, 1, 4, 9])] + [[6, i] for i in some_of([0, 0, 1, 2])] + [[7, i] for i in some_of([0, 1, 1, 2])]
        rest += [None] * odds(.1)
        for x in rest:
            items.insert(r.randint(0, len(items)), x)
        tuned = [r.choice([0, 0, 1, 4, 7]), r.choice([0, 0, 1, 3, 9]), r.choice([100, 50, 50, 73, 90]), odds(.5), odds(.5), r.getrandbits(62)] if odds(.5) else [0, 0, 100, 0, 0, 0]
        paged = [*lst([r.choice([40, 60, 85, 100]) for _ in range(3)]), *lst([r.choice([0, 1, 4, 6]) for _ in range(3)]), 12, 20] if odds(.3) else [0, 0, 0, 0]
        head = [BLENDERS[k % 8], odds(.04), *tuned, *paged, r.choice([0, 1, 3, 5]), r.choice([0, 1, 6, 6, 9, 50])]
        yield head, [y for x in items for y in ([r.randint(-3, 9), 1, *x] if x else [r.randint(-3, 9), 0])], len(items), [x[1] for x in items if x and x[0] == 0]


def f64(x):
    return struct.unpack("<Q", struct.pack("<d", float(x)))[0]


def lean_line(request, told):
    """The request as Lean reads it, with what Rust said about the outside."""
    head, items, count, _ = request
    load, ads_only, t, lo, hi, length, plans, *plan = told.split()
    page = re.search(r"page:Some\(PageScoreTiers\{low:([^,]+),high:([^,]+),keep_pct:\[([^\]]+)\],spacing:\[([^\]]+)\],top_k:(\d+)\}\)", load)
    get = lambda name: re.search(rf"[{{,]{name}:([^,}}]+)", load).group(1)
    spacing = get("spacing")
    values = [f64(get("keep_rate")), -1 if spacing == "None" else spacing[5:-1], int(get("even_spread") == "true"), get("first_slot"), int(get("protect_first") == "true"), get("seed")]
    if page:
        keeps, spaces = page.group(3).split(","), page.group(4).split(",")
        values += [1, f64(page.group(1)), f64(page.group(2)), len(keeps), *keeps, len(spaces), *spaces, page.group(5)]
    else:
        need("page:None" in load, f"unreadable load: {load}")
        values.append(0)
    return " ".join(map(str, [head[0], ads_only, head[-2], head[-1], t, lo, hi, *values, length, plans, *plan, count, *items]))


# --- Steps -----------------------------------------------------------------------

def build_lean(tmp):
    """Everything that BlenderPath.lean imports, each module once, two at a time."""
    env = {**os.environ, "LEAN_PATH": str(tmp), "LEAN_NUM_THREADS": "2"}
    found = {}
    def visit(module):
        path = ROOT / (module.replace(".", "/") + ".lean")
        if module not in found and path.exists():
            found[module] = [d for d in re.findall(r"^(?:public |meta )*import (?:all )?(\S+)", path.read_text(), re.M) if (ROOT / (d.replace(".", "/") + ".lean")).exists()]
            for d in found[module]:
                visit(d)
    visit("BlenderPath")
    own = [m for m in found if m.split(".")[0] in ("BlenderPath", "BlenderProof")]
    for module in own:
        text = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
        plain = re.sub(r'r##".*?"##|/-.*?-/|--[^\n]*', " ", text, flags=re.S)
        need(not re.search(base.FORBIDDEN, plain), f"{module} uses a forbidden word")
    jobs = {}
    with ThreadPoolExecutor(2) as pool:
        def build(module):
            out = tmp / (module.replace(".", "/") + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", out, ROOT / (module.replace(".", "/") + ".lean")], ROOT, 1200, env=env)
        left = dict(found)
        while left or jobs:
            for module in [m for m, ds in left.items() if not any(d in left or d in jobs for d in ds)]:
                jobs[module] = pool.submit(build, module)
                del left[module]
            first = next((m for m, j in jobs.items() if j.done()), next(iter(jobs)))
            jobs.pop(first).result()
    audit = json.loads(run(["lean", "--run", ROOT / "Inventory/Audit.lean", "BlenderPath", *own], ROOT, 900, env=env))
    need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= base.ALLOWED_AXIOMS,
         f"axioms {audit['axioms']}, forbidden {audit['forbidden']}, swapped {audit['swapped']}")
    claims = json.loads((ROOT / "Inventory/claims/BlenderPath.json").read_text())
    named = {t for c in claims for t in c["theorems"]}
    need(named and named <= set(audit["theorems"]), f"the audit does not list {sorted(named - set(audit['theorems']))}")
    (tmp / "Driver.lean").write_text(DRIVER)
    return len(own), len(audit["theorems"])


def rust(binary, batch, change=None):
    env = {**os.environ, **({} if change is None else {"CHANGE": str(change)})}
    lines = "".join(f"B {' '.join(map(str, [*head, count, *items]))}\n" for head, items, count, _ in batch)
    return run([binary], binary.parent, input=lines, env=env).splitlines()


def lean(tmp, lines):
    return run(["lean", "--run", "Driver.lean"], tmp, 900, input="\n".join(lines) + "\n", env={**os.environ, "LEAN_PATH": str(tmp), "LEAN_NUM_THREADS": "1"}).splitlines()


def check_nan(binary, routes):
    """Three of the blenders sort posts by `partial_cmp(..).unwrap_or(Equal)`, which is no order if a score is NaN. Then `sort_by` may panic, and
    the request with it. Lean sorts anyway, so this comparison leaves such scores out, and this count shows why."""
    batch = list(requests(routes, SEED + 99, wild=True))
    lost = [q[0][0] for q, a in zip(batch, rust(binary, batch)) if a == "PANIC"]
    need(lost and not set(lost) & {"slot_spread", "safe_gap", "least_movement"}, f"panics with NaN scores have changed: {sorted(lost)}")
    return len(lost), len(batch), sorted(set(lost))


# --- Pages with and without ads -----------------------------------------------------

def page(n, verdict=lambda i: 1):
    return [[0, 1, 0, i, i, 0, 0, 0, 0, verdict(i), 0, -1, -1, 0, 0, 0] for i in range(1, n + 1)]


def wish(i, place, risk=3):
    return [0, 1, 1, i, place, risk, 0, 0]


def plain(binary, rows, change=None):
    """The feeds for rows of a setting and items, as kinds and IDs, and how many posts and ads are left out."""
    env = {**os.environ, **({} if change is None else {"CHANGE": str(change)})}
    lines = "".join(f"D {' '.join(map(str, [name, len(items), *(y for x in items for y in x)]))}\n" for name, items in rows)
    out = []
    for (name, _), answer in zip(rows, run([binary], binary.parent, input=lines, env=env).splitlines(), strict=True):
        if answer == "PANIC":
            out.append(None)
            continue
        chosen, left, setting = answer.split(" | ")
        need(setting == (name if name != "-" else "slot_spread"), f"another setting: {setting}")
        out.append(([tuple(x.partition("=")[2].split(":")[:2]) for x in chosen.split()], len(left.split())))
    return out


def told(*parts):
    """`3-5` are the posts 3 to 5, `ad100` is an ad."""
    out = []
    for part in parts:
        a, _, b = part.partition("-")
        out += [("Ad", a[2:])] if a.startswith("ad") else [("post", str(i)) for i in range(int(a), int(b or a) + 1)]
    return out


# The requests of BlenderProof/Reach.lean, with the feeds of its theorems.
RISKY, EDGES = (lambda i: 4 if i == 2 else 1), (lambda i: 1 if i in (1, 35) else 3)
WITNESSES = [
    ("-", page(35), (told("1-35"), 0)), ("-", page(35) + [wish(100, 1)], (told("1", "ad100", "2-34"), 1)),
    ("-", page(35, RISKY), (told("1-35"), 0)), ("-", page(35, RISKY) + [wish(100, 1)], (told("1", "ad100", "3", "2", "4-34"), 1)),
    ("-", page(35, EDGES), (told("1-35"), 0)), ("-", page(35, EDGES) + [wish(100, 1)], (told("1", "ad100", "35", "3-34"), 1)),
    ("-", page(35, lambda i: 4) + [wish(100, 1)], (told("1-35"), 1)), ("-", page(34) + [wish(100, 1)], (told("1", "ad100", "2-34"), 0)),
    ("safe_gap", page(35), (told("1-35"), 0)), ("safe_gap", page(35) + [wish(100, 34)], (told("1-34"), 2)),
    # Two wishes as far apart as an `i32` can say, and one further. This program checks for overflow.
    ("-", page(6) + [wish(100, 0), wish(101, 2**31 - 1)], (told("1", "ad100", "2-6"), 1)), ("-", page(6) + [wish(100, -1), wish(101, 2**31 - 1)], None),
]


def check_pages(binary):
    for (name, items, want), got in zip(WITNESSES, plain(binary, [x[:2] for x in WITNESSES]), strict=True):
        need(got == want, f"another feed for {name} {items}\n  Rust {got}\n  Lean {want}")
    r, report = random.Random(SEED), {}
    for name in ("-", *sorted(set(BLENDERS) - {"slot_spread", "slot-spread"})):
        asked = []
        for _ in range(PAGES):
            mix = r.choice([[1], [1, 2, 3, 4], [1, 1, 1, 4], [3, 4], [3, 4, 4, 4, 1], [4], [2]])
            posts = page(r.choice([5, 12, 20, 30, 31, 32, 33, 34, 35, 35, 35]), lambda i: r.choice(mix))
            asked.append((posts, [wish(100 + j, r.choice([3 * j, 5 * j, r.randint(0, 40)]), r.choice([3, 3, 1, 2, 4])) for j in range(r.randint(1, 12))]))
        alone, mixed = plain(binary, [(name, p) for p, _ in asked]), plain(binary, [(name, p + a) for p, a in asked])
        seen = report[name] = {k: 0 for k in ("lost", "lost with no ad in the feed", "lost more than ads", "moved", "lost not the last")}
        for (posts, _), without, (feed, _) in zip(asked, alone, mixed):
            n = len(posts)
            need(without == (told(f"1-{n}"), 0), f"{name}: a post is lost or moved without an ad: {posts}\n  {without}")
            kept = [int(i) for kind, i in feed if kind == "post"]
            ads, lost = len(feed) - len(kept), n - len(kept)
            seen["lost"] += lost > 0
            seen["lost with no ad in the feed"] += lost > 0 and not ads
            seen["lost more than ads"] += lost > ads
            seen["moved"] += kept != sorted(kept)
            seen["lost not the last"] += lost > 0 and sorted(kept) != list(range(1, n - lost + 1))
    # What notes/BlenderPath.md says of these answers. Only the control above is proved.
    default, gap = report["-"], report["safe_gap"]
    need(default["lost"] > 500 and default["lost not the last"] > 50 and default["moved"] > 500, f"the pages lose or move too few posts: {default}")
    need(gap["lost with no ad in the feed"] and not gap["moved"], f"safe_gap: {gap}")
    need(not any(x["lost with no ad in the feed"] or x["lost more than ads"] for name, x in report.items() if name != "safe_gap"), f"a post is lost to no ad: {report}")
    return report


def check_variety(rows):
    """The compared feeds must contain the cases that the Lean file is about."""
    counts = {}
    def seen(name, yes):
        counts[name] = counts.get(name, 0) + bool(yes)
    moved = {name: 0 for name in BLENDERS}
    for (head, _, _, ids), answer in rows:
        chosen, left, _ = answer.split(" | ")
        feed = [x.partition("=")[2] for x in chosen.split()]
        posts = [x for x in feed if x.startswith("post:")]
        came = iter(ids)
        moved[head[0]] += not all(int(x.split(":")[1]) in came for x in posts)
        for kind in ("Ad", "WhoToFollow", "Prompt", "PushToHome", "frame", "FeedSurvey", "VideoCarousel"):
            seen(kind, any(x.startswith(kind) for x in feed) and posts)
        seen(f"ads with {head[0]}", head[1] == 0 and posts and any(x.startswith("Ad:") for x in feed))
        seen("ads only", feed and all(x.startswith("Ad:") for x in feed) and head[1])
        seen("the same post twice", len(set(posts)) < len(posts))
        seen("a post left out", "post:" in left)
        seen("an ad left out", "Ad:" in left)
        seen("a position that is not the place", any(int(x.partition("=")[0]) != i for i, x in enumerate(chosen.split())))
    for name, n in counts.items():
        need(n >= 8, f"too few compared feeds with {name}: {n}")
    # `safe_gap` moves no post in these answers. This is seen, not proved.
    need(all((n == 0) == (name == "safe_gap") for name, n in moved.items()), f"answers with posts in another order: {moved}")
    return counts, moved


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    files = base.check_source(up)
    texts = check_texts(up)
    print(f"source: {files} pinned files, {texts} functions and constants with the published text, each where the evaluator looks for it")
    catalog = (up / "home-mixer/frames/catalog.rs").read_text().split("#[cfg(test)]")[0]
    routes = sorted(set(re.findall(r'"(/[^"]+)"', catalog))) + ["/unknown"]
    need('"T" => toy::run(r),' in base.MAIN, "checks/Delivery.py has changed its command table")
    base.MAIN = base.MAIN.replace('"T" => toy::run(r),', '"B" => blend_run(r), "D" => plain_run(r), "T" => toy::run(r),') + RUST
    base.CHANGES = CHANGES
    with TemporaryDirectory(prefix="blender-path-") as name, ThreadPoolExecutor(3) as pool:
        tmp = Path(name).resolve()
        proofs = pool.submit(build_lean, tmp)
        crates = base.build_base(up, tmp)
        changing = pool.submit(base.build_changed, up, crates, tmp)
        batches = [list(requests(routes, SEED + k)) for k in range(CHUNKS)]
        theirs = [rust(crates / "harness", b) for b in batches]
        for b, x in zip(batches, theirs):
            need(len(b) == len(x) and "PANIC" not in x, "a request panics in Rust, or has no answer")
        print("rust: with NaN scores, {} of {} requests panic, in {}".format(*check_nan(crates / "harness", routes)))
        pages = check_pages(crates / "harness")
        print(f"pages: {len(WITNESSES)} feeds as in Reach.lean. {PAGES} random pages of up to 35 posts for each setting keep every post in its place without ads. With ads:")
        for setting, seen in pages.items():
            print(f"  {setting.replace('-', 'no switch set')}: " + ", ".join(f"{n} {k}" for k, n in seen.items()))
        counts, moved = check_variety([row for b, x in zip(batches, theirs) for row in zip(b, x)])
        print("lean: {} modules, {} theorems, standard axioms only".format(*proofs.result()))
        feeds = [[a.rpartition(" | ")[0] for a in x] for x in theirs]
        lines = [[lean_line(q, a.rpartition(" | ")[2]) for q, a in zip(b, x)] for b, x in zip(batches, theirs)]
        for asked, x, y in zip(lines, feeds, pool.map(lambda b: lean(tmp, b), lines)):
            need(len(x) == len(y), f"{len(x)} Rust answers, {len(y)} Lean answers")
            for case, a, b in zip(asked, x, y):
                need(a == b, f"Rust and Lean differ\n  case {case[:2000]}\n  rust {a[:2500]}\n  lean {b[:2500]}")
        print(f"rust: {CHUNKS * CASES} answers of the selector agree, with order, positions, payloads and what was left out")
        print("variety: " + ", ".join(f"{n} {k}" for k, n in sorted(counts.items(), key=lambda x: x[1])[:6]))
        print("order: answers with posts in another order than they came: " + ", ".join(f"{n} {k}" for k, n in moved.items()))
        changed = changing.result()
        count = lambda change: sum(a != b for batch, x in zip(batches, feeds) for a, b in zip((y.rpartition(" | ")[0] for y in rust(changed, batch, change)), x))
        need(count(None) == 0, "the changeable program differs with nothing changed")
        noticed = [count(i) for i in range(len(CHANGES))]
        shown = [c for i, c in enumerate(CHANGES) if plain(changed, [x[:2] for x in WITNESSES], i) != [x[2] for x in WITNESSES]]
        need(plain(changed, [x[:2] for x in WITNESSES]) == [x[2] for x in WITNESSES], "the changeable program gives other pages with nothing changed")
        need(all(any(text == c[2] for c in shown) for text in ("posts.insert(0, post)", "truncate_recording_drops(&mut items, result_size + 1, drops)")), f"the fixed pages do not notice what they should: {shown}")
        missed = [c for c, n in zip(CHANGES, noticed) if n == 0]
        need(not missed, f"the comparison did not notice these changes: {missed}")
        print(f"sensitivity: all {len(CHANGES)} changed rules were noticed, the rarest in {min(noticed)} answers. The fixed pages notice {len(shown)}")


if __name__ == "__main__":
    main()
