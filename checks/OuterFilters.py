#!/usr/bin/env python3
"""Check OuterFilters.lean and OuterFilterProof/ against an upstream checkout.

    python3 -B checks/OuterFilters.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte, those of the three `enable` methods in Activation.lean too.
   What the theorems take from the text around them must hold: the lists of For You's constructor, the published defaults, and that
   the functions that Lean leaves out as metrics cannot change the feed. Each of a list of altered copies must be noticed. The altered
   texts of OuterFilterProof/Edited.lean must be upstream with one edit each.
2. Upstream's three filters, `ads/util.rs`, `ads/drops.rs` and `params` are compiled with the stand-ins of checks/Delivery.py. For
   random feeds the program runs `enable` and `filter` of each. Lean runs the parsed texts and the functions of the theorems on the same
   feeds. The conditions, and the kept and removed items with positions, payloads and order, must agree.
3. The same feeds go through upstream's own `execute_stages`, with the three filters where For You has them, a source that gives the
   feed and a made-up selector. Lean gives `early` and `late`, the first 48 items and the rest. The response and what the side effects
   get must agree.
4. The same with edits of the texts. Compiled Rust must change, and Lean must follow it.
5. Cases with the answer written down here, in compiled Rust and in Lean: the feed of `third_reorders`, ads without an author, answers with and
   without ancestors, a pushed post that no other item stands for, the ID 0, and an ad that goes for a post beyond the cut.
   The small functions of OuterFilterProof/Refused.lean must give in Rust what the kernel checked for them.
6. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

This tests the reading of Rust and does not prove it. `RequestContext::parse` is not in the release: both sides use a made-up one. The
rules of brand safety run in Rust alone, and Lean reads their answers for each ad and post. Types, switches and Tokio are stand-ins.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Delivery  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 4000, 500, 4
HOME = "home-mixer/"
ORGANIC, PUSH, ADJACENT = (HOME + f"filters/{n}.rs" for n in ("organic_same_author_ad_filter", "push_to_home_dedup_filter", "ad_adjacent_served_filter"))
PARAMS, PIPELINE, SERVED = HOME + "params/param.rs", HOME + "candidate_pipeline/for_you_candidate_pipeline.rs", HOME + "filters/previously_served_posts_filter.rs"
SERVER, UTIL, DROPS = HOME + "server.rs", HOME + "ads/util.rs", HOME + "ads/drops.rs"
MINE, CONDITIONS = "OuterFilterProof/Source.lean", "Activation.lean"
# Name in Lean, Lean file, upstream file, how the item starts.
ITEMS = [
    ("organic", MINE, ORGANIC, "    fn filter("),
    ("push", MINE, PUSH, "    fn filter("),
    ("adjacent", MINE, ADJACENT, "    fn filter("),
    ("isAd", MINE, ADJACENT, "fn is_ad("),
    ("asAd", MINE, ADJACENT, "fn as_ad("),
    ("asPost", MINE, ADJACENT, "fn as_post("),
    ("postTweetId", MINE, ADJACENT, "fn post_tweet_id("),
    ("firstServedAdjacency", MINE, ADJACENT, "fn first_served_adjacency("),
    ("isEligibleNeighbour", MINE, ADJACENT, "fn is_eligible_neighbour("),
    ("isAdNeighbour", MINE, ADJACENT, "fn is_ad_neighbour("),
    ("findSwapInCandidate", MINE, ADJACENT, "fn find_swap_in_candidate("),
    ("insertEligibleNeighbour", MINE, ADJACENT, "fn insert_eligible_neighbour("),
    ("OrganicSameAuthorAdFilter", CONDITIONS, ORGANIC, "    fn enable("),
    ("PushToHomeDedupFilter", CONDITIONS, PUSH, "    fn enable("),
    ("AdAdjacentServedFilter", CONDITIONS, ADJACENT, "    fn enable("),
]
FILE_OF = {n: f for n, _, f, _ in ITEMS}
# Text that must be there once.
AROUND = {
    ORGANIC: ["impl Filter<ScoredPostsQuery, FeedItem> for OrganicSameAuthorAdFilter {\n"],
    PUSH: ["impl Filter<ScoredPostsQuery, FeedItem> for PushToHomeDedupFilter {\n"],
    # The enum of the two sides, and the heads of what Lean takes for metrics. None can write to the feed.
    ADJACENT: ["impl Filter<ScoredPostsQuery, FeedItem> for AdAdjacentServedFilter {\n", "enum Side {\n    Above,\n    Below,\n}\n",
               "fn classify_swap_failure(items: &[FeedItem], ad_idx: usize, served: &HashSet<u64>) -> &'static str {\n",
               "fn count_served_posts(items: &[FeedItem], served: &HashSet<u64>) -> (u64, u64) {\n", "fn emit_action_metrics(inserts: u64, drops: u64) {\n",
               "fn emit_swap_failure(reason: &'static str) {\n", "fn emit_ad_outcome(kept: u64, dropped: u64) {\n", "fn emit_ad_status(clean: u64, needs_action: u64) {\n",
               "fn emit_feed_status(needs_action: bool) {\n", "fn emit_feed_posts(served: u64, unserved: u64) {\n", "fn emit_unserved_bucket(unserved: u64) {\n"],
    DROPS: ["pub(crate) fn blocked_ad(ad: &AdIndexInfo, reason: AdDropReason, tweet_id: u64) -> DroppedAd {\n",
            "pub(crate) fn dropped_ad(ad: &AdIndexInfo, reason: AdDropReason) -> DroppedAd {\n"],
    PIPELINE: ["            Box::new(OrganicSameAuthorAdFilter),\n            Box::new(PushToHomeDedupFilter),\n", "Box::new(AdAdjacentServedFilter)"],
    # By default a served post is gone before For You gets it.
    SERVED: ["        enable_all || (query.is_bottom_request && req_context != ForegroundTruncate)\n", "            !related_post_ids_iter(c).any(|id| served_ids.contains(&id))\n"],
}
DEFAULTS = {"EnableOrganicSameAuthorAdFilter": "true", "EnableAdAdjacentServedFilter": "false", "EnableServedFilterAllRequests": "true"}
NUMBERS = """            for (i, item) in items.iter_mut().enumerate() {
                item.position = i as i32;
            }
"""
FIRST = "            while items.first().is_some_and(is_ad) {\n                removed.push(items.remove(0));\n            }\n"
# Edits that Rust and Lean both run: item, old text, new text. The first four are the texts of OuterFilterProof/Edited.lean. Rust would not
# come back from `isEligibleNeighbour`, so Lean alone runs that one. The loop would not end either without the test for a neighbour of an ad, or
# if the side above were taken for the side below.
EDITS = {
    "push": ("push", "post.tweet_id != push_to_home_id && post.retweeted_tweet_id != push_to_home_id", "post.tweet_id != push_to_home_id"),
    "organic": ("organic", "[post.author_id, post.retweeted_user_id]", "[post.author_id]"),
    "insertEligibleNeighbour": ("insertEligibleNeighbour", """
    let insert_at = match (c_idx < ad_idx, side) {
        (true, Side::Above) => ad_idx - 1,
        (true, Side::Below) => ad_idx,
        (false, Side::Above) => ad_idx,
        (false, Side::Below) => ad_idx + 1,
    };
    items.insert(insert_at, cand);
""", "\n"),
    "isEligibleNeighbour": ("isEligibleNeighbour", "    !served.contains(&post.tweet_id)\n        && !has_avoid(post)\n", "    !has_avoid(post)\n"),
    "no new positions": ("adjacent", NUMBERS, ""),
    "positions from 1": ("adjacent", "item.position = i as i32;", "item.position = i as i32 + 1;"),
    "new positions only after a drop": ("adjacent", "if insert_count > 0 || !removed.is_empty() {", "if !removed.is_empty() {"),
    "ads may lead": ("adjacent", FIRST, ""),
    "ads trimmed after any change": ("adjacent", "if drop_count > 0 {\n            while", "if drop_count + insert_count > 0 {\n            while"),
    "one side only": ("firstServedAdjacency", "        if below_served {\n            return Some((i, Side::Below));\n        }\n", ""),
    "the nearest from below": ("findSwapInCandidate", "Side::Above => left.into_iter().chain(right).collect()", "Side::Above => right.into_iter().chain(left).collect()"),
    "no brand safety": ("isEligibleNeighbour", "        && !has_avoid(post)\n", ""),
    "no excluded handles": ("isEligibleNeighbour", "        && !should_drop_handle(ad, Some(post), None)\n", ""),
    "ancestors do not count": ("organic", "\n                    .chain(post.ancestor_users.iter().copied())", ""),
    "a negative author counts": ("organic", ".is_none_or(|author|", ".is_some_and(|author|"),
    "the pushed post is dropped unasked": ("PushToHomeDedupFilter", "query.push_to_home_post_id.is_some()", "!query.push_to_home_post_id.is_some()"),
    "on for older posts": ("AdAdjacentServedFilter", "        if query.is_bottom_request {\n            return false;\n        }\n", ""),
    "on at launch": ("AdAdjacentServedFilter", "                | RequestContext::Launch\n", ""),
}
FOUR, LEAN_ONLY = list(EDITS)[:4], "isEligibleNeighbour"


def fail(text):
    raise SystemExit(f"OuterFilters: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def read_files(up):
    return {n: (up / n).read_bytes().decode() for n in {*FILE_OF.values(), *AROUND, PARAMS, SERVER, UTIL}}


def upstream(files):
    return {name: ServerPath.grab(files[file], start, file) for name, _, file, start in ITEMS}


def items_of(path, macro):
    text = (ROOT / path).read_bytes().decode()
    return dict(re.findall(macro + r' (\w+) r##"(.*?)"##$', text, re.M | re.S))


def embedded():
    mine, conditions = items_of(MINE, "feed_item"), items_of(CONDITIONS, "rust_item")
    need(list(mine) == [n for n, file, _, _ in ITEMS if file == MINE], f"{MINE} does not hold the twelve items alone")
    return {**mine, **{n: conditions.get(n) for n, file, _, _ in ITEMS if file == CONDITIONS}}


def outside_tests(text):
    return text.split("#[cfg(test)]")[0]


def problems(files, have):
    try:
        want = upstream(files)
    except (ValueError, SystemExit) as e:
        return [str(e)]
    bad = [f"{n} is not upstream's text" for n in want if have.get(n) != want[n]]
    for file, texts in AROUND.items():
        bad += [f"{file}: {t.strip()[:70]!r} is there {files[file].count(t)} times" for t in texts if outside_tests(files[file]).count(t) != 1]
    for name, value in DEFAULTS.items():
        found = re.findall(rf'param!\(\s*{name},\s*bool,\s*"[^"]*",\s*(\w+),?\s*\);', files[PARAMS])
        bad += [] if found == [value] else [f"the default of {name} is {found}"]
    # Only the timeline method copies the context of the request into the query (`OuterFilters.at_launch`).
    plain = ServerPath.grab(files[SERVER], "    async fn get_for_you_feed(\n        &self,\n        request:", SERVER)
    urt = ServerPath.grab(files[SERVER], "    async fn get_for_you_feed_urt(\n        &self,\n        request:", SERVER)
    bad += [] if "request_context" not in plain and "query.request_context = request_context;" in urt else ["the methods of server.rs take the context otherwise"]
    return bad


def altered(files, have):
    """Each copy with one change must be noticed."""
    count = 0
    for name, _, file, _ in ITEMS:
        text = have[name]
        i = len(text) // 2
        copy = text[:i] + ("x" if text[i] != "x" else "y") + text[i + 1:]
        need(problems(files, {**have, name: copy}), f"a change in the Lean text of {name} went unnoticed")
        need(problems({**files, file: files[file].replace(text, copy)}, have), f"a change in the Rust text of {name} went unnoticed")
        count += 2
    for file, texts in AROUND.items():
        for t in texts:
            need(problems({**files, file: files[file].replace(t, t[:-2] + "?" + t[-1])}, have), f"{file}: a change of {t[:50]!r} went unnoticed")
            count += 1
    for name, value in DEFAULTS.items():
        copy = re.sub(rf'({name},\s*bool,\s*"[^"]*",\s*){value}', rf'\g<1>{"false" if value == "true" else "true"}', files[PARAMS])
        need(problems({**files, PARAMS: copy}, have), f"another default of {name} went unnoticed")
        count += 1
    return count


# --- Rust ---------------------------------------------------------------------------

PARSE = """impl RequestContext { pub fn parse(s: &str) -> Self { match s { "ptr" => Self::PullToRefresh, "launch" => Self::Launch, "signup" => Self::Signup,
            "truncate" => Self::ForegroundTruncate, "gap" => Self::Gap, _ => Self::Other } } }"""

MAIN = r'''#![allow(dead_code, unused, async_fn_in_trait)]
mod ads { #[path = "@U@/home-mixer/ads/drops.rs"] pub mod drops; #[path = "@U@/home-mixer/ads/util.rs"] pub mod util; }
#[path = "@U@/home-mixer/params/mod.rs"] mod params;
mod filters { #[path = "@ADJACENT@"] pub mod served; #[path = "@ORGANIC@"] pub mod author; #[path = "@PUSH@"] pub mod push; }
mod models { pub mod query {
    #[derive(Clone, Default)] pub struct ScoredPostsQuery { pub params: xai_feature_switches::Params, pub is_bottom_request: bool, pub served_ids: Vec<u64>,
        pub request_context: String, pub push_to_home_post_id: Option<u64>, pub ad_drops: std::sync::Arc<crate::ads::drops::AdDrops> }
    impl std::fmt::Debug for ScoredPostsQuery { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Query") } }
    impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for ScoredPostsQuery { fn params(&self) -> &xai_feature_switches::Params { &self.params } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
} }
use models::query::ScoredPostsQuery as Q; use params::*; use xai_home_mixer_proto::{feed_item::Item, *}; use xai_recsys_proto::*;
use std::sync::{Arc, Mutex}; use xai_candidate_pipeline::{candidate_pipeline::{CandidatePipeline, PipelineStage}, filter::{Filter, FilterResult}, hydrator::Hydrator, query_hydrator::QueryHydrator,
    scorer::Scorer, selector::{Selector, SelectResult}, side_effect::{SideEffect, SideEffectInput}, source::Source};

struct In<'a>(std::str::SplitAsciiWhitespace<'a>);
impl In<'_> {
    fn n(&mut self) -> i128 { self.0.next().expect("short line").parse().unwrap() }
    fn u(&mut self) -> u64 { self.n().try_into().unwrap() }
    fn i(&mut self) -> i64 { self.n().try_into().unwrap() }
    fn b(&mut self) -> bool { self.n() != 0 }
    fn us(&mut self) -> Vec<u64> { let n = self.n(); (0..n).map(|_| self.u()).collect() }
    fn words(&mut self) -> Vec<String> { self.us().iter().map(|k| format!("w{k}")).collect() }
    fn item(&mut self, mark: u64) -> FeedItem { let position = self.i() as i32; FeedItem { position, item: Some(match self.n() {
        0 => Item::Post(ScoredPost { in_reply_to_tweet_id: mark, tweet_id: self.u(), author_id: self.u(), retweeted_tweet_id: self.u(), retweeted_user_id: self.u(), brand_safety_verdict: self.i() as i32,
            ancestor_users: self.us(), tweet_text: self.words().join(" "), ..Default::default() }),
        1 => Item::Ad(AdIndexInfo { impression_id: mark as i64, post_id: self.i(), author_id: self.i(), ad_adjacency_control: Some(AdAdjacencyControl { brand_safety_risk: self.i() as i32,
            handles: self.us().iter().map(|&x| x as i64).collect(), keywords: self.words() }), ..Default::default() }),
        2 => Item::WhoToFollow(WhoToFollowModule { id: mark }), 3 => Item::Prompt(Prompt { id: mark }), 4 => Item::PushToHome(PushToHomePost { id: mark }), 5 => Item::FeedSurvey(FeedSurvey { id: mark }),
        _ => return FeedItem { position, item: None } }) } }
}
const CONTEXTS: [&str; 7] = ["", "ptr", "launch", "signup", "truncate", "gap", "auto"];
fn show(xs: &[FeedItem], all: &[FeedItem]) -> String { xs.iter().map(|x| { let (what, mark) = match &x.item {
        Some(Item::Post(p)) => (format!("P{},{},{},{},{}", p.tweet_id, p.author_id, p.retweeted_tweet_id, p.retweeted_user_id, p.brand_safety_verdict), Some(p.in_reply_to_tweet_id)),
        Some(Item::Ad(a)) => (format!("A{},{}", a.post_id, a.author_id), Some(a.impression_id as u64)),
        Some(Item::WhoToFollow(m)) => ("O".into(), Some(m.id)), Some(Item::Prompt(m)) => ("O".into(), Some(m.id)), Some(Item::PushToHome(m)) => ("O".into(), Some(m.id)), Some(Item::FeedSurvey(m)) => ("O".into(), Some(m.id)),
        None => ("N".into(), None), _ => unreachable!() };
    if let Some(m) = mark { assert!(all[m as usize - 1].item == x.item, "another payload"); }
    format!("{}:{what}#{}", x.position, mark.unwrap_or(0)) }).collect::<Vec<_>>().join(" ") }
struct Give(Vec<FeedItem>);
#[stubs::async_trait] impl Source<Q, FeedItem> for Give { async fn source(&self, _: &Q) -> Result<Vec<FeedItem>, String> { Ok(self.0.clone()) } }
// The made-up selector: it leaves out every third prompt, turns the rest around if asked, and numbers it.
struct Choose(bool);
impl Selector<Q, FeedItem> for Choose { fn score(&self, _: &FeedItem) -> f64 { 0.0 } fn select(&self, _: &Q, c: Vec<FeedItem>) -> SelectResult<FeedItem> {
    let (mut selected, non_selected): (Vec<_>, Vec<_>) = c.into_iter().partition(|x| !matches!(&x.item, Some(Item::Prompt(p)) if p.id % 3 == 0));
    if self.0 { selected.reverse(); } for (i, x) in selected.iter_mut().enumerate() { x.position = i as i32; } SelectResult { selected, non_selected } } }
struct Keep(Arc<Mutex<Vec<FeedItem>>>);
#[stubs::async_trait] impl SideEffect<Q, FeedItem> for Keep { async fn side_effect(&self, i: Arc<SideEffectInput<Q, FeedItem>>) -> Result<(), String> { *self.0.lock().unwrap() = i.non_selected_candidates.clone(); Ok(()) } }
struct ForYou { sources: Vec<Box<dyn Source<Q, FeedItem>>>, filters: Vec<Box<dyn Filter<Q, FeedItem>>>, selector: Choose, post: Vec<Box<dyn Filter<Q, FeedItem>>>, lost: Arc<Mutex<Vec<FeedItem>>> }
impl CandidatePipeline<Q, FeedItem> for ForYou {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &[] } fn sources(&self) -> &[Box<dyn Source<Q, FeedItem>>] { &self.sources } fn hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] }
    fn filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &self.filters } fn scorers(&self) -> &[Box<dyn Scorer<Q, FeedItem>>] { &[] } fn selector(&self) -> &dyn Selector<Q, FeedItem> { &self.selector }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &self.post }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, FeedItem>>>> { Arc::new(vec![Box::new(Keep(self.lost.clone()))]) } fn result_size(&self) -> usize { FOR_YOU_MAX_RESULT_SIZE } }
/// What brand safety says of each post, and of each ad with each post. Lean reads this.
fn table(xs: &[FeedItem]) -> String { use ads::util::*; let posts: Vec<_> = xs.iter().filter_map(|x| match &x.item { Some(Item::Post(p)) => Some(p), _ => None }).collect(); let bit = |b: bool| if b { '1' } else { '0' };
    let mut out: String = posts.iter().map(|p| bit(has_avoid(p))).collect(); out.push('.');
    for x in xs { if let Some(Item::Ad(a)) = &x.item { for p in &posts { out.push((b'0' + should_drop_bsr_low(a, Some(p), None) as u8 + 2 * should_drop_handle(a, Some(p), None) as u8 + 4 * should_drop_keyword(a, Some(p), None) as u8) as char); } } } out }
fn run(line: &str) -> String { let r = &mut In(line.split_ascii_whitespace()); let mut q = Q::default();
    q.params.set(EnableAdAdjacentServedFilter, r.b()); q.params.set(EnableOrganicSameAuthorAdFilter, r.b()); q.is_bottom_request = r.b(); q.request_context = CONTEXTS[r.u() as usize].into();
    q.push_to_home_post_id = r.b().then_some(()).map(|_| 0); let id = r.u(); q.push_to_home_post_id = q.push_to_home_post_id.map(|_| id); let turn = r.b(); q.served_ids = r.us();
    let n = r.u(); let xs: Vec<_> = (1..=n).map(|m| r.item(m)).collect();
    let all: [Box<dyn Filter<Q, FeedItem>>; 3] = [Box::new(filters::author::OrganicSameAuthorAdFilter), Box::new(filters::push::PushToHomeDedupFilter), Box::new(filters::served::AdAdjacentServedFilter)];
    let mut out = vec![table(&xs)];
    for f in &all { out.push(match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let o = f.filter(&q, xs.clone()); format!("{} {} > {}", f.enable(&q) as u8, show(&o.kept, &xs), show(&o.removed, &xs)) })) { Ok(x) => x, Err(_) => format!("{} PANIC", f.enable(&q) as u8) }); }
    let [a, b, c] = all; let line = ForYou { sources: vec![Box::new(Give(xs.clone()))], filters: vec![a, b], selector: Choose(turn), post: vec![c], lost: Default::default() };
    out.push(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let o = stubs::block_on(line.execute(q)); let lost = line.lost.lock().unwrap();
        format!("{} > {} > {}", show(&o.selected_candidates, &xs), show(&o.filtered_candidates, &xs), show(&lost, &xs)) })).unwrap_or("PANIC".into()));
    out.join(" | ") }
fn main() { std::panic::set_hook(Box::new(|_| {})); let mut s = String::new(); std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap(); for l in s.lines() { println!("{}", run(l)); } }
'''


def build_base(up, tmp):
    """The stand-ins of checks/Delivery.py and X's candidate-pipeline crate."""
    base = tmp / "base"
    base.mkdir()
    stub = "impl RequestContext { pub fn parse(_: &str) -> Self { Self::Other } }"
    need(Delivery.PIPELINE.count(stub) == 1, "checks/Delivery.py has another stand-in for RequestContext")
    for name, text in (("macros", Delivery.MACROS), ("stubs", Delivery.STUBS), ("pipeline", Delivery.PIPELINE.replace(stub, PARSE))):
        (base / f"{name}.rs").write_text(text)
    Delivery.run([*Delivery.RUSTC, "--crate-type", "proc-macro", "--crate-name", "macros", "macros.rs"], base)
    macros = next(p for p in base.glob("*macros.*") if p.suffix in (".so", ".dylib", ".dll"))
    Delivery.run([*Delivery.RUSTC, "--crate-type", "rlib", "--crate-name", "stubs", "--extern", f"macros={macros}", "stubs.rs"], base)
    Delivery.build_engine(up, base, base)
    return base


def build(up, base, out, texts=None):
    """The program with the three filters. `texts` gives other text for some of their files."""
    out.mkdir()
    main = MAIN
    for mark, file in (("@ADJACENT@", ADJACENT), ("@ORGANIC@", ORGANIC), ("@PUSH@", PUSH)):
        path = up / file
        if texts and file in texts:
            path = out / Path(file).name
            path.write_bytes(texts[file].encode())
        main = main.replace(mark, path.as_posix())
    (out / "main.rs").write_text(main.replace("@U@", up.as_posix()))
    Delivery.run([*Delivery.RUSTC, "--crate-name", "harness", *Delivery.externs(base), "--extern", f"xai_candidate_pipeline={base}/libxai_candidate_pipeline.rlib",
                  "--extern", f"stubs={base}/libstubs.rlib", "-L", base, "main.rs"], out)
    return out / "harness"


# --- Lean ---------------------------------------------------------------------------

DRIVER = r'''import OuterFilterProof.Enable
open OuterFilter ForYou
open ServerProof (FeedItem Item Query)

/-- An item that is no post: its mark, and the ad. -/
structure Other where
  mark : Nat
  ad : Option (Ad × Nat) := none
  prompt : Bool := false

abbrev P := StateM (List Int)
def int : P Int := modifyGet fun | x :: xs => (x, xs) | [] => (0, [])
def nat : P Nat := return (← int).toNat
def flag : P Bool := return (← int) != 0
def many {α} (r : P α) : P (List α) := do (List.range (← nat)).mapM fun _ => r

def item (mark ads : Nat) : P (FeedItem Other) := do
  let at_ ← int
  match ← nat with
  | 0 => let id ← nat; let author ← nat; let re ← nat; let of ← nat; let verdict ← int; let users ← many nat; let _ ← many nat
         return ⟨at_, .post { tweetId := id, authorId := author, retweetedTweetId := re, retweetedUserId := of, brandSafetyVerdict := verdict, ancestorUsers := users, inReplyToTweetId := mark }⟩
  | 1 => let id ← int; let author ← int; let _ ← int; let _ ← many nat; let _ ← many nat; return ⟨at_, .other { mark, ad := some (⟨id, author⟩, ads) }⟩
  | 6 => return ⟨at_, .unset⟩
  | k => return ⟨at_, .other { mark, prompt := k == 3 }⟩

def contexts : List String := ["", "ptr", "launch", "signup", "truncate", "gap", "auto"]
def parse (s : String) : String := "RequestContext::" ++ match s with
  | "ptr" => "PullToRefresh" | "launch" => "Launch" | "signup" => "Signup" | "truncate" => "ForegroundTruncate" | "gap" => "Gap" | _ => "Other"

def one (i : FeedItem Other) : String := s!"{i.position}:" ++ match i.item with
  | .post p => s!"P{p.tweetId},{p.authorId},{p.retweetedTweetId},{p.retweetedUserId},{p.brandSafetyVerdict}#{p.inReplyToTweetId}"
  | .other o => (match o.ad with | some (a, _) => s!"A{a.postId},{a.author}" | none => "O") ++ s!"#{o.mark}"
  | .unset => "N#0" | .frame _ => "?"
def list (xs : List (FeedItem Other)) : String := " ".intercalate (xs.map one)
def pair (r : List (FeedItem Other) × List (FeedItem Other)) : String := s!"{list r.1} > {list r.2}"
def ran {α} (f : α → String) : Ran α → String | .gives a => f a | .panics => "PANIC" | .tired => "TIRED" | .stuck => "STUCK"

def choose (turn : Bool) (cs : List (FeedItem Other)) : List (FeedItem Other) × List (FeedItem Other) :=
  let out (i : FeedItem Other) : Bool := match i.item with | .other o => o.prompt && o.mark % 3 == 0 | _ => false
  let kept := cs.filter (!out ·)
  (numbered (if turn then kept.reverse else kept), cs.filter out)

structure Edit where
  name : String
  text : Bridge.Rs

def helpers : List (String × String) := [("isAd", "is_ad"), ("asAd", "as_ad"), ("asPost", "as_post"), ("postTweetId", "post_tweet_id"), ("firstServedAdjacency", "first_served_adjacency"),
  ("isEligibleNeighbour", "is_eligible_neighbour"), ("isAdNeighbour", "is_ad_neighbour"), ("findSwapInCandidate", "find_swap_in_candidate"), ("insertEligibleNeighbour", "insert_eligible_neighbour")]

def answer (e : Option Edit) (line table : String) : String := Id.run do
  let digits := table.splitOn "."
  let bits (s : Option String) : Array Nat := ((s.getD "").toList.map fun c => c.toNat - 48).toArray
  let avoid := bits digits[0]?
  let rules := bits digits[1]?
  let ((adj, org, bottom, context, some_, id, turn, served, xs), _) := (do
    let adj ← flag; let org ← flag; let bottom ← flag; let context ← nat; let some_ ← flag; let id ← nat; let turn ← flag; let served ← many nat
    let n ← nat
    let mut xs := #[]
    let mut ads := 0
    for m in List.range n do
      let x ← item (m + 1) ads
      if (match x.item with | .other o => o.ad.isSome | _ => false) then ads := ads + 1
      xs := xs.push x
    return (adj, org, bottom, context, some_, id, turn, served, xs.toList) : P _).run ((line.splitOn " ").map String.toInt!)
  let marks : Array Nat := (xs.filterMap fun i => match i.item with | .post p => some p.inReplyToTweetId | _ => none).toArray
  let place (p : Entry.Post) : Nat := marks.findIdx (· == p.inReplyToTweetId)
  let R : Reads Other := {
    ad := fun o => o.ad.map (·.1)
    avoid := fun p => avoid.getD (place p) 0 == 1
    refuses := fun n o p => match o.ad with
      | some (_, k) => rules.getD (k * marks.size + place p) 0 / (if n == "should_drop_bsr_low" then 1 else if n == "should_drop_handle" then 2 else 4) % 2 == 1
      | none => false
    flag := fun _ p => if p == "EnableAdAdjacentServedFilter" then adj else if p == "EnableOrganicSameAuthorAdFilter" then org else false
    context := parse }
  let q : Query Other := { Small.queryOf ⟨0, none, false⟩ served (if some_ then some id else none) with isBottomRequest := bottom, requestContext := contexts.getD context "" }
  let text (n : String) (t : Bridge.Rs) : Bridge.Rs := match e with | some e => if e.name == n then e.text else t | none => t
  let T : Texts := fun n => match e with | some e => if (helpers.lookup e.name) == some n then some e.text else file n | none => file n
  let mut out := #[]
  let mut same := true
  for (n, body, on, spec, cond) in [("organic", Src.organic, ("OrganicSameAuthorAdFilter", Activation.Src.OrganicSameAuthorAdFilter), organic R xs, organicOn R q),
      ("push", Src.push, ("PushToHomeDedupFilter", Activation.Src.PushToHomeDedupFilter), push_ q xs, pushOn q),
      ("adjacent", Src.adjacent, ("AdAdjacentServedFilter", Activation.Src.AdAdjacentServedFilter), adjacent R q xs, adjacentOn R q)] do
    let r := ran pair (runFilter T R (text n body) (enough xs) q xs)
    let b := ran (fun b : Bool => if b then "1" else "0") (runEnable R (text on.1 on.2) q)
    same := same && r == pair spec && b == (if cond then "1" else "0")
    out := out.push s!"{b} {r}"
  if e.isSome then return " | ".intercalate out.toList
  let a := early R q xs
  let c := choose turn a.1
  let l := late R q c.1
  out := out.push s!"{list (l.1.take 48)} > {list (a.2 ++ l.2)} > {list (c.2 ++ l.1.drop 48)}"
  return " | ".intercalate out.toList ++ (if same then "" else " | THE FUNCTIONS OF THE THEOREMS DIFFER")

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let tables ← IO.FS.lines args[1]!
  let out ← IO.getStdout
  for a in args.drop 2 do
    let e ← if a == "-" then pure none else do
      let [n, f] := a.splitOn "=" | throw (.userError a)
      let some t := parseItem (← IO.FS.readFile f) | throw (.userError s!"{n} is outside the fragment")
      pure (some ⟨n, t⟩)
    for (l, t) in lines.zip tables do out.putStrLn (answer e l t)
'''

FORGED = r'''import OuterFilterProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``OuterFilter.Src.@NAME@
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``OuterFilter.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
'''


def replay_forged(lib, texts):
    """The kernel must accept the claim about the published text, and reject it about an altered one."""
    for name in ("push", "organic"):
        for text, ok in ((texts[name], True), (ServerPath.swap(texts[name], *EDITS[name][1:]), False)):
            module = f"Forged{name}{'' if ok else 'Other'}"
            (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
            RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
            done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
            need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Cases --------------------------------------------------------------------------

def feeds(count, seed):
    """Few ids, so that they meet. Some are 0, negative or as large as the type allows."""
    r = random.Random(seed)
    top = 2**64 - 1
    out = []
    for i in range(count):
        user = lambda: top if r.random() < .02 else 2**63 if r.random() < .02 else r.randrange(0, 9)
        some = lambda k, f, p=1.0: (lambda m: [m] + [f() for _ in range(m)])(r.randrange(k) if r.random() < p else 0)
        ads, others, safe = r.choice([.1, .25, .45]), r.choice([0, 0, .1, .3]), r.random() < .5
        def item():
            at, x = r.choice([-1, 0, 3, r.randrange(60), 2**31 - 1, -2**31]), r.random()
            if x < ads:
                author = r.choice([0, -1, -2**63, 2**63 - 1]) if r.random() < .15 else r.randrange(1, 14)
                return [at, 1, r.randrange(100, 104), author, r.choice([0, 1, 1, 3]), *some(3, lambda: r.randrange(1, 9), .4), *some(2, lambda: r.randrange(1, 5), .3)]
            if x < ads + others:
                return [at, r.choice([2, 3, 3, 4, 5, 6])]
            verdict = r.choice([0, 1, 1, 1]) if safe else r.choice([0, 1, 2, 3, 4, 5, -1])
            repost = r.random() < .25
            return [at, 0, top if r.random() < .01 else r.randrange(1, 16), user(), r.randrange(1, 16) if repost else 0, user() if repost else 0, verdict, *some(3, user, .3), *some(3, lambda: r.randrange(1, 5), .4)]
        n = r.randrange(49, 64) if i % 40 == 0 else r.choice([0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20])
        served = [r.randrange(1, 16) for _ in range(r.choice([0, 1, 1, 2, 3, 5, 9]))]
        pushed = r.random() < .4
        out.append(" ".join(map(str, [int(r.random() < .7), int(r.random() < .7), int(r.random() < .2), r.choice([0, 0, 0, 0, 6, 6, 6, 1, 2, 3, 4, 5]), int(pushed), top if r.random() < .05 else r.randrange(1, 16),
                                      int(r.random() < .3), len(served), *served, n, *[x for _ in range(n) for x in item()]])))
    return out


def case(items, adj=0, bottom=0, context=0, pushed=None, turn=0, served=()):
    return " ".join(map(str, [adj, 1, bottom, context, int(pushed is not None), pushed or 0, turn, len(served), *served, len(items), *[x for i in items for x in i]]))


def post(at, tweet, author, reposts=0, of=0, ancestors=()):
    return [at, 0, tweet, author, reposts, of, 1, len(ancestors), *ancestors, 0]


def ad(at, tweet, author):
    return [at, 1, tweet, author, 1, 0, 0]


FEED = [post(0, 1, 10), ad(1, 100, 900), post(2, 5, 11), post(3, 6, 12), post(4, 7, 13)]
SAME = [post(0, 1, 7, of=40), ad(1, 100, 40), ad(2, 101, 7), ad(3, 102, -7), ad(4, 103, 0), ad(5, 104, 9)]
PUSHED = [post(0, 5, 11), post(1, 8, 12, reposts=5, of=11), post(2, 9, 13, ancestors=[11])]
AUTHOR, NAMED, THIRD, WHOLE = range(4)
# Case, which part of the answer, and what it must be: whether the filter is on, and the kept and removed items with positions. For the
# pipeline it is the response, and what the filters removed.
FIXED = {
    "third_reorders": (case(FEED, adj=1, served=[1]), THIRD, "on P1@0 P6@1 A100@2 P5@3 P7@4 >"),
    "third_reorders in the pipeline": (case(FEED, adj=1, served=[1]), WHOLE, "P1@0 P6@1 A100@2 P5@3 P7@4 >"),
    "as published": (case(FEED, served=[1]), WHOLE, "P1@0 A100@1 P5@2 P6@3 P7@4 >"),
    "all served": (case(FEED, adj=1, served=[1, 5, 6, 7]), WHOLE, "P1@0 P5@1 P6@2 P7@3 > A100@1"),
    "none served": (case(FEED, adj=1), WHOLE, "P1@0 A100@1 P5@2 P6@3 P7@4 >"),
    "same_author, and ads of nobody": (case(SAME), AUTHOR, "on P1@0 A102@3 A103@4 A104@5 > A100@1 A101@2"),
    "an answer without ancestors": (case([post(0, 1, 7), ad(1, 100, 40)]), AUTHOR, "on P1@0 A100@1 >"),
    "an answer with ancestors": (case([post(0, 1, 7, ancestors=[40]), ad(1, 100, 40)]), AUTHOR, "on P1@0 > A100@1"),
    "a pushed post in no other item": (case(PUSHED, pushed=5), WHOLE, "P9@0 > P5@0 P8@1"),
    "no pushed post": (case(PUSHED), NAMED, "off P5@0 P8@1 P9@2 >"),
    "the ID 0": (case(PUSHED, pushed=0), NAMED, "on P8@1 > P5@0 P9@2"),
    # The made-up selector turns the list around, so post 1 is the last of 50 and is cut off.
    "an ad gone for a post beyond the cut": (case([post(0, 1, 10), ad(0, 101, 10), *[post(0, k, 11) for k in range(2, 51)]], turn=1), WHOLE,
                                             " ".join(f"P{50 - k}@{k}" for k in range(48)) + " > A101@0"),
}


def fixed(answers):
    """Each case of FIXED must have its answer."""
    for (name, (_, part, want)), answer in zip(FIXED.items(), answers):
        _, three, whole = parts(answer)
        on, kept, gone = three[part] if part < WHOLE else (None, whole[0], whole[1])
        items = lambda xs: " ".join(f"{what.split(',')[0]}@{at}" for at, what in xs)
        got = f"{'' if on is None else 'on ' if on else 'off '}{items(kept)} > {items(gone)}".strip()
        need(got == want, f"{name}: Rust gives\n  {got}\nand not\n  {want}")


def edges(tmp):
    """The functions of `Refused.agrees` in Rust, each with the arguments and the answer that Lean has."""
    text = (ROOT / "OuterFilterProof/Refused.lean").read_text().split("theorem agrees")[1].split("/--")[0]
    found = re.findall(r'answer "(fn (\w+)\(.*)" \[(.*)\] = some "(\w+)"', text)
    need(len(found) == text.count("answer ") > 5, "a case of Refused.agrees cannot be read")
    value = lambda s: re.sub(r"\.int (\d+)", r"\1", s.replace(".some", "Some").replace(".none", "None").replace(".list [", "vec!["))
    calls = "\n".join(f'{{ {function} show(|| {name}({value(args)})); }}' for function, name, args, _ in found)
    (tmp / "edges.rs").write_text("""fn show(f: impl FnOnce() -> u64 + std::panic::UnwindSafe) { println!("{}", std::panic::catch_unwind(f).map_or("panic".into(), |n| n.to_string())); }
fn main() { std::panic::set_hook(Box::new(|_| {}));\n""" + calls + "\n}\n")
    Delivery.run([*Delivery.RUSTC, "-C", "debug-assertions", "edges.rs"], tmp)
    got = Delivery.run([tmp / "edges"], tmp).split()
    need(got == [want for *_, want in found], f"Refused.agrees: Rust gives {got}")
    return len(got)


def parts(answer):
    """The table, and for each filter whether it is on, what it kept and what it removed. Then the pipeline."""
    table, *three, whole = answer.split(" | ")
    split = lambda x: [[tuple(i.split(":")) for i in p.split()] for p in x.split(">")]
    return table, [(x[0] == "1", *split(x[2:])) for x in three], split(whole)


def reached(case, answer):
    """Names of what happened in one case."""
    _, (organic, push, adjacent), whole = parts(answer)
    xs = case.split(" ")
    on, bottom, context = xs[0] == "1", xs[2] == "1", int(xs[3])
    seen = set()
    if organic[2]: seen.add("an ad gone for its author")
    if push[2]: seen.add("a pushed post gone")
    if any(i[1].split(",")[2] != "0" for i in push[2]): seen.add("a repost gone")
    acted = adjacent[1] and [i[0] for i in adjacent[1]] == [str(k) for k in range(len(adjacent[1]))]
    if adjacent[2]: seen.add("an ad dropped next to a served post")
    if len(adjacent[2]) > 1: seen.add("two or more ads dropped")
    kept = [i[1] for i in adjacent[1]]
    marks = [int(i.split("#")[1]) for i in kept if i[0] == "P"]
    if marks != sorted(marks): seen.add("a post moved")
    if marks != sorted(marks) and not adjacent[2]: seen.add("a post moved and no ad dropped")
    if not acted and adjacent[1] and not adjacent[2]: seen.add("positions left alone")
    if adjacent[0]: seen.add("the third filter on")
    if on and bottom: seen.add("off for older posts")
    if on and not bottom and not adjacent[0]: seen.add(f"off for context {context}")
    if len(whole[0]) == 48 and len(whole[2]) > 0: seen.add("more than 48 items")
    if adjacent[0] and any(":A" in ":".join(i) for i in whole[1]) and len(whole[0]) > 2: seen.add("an ad gone in the pipeline")
    return seen


WANTED = {"an ad gone for its author", "a pushed post gone", "a repost gone", "an ad dropped next to a served post", "two or more ads dropped", "a post moved", "a post moved and no ad dropped",
          "positions left alone", "the third filter on", "off for older posts", *(f"off for context {k}" for k in range(1, 6)), "more than 48 items", "an ad gone in the pipeline"}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = read_files(up), embedded()
    need(not (bad := problems(files, have)), "\n".join(bad))
    texts, edited = upstream(files), items_of("OuterFilterProof/Edited.lean", "feed_item")
    need(list(edited) == FOUR, f"OuterFilterProof/Edited.lean holds {list(edited)}")
    for name, text in edited.items():
        need(text == ServerPath.swap(texts[name], *EDITS[name][1:]), f"OuterFilterProof.Edited.{name} is not upstream with one edit")
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, have)} altered copies are noticed", flush=True)

    RunnerComposition.TOP = "OuterFilterProof.Enable"
    os.environ["LEAN_NUM_THREADS"] = "1"
    cases = [c for c, _, _ in FIXED.values()] + feeds(CASES, 20261223)
    both = [n for n in EDITS if n != LEAN_ONLY]
    with TemporaryDirectory(prefix="outer-filters-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = build_base(up, tmp)
        rust = pool.submit(build, up, base, tmp / "published")
        others = {}
        for i, name in enumerate(both):
            item, old, new = EDITS[name]
            file = FILE_OF[item]
            whole = files[file].replace(texts[item], ServerPath.swap(texts[item], old, new))
            others[name] = pool.submit(build, up, base, tmp / f"edit{i}", {file: whole})
            (lib / f"text{i}.rs").write_text(ServerPath.swap(texts[item], old, new))
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(DRIVER)
        # An edit may keep the loop of the third filter from ending. That fails here.
        ask = lambda exe, lines: Delivery.run([exe], tmp, timeout=30, input="\n".join(lines) + "\n").splitlines()
        real = ask(rust.result(), cases)
        need(len(real) == len(cases), "a case without an answer")
        fixed(real)
        small = edges(tmp)
        table = [x.split(" | ")[0] for x in real]
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
            (lib / f"tables{k}").write_text("\n".join(table[k::WORKERS]))
        (lib / "some").write_text("\n".join(cases[:EDIT_CASES]))
        (lib / "tables").write_text("\n".join(table[:EDIT_CASES]))
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}", f"tables{k}", "-") for k in range(WORKERS)]
        names = [f"{EDITS[n][0]}=text{i}.rs" for i, n in enumerate(both)]
        edits = [pool.submit(lean, "some", "tables", *names[k::WORKERS]) for k in range(WORKERS)]
        forged = pool.submit(replay_forged, lib, texts)

        model = [None] * len(cases)
        for k, job in enumerate(jobs):
            model[k::WORKERS] = job.result()
        cut = lambda lines: [x.split(" | ", 1)[1] for x in lines]
        RunnerComposition.agree("published", cases, cut(real), model)
        need(not any("PANIC" in x for x in real), "a filter panicked")
        counts = Counter(n for c, a in zip(cases, real) for n in reached(c, a))
        need(WANTED <= set(counts), f"never reached: {WANTED - set(counts)}")
        print(f"ok    {len(FIXED)} cases have the answers written down here, in compiled Rust and in Lean, and {small} small functions give in Rust what the kernel checked", flush=True)
        print(f"ok    {CASES} random feeds give the same conditions, kept and removed items, positions and payloads in compiled Rust and in Lean, for each filter alone and for "
              "the three inside X's execute_stages. Reached: " + ", ".join(f"{n} {c}" for n, c in sorted(counts.items())), flush=True)

        followed = {}
        for k, job in enumerate(edits):
            lines, mine = job.result(), both[k::WORKERS]
            need(len(lines) == len(mine) * EDIT_CASES, "an edit without its answers")
            followed.update({n: lines[j * EDIT_CASES:(j + 1) * EDIT_CASES] for j, n in enumerate(mine)})
        three = lambda lines: [" | ".join(x.split(" | ")[1:4]) for x in lines]
        before, shown = three(real[:EDIT_CASES]), {}
        for name in both:
            after = three(ask(others[name].result(), cases[:EDIT_CASES]))
            RunnerComposition.agree(f"edit {name!r}", cases[:EDIT_CASES], after, followed[name])
            shown[name] = sum(a != b for a, b in zip(before, after))
            need(shown[name], f"the edit {name!r} changes nothing")
        print(f"ok    {len(both)} edits of the texts change compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in shown.items()), flush=True)
        forged.result()
        print("ok    the kernel rejects a forged parse of an altered text, and accepts the same proof for the published one")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
