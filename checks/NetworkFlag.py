#!/usr/bin/env python3
"""Check NetworkFlag.lean and NetworkProof/ against an upstream checkout.

    python3 -B checks/NetworkFlag.py /path/to/x-algorithm

1. The 35 `update` texts and the two calls that make a cache key must equal upstream byte for byte. They must be all
   `impl QueryHydrator` of the release. Nothing outside tests may assign the flag except the lines of server.rs that
   `HandlerQueries` covers, the query must derive `Clone`, and `self.inner` must have the type that Lean uses. The frame
   catalog must ask `Surface::matches` for every frame, and of the eight sources of For You only ScoredPostsSource may
   name `Item::Post`. Each of a list of altered copies must be noticed.
2. **Every update in compiled Rust.** The query is upstream's struct with all its fields. Each `update` is upstream's text. Every
   field of the result must be the one that Lean gets from the text: from the query, from what was hydrated, or combined.
3. **The way from a For You request to the sources of Phoenix, in compiled Rust.** The program of checks/ForYouPath.py, with upstream's server, both
   constructors, the clone in scored_posts_source.rs and the whole runner. Here all query hydrators have upstream's `update` too, and
   the ten sources of Phoenix, PushToHomeSource and CachedPostsQueryHydrator upstream's `enable`. Every hydrator returns a query with the opposite
   flag. Sources mark their posts with the flag that they read. Lean must give the same items, the same
   sources and the same flags for each request. Profile answers, failures, cached posts, topics and switches vary.
4. Edits. If an `update` copies the flag, compiled Rust must change and Lean must follow. Edits of the clone, of
   `enable` and of the server must change compiled Rust.
5. A forged proof that an altered `update` parses to the published tree must fail when the kernel replays it.
6. The `if let` of the theorem `patterns` in NetworkProof/Refused.lean must give in compiled Rust what the theorem lists. Where Lean
   is stuck, Rust must take the first branch, so going on to `else` would be wrong.

What a component other than these does is made up. `hydrate` is not upstream's: it only returns queries. The theorems are not
checked here. VerifyAll.py compiles every module, replays it through the kernel and reads its axioms. Standard library only, plus
`lean`, `leanchecker` and `rustc`. Work happens in a temporary folder.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import FollowingPath  # noqa: E402
import ForYouPath  # noqa: E402
import RetrievalRoutes  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
WORKERS, RANDOM_CASES, EDIT_CASES, SEEDS = 3, 160, 70, 24
HYDRATORS = "home-mixer/query_hydrators/"
CACHED = HYDRATORS + "cached_posts_query_hydrator.rs"
WRITER = "home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs"
QUERY, FEATURES = "home-mixer/models/query.rs", "home-mixer/models/user_features.rs"
SERVER, PARAMS, SOURCES = "home-mixer/server.rs", "home-mixer/params/param.rs", "home-mixer/sources/"
ADS = HYDRATORS + "ads_user_state_query_hydrator.rs"
CLONE = SOURCES + "scored_posts_source.rs"
CATALOG, FOR_YOU = "home-mixer/frames/catalog.rs", "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs"
FRAMES = [SOURCES + "jetfuel_frame_source.rs", SOURCES + "jetfuel_direct_frame_source.rs", HYDRATORS + "frame_dismissal_query_hydrator.rs",
          "home-mixer/side_effects/frame_dismissal_side_effect.rs"]
FILES = {**RetrievalRoutes.FILES, "CachedPostsSource": "cached_posts_source", "PushToHomeSource": "push_to_home_source"}
SWITCHES = RetrievalRoutes.SWITCHES[:11]
# Every line outside tests that gives the flag, or something with its name, a value or a type.
WRITES = {
    QUERY: ["pub in_network_only: bool,", "in_network_only: bool,", "in_network_only,"],
    SERVER: ["let in_network_only =", "in_network_only,"] + ["query.in_network_only = true;"] * 4,
    # A local variable of this name. It is not the field.
    "home-mixer/candidate_hydrators/broadcast_liveness_hydrator.rs": ["let in_network_only = true;"],
}
# Text that must be there once.
ONCE = {
    QUERY: ["#[derive(Clone, Default, Debug, Serialize)]\npub struct ScoredPostsQuery {\n", "    pub in_network_only: bool,\n"],
    ADS: ["pub struct AdsUserStateQueryHydrator {\n    pub inner: UserDemographicsQueryHydrator,\n}\n"],
    WRITER: ["        let user_id = input.query.user_id;\n"],
    # From the four conditions that ask for frames to `Surface::matches`, which reads the flag.
    CATALOG: ["            Surface::ForYouHome => !query.is_topic_request() && !query.in_network_only,\n",
              "            jetfuel_enabled && timeline.surface.matches(query) && (timeline.enabled)(query)\n",
              "    candidates_in(timelines, query).filter(move |frame| !fatigued(frame, query))\n",
              "-> impl Iterator<Item = &'static FrameDef> + '_ {\n    eligible_in(TIMELINES, query)\n",
              "    let mut keys: Vec<&'static str> = candidates_in(TIMELINES, query)\n"],
    FRAMES[0]: ["        frames::eligible(query).any(via_strato)\n"],
    FRAMES[1]: ["        frames::eligible(query).any(via_jetfuel)\n"],
    FRAMES[2]: ["        !frames::fatigue_keys(query).is_empty()\n"],
    FRAMES[3]: ["        is_prod() && !frames::fatigue_keys(&query).is_empty()\n"],
}
# The kinds of item that each source of For You names, outside tests, in the order of the constructor.
KINDS = [("ScoredPostsSource", {"Post", "VideoCarousel"}), ("AdsSource", {"Ad"}), ("WhoToFollowSource", {"WhoToFollow"}), ("PromptsSource", {"Prompt"}),
         ("PushToHomeSource", {"PushToHome"}), ("JetfuelFrameSource", {"Frame"}), ("JetfuelDirectFrameSource", {"Frame"}), ("FeedSurveySource", {"FeedSurvey"})]


def fail(text):
    raise SystemExit(f"NetworkFlag: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

IMPL = re.compile(r"^impl(?:<[^{]*?>)? QueryHydrator<([^{]*?)> for (\w+)[^{]*\{\n(.*?)^\}$", re.M | re.S)


def updates(files):
    """{type: (file, text of its `update`)} from every `impl QueryHydrator` that is not in a test."""
    out = {}
    for file, text in files.items():
        if "QueryHydrator<" not in text or not file.startswith("home-mixer/"):
            continue
        code = RetrievalRoutes.published(text)
        found = [m for m in IMPL.finditer(text) if code[m.start():m.start() + 4] == "impl"]
        need(len(found) == len(re.findall(r"\bimpl\b[^{;]*\bQueryHydrator\s*<", code)), f"{file} has another form of `impl QueryHydrator`")
        for m in found:
            need(m[1] == "ScoredPostsQuery" and m[2] not in out, f"{file}: {m[0][:90]!r}")
            out[m[2]] = (file, ServerPath.grab(m[3], "    fn update(", file))
    return out


def key_call(text):
    calls = re.findall(r"redis_client::cached_posts_key\(\n.*?\n        \)", text, re.S)
    return calls[0] if len(calls) == 1 else None


def kinds(files):
    """What `KINDS` lists, from the text. `Frame` counts if the source hands on what `frames::collect` or its own function makes."""
    made = re.search(r"let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec!\[(.*?)\n        \];", files[FOR_YOU], re.S)
    out = []
    for t in re.findall(r"^            Box::new\((\w+)", made[1] if made else "", re.M):
        code = RetrievalRoutes.published(files[SOURCES + re.sub(r"(?<!^)(?=[A-Z])", "_", t).lower() + ".rs"])
        named = {m or "*" for m in re.findall(r"(?<!type )(?<!\w)Item::(\w*)", code)}
        out.append((t, named | ({"Frame"} if re.search(r"\bframes::collect\(", code) else set())))
    return out


def embedded():
    """The texts in NetworkProof/Source.lean: {type: (file, text)} and the three parts of the keys."""
    mine = (ROOT / "NetworkProof/Source.lean").read_bytes().decode()
    items = {name: (file, text) for file, name, text in re.findall(r'^-- (\S+)\nflag_item (\w+) r##"(.*?)"##$', mine, re.M | re.S)}
    table = re.findall(r'^  \("(\w+)", (\w+)\)[,\]]', mine, re.M)
    need(mine.count("\nflag_item ") == len(items) == len(table) == len({n for _, n in table}), "NetworkProof/Source.lean has another form")
    keys = dict(re.findall(r'^def (\w+) : String := r##"(.*?)"##$', mine, re.M | re.S))
    return {t: items[n] for t, n in table}, keys


def problems(files, have):
    """What is not as the theorems take it."""
    mine, keys = have
    try:
        theirs = updates(files)
    except SystemExit as e:
        return [str(e)]
    out = [f"{t}: `update` is not upstream's" for t in sorted({*mine, *theirs}) if mine.get(t) != theirs.get(t)]
    if keys != {"readKey": key_call(files[CACHED]), "writeKey": key_call(files[WRITER]), "writeUser": "input.query.user_id"}:
        out.append("the key of the cache is not upstream's")
    for file, texts in ONCE.items():
        out += [f"{file}: {t[:70]!r} occurs {files[file].count(t)} times" for t in texts if files[file].count(t) != 1]
    writes, calls = {}, {}
    for file, text in files.items():
        if "in_network_only" in text:
            for line in re.findall(r"[^\n]*\bin_network_only\b[^\n]*", RetrievalRoutes.published(text)):
                if re.search(r"\bin_network_only\s*(?:=(?!=)|:|[-+*/|&^]=)|(?<!\.)\bin_network_only\s*[,}]|&mut\s[\w.]*\bin_network_only", line):
                    writes.setdefault(file, []).append(line.strip())
        # Its tests and its benchmark call the function too.
        if "cached_posts_key" in text and "/performance_tests.rs" not in file:
            calls[file] = len(re.findall(r"\bcached_posts_key\(", RetrievalRoutes.published(text)))
        if re.search(r"\bimpl\s+(?:Clone|Drop|DerefMut)\s+for\s+ScoredPostsQuery\b", text):
            out.append(f"{file} has its own `Clone` or `Drop` for the query")
    if writes != WRITES:
        out.append(f"the flag is written elsewhere: {writes}")
    if (found := kinds(files)) != KINDS:
        out.append(f"the sources of For You name other items: {[k for k in found if k not in KINDS] or [k[0] for k in found]}")
    if calls != {CACHED: 1, WRITER: 1}:
        out.append(f"the key is made in {calls}")
    return out


BLOCKED, SERVED, MUTED = (HYDRATORS + f"{n}_query_hydrator.rs" for n in ("blocked_user_ids", "served_history", "muted_user_ids"))
COPY = {
    BLOCKED: "        query.user_features.blocked_user_ids = hydrated.user_features.blocked_user_ids;\n",
    SERVED: "        query.served_history = hydrated.served_history;\n",
    MUTED: "        query.user_features.muted_user_ids = hydrated.user_features.muted_user_ids;\n",
}


def altered(files, have):
    """Copies with one change each. All must be noticed."""
    changes = [(f, t, re.sub(r"\w(?=\W*$)", lambda m: "X" if m[0] != "X" else "Y", t)) for f, ts in ONCE.items() for t in ts]
    for file, text in updates(files).values():
        changes.append((file, text, text.replace("hydrated.", "query.", 1) if "hydrated." in text else text.replace("inner", "other", 1)))
    changes += [(f, line, line + "        query.in_network_only = hydrated.in_network_only;\n") for f, line in COPY.items()]
    changes += [
        (CACHED, "            query.in_network_only,\n", ""),
        (WRITER, "            input.query.in_network_only,\n", "            false,\n"),
        (WRITER, "        let user_id = input.query.user_id;\n", "        let user_id = 0;\n"),
        (CLONE, "        !query.is_ads_only_timeline()\n", "        !query.is_ads_only_timeline()\n    }\n    fn other(query: &mut ScoredPostsQuery) {\n        query.in_network_only = false;\n"),
        (CLONE, "        !query.is_ads_only_timeline()\n", "        !query.is_ads_only_timeline()\n    }\n    fn other(query: &mut ScoredPostsQuery) {\n        set(&mut query.in_network_only);\n"),
        (SOURCES + "push_to_home_source.rs", "feed_item::Item::PushToHome(pth_post)", "feed_item::Item::Post(pth_post)"),
        (SOURCES + "ads_source.rs", "feed_item::Item::Ad(ad)", "feed_item::Item::Post(ad)"),
        (FOR_YOU, "            Box::new(FeedSurveySource),\n", "            Box::new(FeedSurveySource),\n            Box::new(ReverseChronPostsSource),\n"),
        (QUERY, "impl ScoredPostsQuery {\n", "impl Drop for ScoredPostsQuery {}\nimpl ScoredPostsQuery {\n"),
        (CLONE, "#[async_trait]\nimpl Source<", "#[async_trait]\nimpl QueryHydrator<ScoredPostsQuery> for ScoredPostsSource {\n    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {\n    }\n}\n\n#[async_trait]\nimpl Source<"),
    ]
    for file, old, new in changes:
        need(old != new and files[file].count(old) >= 1, f"cannot alter {file}: {old[:70]!r}")
        need(problems({**files, file: files[file].replace(old, new, 1)}, have), f"a change to {file} is not noticed: {new[:90]!r}")
    return len(changes)


# --- The updates alone --------------------------------------------------------------

STD = {"Vec", "Option", "String", "HashMap", "HashSet", "Arc", "OnceLock"}
CELL = "video_carousel_ctr_model"
MAKE = r"""#![allow(warnings)]
use std::{collections::{HashMap, HashSet}, fmt::Debug, hash::Hash, sync::{Arc, OnceLock}};
/// Some value for each `n`.
trait Make { fn make(n: u64) -> Self; }
macro_rules! number { ($($t:ty)*) => { $(impl Make for $t { fn make(n: u64) -> Self { n as $t } })* } } number!(u64 i64 i32 usize f32 f64);
impl Make for bool { fn make(n: u64) -> Self { n == 1 } }
impl Make for String { fn make(n: u64) -> Self { n.to_string() } }
impl<T: Make> Make for Vec<T> { fn make(n: u64) -> Self { vec![T::make(n)] } }
impl<T: Make> Make for Option<T> { fn make(n: u64) -> Self { Some(T::make(n)) } }
impl<T: Make> Make for Arc<T> { fn make(n: u64) -> Self { Arc::new(T::make(n)) } }
impl<T: Make> Make for OnceLock<T> { fn make(n: u64) -> Self { OnceLock::from(T::make(n)) } }
impl<T: Make + Eq + Hash> Make for HashSet<T> { fn make(n: u64) -> Self { [T::make(n)].into() } }
impl<K: Make + Eq + Hash, T: Make> Make for HashMap<K, T> { fn make(n: u64) -> Self { [(K::make(n), T::make(n))].into() } }
impl<T: Make + Copy, const N: usize> Make for [T; N] { fn make(n: u64) -> Self { [T::make(n); N] } }
macro_rules! opaque { ($($t:ident)*) => { $(#[derive(Clone, Default, Debug)] pub struct $t(u64); impl Make for $t { fn make(n: u64) -> Self { $t(n) } })* } }
trait QueryHydrator { fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery); }
fn code(t: &str) -> u64 { t.bytes().fold(7, |h, b| (h * 31 + b as u64) % 1000003) }
fn coin(t: &str, seed: u64, who: u64) -> bool { (code(t) * 7919 + seed * 104729 + who * 31337) % 10007 % 2 == 0 }
fn one(b: bool) -> String { if b { "T" } else { "F" }.into() }
fn which(now: &dyn Debug, q: &dyn Debug, h: &dyn Debug) -> String { let s = |x: &dyn Debug| format!("{x:?}"); assert!(s(q) != s(h));
  if s(now) == s(q) { "q" } else if s(now) == s(h) { "h" } else { "?" }.into() }
fn cell<T: Debug>(now: &OnceLock<T>, q: &dyn Debug, h: &dyn Debug) -> String { match now.get() { None => "-".into(), Some(m) => which(&Some(m), q, h) } }
"""


def fields(files):
    """The fields of the query with their types, and its struct with `UserFeatures`. Paths in types are cut."""
    def struct(file, name):
        text = ServerPath.grab(files[file], f"pub struct {name} {{\n", file)
        text = re.sub(r"^    #\[[^\n]*\]\n", "", text, flags=re.M)
        return re.sub(r"\b(?:[a-z_]\w*::)+(?=[A-Z])", "", text)
    query, features = struct(QUERY, "ScoredPostsQuery"), struct(FEATURES, "UserFeatures")
    split = lambda s: re.findall(r"^    pub (\w+):\s*([^\n]*?(?:\n {8}[^\n]*?)*),$", s, re.M)  # noqa: E731
    outer, inner = split(query), split(features)
    need(query.count("\n    pub ") == len(outer) and features.count("\n    pub ") == len(inner), "the query has another form")
    return outer, inner, query, features


def updates_program(files, extra):
    """Every `update` on upstream's query. `extra` are edited texts, as (name, text)."""
    outer, inner, query, features = fields(files)
    types = {t for _, ty in outer + inner for t in re.findall(r"\b[A-Z]\w*", ty)} - STD - {"UserFeatures"}
    leaves = [(f, t, f) for f, t in outer if f != "user_features"] + [(f"user_features.{f}", t, f) for f, t in inner]

    def value(path, ty):
        if ty == "bool":
            return f'coin("{path}", seed, who)'
        if path == CELL:
            return f'if coin("{path}", seed, who) {{ Make::make(who) }} else {{ Default::default() }}'
        return "Make::make(who)"

    def shown(path, ty):
        if ty == "bool":
            return f"one(now.{path})"
        if path == CELL:
            return f'cell(&now.{path}, &Some(<{ty} as Make>::make(1).get().unwrap()), &Some(<{ty} as Make>::make(2).get().unwrap()))'
        return f"which(&now.{path}, &<{ty} as Make>::make(1), &<{ty} as Make>::make(2))"

    fill = ", ".join(f"{f}: {value(f, t)}" for f, t in outer if f != "user_features")
    fill += ", user_features: UserFeatures { " + ", ".join(f"{f}: {value('user_features.' + f, t)}" for f, t in inner) + " }"
    show = ", ".join(f'("{p}", {shown(p, t)})' for p, t, _ in leaves)
    texts = {t: u for t, (_, u) in updates(files).items()} | dict(extra)
    held = re.search(r"pub inner: (\w+),", ONCE[ADS][0])[1]
    impls = "".join(f"#[derive(Default)] pub struct {t}{f' {{ pub inner: {held} }}' if 'self.inner.' in u else ';'}\nimpl QueryHydrator for {t} {{\n{u}\n}}\n" for t, u in texts.items())
    arms = " ".join(f'"{t}" => Box::new({t}::default()),' for t in texts)
    return f"""{MAKE}
opaque!({" ".join(sorted(types))});
#[derive(Clone, Default, Debug)] {features}
#[derive(Clone, Default, Debug)] {query}
{impls}
fn query(seed: u64, who: u64) -> ScoredPostsQuery {{ ScoredPostsQuery {{ {fill} }} }}
fn show(now: &ScoredPostsQuery) -> Vec<(&'static str, String)> {{ let mut v = vec![{show}]; v.sort(); v }}
fn main() {{ for line in std::io::stdin().lines() {{ let line = line.unwrap(); let (t, seed) = line.split_once(' ').unwrap(); let seed = seed.parse().unwrap();
  let of: Box<dyn QueryHydrator> = match t {{ {arms} _ => panic!("{{t}}") }};
  let mut q = query(seed, 1).clone(); assert!(show(&q) == show(&query(seed, 1)), "the clone is another query"); of.update(&mut q, query(seed, 2));
  println!("{{}}", show(&q).iter().map(|(f, v)| format!("{{f}}={{v}}")).collect::<Vec<_>>().join(" ")); }} }}
"""


# --- The whole path in Rust ---------------------------------------------------------

COMPONENTS = r"""  use crate::{params::*, util::video_carousel, sources::sid_source::sid_source_enabled, models::engagement_signals::*};
  use crate::ext::xai_candidate_pipeline::component_library::utils::client_utils::RequestContext;
@HELPERS@
  /// `self.inner` of AdsUserStateQueryHydrator.
  pub struct Inner; impl Inner {
@INNER@
  }
  fn failing(t: &str) -> bool { world(|w| w.fails.contains(t)) }
  /// What a query hydrator returns: like upstream's a new query, here with wrong values where no `update` may look.
  fn hydrated(t: &str, q: &Q) -> Result<Q, String> { if failing(t) { return Err("down".into()) }
    let mut h = Q { in_network_only: !q.in_network_only, user_id: 99, topic_ids: vec![1; 9], push_to_home_post_id: Some(77), ..Default::default() };
    let signals = |some: bool| Some([(EngagementSignalType::Reply, if some { vec![EngagementSignal { tweet_id: 1, author_id: None, engaged_at_ms: 1 }] } else { vec![] })].into());
    world(|w| match t { "CachedPostsQueryHydrator" => if let Some(ids) = &w.stored { h.has_cached_posts = true; h.cached_posts = ids.iter().map(|i| PostCandidate { tweet_id: *i, ..Default::default() }).collect() },
      "ServedHistoryQueryHydrator" => h.video_carousel_eligible = w.eligible, "VideoCarouselTapperQueryHydrator" => h.video_carousel_eligible = w.tapper,
      "ExplicitEngagementSignalsQueryHydrator" => h.explicit_engagement_signals = signals(w.signals == 1), "ImplicitEngagementSignalsQueryHydrator" => h.implicit_engagement_signals = signals(w.signals == 2), _ => {} });
    Ok(h) }
  /// The posts of a source. They tell which one it was and the flag that it read.
  fn retrieved<C: One>(t: &str, n: u64, q: &Q) -> Result<Vec<C>, String> { world(|w| w.asked.push(t.into())); if failing(t) { return Err("down".into()) }
    Ok(if t == "CachedPostsSource" { q.cached_posts.iter().map(|p| C::make(p.tweet_id)).collect() }
      else if t == "PushToHomeSource" { q.push_to_home_post_id.map(C::make).into_iter().collect() }
      else { (0..2).map(|i| C::make(10 * n + i + if q.in_network_only { 500 } else { 0 })).collect() }) }
  macro_rules! component {
@UPDATES@
@SOURCES@
    (Source, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Source<Q, Item> for $t {
      async fn source(&self, _: &Q) -> Result<Vec<Item>, String> { Ok(vec![]) } } };
    (Hydrator, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Hydrator<Q, Item> for $t {
      async fn hydrate(&self, _: &Q, cs: &[Item]) -> Vec<Result<Item, String>> { cs.iter().map(|c| Ok(c.clone())).collect() } fn update(&self, _: &mut Item, _: Item) {} } };
    (Filter, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Filter<Q, Item> for $t {
      fn filter(&self, _: &Q, kept: Vec<Item>) -> FilterResult<Item> { FilterResult { kept, removed: vec![] } } } };
    (Scorer, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> Scorer<Q, Item> for $t {
      async fn score(&self, _: &Q, cs: &[Item]) -> Vec<Result<Item, String>> { cs.iter().map(|c| Ok(c.clone())).collect() } fn update(&self, _: &mut Item, _: Item) {} } };
    (Selector, $n:literal, $t:ty, [$($g:ident)*]) => { impl<$($g: Send + Sync + 'static),*> Selector<Q, Item> for $t { fn score(&self, _: &Item) -> f64 { 0.0 }
      fn select(&self, _: &Q, selected: Vec<Item>) -> SelectResult<Item> { SelectResult { selected, non_selected: vec![] } } } };
    (SideEffect, $n:literal, $t:ty, [$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*> SideEffect<Q, Item> for $t {
      async fn side_effect(&self, i: Arc<SideEffectInput<Q, Item>>) -> Result<(), String> { world(|w| w.seen.insert(format!("{}{}", if PREFIX == "" { "feed/" } else { PREFIX }, i.query.in_network_only))); Ok(()) } } };
  }
"""
NEST = r"""
fn nest(r: &mut R) -> String {
  let all = |s: String| s.split(',').filter(|x| *x != "-").map(String::from).collect::<Vec<_>>();
  let method = r.n(); let (kind, ms) = (r.t(), r.n()); let (flag, topics, eligible, tapper, signals, killed) = (r.b(), r.n(), r.b(), r.b(), r.n(), r.b());
  let push = r.t().parse().unwrap_or(0); let refresh = r.b(); let stored = r.t(); let fails = all(r.t()); let switches = all(r.t()).iter().map(|p| { let (k, v) = p.split_once('=').unwrap(); (k.to_string(), v.to_string()) }).collect(); let on = all(r.t());
  let profile = |allow| Some(clients::gizmoduck_client::ViewerData { allow_for_you_recommendations: allow, ..Default::default() });
  let value = match kind.as_str() { "true" => profile(Some(true)), "false" => profile(Some(false)), "none" => profile(None), _ => None };
  world(|x| *x = World { fails: fails.into_iter().collect(), on: on.into_iter().collect(), stored: (stored != "-").then(|| stored.split('.').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect()),
    eligible, tapper, signals, killed, switches, now_id: 1000, encodes: true, viewer: Reply { hangs: kind == "hangs", ms, value }, revived: Reply { hangs: false, ms: 3, value: Some(Some(5)) }, ..Default::default() });
  let b = server::QueryBuilder::mock();
  let phoenix = clock::run(1, candidate_pipeline::phoenix_candidate_pipeline::make()).unwrap();
  let scored = Arc::new(scored_posts_server::ScoredPostsServer::new(b.clone(), Arc::new(phoenix)));
  let pipeline = clock::run(1, candidate_pipeline::for_you_candidate_pipeline::make(scored)).unwrap();
  let for_you = for_you_server::ForYouFeedServer::new(b, pipeline, Arc::new(xai_candidate_pipeline::component_library::clients::ProdJetfuelClient));
  let query = Some(pb::ScoredPostsQuery { viewer_id: 5, in_network_only: flag, topic_ids: vec![7; topics as usize], push_to_home_post_id: push, language_code: "en".into(), request_id: 4000,
    request_context: if refresh { "ptr" } else { "launch" }.into(), ..Default::default() });
  let ids = |v: &Vec<pb::FeedItem>| v.iter().map(|i| match &i.item { Some(Item::Post(p)) => p.tweet_id.to_string(), Some(Item::Prompt(p)) => format!("own {}", p.kind), _ => "?".into() }).collect::<Vec<_>>().join(", ");
  use pb::for_you_feed_service_server::*; let meta = tonic::metadata::MetadataMap(None); let o = Default::default();
  let urt = |ok: bool| match world(|w| w.timeline.take()) { Some((items, _)) if ok => ids(&items), _ => "failed".into() };
  let out = clock::run(1, async { match method {
    2 => ForYouFeedService::get_for_you_feed(&for_you, Request { meta, body: pb::ForYouFeedQuery { query } }).await.map_or("refused".into(), |x| ids(&x.0.items)),
    3 => urt(ForYouFeedService::get_for_you_feed_urt(&for_you, Request { meta, body: pb::ForYouFeedQuery { query } }).await.is_ok()),
    4 => ForYouFeedService::get_debug_for_you_feed(&for_you, Request { meta, body: pb::DebugForYouFeedQuery { query, feature_switch_overrides: o } }).await.map_or("refused".into(), |x| ids(&x.0.items)),
    _ => urt(ForYouFeedService::get_debug_for_you_feed_urt(&for_you, Request { meta, body: pb::DebugForYouFeedQuery { query, feature_switch_overrides: o } }).await.is_ok()) } }).unwrap_or("hangs".into());
  for task in ext::tokio::SPAWNED.take() { clock::run(1, task).unwrap(); }
  world(|w| format!("{out} | {} | {}", w.asked.join(" "), w.seen.iter().cloned().collect::<Vec<_>>().join(" ")))
}
"""


def macro_arms(files):
    """One arm per component whose text is upstream's."""
    head = "[$($g:ident)*]) => { #[helper::boxed] impl<$($g: Send + Sync + 'static),*>"
    grab = RetrievalRoutes.method
    query = []
    for t, (file, text) in updates(files).items():
        enable = grab(files[file], "QueryHydrator", t, "enable") if t == "CachedPostsQueryHydrator" else f'      fn enable(&self, _: &Q) -> bool {{ on("{t}") }}'
        query.append(f'    (QueryHydrator, "{t}", $t:ty, {head} QueryHydrator<Q> for $t {{\n{enable}\n      async fn hydrate(&self, q: &Q) -> Result<Q, String> {{ hydrated("{t}", q) }}\n'
                     + text.replace("self.inner.", "Inner.") + "\n    } };")
    sources = [f'    (Source, "{t}", $t:ty, {head} Source<Q, Item> for $t {{\n' + grab(files[f"{SOURCES}{f}.rs"], "Source", t, "enable")
               + f'\n      async fn source(&self, q: &Q) -> Result<Vec<Item>, String> {{ retrieved("{t}", {k + 1}, q) }} }} }};' for k, (t, f) in enumerate(FILES.items())]
    helpers = [RetrievalRoutes.item(files[CACHED], r"\bfn is_explicit_refresh\b"), RetrievalRoutes.item(files[SOURCES + "simclusters_source.rs"], r"\bpub\(crate\) fn has_post_signals\b"),
               RetrievalRoutes.item(files[SOURCES + "phoenix_moe_source.rs"], r"\bpub const PHOENIX_MOE_SOURCE_KILL_SWITCH_DECIDER\b")]
    inner = updates(files)["UserDemographicsQueryHydrator"][1]
    return (COMPONENTS.replace("@HELPERS@", "\n".join(helpers)).replace("@INNER@", inner.replace("fn update", "pub fn update"))
            .replace("@UPDATES@", "\n".join(query)).replace("@SOURCES@", "\n".join(sources)))


def flag_harness(nested):
    """The program of checks/ForYouPath.py with these components and requests."""
    def harness(files):
        ext, main, compiled = nested(files)
        ext = ServerPath.swap(ext, "pub struct World { ", "pub struct World { pub fails: std::collections::HashSet<String>, pub stored: Option<Vec<u64>>, pub eligible: bool, pub tapper: bool, pub signals: u64, pub killed: bool, "
                              "pub asked: Vec<String>, pub seen: std::collections::BTreeSet<String>, ")
        ext = ServerPath.swap(ext, "impl Decider { ", "impl Decider { pub fn enabled(&self, _: &str) -> bool { crate::ext::world(|w| w.killed) } ")
        once = lambda text: ServerPath.once(main, text, "the program of ForYouPath.py")  # noqa: E731
        start, end = once("  macro_rules! component {"), once("  pub mod for_you_candidate_pipeline {")
        main = main[:start] + macro_arms(files) + main[end:]
        start, end = once("fn nest(r: &mut R) -> String {"), once("fn ids(v: &[PostCandidate])")
        return ext, main[:start] + NEST + main[end:], compiled
    return harness


# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import NetworkProof.Example
open ServerProof HandlerProof WiringProof RouteProof PathProof ForYou NetworkProof
open Bridge (Rs)

/-! ## One update -/

def code (t : String) : Nat := t.toUTF8.toList.foldl (fun h b => (h * 31 + b.toNat) % 1000003) 7
def coin (t : String) (seed who : Nat) : Bool := (code t * 7919 + seed * 104729 + who * 31337) % 10007 % 2 == 0

/-- The query with every field of `queryV`. A value is the name of the query that it comes from. -/
partial def filled (seed who : Nat) (path : String) : V Nat → V Nat
  | .bool _ => .bool (coin path seed who)
  | v => match v, path with
    | .struct n fs, "" => .struct n (fs.map fun (f, v) => (f, filled seed who f v))
    | .struct n fs, "user_features" => .struct n (fs.map fun (f, v) => (f, filled seed who (path ++ "." ++ f) v))
    | _, _ => if path = "video_carousel_ctr_model" then (if coin path seed who then .list [.nat who] else .list []) else .nat who

partial def leaves (path : String) : V Nat → List String
  | .struct _ fs => fs.flatMap fun (f, v) => leaves (if path = "" then f else path ++ "." ++ f) v
  | v => [path ++ "=" ++ match v with | .bool b => if b then "T" else "F" | .nat 1 | .list [.nat 1] => "q" | .nat 2 | .list [.nat 2] => "h" | .list [] => "-" | _ => "?"]

def update (texts : List (String × Rs)) (type : String) (seed : Nat) : String :=
  let some' := queryV NetworkProof.Example.blank
  let (q, h) := (filled seed 1 "" some', filled seed 2 "" some')
  match (match texts.lookup type with | some t => NetworkProof.run (fun _ _ => none) t q h | none => applied type q h) with
  | some v => " ".intercalate ((leaves "" v).toArray.qsort (· < ·)).toList
  | none => "no meaning"

/-! ## A request -/

abbrev X := Nat

structure Case where
  method : Method
  viewer : ServerProof.Remote (Option Entry.ViewerData)
  flag : Bool
  topics : Nat
  eligible : Bool
  tapper : Bool
  signals : Nat
  killed : Bool
  push : Nat
  refresh : Bool
  stored : Option (List Nat)
  fails : List String
  flips : List String
  /-- Edited texts of `update`. -/
  texts : List (String × Rs)

def known : V X → Activation.V | .bool b => .ofBool b | _ => .other

/-- Fields from the query, switches from the case. -/
def Case.store (c : Case) (q : Query X) : Store where
  field f := match f with
    | "in_network_only" => .ofBool q.inNetworkOnly
    | "has_cached_posts" => known q.hidden.hasCachedPosts
    | "topic_ids" => if q.topicIds.isEmpty then .empty else .lit (.arr (.cons (.int 7 "") .nil))
    | "video_carousel_eligible" => known q.hidden.videoCarouselEligible
    | "video_carousel_hidden" => known q.hidden.videoCarouselHidden
    | "is_bottom_request" => .ofBool q.isBottomRequest
    | _ => .ofBool false
  switch p := match Activation.published p with
    | some (.lit (.bool b)) => .ofBool (b != c.flips.contains p)
    | some v => v
    | none => .ofBool false

def has : V X → Bool | .some (.nat n) => n != 0 | _ => false

/-- What the conditions read beside those: `len() > 6`, `== RequestType::ForYou`, the signals, the kill switch, the kind of refresh and
the post of a notification. The places in PhoenixMOESource are those of checks/RetrievalRoutes.py. -/
def Case.other (c : Case) (type : String) (q : Query X) (π : List Nat) : Activation.V :=
  let bulk := decide (q.topicIds.length > 6)
  let forYou := decide (q.requestType = .forYou)
  .ofBool <| match type with
  | "CachedPostsQueryHydrator" => q.requestContext == "ptr"
  | "SimclustersSource" | "SidSource" => has q.hidden.explicitEngagementSignals || has q.hidden.implicitEngagementSignals
  | "PhoenixSource" | "PhoenixTopicsSource" => bulk
  | "PopularVideoSource" => forYou
  | "PhoenixMOESource" => if π = [0, 1, 0, 0] then c.killed else if π = [0, 0, 1, 1, 1, 0, 0, 0, 0, 0] then bulk else forYou
  | "PushToHomeSource" => q.pushToHomePostId.isSome
  | _ => false

def Case.on (c : Case) (k : Built) (q : Query X) : Bool := ((condition k).bind ((c.store q).enabled (c.other k.type q))).getD false

/-- What a query hydrator returns. The flag is the opposite one. -/
def Case.hydrated (c : Case) (type : String) (q : Query X) : Query X :=
  let h : Query X := { NetworkProof.Example.blank with inNetworkOnly := !q.inNetworkOnly, userId := 99, topicIds := List.replicate 9 1, pushToHomePostId := some 77 }
  let signals (n : Nat) : V X := .some (.nat (if c.signals = n then 1 else 0))
  match type with
  | "CachedPostsQueryHydrator" => match c.stored with
    | some ps => { h with hidden.cachedPosts := .list (ps.map .nat), hidden.hasCachedPosts := .bool true }
    | none => h
  | "ServedHistoryQueryHydrator" => { h with hidden.videoCarouselEligible := .bool c.eligible }
  | "VideoCarouselTapperQueryHydrator" => { h with hidden.videoCarouselEligible := .bool c.tapper }
  | "ExplicitEngagementSignalsQueryHydrator" => { h with hidden.explicitEngagementSignals := signals 1 }
  | "ImplicitEngagementSignalsQueryHydrator" => { h with hidden.implicitEngagementSignals := signals 2 }
  | _ => h

/-- The published effect, or what an edited text does. -/
def Case.update (c : Case) (type : String) (q h : Query X) : Query X := match c.texts.lookup type with
  | some t => ((NetworkProof.run (fun _ _ => none) t (queryV q) (queryV h)).bind asQuery).getD q
  | none => effect type q h

def places : List String := ["ThunderSource", "PopularPostsSource", "TweetMixerSource", "SimclustersSource", "PhoenixSource", "PhoenixTopicsSource",
  "PhoenixMOESource", "PopularVideoSource", "SidSource"]

def Case.works (c : Case) {C : Type} (make : Nat → C) : Works (Query X) C where
  store := c.store
  other k q := c.other k.type q
  on := c.on
  on_text k x q b h e := by simp only [Case.on, h, Option.bind_some, e, Option.getD_some]
  flag f q := (c.store q).field f == .ofBool true
  flag_store f q b h := by rw [h]; cases b <;> rfl
  query k := { hydrate := fun q => some (if c.fails.contains k.type then .error "down" else .ok (c.hydrated k.type q)), update := c.update k.type }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun x _ => x }
  source k q := if c.fails.contains k.type then none else some <| List.map make <|
    if k.type = "CachedPostsSource" then NetworkProof.Example.nats q.hidden.cachedPosts
    else if k.type = "PushToHomeSource" then q.pushToHomePostId.toList
    else match places.findIdx? (· = k.type) with
      | some n => (List.range 2).map (10 * (n + 1) + · + if q.inNetworkOnly then 500 else 0)
      | none => []
  filter _ _ cs := (cs, [])
  score _ _ cs := cs.map some
  update _ x _ := x
  select _ _ cs := (cs, [])

def Case.site (c : Case) : Site X := { NetworkProof.Example.site {} with
  servers := { PathProof.Example.site.servers with posts := fun _ xs => xs, base := { PathProof.Example.base with viewer := fun _ _ => c.viewer } }
  post := fun x => { tweetId := x }
  outer := fun _ => c.works fun id => ⟨0, .other id⟩
  inner := fun _ => c.works id
  outerRun := fun _ => calmRun (c.works fun id => ⟨0, .other id⟩)
  innerRun := fun _ => calmRun (c.works id) }

def showItems (v : V X) : String := match asItems v with
  | some is => ", ".intercalate (is.map fun i => match i.item with | .post p => toString p.tweetId | .other id => s!"own {id}" | _ => "?")
  | none => "stuck"

def Case.run (c : Case) : String :=
  let S := c.site.running
  let p : Entry.ProtoQuery := { viewerId := 5, inNetworkOnly := c.flag, topicIds := List.replicate c.topics 7, pushToHomePostId := c.push, languageCode := "en",
                                requestId := 4000, requestContext := if c.refresh then "ptr" else "launch" }
  match ServerProof.run (S.server.world 6) c.method.text [S.server.server, requestV 1 (some p) (c.method.given [])] [] with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, v) :: _)) :: _)), _) t =>
    let items := match c.method with
      | .plain | .debug => showItems v
      | _ => (t.findSome? fun (e : Event X Built) => match e with | .call ⟨_, "urt::make_urt_timeline", v :: _⟩ => some (showItems v) | _ => none).getD "failed"
    -- The query that the source between the pipelines got, then what `NetworkProof.deep` makes of it.
    match t.findSome? (fun (e : Event X Built) => match e with | .stage ⟨.comp .source k, "run", .query q :: _⟩ => if k = scoredPosts then some q else none | _ => none) with
    | some q =>
      let W := S.inner []
      let q' := (W.pipeline phoenix).query q
      let own := if (S.outer []).on (.made "PushToHomeSource" "" .nil) q then ["PushToHomeSource"] else []
      s!"{items} | {" ".intercalate ((phoenix.sources.filter (W.on · q')).map (·.type) ++ own)} | feed/{q.inNetworkOnly} phoenix/{q'.inNetworkOnly}"
    | none => "no source"
  | .ok (.err _, _) _ => "refused"
  | .never _ => "hangs"
  | _ => "stuck"

/-- The query hydrators that are on for a new query, which decides those that can show. -/
def Case.first (c : Case) : List String :=
  ((forYou.query ++ forYou.dependent ++ phoenix.query ++ phoenix.dependent).filter (c.on · { NetworkProof.Example.blank with inNetworkOnly := c.flag })).map (·.type)

def names (s : String) : List String := (s.splitOn ",").filter (· ≠ "-")

def Case.read (l : String) (texts : List (String × Rs)) : Option Case := match l.splitOn " " with
  | [m, kind, ms, flag, topics, eligible, tapper, signals, killed, push, refresh, stored, fails, flips] =>
    -- The clock of the compiled program wakes both futures at 200 ms, and `timeout` asks the reply first. That is `late`.
    let late := ms = "200"
    let profile (allow : Option Bool) : ServerProof.Remote (Option Entry.ViewerData) := .returns ms.toNat! late (some { allowForYouRecommendations := allow })
    some { method := if m = "2" then .plain else if m = "3" then .urt else if m = "4" then .debug else .urtDebug
           viewer := if kind = "hangs" then .hangs else if kind = "true" then profile (some true) else if kind = "false" then profile (some false)
             else if kind = "none" then profile none else .returns ms.toNat! late none
           flag := flag = "1", topics := topics.toNat!, eligible := eligible = "1", tapper := tapper = "1", signals := signals.toNat!, killed := killed = "1"
           push := push.toNat?.getD 0, refresh := refresh = "1"
           stored := if stored = "-" then none else some ((stored.splitOn ".").filterMap (·.toNat?))
           fails := names fails, flips := names flips, texts }
  | _ => none

/-- `run KIND FILE [TYPE TEXT]..`: requests or updates, with the published texts or with these. -/
def main (args : List String) : IO Unit := do
  let kind :: file :: rest := args | throw (.userError "arguments")
  let rec pairs : List String → IO (List (String × Rs))
    | type :: f :: r => do
      let some t := NetworkProof.parseItem (← IO.FS.readFile f) | throw (.userError s!"no parse of {f}")
      return (type, t) :: (← pairs r)
    | _ => return []
  let texts ← pairs rest
  for l in ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "") do
    if kind = "updates" then
      match l.splitOn " " with | [t, seed] => IO.println (update texts t seed.toNat!) | _ => IO.println "?"
    else match Case.read l texts with
      | some c => IO.println (",".intercalate c.first); IO.println c.run
      | none => IO.println "?"; IO.println "?"
"""

FORGED = r"""import NetworkProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``NetworkProof.Src.blockedUserIdsQueryHydrator
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``NetworkProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, text):
    """The kernel must accept the claim about the published text, and reject it about the one that copies the flag."""
    for ok, t in [(True, text), (False, ServerPath.swap(text, COPY[BLOCKED], COPY[BLOCKED] + LOSES))]:
        module = "Forged" if ok else "ForgedOther"
        (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{t}"##'))
        RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
        done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
        need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Edits --------------------------------------------------------------------------

LOSES = "        query.in_network_only = hydrated.in_network_only;\n"
# Edits of an `update`: type, file, old, new. Lean runs each edited text.
EDITS = {
    "a hydrator of Phoenix copies the flag": ("BlockedUserIdsQueryHydrator", BLOCKED, COPY[BLOCKED], COPY[BLOCKED] + LOSES),
    "a hydrator of For You copies the flag": ("ServedHistoryQueryHydrator", SERVED, COPY[SERVED], COPY[SERVED] + LOSES),
    "a hydrator of Phoenix can only set the flag": ("MutedUserIdsQueryHydrator", MUTED, COPY[MUTED], COPY[MUTED] + LOSES.replace(" = ", " |= ")),
}
# Edits elsewhere on the way: file, old, new. Lean does not read them here. They show that the compiled program goes through these places.
ELSEWHERE = {
    "Phoenix gets a query without the flag": (CLONE, ".run_pipeline(query.clone())", ".run_pipeline(ScoredPostsQuery { in_network_only: false, ..query.clone() })"),
    "PopularPostsSource does not read the flag": (SOURCES + "popular_posts_source.rs", "            && !query.in_network_only\n", ""),
    "ThunderSource stops for the flag": (SOURCES + "thunder_source.rs", "        !query.has_cached_posts\n", "        !query.has_cached_posts && !query.in_network_only\n"),
    "the server forgets the opt-out": (SERVER, "viewer_data.allow_for_you_recommendations == Some(false)", "viewer_data.allow_for_you_recommendations == Some(true)"),
}


# --- Requests -----------------------------------------------------------------------

def requests(types):
    """Method, profile and its time, then flag, topics, eligible, tapper, signals, kill switch, push, refresh, cached posts, failures, switches that are not at
    their default."""
    plain = dict(flag=0, topics=0, eligible=1, tapper=0, signals=1, killed=0, push="-", refresh=0, stored="-", fails="-", flips="-")
    row = lambda m, kind, ms, **k: " ".join(map(str, [m, kind, ms, *{**plain, **k}.values()]))  # noqa: E731
    out = [row(2 + k % 4, kind, ms, flag=flag) for k, (kind, ms, flag) in enumerate(itertools.product(("false", "true", "none", "err", "hangs"), (0, 199, 200, 201), (0, 1)))]
    out += [row(2, "false", 5, stored=s, fails=f) for s in ("-", "40.41") for f in ("-", "CachedPostsQueryHydrator", "ThunderSource", "CachedPostsSource", ",".join(types))]
    out += [row(2, kind, 5, flips=s, topics=n) for s in SWITCHES for kind in ("false", "true") for n in (0, 1)]
    out += [row(2, "false", 5, push=90), row(2, "true", 5, push=90)]
    r = random.Random(7)
    fail_some = ["CachedPostsQueryHydrator", "ServedHistoryQueryHydrator", "BlockedUserIdsQueryHydrator", "MutedUserIdsQueryHydrator", "ExplicitEngagementSignalsQueryHydrator",
                 "ThunderSource", "PhoenixSource", "PopularPostsSource", "CachedPostsSource"]
    pick = lambda xs, p: ",".join(x for x in xs if r.random() < p) or "-"  # noqa: E731
    for _ in range(RANDOM_CASES):
        out.append(row(r.randrange(2, 6), r.choice(["false", "false", "true", "none", "err", "hangs"]), r.choice([0, 5, 199, 201]), flag=int(r.random() < .25), topics=r.choice([0, 0, 1, 6, 7]),
                       eligible=int(r.random() < .7), tapper=r.randrange(2), signals=r.randrange(4), killed=int(r.random() < .3), push=r.choice(["-", "-", 90]), refresh=r.randrange(2),
                       stored=r.choice(["-", "-", "40.41", "40"]), fails=pick(fail_some, .15), flips=pick(SWITCHES, .4)))
    return out


def one_update(fn, ty, value):
    """An `update` with one `if let`, as `FollowingPath.patterns` wants it."""
    query = lambda yes, no: f"Q {{ a: 0, m: {value}, yes: {yes}, no: {no} }}"  # noqa: E731
    return f"struct Q {{ a: u64, m: {ty}, yes: u64, no: u64 }} struct H; impl H {{ {fn} }}", f"let mut query = {query(0, 0)}; H.update(&mut query, {query(1, 2)}); query.a"


def opted(case):
    """Whether the request asks for followed accounts only or the profile says so in time."""
    m, kind, ms, flag, *_ = case.split()
    return flag == "1" or (kind == "false" and int(ms) <= 200)


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = ForYouPath.all_files(up), embedded()
    need(not (bad := problems(files, have)), "\n".join(bad))
    noticed = altered(files, have)
    texts = {t: u for t, (_, u) in updates(files).items()}
    print(f"ok    {len(texts)} `update` texts are upstream's and are all of the release. Both keys of the cache, the way to the frame catalog and the kinds of item are as the theorems take them. {noticed} altered copies are noticed")

    ServerPath.joined_harness = flag_harness(ForYouPath.nested_harness(ServerPath.joined_harness))
    RunnerComposition.TOP = "NetworkProof.Example"
    os.environ["LEAN_NUM_THREADS"] = "1"
    keys = dict(re.findall(r'param!\(\s*(\w+),\s*bool,\s*"([^"]+)"', files[PARAMS]))
    default = dict(re.findall(r'param!\(\s*(\w+),\s*bool,\s*"[^"]+",\s*(true|false)', files[PARAMS]))
    cases = requests(texts)
    rows = [f"{t} {seed}" for t in texts for seed in range(SEEDS)]
    edited = [(f"Edited{i}", ServerPath.swap(texts[t], old, new)) for i, (t, _, old, new) in enumerate(EDITS.values())]
    with TemporaryDirectory(prefix="network-flag-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib, small = tmp / "lean", tmp / "updates"
        lib.mkdir()
        small.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib)}
        count, unread = FollowingPath.patterns("NetworkProof/Refused.lean", one_update, tmp, env)
        print(f"ok    compiled Rust takes the listed branch of `if let` for {count} values. It takes the first one for the {unread} where Lean is stuck")
        (small / "main.rs").write_text(updates_program(files, edited))
        alone = pool.submit(RunnerComposition.run, ["rustc", "--edition", "2024", "-A", "warnings", "main.rs"], small)
        built = [pool.submit(ServerPath.build_rust, tmp / "published", files, env, False, True)]
        for i, (file, old, new) in enumerate([e[1:] for e in EDITS.values()] + list(ELSEWHERE.values())):
            built.append(pool.submit(ServerPath.build_rust, tmp / f"edit{i}", {**files, file: ServerPath.swap(files[file], old, new)}, env, False, True))
        RunnerComposition.compile_all(pool, lib)
        (lib / "Driver.lean").write_text(DRIVER)
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()  # noqa: E731
        forged = pool.submit(replay_forged, lib, texts["BlockedUserIdsQueryHydrator"])
        for name, lines in [("rows", rows), ("some", cases[:EDIT_CASES]), *((f"cases{k}", cases[k::WORKERS]) for k in range(WORKERS)), *((f"rows{i}", [f"{n} {s}" for s in range(SEEDS)]) for i, (n, _) in enumerate(edited))]:
            (lib / name).write_text("\n".join(lines))
        for i, (_, text) in enumerate(edited):
            (lib / f"text{i}.rs").write_text(text)
        jobs = [pool.submit(lean, "path", f"cases{k}") for k in range(WORKERS)]
        single = pool.submit(lean, "updates", "rows")
        single_edits = [pool.submit(lean, "updates", f"rows{i}", n, f"text{i}.rs") for i, (n, _) in enumerate(edited)]
        edits = [pool.submit(lean, "path", "some", t, f"text{i}.rs") for i, (t, *_) in enumerate(EDITS.values())]

        # 2. The updates.
        alone.result()
        every = rows + [f"{n} {s}" for n, _ in edited for s in range(SEEDS)]
        rust = Entry.answers([small / "main"], small, env, every)
        for c, r, l in zip(every, rust, single.result() + [x for job in single_edits for x in job.result()], strict=True):
            need(r == l, f"update {c}\n  rust {r}\n  lean {l}")
        count = len(rust[0].split())
        flag = lambda r: re.search(r"\bin_network_only=(\w)", r)[1]  # noqa: E731
        kept = {flag(r) for c, r in zip(rows, rust)}
        need(kept == {"T", "F"} and count > 90, f"{count} fields, flags {kept}")
        before = {s: flag(rust[rows.index(f"IpQueryHydrator {s}")]) for s in range(SEEDS)}
        need(all(flag(r) == before[int(c.split()[1])] for c, r in zip(rows, rust)), "an update changed the flag")
        for i, (n, _) in enumerate(edited):
            need(any(flag(r) != before[int(c.split()[1])] for c, r in zip(every, rust) if c.startswith(n + " ")), f"{n} keeps the flag")
        print(f"ok    each of the {len(texts)} updates gives the same {count} fields in compiled Rust and in Lean, for {SEEDS} pairs of queries. None changes the flag. {len(edited)} edited ones do, and Lean follows them")

        # 3. The path.
        given, answers = [None] * len(cases), [None] * len(cases)
        for k, job in enumerate(jobs):
            lines = job.result()
            need(len(lines) == 2 * len(cases[k::WORKERS]), f"{len(lines)} lines from Lean")
            for i, c in enumerate(cases[k::WORKERS]):
                *head, flips = c.split()
                switches = ",".join(f"{keys[s]}={'false' if default[s] == 'true' else 'true'}" for s in flips.split(",") if s != "-") or "-"
                given[k + WORKERS * i], answers[k + WORKERS * i] = " ".join(["nest", *head, switches, lines[2 * i] or "-"]), lines[2 * i + 1]
        for b in built:
            b.result()
        rust = Entry.answers([tmp / "published/pinned"], tmp, env, given)
        ran = {}
        for c, r, l in zip(cases, rust, answers, strict=True):
            need(r == l, f"request {c}\n  rust {r}\n  lean {l}")
            asked = set(r.split(" | ")[1].split()) - {"PushToHomeSource"}
            on = str(opted(c)).lower()
            need(r.endswith(f"| feed/{on} phoenix/{on}"), f"request {c}: another flag in {r}")
            need(not opted(c) or asked in ({"ThunderSource"}, {"CachedPostsSource"}), f"request {c}: sources {asked}")
            for s in asked:
                ran.setdefault(s, set()).add(opted(c))
        need(ran == {s: {True, False} if s in ("ThunderSource", "CachedPostsSource") else {False} for s in FILES if s != "PushToHomeSource"}, f"sources that ran: {ran}")
        need(any(opted(c) and "own 90" in r for c, r in zip(cases, rust)), "no pushed post beside the flag")
        need(any(opted(c) and r.startswith(" | ThunderSource") for c, r in zip(cases, rust)), "no request without posts")
        flagged = sum(map(opted, cases))
        print(f"ok    {len(cases)} requests give the same items, sources and flags in compiled Rust and in Lean. {flagged} have the flag, and Phoenix asked one source for each of them. "
              f"Every other source ran without it")

        # 4. Edits.
        for i, name in enumerate([*EDITS, *ELSEWHERE]):
            other = Entry.answers([tmp / f"edit{i}/pinned"], tmp, env, given[:EDIT_CASES])
            changed = sum(a != b for a, b in zip(other, rust))
            need(changed, f"an edit does not show: {name}")
            if i < len(EDITS):
                lines = edits[i].result()[1::2]
                for c, r, l in zip(cases, other, lines, strict=False):
                    need(r == l, f"{name}, request {c}\n  rust {r}\n  lean {l}")
                need(len(lines) == EDIT_CASES, "missing lines from Lean")
        print(f"ok    {len(EDITS)} edits of an `update` change compiled Rust, and Lean gives the same new answers. {len(ELSEWHERE)} edits of the clone, a source and the server change compiled Rust too")
        forged.result()
        print("ok    the kernel accepts that the published `update` of BlockedUserIdsQueryHydrator parses to its tree, and rejects a forged proof about one that copies the flag")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
