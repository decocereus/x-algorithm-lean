#!/usr/bin/env python3
"""Check ServedHistory.lean and HistoryProof/ against an upstream checkout.

    python3 -B checks/ServedHistory.py /path/to/x-algorithm

1. Every text in HistoryProof/Source.lean must equal upstream byte for byte. Altered copies must be noticed.
2. Compiled Rust. Five whole files of upstream run: the lookup, its client, the side effects that store what was served and that delete old responses, and the filter. Lean must agree on
   (a) `recently_served_ids` and `is_module_eligible`, with overflow, (b) `other_platform_recent`, its scans and its count of failures, (c) `build_post_entries`,
   (d) whole stories: responses are stored by upstream's side effect and client, a later request looks them up, and upstream's filter decides. The edges at 100 IDs are among
   these, (e) `for_request` on every variant, with the key of the storage, (f) answers with records that cannot be read or have a short key, and (g) the deletion after 50 responses.
3. The same histories without overflow checks, as in a release build.
4. Edited Rust must differ from Lean. For the two edits of `for_request` that `HistoryProof/Feed.lean` has as texts, Lean must follow the edit.
5. The kernel must reject a forged proof that an edited text parses to the published tree.

The database is a sorted map in memory. The Thrift encoding, `app_id_to_served_history_id`, `RequestContext`, the proto types and the traits are stand-ins. The
only changes to upstream's files are mechanical: paths of crates, derives of `strum`, and `#[async_trait]` written out. What Lean computes here are the short
forms that ServedHistory.lean proves about the texts, and `feedText`, which runs the parsed `for_request` itself. The key, the storage and the deletion are written by hand in the driver. The theorems themselves are checked by VerifyAll.py. Standard library only, plus `lean`, `leanchecker` and
`rustc`. Work happens in a temporary folder.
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
import RetrievalRoutes  # noqa: E402
import RunnerComposition  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
WORKERS = 3
LOOKUP = "home-mixer/query_hydrators/served_history_query_hydrator.rs"
CLIENT = "home-mixer/clients/served_history_client.rs"
STORE = "home-mixer/side_effects/update_served_history_side_effect.rs"
TRIM = "home-mixer/side_effects/truncate_served_history_side_effect.rs"
FILTER = "home-mixer/filters/previously_served_posts_filter.rs"
RELATED, CASE = "home-mixer/util/candidates_util.rs", "home-mixer/util/string_case.rs"
PARAMS, QUERY, RESULT = "home-mixer/params/param.rs", "home-mixer/models/query.rs", "candidate-pipeline/filter.rs"
FILES = [LOOKUP, CLIENT, STORE, TRIM, FILTER, RELATED, CASE, PARAMS, QUERY, RESULT]
KINDS = ["TWEET", "PROMOTED_TWEET", "WHO_TO_FOLLOW", "ANNOTATION", "VIDEO_CAROUSEL_MODULE", "PROMPT"]

# file, text, edited text. Each must change what Rust gives.
EDITS = [
    (LOOKUP, "is_some_and(|t| t >= min_time_ms)", "is_some_and(|t| t > min_time_ms)"),
    (LOOKUP, "|sh| Reverse(sh.served_time_ms)", "|sh| sh.served_time_ms"),
    (LOOKUP, "[ids.tweet_id, ids.source_tweet_id]", "[ids.tweet_id, ids.quote_tweet_id]"),
    (LOOKUP, "[ids.tweet_id, ids.source_tweet_id]", "[ids.source_tweet_id, ids.tweet_id]"),
    (LOOKUP, "entry.entity_type != EntityIdType::VIDEO", "entry.entity_type == EntityIdType::VIDEO"),
    (LOOKUP, "        .take(max_items)\n", ""),
    (LOOKUP, ">= fatigue_interval_ms", "> fatigue_interval_ms"),
    (LOOKUP, "None => true", "None => false"),
    (LOOKUP, "other != platform", "other == platform"),
    (LOOKUP, "if !query.params.get(EnableCross", "if query.params.get(EnableCross"),
    (LOOKUP, "entries.iter().chain(&other_platform_entries)", "other_platform_entries.iter().chain(&entries)"),
    (LOOKUP, "let entries = entries.map_err(|e| e.to_string())?;", "let entries = entries.unwrap_or_default();"),
    (CLIENT, "Some(i64::MAX - inverted)", "Some(inverted)"),
    (CLIENT, "RequestType::Following => TimelineType::HomeLatest", "RequestType::Following => TimelineType::Home"),
    (CLIENT, "        match request_type {\n", "        match request_type {\n            _ => TimelineType::Home,\n"),
    (CLIENT, '"{timeline_type}-{user_id}"', '"{timeline_type}-0"'),
    (CLIENT, "client_platform.to_be_bytes().to_vec()", "0i32.to_be_bytes().to_vec()"),
    (CLIENT, "const SCAN_LIMIT: u32 = 100", "const SCAN_LIMIT: u32 = 101"),
    (CLIENT, "part.len() >= 8", "part.len() > 8"),
    (TRIM, "const MAX_RESPONSES: usize = 50", "const MAX_RESPONSES: usize = 51"),
    (STORE, "nonzero(post.retweeted_tweet_id)", "nonzero(0)"),
    (STORE, "        tweet_ids.push(post.tweet_id);\n", ""),
    (STORE, "tweet_id: Some(ad.post_id)", "tweet_id: None"),
    (FILTER, "!related_post_ids_iter(c)", "related_post_ids_iter(c)"),
    (RELATED, "        .chain(candidate.in_reply_to_tweet_id)\n}", "}"),
]


# The edits of `for_request` and the same texts in Lean.
FEEDS = {"RequestType::Following => TimelineType::Home": "oneFeed", "        match request_type {\n            _ => TimelineType::Home,\n": "wildFirst"}


def fail(text):
    raise SystemExit(f"ServedHistory: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def embedded():
    """[(file, name, text)] of HistoryProof/Source.lean."""
    mine = (ROOT / "HistoryProof/Source.lean").read_bytes().decode()
    items = re.findall(r'^-- (\S+)\n(?:rust_items?|field_item) (\w+) r##"(.*?)"##$', mine, re.M | re.S)
    need(len(items) == len(re.findall(r"^(?:rust_items?|field_item) ", mine, re.M)) == len({n for _, n, _ in items}) > 10, "HistoryProof/Source.lean has another form")
    return items


def problems(files, mine):
    out = []
    for file, name, text in mine:
        code = RetrievalRoutes.published(files[file])
        for part in re.findall(r"param!\(.*?\);", text, re.S) if name == "declarations" else [text]:
            at = [m.start() for m in re.finditer(re.escape(part), files[file])]
            # `published` blanks comments, strings and tests, so a copy in one of them does not count.
            if len(at) != 1 or code[at[0]:at[0] + len(part)].split()[:2] != part.split()[:2]:
                out.append(f"{name} is not upstream's text in {file}")
    return out


def altered(files, mine):
    n = 0
    for file, name, text in mine:
        for part in re.findall(r"param!\(.*?\);", text, re.S) if name == "declarations" else [text]:
            for new in (part[:-2] + " " + part[-2:], "/* " + part + " */", ""):
                need(problems({**files, file: files[file].replace(part, new, 1)}, mine), f"a change of {name} is not noticed")
                n += 1
    return n


def variants(files, mine):
    """`requests` and `feeds` of HistoryProof/Feed.lean must be upstream's enums, and its edited texts the edits above."""
    lean = (ROOT / "HistoryProof/Feed.lean").read_bytes().decode()
    for file, enum, name in ((QUERY, "RequestType", "requests"), (CLIENT, "TimelineType", "feeds")):
        body = re.search(rf"\benum {enum} \{{(.*?)\n\}}", files[file], re.S)[1]
        theirs = re.findall(r"^    (\w+),$", body, re.M)
        ours = re.findall(r'"(\w+)::(\w+)"', re.search(rf"^def {name} : List String := \[(.*?)\]$", lean, re.M)[1])
        need(len(theirs) >= 5 and ours == [(enum, v) for v in theirs], f"{name} is not upstream's {enum}: {theirs}")
    text = next(t for _, n, t in mine if n == "forRequest")
    for _, old, new in EDITS:
        if new in FEEDS:
            here = re.search(rf'^rust_item Edited\.{FEEDS[new]} r##"(.*?)"##$', lean, re.M | re.S)
            need(text.count(old) == 1 and here and here[1] == text.replace(old, new), f"Edited.{FEEDS[new]} is not the edit")


# --- Rust ---------------------------------------------------------------------------

def close(text, at, pair="{}"):
    """The end of the bracket that opens at `at`."""
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] == pair[0]) - (text[i] == pair[1])
        if not depth:
            return i + 1
    fail("a bracket is open")


def boxed(text):
    """`#[async_trait]` written out: each `async fn` in its block returns a boxed future."""
    while (at := text.find("#[async_trait]\n")) >= 0:
        start = text.index("{", at)
        end = close(text, start)
        block = text[start:end]
        while m := re.search(r"async fn (\w+)\(", block):
            a = close(block, m.end() - 1, "()")
            args = re.sub(r"&(?!')", "&'a ", block[m.end():a - 1])
            tail = re.compile(r"\s*->\s*(.*?)\s*([{;])", re.S).match(block, a)
            ret, body = tail[1], tail.end() - 1
            stop = close(block, body) if tail[2] == "{" else body + 1
            inner = f" {{ Box::pin(async move {block[body:stop]}) }}" if tail[2] == "{" else ";"
            block = block[:m.start()] + f"fn {m[1]}<'a>({args}) -> std::pin::Pin<Box<dyn std::future::Future<Output = {ret}> + 'a>>{inner}" + block[stop:]
        text = text[:at] + text[at + len("#[async_trait]\n"):start] + block + text[end:]
    return text


def fitted(text, crate):
    """One file of upstream as a module. Everything from the first test on goes."""
    text = text.split("\n#[cfg(test)]\n")[0]
    text = re.sub(r"\bcrate::", f"crate::{crate}::", boxed(text))
    text = re.sub(r"(?<![\w:])(anyhow|tonic|futures|thrift|tracing|tokio|xai_\w+)::(?=[\w{])", r"crate::ext::\1::", text)
    # `strum::Display` of `TimelineType`.
    if m := re.search(r"#\[derive\(Debug, Clone, Copy, strum::Display\)\]\n#\[strum\(serialize_all = \"lowercase\"\)\]\npub enum (\w+) \{(.*?)\n\}", text, re.S):
        names = re.findall(r"(?:#\[strum\(serialize = \"(\w+)\"\)\]\s*)?(\w+),", m[2])
        shown = " ".join(f'{m[1]}::{v} => "{s or v.lower()}",' for s, v in names)
        text = text.replace(m[0], f"#[derive(Debug, Clone, Copy)]\npub enum {m[1]} {{ {', '.join(v for _, v in names)} }}\n"
                            f"impl std::fmt::Display for {m[1]} {{ fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ f.write_str(match self {{ {shown} }}) }} }}")
    return text


def program(files):
    """The published files as module `v0`, and one module for each edit."""
    grab = RetrievalRoutes.item
    versions = [files]
    for file, old, new in EDITS:
        need(files[file].count(old) == 1, f"cannot edit {file}: {old!r}")
        versions.append({**files, file: files[file].replace(old, new)})
    used = sorted({p for f in (LOOKUP, STORE, FILTER) for p in re.findall(r"params\s*\.get\((\w+)\)", files[f])})
    params = []
    for p in used:
        m = re.search(rf"param!\(\s*{p},\s*(\w+),\s*\"[^\"]+\",\s*(\w+)\s*\);", files[PARAMS])
        need(m, f"no parameter {p}")
        params.append(f'pub struct {p}; impl Param for {p} {{ type T = {m[1]}; const NAME: &str = "{p}"; fn default() -> {m[1]} {{ {m[2]} }} }}')
    base = SHARED.replace("@PARAMS@", "\n".join(params)).replace("@REQUEST@", "#[derive(Clone, Copy, Default, Debug, PartialEq)] pub " + re.sub(r"^pub ", "", grab(files[QUERY], r"\benum RequestType\b")))
    result = "\n".join("pub " * (not t.startswith(("pub", "impl"))) + t for t in (grab(files[RESULT], r"\bstruct FilterResult\b"), grab(files[RESULT], r"\bimpl<\w+> FilterResult\b")))
    out = [base.replace("@RESULT@", result)]
    for n, v in enumerate(versions):
        c = f"v{n}"
        out.append(f"""pub mod {c} {{
pub use crate::shared::{{models, params, frames}};
pub mod clients {{ pub use crate::shared::s2s; pub mod served_history_client {{ {fitted(v[CLIENT], c)}
  pub fn key(t: TimelineType, user: u64, platform: i32) -> Vec<Vec<u8>> {{ timeline_pkey(t, user, platform) }} }} }}
pub mod util {{ pub mod string_case {{ {v[CASE]} }} pub mod candidates_util {{ use crate::shared::models::candidate::PostCandidate; pub {re.sub("^pub ", "", grab(v[RELATED], r"fn related_post_ids_iter"))} }} }}
pub mod lookup {{ {fitted(v[LOOKUP], c)}
  pub fn recent(h: &[ServedHistory], now: i64, minutes: u32, max: usize) -> Vec<u64> {{ recently_served_ids(h, now, minutes, max) }}
  pub async fn others(h: &ServedHistoryQueryHydrator, q: &ScoredPostsQuery, t: TimelineType, p: i32, m: u32) -> Vec<ServedHistory> {{ h.other_platform_recent(q, t, p, m).await }} }}
pub mod store {{ {fitted(v[STORE], c)}
  pub fn entries(p: &ScoredPost, at: i64) -> Vec<EntryWithItemIds> {{ build_post_entries(p, at) }} }}
pub mod trim {{ {fitted(v[TRIM], c)} }}
pub mod filter {{ {fitted(v[FILTER], c)} }}
{ANSWER.replace("@V@", c)}
}}""")
    return "\n".join([*out, MAIN.replace("@ARMS@", " ".join(f"{n} => v{n}::answer(&w)," for n in range(len(versions))))])


SHARED = r"""
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
#[derive(Default)] pub struct World { pub rows: BTreeMap<(Vec<Vec<u8>>, Vec<Vec<u8>>), Vec<u8>>, pub values: Vec<ext::xai_x_thrift::served_history::ServedHistory>, pub inclusive: bool, pub down: Vec<i32>, pub receiver: bool, pub failures: u64 }
pub static WORLD: Mutex<Option<World>> = Mutex::new(None);
pub fn world<T>(f: impl FnOnce(&mut World) -> T) -> T { f(WORLD.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_with(World::default)) }
pub fn block_on<T>(f: impl std::future::Future<Output = T>) -> T {
    let mut f = Box::pin(f);
    match f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) { std::task::Poll::Ready(v) => v, _ => panic!("pending") }
}
pub mod ext {
    pub mod anyhow { pub type Error = String; pub type Result<T, E = String> = std::result::Result<T, E>; macro_rules! anyhow_ { ($($t:tt)*) => { format!($($t)*) } } pub(crate) use anyhow_ as anyhow; }
    pub mod tracing { macro_rules! warn_ { ($($t:tt)*) => { { let _ = format!($($t)*); } } } pub(crate) use warn_ as warn; }
    pub mod tokio { macro_rules! join_ { ($a:expr, $b:expr $(,)?) => { ($a.await, $b.await) } } pub(crate) use join_ as join; }
    pub mod tonic { pub use std::marker::PhantomData as async_trait; }
    pub mod futures { pub mod future { pub async fn join_all<F: std::future::Future>(fs: impl IntoIterator<Item = F>) -> Vec<F::Output> { let mut out = vec![]; for f in fs { out.push(f.await); } out } } }
    pub mod thrift { #[derive(Clone, Debug, PartialEq)] pub struct OrderedFloat(pub f64); impl From<f64> for OrderedFloat { fn from(x: f64) -> Self { Self(x) } } }
    pub mod xai_stats_receiver {
        pub struct Receiver; impl Receiver { pub fn incr(&self, name: &str, _: &[u8], n: u64) { assert_eq!(name, "ServedHistory.cross_platform_scan_failures"); crate::world(|w| w.failures += n) } }
        pub fn global_stats_receiver() -> Option<Receiver> { crate::world(|w| w.receiver).then_some(Receiver) }
    }
    pub mod xai_recsys_proto { #[derive(Clone, Default, Debug)] pub struct AdIndexInfo { pub impression_id: u64, pub post_id: i64, pub author_id: i64 } }
    pub mod xai_urt_thrift { pub mod operation { #[derive(Clone, Debug, PartialEq)] pub struct CursorType(pub i32); impl CursorType { pub const TOP: Self = Self(1); pub const BOTTOM: Self = Self(2); pub const GAP: Self = Self(3); } } }
    pub mod xai_x_thrift {
        pub mod served_history {
            use crate::ext::thrift::OrderedFloat;
            #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct EntityIdType(pub i32);
            impl EntityIdType { pub const TWEET: Self = Self(0); pub const PROMOTED_TWEET: Self = Self(1); pub const WHO_TO_FOLLOW: Self = Self(2); pub const ANNOTATION: Self = Self(3); pub const VIDEO_CAROUSEL_MODULE: Self = Self(4); pub const PROMPT: Self = Self(5); }
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Default)] pub struct RequestType(pub i32);
            impl RequestType { pub const POLLING: Self = Self(1); pub const INITIAL: Self = Self(2); pub const NEWER: Self = Self(3); pub const OLDER: Self = Self(4); pub const MIDDLE: Self = Self(5); pub const OTHER: Self = Self(6); }
            #[derive(Clone, Debug, PartialEq)] pub struct TweetScoreV1 { pub score: OrderedFloat, pub served_type: Option<String>, pub debug_info: Option<String>, pub prediction_request_id: Option<i64>, pub topics: Option<Vec<i64>>, pub tags: Option<Vec<i64>>, pub predicted_scores: Option<Vec<i64>> }
            #[derive(Clone, Debug, PartialEq)] pub enum TweetScore { TweetScoreV1(TweetScoreV1) }
            #[derive(Clone, Debug, PartialEq, Default)] pub struct ItemIds { pub tweet_id: Option<i64>, pub source_tweet_id: Option<i64>, pub quote_tweet_id: Option<i64>, pub source_author_id: Option<i64>, pub quote_author_id: Option<i64>, pub in_reply_to_tweet_id: Option<i64>, pub in_reply_to_author_id: Option<i64>, pub article_id: Option<i64>, pub tweet_score: Option<TweetScore>, pub entry_id_to_replace: Option<i64>, pub user_id: Option<i64>, pub impression_id: Option<String> }
            #[derive(Clone, Debug, PartialEq)] pub struct EntryWithItemIds { pub entity_type: EntityIdType, pub sort_index: Option<i64>, pub size: Option<i16>, pub item_ids: Option<Vec<ItemIds>> }
            #[derive(Clone, Debug, PartialEq, Default)] pub struct ServedHistory { pub request_type: RequestType, pub entries: Vec<EntryWithItemIds>, pub served_id: Option<i64>, pub served_time_ms: Option<i64> }
        }
        use served_history::ServedHistory;
        /// The bytes are a place in a list.
        pub fn serialize_compact(h: &ServedHistory) -> Result<Vec<u8>, String> { Ok(crate::world(|w| { w.values.push(h.clone()); (w.values.len() - 1).to_be_bytes().to_vec() })) }
        pub trait Read: Sized { fn read(b: &[u8]) -> Result<Self, String>; }
        impl Read for ServedHistory { fn read(b: &[u8]) -> Result<Self, String> { let n = usize::from_be_bytes(b.try_into().map_err(|_| "bytes".to_string())?); crate::world(|w| w.values.get(n).cloned()).ok_or("no value".into()) } }
        pub fn deserialize_compact<T: Read>(b: &[u8]) -> Result<T, String> { T::read(b) }
    }
    pub mod xai_manhattan {
        #[derive(Clone, Debug)] pub struct Tenant { pub cluster: String, pub app_id: String, pub dataset: String }
        pub enum ConsistencyLevel { SoftDcReadMyWrites }
        #[derive(Clone)] pub struct Key(Vec<Vec<u8>>);
        impl From<Vec<Vec<u8>>> for Key { fn from(x: Vec<Vec<u8>>) -> Self { Self(x) } }
        impl Key { pub fn into_byte_vecs(self) -> Vec<Vec<u8>> { self.0 } }
        pub enum LkeySelector<'a> { Range { from: Option<Key>, to: Option<Key> }, Other(&'a ()) }
        pub mod s2s { pub struct S2sConfig { pub client_cert_path: String, pub client_key_path: String, pub ca_cert_path: String } }
        pub struct Value(Vec<u8>); impl Value { pub fn as_bytes(&self) -> &[u8] { &self.0 } }
        pub struct Item { key: Key, bytes: Vec<u8> } impl Item { pub fn value(&self) -> Value { Value(self.bytes.clone()) } pub fn lkey(&self) -> Key { self.key.clone() } }
        pub struct Builder; impl Builder { pub fn timeout(self, _: std::time::Duration) -> Self { self } pub fn early_terminate_empty_scan(self, _: bool) -> Self { self } pub async fn build(self) -> Result<NativeManhattanClient, String> { Ok(NativeManhattanClient) } }
        /// Rows in the order of their keys. Whether `to` itself belongs to a range is not in the release, so both are run.
        pub struct NativeManhattanClient;
        impl NativeManhattanClient {
            pub fn builder_from_tenant_s2s(_: &Tenant, _: &str, _: s2s::S2sConfig) -> Builder { Builder }
            pub async fn scan_with_consistency(&self, _: Tenant, p: Vec<Vec<u8>>, r: LkeySelector<'_>, limit: u32, _: ConsistencyLevel) -> Result<Vec<Item>, String> {
                let LkeySelector::Range { from: None, to } = r else { return Err("range".into()) };
                crate::world(|w| {
                    if w.down.contains(&i32::from_be_bytes(p[1][..].try_into().unwrap())) { return Err("down".to_string()); }
                    let last = |k: &Vec<Vec<u8>>| to.as_ref().is_none_or(|t| if w.inclusive { k <= &t.0 } else { k < &t.0 });
                    Ok(w.rows.iter().filter(|((q, k), _)| *q == p && last(k)).take(limit as usize).map(|((_, k), v)| Item { key: Key(k.clone()), bytes: v.clone() }).collect())
                })
            }
            pub async fn put(&self, _: Tenant, p: Vec<Vec<u8>>, l: Vec<Vec<u8>>, v: Vec<u8>) -> Result<(), String> { crate::world(|w| w.rows.insert((p, l), v)); Ok(()) }
            pub async fn delete(&self, _: Tenant, p: Vec<Vec<u8>>, l: Vec<Vec<u8>>) -> Result<(), String> { crate::world(|w| w.rows.remove(&(p, l))); Ok(()) }
        }
    }
    pub mod xai_home_mixer_proto {
        #[derive(Clone, Default, Debug)] pub struct ScoredPost { pub tweet_id: u64, pub ancestors: Vec<u64>, pub retweeted_tweet_id: u64, pub retweeted_user_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: u64, pub prediction_request_id: u64, pub served_type: i32, pub score: f32 }
        #[derive(Clone, Default, Debug)] pub struct PushToHomePost { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: u64, pub served_type: i32 }
        #[derive(Clone, Default, Debug)] pub struct VideoCarouselModule { pub videos: Vec<ScoredPost> }
        #[derive(Clone, Default, Debug)] pub struct Recommendation { pub user_id: i64 }
        #[derive(Clone, Default, Debug)] pub struct Recommendations { pub user_recommendations: Vec<Recommendation> }
        #[derive(Clone, Default, Debug)] pub struct WhoToFollowModule { pub who_to_follow_response: Option<Recommendations> }
        #[derive(Clone, Default, Debug)] pub struct Frame { pub fetch_route: String }
        #[derive(Clone, Default, Debug)] pub struct FeedItem { pub item: Option<feed_item::Item> }
        pub mod feed_item { use super::*; #[derive(Clone, Debug)] pub enum Item { Post(ScoredPost), Ad(crate::ext::xai_recsys_proto::AdIndexInfo), WhoToFollow(WhoToFollowModule), Prompt(()), PushToHome(PushToHomePost), Frame(Frame), FeedSurvey(()), VideoCarousel(VideoCarouselModule) } }
        #[derive(Clone, Copy, Debug)] pub enum ServedType { Undefined, ForYou }
        impl TryFrom<i32> for ServedType { type Error = (); fn try_from(n: i32) -> Result<Self, ()> { match n { 0 => Ok(Self::Undefined), 1 => Ok(Self::ForYou), _ => Err(()) } } }
        impl ServedType { pub fn as_str_name(&self) -> &'static str { match self { Self::Undefined => "UNDEFINED", Self::ForYou => "FOR_YOU" } } }
    }
    pub mod xai_candidate_pipeline {
        pub mod component_library { pub mod utils { pub fn is_prod() -> bool { true } pub mod client_utils {
            pub fn app_id_to_served_history_id(app: i32) -> i32 { match app { 258901 => 2, 129032 => 1, 3033300 => 3, _ => 0 } }
            #[derive(PartialEq)] pub enum RequestContext { Foreground, ForegroundTruncate } impl RequestContext { pub fn parse(s: &str) -> Self { if s == "truncate" { Self::ForegroundTruncate } else { Self::Foreground } } }
        } } }
        type Boxed<'a, T> = std::pin::Pin<Box<dyn std::future::Future<Output = T> + 'a>>;
        pub mod side_effect { use super::Boxed; use std::sync::Arc; pub struct SideEffectInput<Q, C> { pub query: Arc<Q>, pub selected_candidates: Vec<C> }
            pub trait SideEffect<Q, C> { fn enable(&self, q: Arc<Q>) -> bool; fn side_effect<'a>(&'a self, i: Arc<SideEffectInput<Q, C>>) -> Boxed<'a, Result<(), String>>; } }
        pub mod query_hydrator { use super::Boxed; pub trait QueryHydrator<Q> { fn enable(&self, q: &Q) -> bool; fn hydrate<'a>(&'a self, q: &'a Q) -> Boxed<'a, Result<Q, String>>; fn update(&self, q: &mut Q, h: Q); } }
        pub mod filter { @RESULT@ pub trait Filter<Q, C> { fn enable(&self, q: &Q) -> bool; fn filter(&self, q: &Q, c: Vec<C>) -> FilterResult<C>; } }
    }
}
pub mod shared {
    pub mod frames { pub const FRAME_ENTITY_TYPE: crate::ext::xai_x_thrift::served_history::EntityIdType = crate::ext::xai_x_thrift::served_history::EntityIdType(9); }
    pub mod s2s { pub static S2S_CHAIN_PATH: String = String::new(); pub static S2S_CRT_PATH: String = String::new(); pub static S2S_KEY_PATH: String = String::new(); }
    pub mod params {
        pub trait Param { type T: std::str::FromStr; const NAME: &str; fn default() -> Self::T; }
        #[derive(Clone, Default, Debug)] pub struct Params(pub std::collections::HashMap<String, String>);
        impl Params { pub fn get<P: Param>(&self, _: P) -> P::T { match self.0.get(P::NAME) { Some(s) => s.parse().ok().expect("value"), None => P::default() } } }
        @PARAMS@
    }
    pub mod models {
        pub mod candidate { #[derive(Clone, Default, Debug)] pub struct PostCandidate { pub tweet_id: u64, pub retweeted_tweet_id: Option<u64>, pub in_reply_to_tweet_id: Option<u64>, pub quoted_tweet_id: Option<u64>, pub ancestors: Vec<u64> } }
        pub mod query {
            @REQUEST@
            #[derive(Clone, Default, Debug)] pub struct Cursor { pub cursor_type: Option<crate::ext::xai_urt_thrift::operation::CursorType> }
            #[derive(Clone, Default, Debug)] pub struct ScoredPostsQuery { pub user_id: u64, pub client_app_id: i32, pub request_type: RequestType, pub params: crate::shared::params::Params, pub request_time_ms: i64, pub request_id: u64, pub is_polling: bool, pub cursor: Option<Cursor>,
                pub request_context: String, pub is_bottom_request: bool, pub served_history: Vec<crate::ext::xai_x_thrift::served_history::ServedHistory>, pub served_ids: Vec<u64>, pub who_to_follow_eligible: bool, pub feed_survey_eligible: bool, pub video_carousel_eligible: bool }
        }
    }
}
use ext::xai_x_thrift::served_history::*;
use shared::models::query::{RequestType as Feed, ScoredPostsQuery as Q};
fn list<'a>(s: &'a str, by: char) -> Vec<&'a str> { if s == "-" || s.is_empty() { vec![] } else { s.split(by).collect() } }
fn opt<T: std::str::FromStr>(s: &str) -> Option<T> { s.parse().ok() }
fn num<T: std::str::FromStr>(s: &str) -> T { s.parse().ok().unwrap_or_else(|| panic!("number {s}")) }
fn history(s: &str) -> Vec<ServedHistory> {
    list(s, ';').iter().map(|r| { let (t, es) = r.split_once('@').unwrap(); ServedHistory { served_time_ms: opt(t), entries: list(es, '|').iter().map(|e| { let mut ps = e.split(','); let k = num(ps.next().unwrap()); let rest: Vec<&str> = ps.collect();
        EntryWithItemIds { entity_type: EntityIdType(k), sort_index: None, size: None, item_ids: if rest == ["!"] { None } else { Some(rest.iter().map(|p| { let (a, b) = p.split_once('.').unwrap(); ItemIds { tweet_id: opt(a), source_tweet_id: opt(b), quote_tweet_id: Some(77), ..Default::default() } }).collect()) } } }).collect(), ..Default::default() } }).collect()
}
fn dash<T: ToString>(x: Option<T>) -> String { x.map_or("-".into(), |x| x.to_string()) }
fn show_entries(es: &[EntryWithItemIds]) -> String { es.iter().map(|e| format!("{}{}", e.entity_type.0, match &e.item_ids { None => ",!".into(), Some(is) => is.iter().map(|i| format!(",{}.{}", dash(i.tweet_id), dash(i.source_tweet_id))).collect::<String>() })).collect::<Vec<_>>().join("|") }
fn show(h: &[ServedHistory]) -> String { if h.is_empty() { return "-".into(); } h.iter().map(|r| format!("{}@{}", dash(r.served_time_ms), show_entries(&r.entries))).collect::<Vec<_>>().join(";") }
fn feed(s: &str) -> Feed { match s { "RankedFollowing" => Feed::RankedFollowing, "Following" => Feed::Following, "ScoredPosts" => Feed::ScoredPosts, "PhoenixScores" => Feed::PhoenixScores, _ => Feed::ForYou } }
fn post(s: &str) -> ext::xai_home_mixer_proto::ScoredPost { let p: Vec<&str> = s.split('.').collect(); ext::xai_home_mixer_proto::ScoredPost { tweet_id: num(p[0]), retweeted_tweet_id: num(p[1]), in_reply_to_tweet_id: num(p[2]), ancestors: list(p[3], '~').iter().map(|x| num(x)).collect(), author_id: 5, served_type: 1, score: 0.5, ..Default::default() } }
fn caught<T: std::fmt::Debug>(f: impl FnOnce() -> T) -> String { std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_or("panic".into(), |v| format!("{v:?}")) }
"""

ANSWER = r"""
/// Answers of the scans for `others`.
struct Told(HashMap<i32, Option<Vec<ServedHistory>>>, Mutex<Vec<String>>);
use std::collections::HashMap; use std::sync::{Arc, Mutex}; use crate::*; use crate::@V@::clients::served_history_client::*;
type Boxed<'a, T> = std::pin::Pin<Box<dyn std::future::Future<Output = T> + 'a>>;
impl ServedHistoryClient for Told {
    fn get_recent<'a>(&'a self, _: u64, _: TimelineType, _: i32) -> Boxed<'a, Result<Vec<ServedHistory>, String>> { panic!() }
    fn get_since<'a>(&'a self, user: u64, t: TimelineType, p: i32, since: i64) -> Boxed<'a, Result<Vec<ServedHistory>, String>> { Box::pin(async move { self.1.lock().unwrap().push(format!("{user}/{t}/{p}/{since}")); self.0.get(&p).cloned().flatten().ok_or("down".to_string()) }) }
    fn put<'a>(&'a self, _: u64, _: TimelineType, _: i32, _: i64, _: &'a ServedHistory) -> Boxed<'a, Result<(), String>> { panic!() }
    fn delete<'a>(&'a self, _: u64, _: TimelineType, _: i32, _: &'a [i64]) -> Boxed<'a, Result<(), String>> { panic!() }
}
pub fn answer(w: &[&str]) -> String {
    use crate::ext::xai_candidate_pipeline::{filter::Filter, query_hydrator::QueryHydrator, side_effect::*};
    use crate::ext::xai_home_mixer_proto::{feed_item::Item, *};
    match w[0] {
        "recent" => { let h = history(w[1]); let now = num(w[2]); format!("{} {}", caught(|| lookup::recent(&h, now, num(w[3]), num(w[4]))), caught(|| lookup::is_module_eligible(&h, EntityIdType(num(w[5])), num(w[6]), now))) }
        "others" => {
            crate::world(|x| { *x = World { receiver: w[6] == "1", ..Default::default() } });
            let told = Arc::new(Told(list(w[5], '&').iter().map(|s| { let (p, h) = s.split_once('=').unwrap(); (num(p), (h != "!").then(|| history(h))) }).collect(), Mutex::new(vec![])));
            let q = Q { user_id: 8, request_time_ms: num(w[1]), params: params::Params([("EnableCrossPlatformServedIds".to_string(), w[3].to_string())].into()), ..Default::default() };
            let it = lookup::ServedHistoryQueryHydrator::from_client(told.clone());
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| block_on(lookup::others(&it, &q, TimelineType::Home, num(w[4]), num(w[2]))))).map_or("panic".into(), |h| show(&h));
            format!("{r} {} {}", told.1.lock().unwrap_or_else(|e| e.into_inner()).join(","), crate::world(|x| x.failures))
        }
        "feed" => { let t = TimelineType::for_request(feed(w[1])); let k = key(t, num(w[2]), num(w[3])); format!("{t:?} {} {}", String::from_utf8(k[0].clone()).unwrap(), k[1].iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",")) }
        // responses, those that cannot be read, whether one more has a short key
        "raw" | "trim" => {
            crate::world(|x| { *x = World::default() });
            let one = |i: i64| ServedHistory { entries: vec![EntryWithItemIds { entity_type: EntityIdType::TWEET, sort_index: None, size: None, item_ids: Some(vec![ItemIds { tweet_id: Some(i), ..Default::default() }]) }], ..Default::default() };
            let now: i64 = 1_700_000_000_000;
            let bad: Vec<i64> = list(w[2], ',').iter().map(|x| num(x)).collect();
            let client = Arc::new(block_on(ProdServedHistoryClient::new("dc")).unwrap());
            for i in 0..num::<i64>(w[1]) { block_on(client.put(8, TimelineType::Home, 2, now - i, &one(i + 1))).unwrap(); if bad.contains(&i) { crate::world(|x| *x.rows.get_mut(&(key(TimelineType::Home, 8, 2), vec![(i64::MAX - now + i).to_be_bytes().to_vec()])).unwrap() = vec![1]); } }
            if w[3] == "1" { let v = crate::ext::xai_x_thrift::serialize_compact(&one(900)).unwrap(); crate::world(|x| x.rows.insert((key(TimelineType::Home, 8, 2), vec![vec![7]]), v)); }
            let q = Q { user_id: 8, client_app_id: 258901, request_time_ms: now, params: params::Params([("ExcludeServedTweetIdsNumber".to_string(), "500".to_string())].into()), ..Default::default() };
            let it = lookup::ServedHistoryQueryHydrator::from_client(client.clone());
            let read = || { let mut q = q.clone(); let h = block_on(it.hydrate(&q)).unwrap(); it.update(&mut q, h); q };
            let mut seen = read();
            if w[0] == "trim" {
                let effect = trim::TruncateServedHistorySideEffect::new(client);
                let q = Arc::new(seen);
                if SideEffect::<Q, FeedItem>::enable(&effect, q.clone()) { block_on(effect.side_effect(Arc::new(SideEffectInput::<Q, FeedItem> { query: q, selected_candidates: vec![] }))).unwrap(); }
                seen = read();
            }
            format!("{:?} {}", seen.served_ids, show(&seen.served_history))
        }
        "write" => show_entries(&store::entries(&post(w[1]), 3)),
        // inclusive, platforms that are down, minutes, limit, cross, events, request
        "story" => {
            crate::world(|x| { *x = World { inclusive: w[1] == "1", down: list(w[2], ',').iter().map(|p| num(p)).collect(), ..Default::default() } });
            let given: HashMap<String, String> = [("ExcludeServedTweetIdsDuration", w[3]), ("ExcludeServedTweetIdsNumber", w[4]), ("EnableCrossPlatformServedIds", w[5])].into_iter().filter(|x| x.1 != "-").map(|(a, b)| (a.to_string(), b.to_string())).collect();
            let client = Arc::new(block_on(ProdServedHistoryClient::new("dc")).unwrap());
            for e in list(w[6], '&') {
                let p: Vec<&str> = e.split('/').collect();
                let items = list(p[4], '+').iter().map(|s| { let (k, x) = s.split_once(':').unwrap(); FeedItem { item: Some(match k {
                    "p" => Item::Post(post(x)), "a" => Item::Ad(crate::ext::xai_recsys_proto::AdIndexInfo { post_id: num(x), ..Default::default() }), "c" => Item::VideoCarousel(VideoCarouselModule { videos: list(x, '~').iter().map(|n| ScoredPost { tweet_id: num(n), ..Default::default() }).collect() }),
                    "h" => Item::PushToHome(PushToHomePost { tweet_id: num(x), ..Default::default() }), "w" => Item::WhoToFollow(WhoToFollowModule { who_to_follow_response: Some(Recommendations { user_recommendations: vec![Recommendation { user_id: num(x) }] }) }), "o" => Item::Prompt(()), _ => Item::FeedSurvey(()) }) } }).collect();
                let q = Arc::new(Q { user_id: num(p[0]), request_type: feed(p[1]), client_app_id: num(p[2]), request_time_ms: num(p[3]), ..Default::default() });
                let it = store::UpdateServedHistorySideEffect::new(client.clone());
                assert!(it.enable(q.clone()));
                block_on(it.side_effect(Arc::new(SideEffectInput { query: q, selected_candidates: items }))).unwrap();
            }
            let p: Vec<&str> = w[7].split('/').collect();
            let mut q = Q { user_id: num(p[0]), request_type: feed(p[1]), client_app_id: num(p[2]), request_time_ms: num(p[3]), served_ids: list(p[4], ',').iter().map(|x| num(x)).collect(), params: params::Params(given), ..Default::default() };
            let it = lookup::ServedHistoryQueryHydrator::from_client(client);
            assert!(it.enable(&q) && filter::PreviouslyServedPostsFilter.enable(&q));
            let ok = match block_on(it.hydrate(&q)) { Ok(h) => { it.update(&mut q, h); "ok" } Err(_) => "err" };
            let cs = list(p[5], ',').iter().map(|c| { let c: Vec<&str> = c.split('.').collect(); models::candidate::PostCandidate { tweet_id: num(c[0]), retweeted_tweet_id: opt(c[1]), in_reply_to_tweet_id: opt(c[2]), quoted_tweet_id: Some(1), ancestors: vec![2] } }).collect();
            let r = filter::PreviouslyServedPostsFilter.filter(&q, cs);
            let ids = |v: &[models::candidate::PostCandidate]| format!("{:?}", v.iter().map(|c| c.tweet_id).collect::<Vec<_>>());
            format!("{ok} {:?} {} {} {} {} {}", q.served_ids, q.who_to_follow_eligible, q.feed_survey_eligible, q.video_carousel_eligible, ids(&r.kept), ids(&r.removed))
        }
        x => panic!("{x}"),
    }
}
"""

MAIN = r"""
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut w: Vec<&str> = line.split(' ').collect();
        let edit: usize = num(w.pop().unwrap());
        println!("{}", match edit { @ARMS@ _ => panic!() });
    }
}
"""

# --- Lean ---------------------------------------------------------------------------

DRIVER = r"""import HistoryProof.Feed
open HistoryProof
namespace Check

def list (s : String) (by_ : String) : List String := if s = "-" || s = "" then [] else s.splitOn by_
def kinds : List String := ["TWEET", "PROMOTED_TWEET", "WHO_TO_FOLLOW", "ANNOTATION", "VIDEO_CAROUSEL_MODULE", "PROMPT"].map ("EntityIdType::" ++ ·)
def kind (s : String) : String := kinds.getD s.toNat! "?"
def int (s : String) : Int := s.toInt!
def history (s : String) : List Response := (list s ";").map fun r => match r.splitOn "@" with
  | [t, es] => ⟨t.toInt?, (list es "|").map fun e => match e.splitOn "," with
    | k :: ["!"] => ⟨kind k, none⟩
    | k :: is => ⟨kind k, some (is.map fun i => match i.splitOn "." with | [a, b] => ⟨a.toInt?, b.toInt?⟩ | _ => ⟨none, none⟩)⟩
    | [] => ⟨"?", none⟩⟩
  | _ => ⟨none, []⟩
def dash (x : Option Int) : String := (x.map toString).getD "-"
def showEntries (es : List Entry) : String := "|".intercalate (es.map fun e => toString (kinds.idxOf e.kind) ++ match e.ids with
  | none => ",!"
  | some is => String.join (is.map fun i => s!",{dash i.tweet}.{dash i.source}"))
def show_ (h : List Response) : String := if h.isEmpty then "-" else ";".intercalate (h.map fun r => s!"{dash r.time}@{showEntries r.entries}")

def fits (i : Int) : Bool := decide (-9223372036854775808 ≤ i ∧ i < 9223372036854775808)
/-- `recent_outcome` and `eligible_outcome`. -/
def recent (h : List Response) (now : Int) (minutes max : Nat) : String := if fits (now - minutes * 60000) then toString (recentList h now minutes max) else "panic"
def may (h : List Response) (k : String) (gap now : Int) : String := match lastTime h k with
  | none => "true"
  | some t => if fits (now - t) then toString (decide (gap ≤ now - t)) else "panic"

def idOf (app : Int) : Int := if app = 258901 then 2 else if app = 129032 then 1 else if app = 3033300 then 3 else 0
def post (s : String) : Post Unit := match s.splitOn "." with
  | [i, o, p, as] => { id := i.toNat!, original := o.toNat!, parent := p.toNat!, ancestors := (list as "~").map (·.toNat!), score := () }
  | _ => { id := 0, score := () }
def written (p : Post Unit) : List Entry := (shown p).map (tweetEntry p)

/-- Everything but posts is by hand here: the theorems do not cover how it is stored. -/
def item (s : String) : List Entry := match s.splitOn ":" with
  | ["p", x] => written (post x)
  | ["h", x] => [⟨kind "0", some [⟨x.toInt?, none⟩]⟩]
  | ["a", x] => [⟨kind "1", some [⟨x.toInt?, none⟩]⟩]
  | ["c", x] => [⟨kind "4", some ((list x "~").map fun n => ⟨n.toInt?, none⟩)⟩]
  | ["w", _] => [⟨kind "2", some [⟨none, none⟩]⟩]
  | ["o", _] => [⟨kind "5", none⟩]
  | _ => [⟨kind "3", none⟩]
def feedOf (text : Bridge.Rs) (s : String) : String := match feedText text ("RequestType::" ++ s) with
  | some t => (t.drop "TimelineType::".length).toString
  | none => "refused"
def feed : String → String := feedOf Src.forRequest
/-- A platform as four bytes, the first one highest. -/
def bytes (n : Nat) : String := ",".intercalate ([16777216, 65536, 256, 1].map fun d => toString (n / d % 256))
/-- What the storage gives of `n` responses a millisecond apart: at most 100, and of these the ones that can be read. A short key comes first and gives no time. -/
def raw (rows : List Nat) (bad : List Nat) (short : Bool) : List Response :=
  let one := fun (t : Option Int) (i : Nat) => (⟨t, [⟨kind "0", some [⟨some (i : Int), none⟩]⟩]⟩ : Response)
  (((if short then [(none, 900)] else []) ++ rows.map fun i => (some i, i + 1)).take 100).filterMap fun (i, id) => match i with
    | none => some (one none id)
    | some i => if bad.contains i then none else some (one (some (1700000000000 - i)) id)

structure Row where
  user : String
  feed : String
  platform : Int
  time : Int
  entries : List Entry
def insert (r : Row) : List Row → List Row
  | [] => [r]
  | a :: l => if a.time < r.time then r :: a :: l else a :: insert r l
/-- The storage: a row per user, feed, platform and time, newest first, and at most 100 of them in an answer. -/
def stored (events : String) : List Row := (list events "&").foldl (fun rows e => match e.splitOn "/" with
  | [u, f, a, t, is] =>
    let r : Row := ⟨u, feed f, idOf (int a), int t, (list is "+").flatMap item⟩
    if r.entries.isEmpty then rows else insert r (rows.filter fun q => !(q.user = r.user && q.feed = r.feed && q.platform = r.platform && q.time = r.time))
  | _ => rows) []
def scanned (rows : List Row) (u f : String) (p : Int) (since : Int → Bool) : List Response :=
  ((rows.filter fun r => r.user = u && r.feed = feed f && r.platform = p && since r.time).take 100).map fun r => ⟨some r.time, r.entries⟩

def cand (s : String) : Bridge.Cand Unit := match s.splitOn "." with
  | [i, o, p] => { tweet_id := i.toNat!, author_id := 0, retweeted_tweet_id := o.toNat?, in_reply_to_tweet_id := p.toNat? }
  | _ => { tweet_id := 0, author_id := 0 }

def answer (l : String) : String := match l.splitOn " " with
  | ["recent", h, now, minutes, max, k, gap] => s!"{recent (history h) (int now) minutes.toNat! max.toNat!} {may (history h) (kind k) (int gap) (int now)}"
  | ["others", now, minutes, cross, own, replies, receiver] =>
    let told := (list replies "&").map fun s => match s.splitOn "=" with | [p, h] => (int p, if h = "!" then none else some (history h)) | _ => (0, none)
    let scan : Int → Scan := fun p => match (told.find? (·.1 = p)).bind (·.2) with | some h => .ok h | none => .error "down"
    let since := int now - minutes.toNat! * 60000
    if cross = "false" then "-  0" else if !fits since then "panic  0" else
      let ps := (apps.map idOf).filter (· != int own)
      s!"{show_ (otherList idOf scan (int own))} {",".intercalate (ps.map fun p => s!"8/home/{p}/{since}")} {if receiver = "1" then (ps.filter fun p => (scan p).failed).length else 0}"
  | ["feed", f, user, platform] => let t := feed f; s!"{t} {t.toLower}-{user} {bytes platform.toNat!}"
  | ["edited", which, f] => feedOf (if which = "oneFeed" then Edited.oneFeed else Edited.wildFirst) f
  | ["raw", n, bad, short] => let h := raw (List.range n.toNat!) ((list bad ",").map (·.toNat!)) (short = "1"); s!"{recentList h 1700000000000 10 500} {show_ h}"
  | ["trim", n, _, _] =>
    let rows := List.range n.toNat!
    let seen := rows.take 100
    let h := raw (if seen.length > 50 then rows.take 50 ++ rows.drop 100 else rows) [] false
    s!"{recentList h 1700000000000 10 500} {show_ h}"
  | ["write", p] => showEntries (written (post p))
  | ["story", inclusive, down, minutes, max, cross, events, request] => match request.splitOn "/" with
    | [u, f, a, now, sent, cs] =>
      let rows := stored events
      let off := (list down ",").map int
      let now := int now
      let minutes := minutes.toNat?.getD 10
      let since := now - minutes * 60000
      let own := scanned rows u f (idOf (int a)) fun _ => true
      let scan : Int → Scan := fun p => if off.contains p then .error "down" else .ok (scanned rows u f p fun t => if inclusive = "1" then decide (since ≤ t) else decide (since < t))
      let failed := off.contains (idOf (int a))
      let others := if cross = "true" then otherList idOf scan (idOf (int a)) else []
      let ids := if failed then (list sent ",").map (·.toNat!) else recentList (own ++ others) now minutes (max.toNat?.getD 100)
      let flag := fun k gap => if failed then "false" else may own (kind k) gap now
      let cs := (list cs ",").map cand
      let drop := fun c => (Bridge.related c).any ids.contains
      s!"{if failed then "err" else "ok"} {ids} {flag "2" (30 * 3600000)} {flag "3" (1440 * 60000)} {flag "4" (60 * 60000)} {(cs.filter fun c => !drop c).map (·.tweet_id)} {(cs.filter drop).map (·.tweet_id)}"
    | _ => "bad"
  | _ => "bad"
end Check
def main (args : List String) : IO Unit := do for l in ← IO.FS.lines args.head! do IO.println (Check.answer l)
"""

FORGED = r"""import HistoryProof.Source
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) (mkConst ``HistoryProof.Src.recentlyServedIds)
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``Bridge.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, text):
    """The kernel must accept the claim about the published text and reject it about one with `>` for `>=`."""
    for name, t, ok in [("Forged", text, True), ("ForgedOther", text.replace("t >= min_time_ms", "t > min_time_ms"), False)]:
        need(ok or t != text, "the text has another form")
        (lib / f"{name}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{t}"##'))
        RunnerComposition.run(["lean", "-o", f"{name}.olean", f"{name}.lean"], lib, LEAN_PATH=str(lib))
        done = StageRunner.run(["leanchecker", name], lib, ok=False, LEAN_PATH=str(lib))
        need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {name}: exit {done.returncode}\n{done.stdout[-1500:]}")


# --- Cases --------------------------------------------------------------------------

BIG = 2**63
NOW = 1_700_000_000_000


def some_history(r, times, size=6):
    n = lambda: r.choice([r.randrange(1, 60), r.randrange(1, 60), -r.randrange(1, 9), BIG - 1, -BIG, "-"])  # noqa: E731
    entry = lambda: ",".join([str(r.choice([0, 0, 0, 1, 2, 3, 4, 5])), *(["!"] if r.random() < .15 else [f"{n()}.{n()}" for _ in range(r.randrange(4))])])  # noqa: E731
    return ";".join(f"{r.choice(times)}@{'|'.join(entry() for _ in range(r.randrange(4)))}" for _ in range(r.randrange(size + 1))) or "-"


def recents(count):
    r, out = random.Random(3), []
    for _ in range(count):
        now, minutes, gap = r.choice([NOW, NOW, 10**10, 0, BIG - 1, -BIG, -BIG + 600_000]), r.choice([0, 1, 10, 10, 60, 2**32 - 1]), r.choice([0, 60_000, 3_600_000, 86_400_000])
        times = [t for t in (now, now - 1, now - minutes * 60_000, now - minutes * 60_000 - 1, now - gap, now - gap + 1, now + 5, BIG - 1, -BIG) if -BIG <= t < BIG] + ["-"]
        out.append(f"recent {some_history(r, times)} {now} {minutes} {r.choice([0, 1, 2, 3, 5, 100])} {r.randrange(6)} {gap}")
    full = lambda n, first=1: "|".join(f"0,{first + i}.-" for i in range(n))  # noqa: E731
    edge = [f"{NOW - 600_000}@0,1.-", f"{NOW - 600_001}@0,1.-", f"{NOW}@{full(101)}", f"{NOW - 5}@0,500.-;{NOW}@{full(100)}", f"{NOW - 5}@{full(100)};{NOW}@0,500.-", f"{NOW}@{full(99)};{NOW}@0,500.501",
            f"{NOW}@0,1.-;{NOW}@0,2.-;{NOW}@0,3.-"]
    return out + [f"recent {h} {NOW} 10 100 4 3600000" for h in edge]


def others(count):
    r, out = random.Random(5), []
    for _ in range(count):
        now, minutes = r.choice([NOW, NOW, NOW, -BIG, -BIG + 600_000]), r.choice([0, 10, 60])
        replies = "&".join(f"{p}={'!' if r.random() < .3 else some_history(r, [NOW, NOW - 5, '-'], 3)}" for p in (1, 2, 3))
        out.append(f"others {now} {minutes} {r.choice(['true', 'true', 'false'])} {r.randrange(4)} {replies} {r.randrange(2)}")
    return out


def a_post(r, ids):
    chain = "~".join(str(r.choice(ids)) for _ in range(r.randrange(4))) if r.random() < .3 else "-"
    return f"{r.choice(ids)}.{r.choice(ids) if r.random() < .3 else 0}.{r.choice(ids) if r.random() < .3 else 0}.{chain or '-'}"


def stories(count):
    r, out = random.Random(7), []
    for _ in range(count):
        ids, minutes = range(1, 25), r.choice(["-", "-", "1", "60"])
        window = (10 if minutes == "-" else int(minutes)) * 60_000
        ago = [0, 1, 5, window, window + 1, window - 1, 3_600_000, 3_599_999, 86_400_000, 86_399_999, 108_000_000, 107_999_999]
        who = lambda: f"{r.choice([8, 8, 8, 9])}/{r.choice(['ForYou', 'ForYou', 'ScoredPosts', 'RankedFollowing', 'Following'])}/{r.choice([258901, 258901, 129032, 3033300, 7])}"  # noqa: E731
        asked = who()
        item = lambda: r.choice(["p:" + a_post(r, ids)] * 6 + [f"a:{r.choice(ids)}", f"h:{r.choice(ids)}", f"c:{r.choice(ids)}~{r.choice(ids)}", "w:4", "s:0", "o:0"])  # noqa: E731, B023
        events = "&".join(f"{asked if r.random() < .6 else who()}/{NOW - r.choice(ago)}/{'+'.join(item() for _ in range(r.randrange(5))) or '-'}" for _ in range(r.randrange(7))) or "-"  # noqa: B023
        cs = ",".join(f"{r.choice(ids)}.{r.choice(ids) if r.random() < .3 else '-'}.{r.choice(ids) if r.random() < .3 else '-'}" for _ in range(6))
        down = ",".join(str(p) for p in range(4) if r.random() < .12) or "-"
        sent = ",".join(str(r.choice(ids)) for _ in range(r.randrange(3))) or "-"
        out.append(f"story {r.randrange(2)} {down} {minutes} {r.choice(['-', '-', '3', '1'])} {r.choice(['-', 'true', 'true'])} {events} {asked}/{NOW}/{sent}/{cs}")
    # 101 responses: the storage gives the newest 100, so the oldest is lost even though the window and the limit would keep it.
    many = "&".join(f"8/ForYou/258901/{NOW - i}/p:{i + 1}.0.0.-" for i in range(101))
    out.append(f"story 1 - - 500 - {many} 8/ForYou/258901/{NOW}/-/100.-.-,101.-.-")
    # `ServedHistory.cut`: 98, 99 or 100 newer posts, then the repost 11 of post 10.
    for n in (98, 99, 100):
        newer = "+".join(f"p:{i + 1000}.0.0.-" for i in range(n))
        out.append(f"story 1 - - - - 8/ForYou/258901/{NOW - 60001}/p:11.10.0.-&8/ForYou/258901/{NOW - 60000}/{newer} 8/ForYou/258901/{NOW}/-/10.-.-,11.10.-,16.10.-,12.-.10")
    # `ServedHistory.long_page`: 35 replies, each with a parent and a root.
    page = "+".join(f"p:{3000 + i}.0.{2000 + i}.{2000 + i}~{1000 + i}" for i in range(35))
    return out + [f"story 1 - - - - 8/ForYou/258901/{NOW - 1}/{page} 8/ForYou/258901/{NOW}/-/3032.-.-,1033.-.-,3033.-.-,3034.-.-"]


# How the last five stories must end: kept, then removed.
EDGES = ["[101] [100]", "[] [10, 11, 16, 12]", "[10, 16, 12] [11]", "[10, 11, 16, 12] []", "[3033, 3034] [3032, 1033]"]
REQUESTS = ["ForYou", "RankedFollowing", "Following", "ScoredPosts", "PhoenixScores"]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, mine = {f: (up / f).read_bytes().decode() for f in FILES}, embedded()
    need(not (bad := problems(files, mine)), "\n".join(bad))
    variants(files, mine)
    print(f"ok    {len(mine)} texts are upstream's. {altered(files, mine)} altered copies are noticed")

    os.environ["LEAN_NUM_THREADS"] = "1"
    with TemporaryDirectory(prefix="served-history-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        (tmp / "main.rs").write_text(program(files))
        built = [pool.submit(RunnerComposition.run, ["rustc", "--edition", "2024", "-A", "warnings", "-C", f"overflow-checks={c}", "-o", c, "main.rs"], tmp) for c in ("on", "off")]
        (lib / "Driver.lean").write_text(DRIVER)
        RunnerComposition.TOP = "HistoryProof.Feed"
        RunnerComposition.compile_all(pool, lib)
        forged = pool.submit(replay_forged, lib, next(t for _, n, t in mine if n == "recentlyServedIds"))
        for b in built:
            b.result()
        rust = lambda lines, edit=0, checks="on": RunnerComposition.run([tmp / checks], tmp, stdin="".join(f"{l} {edit}\n" for l in lines)).splitlines()  # noqa: E731

        r = random.Random(11)
        groups = {"recent": recents(4000), "others": others(1500), "write": ["write " + a_post(r, [1, 2, 3, 40, 2**63 - 1, 2**63, 2**64 - 1]) for _ in range(500)], "story": stories(3000),
                  "feed": [f"feed {f} {u} {p}" for f in REQUESTS for u, p in ((8, 3), (2**64 - 1, 66_051))],
                  "raw": [f"raw {n} {bad} {short}" for n in (0, 3, 100, 101) for bad in ("-", "0", "1,2", "99,100") for short in (0, 1)],
                  "trim": [f"trim {n} - 0" for n in (0, 1, 49, 50, 51, 99, 100, 101, 120)]}
        cases = [c for g in groups.values() for c in g]
        edited = {n: [f"edited {FEEDS[new]} {f}" for f in REQUESTS] for n, (_, _, new) in enumerate(EDITS, 1) if new in FEEDS}
        need(len(edited) == len(FEEDS), "an edit of `for_request` is missing")
        (lib / "cases").write_text("\n".join([*cases, *(c for cs in edited.values() for c in cs)]))
        lean = pool.submit(RunnerComposition.run, ["lean", "--run", "Driver.lean", "cases"], lib, LEAN_PATH=str(lib))
        theirs, ours = rust(cases), lean.result().splitlines()
        ours, follow = ours[:len(cases)], ours[len(cases):]
        need(len(theirs) == len(ours) == len(cases), f"{len(cases)} cases, {len(theirs)} from Rust, {len(ours)} from Lean")
        for c, a, b in zip(cases, theirs, ours):
            need(a == b, f"{c}\n  rust {a}\n  lean {b}")
        of = {k: [a for c, a in zip(cases, theirs) if c.startswith(k)] for k in groups}
        seen = Counter()
        for a in of["recent"]:
            ids, module = a.rsplit(" ", 1)
            seen.update([f"list {ids if ids in ('panic', '[]') else 'filled'}", f"module {module}"])
        for a in of["story"]:
            seen.update([a.split(" ")[0], "removed" if not a.endswith(" []") else "none removed"])
        seen.update("failures" for a in of["others"] if not a.endswith(" 0"))
        for k in ("list panic", "list []", "list filled", "module panic", "module true", "module false", "ok", "err", "removed", "none removed", "failures"):
            need(seen[k] >= 100, f"too few cases of {k}: {seen}")
        for a, end in zip(of["story"][-len(EDGES):], EDGES):
            need(a.endswith(f"] true true true {end}"), f"an edge is elsewhere: {a[-120:]}, not {end}")
        # After 120 responses the deletion takes the 51st to the 100th. The 20 before them were not in the answer, so they stay and come back.
        need(of["trim"][-1].startswith(str([*range(1, 51), *range(101, 121)])), "the deletion is another one")
        followed = [a.split(" ")[0] for n in edited for a in rust([f"feed {f} 8 3" for f in REQUESTS], n)]
        need(len(followed) == 2 * len(REQUESTS) and followed == follow, f"edits of `for_request`: Rust {followed}, Lean {follow}")
        print(f"ok    compiled Rust and Lean agree on {len(groups['recent'])} histories for the two helpers ({seen['list panic']} overflow the window, {seen['module panic']} the age), {len(groups['others'])} answers of "
              f"other platforms, {len(groups['write'])} stored posts and {len(groups['story'])} stories from storing to filtering ({seen['err']} with a failed lookup)")
        print(f"ok    they agree on `for_request` and the key for all {len(REQUESTS)} request types and on two edits of it, on {len(groups['raw'])} answers with unreadable records or short keys, "
              f"and on {len(groups['trim'])} histories after the deletion. With 98, 99 and 100 newer IDs a repost takes its original with it, only itself, and nothing")

        release = rust(cases, 0, "off")
        wrapped = [(c, a, b) for c, a, b in zip(cases, theirs, release) if a != b]
        need(wrapped and all("panic" in a for _, a, _ in wrapped), "a build without overflow checks differs elsewhere")
        print(f"ok    without overflow checks the same, except that {len(wrapped)} cases wrap where the checked build panics")

        plain = dict(zip(cases, theirs))
        parts = [c for g in groups.values() for c in [*g[:600], *g[-7:]]]
        for n, (file, old, new) in enumerate(EDITS, 1):
            changed = sum(a != plain[c] for c, a in zip(parts, rust(parts, n)))
            need(changed, f"edit {n} of {file} does not show: {new!r}")
        print(f"ok    {len(EDITS)} edits of the five files and of `related_post_ids_iter` all change what Rust gives")
        forged.result()
        print("ok    the kernel accepts that the published text parses to its tree, and rejects a forged proof about a text with `>` for `>=`")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
