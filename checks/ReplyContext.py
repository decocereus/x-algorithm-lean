#!/usr/bin/env python3
"""Check ReplyContext.lean and ReplyProof/ against an upstream checkout.

    python3 -B checks/ReplyContext.py /path/to/x-algorithm

1. The texts that the theorems run must equal upstream byte for byte. What the theorems take from the text around them must
   hold: which places name the cell, that it is not shared between clones, that both stages get the same query, and the
   published defaults. Each of a list of altered copies must be noticed. The altered texts of ReplyProof/Edited.lean must be
   upstream with one edit each.
2. Upstream's in_network_reply.rs, thunder_source.rs and following_replied_users_hydrator.rs are compiled with stand-ins for
   the crates around them and the real `std::sync::OnceLock`. For random cases the program clones the query, runs `enable`
   and `source` on the clone, and then `enable`, `hydrate` and `update` on what the source gave and some other posts. Lean
   runs the parsed texts on the same cases. The answers, the faces and the cells of both queries must agree. Thunder may
   refuse, panic or never answer. Then the future is dropped. The answer of Thunder has a post that depends on the whole
   request, so the request is compared too.
3. The same with edits of the texts. Compiled Rust must change, and Lean must follow it.
4. The two components, with upstream's cached_posts_source.rs, run inside X's own `execute_stages`. The files of the
   candidate-pipeline crate are upstream's. The query is cloned first, as For You does. `join_all` polls all sources, so
   Thunder may answer before or after the others. A query hydrator, a filter, a selector and other late hydrators run too.
   Lean runs the runner and the server parts of the theorems, `Pair.fetches` and `Pair.part`, on the same requests. The posts,
   their user ids and the cells of both queries must agree. Rust programs that break the link, by a clone at the wrong place
   or a cell that clones share, must disagree with Lean. A clone after the write must change nothing.
5. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

This tests the reading of Rust and does not prove it. Clients and types are stand-ins, and so are the other components of 4.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402
import StageRunner  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, RUNS, WORKERS = 4000, 600, 2000, 4
HOME = "home-mixer/"
THUNDER = HOME + "sources/thunder_source.rs"
READER = HOME + "candidate_hydrators/following_replied_users_hydrator.rs"
CELL = HOME + "models/in_network_reply.rs"
QUERY = HOME + "models/query.rs"
SCORED = HOME + "sources/scored_posts_source.rs"
CACHED = HOME + "sources/cached_posts_source.rs"
CANDIDATE = HOME + "models/candidate.rs"
CACHE = HOME + "side_effects/redis_post_candidate_cache_side_effect.rs"
PARAMS = HOME + "params/param.rs"
PIPELINE = HOME + "candidate_pipeline/phoenix_candidate_pipeline.rs"
RUNNER = "candidate-pipeline/candidate_pipeline.rs"
MINE, PUBLISHED = "ReplyProof/Source.lean", "HydrationProof/PublishedSource.lean"
# Name in Lean and in the driver, Lean file, upstream file, how the item starts.
ITEMS = [
    ("capiDecider", MINE, THUNDER, "pub const THUNDER_CAPI_DECIDER"),
    ("source", MINE, THUNDER, "    async fn source("),
    ("viewerThreshold", MINE, READER, "const VIEWER_FOLLOWERS_THRESHOLD"),
    ("facepileMaxUsers", MINE, READER, "const FACEPILE_MAX_USERS"),
    ("buildReplyAuthorMap", MINE, READER, "    fn build_reply_author_map("),
    ("hydrate", MINE, READER, "    async fn hydrate("),
    ("ThunderSource", "Activation.lean", THUNDER, "    fn enable("),
    ("FollowingRepliedUsersHydrator", "Activation.lean", READER, "    fn enable("),
    ("followingRepliedUsersUpdate", PUBLISHED, READER, "    fn update("),
]
# Every line of home-mixer outside `#[cfg(test)]` that names the cell. One writes it, one reads it. The attribute above the
# field names a function that reads it too, for the JSON of debug requests.
NAMED = {
    THUNDER: ["        let _ = query.in_network_replies.set(replies);"],
    READER: ["        let replies = query.in_network_replies.get().unwrap_or(&empty);"],
    QUERY: ["    pub in_network_replies: InNetworkReplies,", "            in_network_replies: Default::default(),"],
}
# Text that must be there once.
AROUND = {
    CELL: ["pub type InNetworkReplies = OnceLock<Vec<InNetworkReply>>;\n", "use std::sync::OnceLock;\n",
           "#[derive(Clone, Debug, Serialize)]\npub struct InNetworkReply {\n    pub author_id: u64,\n    pub in_reply_to_tweet_id: u64,\n}\n"],
    QUERY: ["#[derive(Clone, Default, Debug, Serialize)]\npub struct ScoredPostsQuery {\n", "    #[serde(serialize_with = \"serialize_in_network_replies\")]\n"],
    # A cached candidate keeps its user ids.
    CANDIDATE: ["    #[serde(default)]\n    pub following_replied_user_ids: Vec<u64>,\n"],
    CACHE: ["serde_json::to_vec(&candidates_to_cache)"],
    CACHED: ["        Ok(query.cached_posts.clone())\n"],
    SCORED: [".run_pipeline(query.clone())"],
    PIPELINE: ["Box::new(FollowingRepliedUsersHydrator),\n", "            thunder_source,\n            popular_posts_source,\n"],
    RUNNER: [".fetch_candidates(&hydrated_query)", ".hydrate_post_selection(&hydrated_query, "],
    THUNDER: ["#[async_trait]\nimpl Source<ScoredPostsQuery, PostCandidate> for ThunderSource {\n"],
    READER: ["#[async_trait]\nimpl Hydrator<ScoredPostsQuery, PostCandidate> for FollowingRepliedUsersHydrator {\n"],
}
DEFAULTS = {"EnableFollowingRepliedUsersFacepile": ("bool", "false"), "FollowingRepliedUsersFacepileMinUsers": ("i64", "0"),
            "FollowingRepliedUsersFacepileMaxPosts": ("i64", "0")}
WRITE = "        let _ = query.in_network_replies.set(replies);\n"
SKIP = "            if excluded_author_ids.contains(&reply.author_id) {\n                continue;\n            }\n"
OWN = "                        .filter(|&aid| aid != candidate.author_id)\n"
# Edits that Rust and Lean both run: item, old text, new text. The first six are the texts of ReplyProof/Edited.lean.
EDITS = {
    "noWrite": ("source", WRITE, ""),
    "earlyWrite": ("source", "        let following_list = ", "        let _ = query.in_network_replies.set(Vec::new());\n        let following_list = "),
    "rootTarget": ("source", "post.in_reply_to_post_id.map(|reply_to_id| InNetworkReply {", "post.conversation_id.map(|reply_to_id| InNetworkReply {"),
    "wrongLimit": ("hydrate", "authors.len() >= min_users", "authors.len() >= max_posts"),
    "withSelf": ("hydrate", OWN, ""),
    "withBlocked": ("buildReplyAuthorMap", SKIP, ""),
    "another request": ("source", "exclude_tweet_ids: excluded_ids,", "exclude_tweet_ids: Vec::new(),"),
    "replies count as root posts": ("hydrate", "let eligible = is_root_tweet && ", "let eligible = "),
    "no limit": ("hydrate", "if eligible && selected_count < max_posts {", "if eligible {"),
    "authors twice": ("buildReplyAuthorMap", "            authors.dedup();\n", ""),
    "authors unsorted": ("buildReplyAuthorMap", "            authors.sort_unstable();\n", ""),
    "two faces": ("facepileMaxUsers", "= 3;", "= 2;"),
    "a threshold of 1001": ("viewerThreshold", "= 1000;", "= 1001;"),
    "the source with cached posts": ("ThunderSource", "!query.has_cached_posts", "query.has_cached_posts"),
}


def fail(text):
    raise SystemExit(f"ReplyContext: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def rust_files(up):
    """home-mixer and the runner. Only these can name a field of the query."""
    names = sorted(p.relative_to(up).as_posix() for p in (up / "home-mixer").rglob("*.rs")) + [RUNNER]
    return {n: (up / n).read_bytes().decode() for n in names}


def upstream(files):
    return {name: ServerPath.grab(files[file], start, file).rstrip("\n") for name, _, file, start in ITEMS}


def items_of(file):
    text = (ROOT / file).read_bytes().decode()
    found = re.findall(r'^\w+_item (\w+) r##"(.*?)"##$', text, re.M | re.S)
    return {n: t.rstrip("\n") for n, t in found}


def embedded():
    mine = items_of(MINE)
    need(list(mine) == [n for n, f, _, _ in ITEMS if f == MINE], f"{MINE} does not hold its items alone: {list(mine)}")
    published = (ROOT / PUBLISHED).read_bytes().decode()
    update = re.findall(r'followingRepliedUsersUpdate r##"(.*?)"##', published, re.S)
    need(len(update) == 1, f"{PUBLISHED}: {len(update)} texts of update")
    acts = items_of("Activation.lean")
    return {**mine, **{n: acts[n] for n in ("ThunderSource", "FollowingRepliedUsersHydrator")}, "followingRepliedUsersUpdate": update[0].rstrip("\n")}


def untested(text):
    return text.split("\n#[cfg(test)]\n")[0]


def problems(files, have):
    """What is not as the theorems take it."""
    bad = []
    for name, _, file, start in ITEMS:
        if files[file].count(start) != 1:
            bad.append(f"{file}: {start!r} is not there once")
        elif ServerPath.grab(files[file], start, file).rstrip("\n") != have[name]:
            bad.append(f"{name} differs from {file}")
    named = {f: [x for x in untested(t).split("\n") if re.search(r"\bin_network_replies\b", x)] for f, t in files.items() if f.startswith(HOME)}
    named = {f: xs for f, xs in named.items() if xs}
    if named != NAMED:
        bad.append(f"the cell is named elsewhere: { {f: xs for f, xs in named.items() if NAMED.get(f) != xs} or NAMED.keys() - named.keys()}")
    bad += [f"{f}: {part!r} is not there once" for f, parts in AROUND.items() for part in parts if files[f].count(part) != 1]
    for name, (ty, value) in DEFAULTS.items():
        if not re.search(rf'param!\(\s*{name},\s*{ty},\s*"[a-z_]+",\s*{value}\s*\);', files[PARAMS]):
            bad.append(f"the default of {name} is not {value}")
    for f, text in files.items():
        if f != READER and re.search(r"\.following_replied_user_ids\s*(=[^=]|\.(push|extend|insert|clear))", untested(text)):
            bad.append(f"{f} writes the faces")
        # A query hydrator that replaces the whole query would replace the cell.
        if "/query_hydrators/" in f and re.search(r"\*\s*(query|q)\s*=[^=]|mem::(swap|take|replace)\(\s*(&mut \*?)?(query|q)\b", untested(text)):
            bad.append(f"{f} replaces the query")
    return bad


def altered(files, have):
    copies = [(file, start, start.replace("fn ", "fn  ").replace("const ", "const  ")) for _, _, file, start in ITEMS]
    copies += [({**{n: f for n, _, f, _ in ITEMS}}[item], old, new) for item, old, new in EDITS.values()]
    copies += [(file, part, part[:-2] + "x" + part[-1]) for file, parts in AROUND.items() for part in parts]
    copies += [
        (QUERY, "    pub in_network_replies: InNetworkReplies,", "    pub in_network_replies: Arc<InNetworkReplies>,"),
        (SCORED, "        let posts = ", "        let _ = query.in_network_replies.set(vec![]);\n        let posts = "),
        (PARAMS, '"rust_home_mixer_enable_following_replied_users_facepile",\n    false', '"rust_home_mixer_enable_following_replied_users_facepile",\n    true'),
        (PARAMS, '"rust_home_mixer_following_replied_users_facepile_max_posts",\n    0', '"rust_home_mixer_following_replied_users_facepile_max_posts",\n    3'),
        (SCORED, "        let posts = ", "        candidate.following_replied_user_ids = vec![];\n        let posts = "),
        (HOME + "query_hydrators/cached_posts_query_hydrator.rs", "        query.cached_posts = hydrated.cached_posts;", "        *query = hydrated;"),
    ]
    for file, old, new in copies:
        ServerPath.once(files[file], old, file)
        need(problems({**files, file: files[file].replace(old, new)}, have), f"nothing notices {new!r} in {file}")
    return len(copies)


# --- Rust ---------------------------------------------------------------------------

RUST = r"""#![allow(dead_code, unused_imports, async_fn_in_trait)]
use std::future::Future; use std::pin::Pin; use std::sync::Arc; use std::task::{Context, Poll, Waker};
use std::panic::{catch_unwind, AssertUnwindSafe};
type Boxed<T> = Pin<Box<dyn Future<Output = T> + Send>>;
#[derive(Clone, Default, Debug)] pub struct LightPost { pub post_id: i64, pub author_id: i64, pub in_reply_to_post_id: Option<i64>, pub conversation_id: Option<i64>, pub source_post_id: Option<i64>, pub source_user_id: Option<i64> }
#[derive(Clone, Debug, PartialEq)] pub struct GetInNetworkPostsRequest { pub user_id: u64, pub following_user_ids: Vec<u64>, pub max_results: u32, pub exclude_tweet_ids: Vec<u64>, pub algorithm: String, pub debug: bool, pub is_video_request: bool, pub per_author_limits: Option<u32> }
pub struct Posts { pub posts: Vec<LightPost> }
pub struct Response<T>(T); impl<T> Response<T> { pub fn into_inner(self) -> T { self.0 } }
/// What Thunder does with a request.
#[derive(Clone)] pub struct Remote { how: i128, posts: Vec<LightPost> }
struct Never; impl Future for Never { type Output = (); fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { Poll::Pending } }
impl Remote { async fn ask(self, r: GetInNetworkPostsRequest, capi: bool) -> Result<Posts, String> {
  match self.how { 1 => Err("down".into()), 2 => panic!("thunder"), 3 => { Never.await; unreachable!() } _ => {
    let mut h: i128 = if capi { 7 } else { 3 };
    let mut add = |x: i128| h = (h * 31 + x) % 1000003;
    add(r.user_id as i128); add(r.following_user_ids.len() as i128); r.following_user_ids.iter().for_each(|x| add(*x as i128)); add(r.max_results as i128);
    add(r.exclude_tweet_ids.len() as i128); r.exclude_tweet_ids.iter().for_each(|x| add(*x as i128)); add(r.algorithm.len() as i128);
    add(r.debug as i128); add(r.is_video_request as i128); add(r.per_author_limits.is_some() as i128);
    let mut posts = self.posts; posts.push(LightPost { post_id: h as i64, author_id: 1, in_reply_to_post_id: Some(2), ..Default::default() });
    Ok(Posts { posts }) } } } }
pub mod params { pub trait Param { type T; fn get(p: &Params) -> Self::T; }
  #[derive(Clone, Default, Debug)] pub struct Params { pub switch: bool, pub min: i64, pub max: i64 }
  impl Params { pub fn get<P: Param>(&self, _: P) -> P::T { P::get(self) } }
  macro_rules! param { ($n:ident, $t:ty, $f:expr) => { pub struct $n; impl Param for $n { type T = $t; fn get(p: &Params) -> $t { let f: fn(&Params) -> $t = $f; f(p) } } } }
  param!(ThunderMaxResults, u32, |_| 1200); param!(ThunderAlgorithm, String, |_| "default".into());
  param!(EnableFollowingRepliedUsersFacepile, bool, |p| p.switch); param!(FollowingRepliedUsersFacepileMinUsers, i64, |p| p.min); param!(FollowingRepliedUsersFacepileMaxPosts, i64, |p| p.max); }
pub mod quality_factor { pub fn apply(x: u32) -> u32 { x / 2 + 1 } }
#[derive(Clone, Debug)] pub struct Decider(pub bool); impl Decider { pub fn enabled(&self, d: &str) -> bool { d == "enable_thunder_capi_home_mixer" && self.0 } }
#[derive(Clone)] pub struct Channel(Remote);
pub struct ThunderClient(Option<Channel>); impl ThunderClient { pub fn get_random_channel(&self) -> Option<&Channel> { self.0.as_ref() } }
pub struct InNetworkPostsServiceClient(Remote); impl InNetworkPostsServiceClient { pub fn new(c: Channel) -> Self { Self(c.0) }
  pub async fn get_in_network_posts(&mut self, r: GetInNetworkPostsRequest) -> Result<Response<Posts>, String> { self.0.clone().ask(r, false).await.map(Response) } }
pub trait ThunderCapiClient { fn get_in_network_posts(&self, r: GetInNetworkPostsRequest) -> Boxed<Result<Posts, String>>; }
impl ThunderCapiClient for Remote { fn get_in_network_posts(&self, r: GetInNetworkPostsRequest) -> Boxed<Result<Posts, String>> { Box::pin(self.clone().ask(r, true)) } }
pub mod pb { #[derive(Clone, Copy, Debug, PartialEq)] pub enum ServedType { ForYouInNetwork, RankedFollowing } }
#[derive(Clone, Debug)] pub struct RetrievalSource(pb::ServedType); impl RetrievalSource { pub fn from_served_type(s: pb::ServedType) -> Self { Self(s) } }
#[derive(Clone, Default, Debug)] pub struct PostCandidate { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub retweeted_user_id: Option<u64>, pub ancestors: Vec<u64>, pub served_type: Option<pb::ServedType>, pub retrieval_sources: Vec<RetrievalSource>, pub following_replied_user_ids: Vec<u64> }
#[derive(Clone, Default, Debug)] pub struct UserFeatures { pub followed_user_ids: Vec<i64>, pub blocked_user_ids: Vec<i64>, pub muted_user_ids: Vec<i64>, pub follower_count: Option<i64> }
#[derive(Clone, Default, Debug)] pub struct ScoredPostsQuery { pub user_id: u64, pub user_features: UserFeatures, pub seen_ids: Vec<u64>, pub params: params::Params, pub decider: Option<Decider>, pub in_network_only: bool, pub has_cached_posts: bool,
@FIELD@
}
pub trait Source<Q, C> { fn enable(&self, q: &Q) -> bool; async fn source(&self, q: &Q) -> Result<Vec<C>, String>; }
pub trait Hydrator<Q, C> { fn enable(&self, q: &Q) -> bool; async fn hydrate(&self, q: &Q, cs: &[C]) -> Vec<Result<C, String>>; fn update(&self, c: &mut C, h: C); }
use cell::*;
pub mod cell { use std::sync::OnceLock;
@CELL@
}
pub mod thunder { use super::*; use super::params::*;
@THUNDER@
}
pub mod reader { use super::*; use super::params::*; use std::collections::{HashMap, HashSet as FxHashSet};
@READER@
}
fn now<T>(f: impl Future<Output = T>) -> Option<T> { let mut f = Box::pin(f); match f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { Poll::Ready(x) => Some(x), Poll::Pending => None } }
struct In(std::vec::IntoIter<i128>);
impl In { fn n(&mut self) -> i128 { self.0.next().unwrap() } fn b(&mut self) -> bool { self.n() == 1 } fn o(&mut self) -> Option<i64> { let b = self.b(); let x = self.n() as i64; b.then_some(x) }
  fn l<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> { let n = self.n(); (0..n).map(|_| f(self)).collect() } }
fn list(xs: &[u64]) -> String { format!("[{}]", xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")) }
fn opt(x: Option<u64>) -> String { x.map_or("-".into(), |x| x.to_string()) }
fn cell(q: &ScoredPostsQuery) -> String { q.in_network_replies.get().map_or("unset".into(), |v| v.iter().map(|r| format!("{}>{}", r.author_id, r.in_reply_to_tweet_id)).collect::<Vec<_>>().join(",") + ";") }
fn main() { std::panic::set_hook(Box::new(|_| {}));
  for line in std::io::stdin().lines() { let line = line.unwrap(); let mut i = In(line.split(' ').map(|x| x.parse().unwrap()).collect::<Vec<i128>>().into_iter());
    let mut q = ScoredPostsQuery { user_id: i.n() as u64, in_network_only: i.b(), has_cached_posts: i.b(), ..Default::default() };
    let (some, via) = (i.b(), i.b()); q.decider = some.then_some(Decider(via));
    let (capi, channel, how) = (i.b(), i.b(), i.n());
    q.params = params::Params { switch: i.b(), min: i.n() as i64, max: i.n() as i64 };
    q.user_features = UserFeatures { follower_count: i.o(), followed_user_ids: i.l(|i| i.n() as i64), blocked_user_ids: i.l(|i| i.n() as i64), muted_user_ids: i.l(|i| i.n() as i64) };
    q.seen_ids = i.l(|i| i.n() as u64);
    if i.b() { let rs = i.l(|i| InNetworkReply { author_id: i.n() as u64, in_reply_to_tweet_id: i.n() as u64 }); let _ = q.in_network_replies.set(rs); } else { i.l(|i| { i.n(); i.n() }); }
    let posts = i.l(|i| LightPost { post_id: i.n() as i64, author_id: i.n() as i64, in_reply_to_post_id: i.o(), conversation_id: i.o(), source_post_id: i.o(), source_user_id: i.o() });
    let others: Vec<PostCandidate> = posts.iter().map(|p| PostCandidate { tweet_id: p.post_id as u64, author_id: p.author_id as u64, ..Default::default() }).collect();
    let remote = Remote { how, posts };
    let source = thunder::ThunderSource { thunder_client: Arc::new(ThunderClient(channel.then(|| Channel(remote.clone())))), thunder_capi_client: capi.then(|| Arc::new(remote.clone()) as Arc<dyn ThunderCapiClient + Send + Sync>) };
    // As scored_posts_source.rs does for Phoenix.
    let mine = q; let q = mine.clone();
    let mut out = String::new(); let mut cs = vec![]; let mut ended = true;
    if source.enable(&q) {
      match catch_unwind(AssertUnwindSafe(|| now(source.source(&q)))) {
        Err(_) => { out += "panic"; ended = false } Ok(None) => { out += "never"; ended = false }
        Ok(Some(Err(e))) => out += if e.starts_with("ThunderSource(capi): ") { "capi error" } else if e == "ThunderSource: no available channel" { "no channel" } else { "error" },
        Ok(Some(Ok(v))) => { for c in &v { out += &format!("{} {} {} {} {} {} {:?} {:?}/", c.tweet_id, c.author_id, opt(c.in_reply_to_tweet_id), opt(c.retweeted_tweet_id), opt(c.retweeted_user_id), list(&c.ancestors), c.served_type.unwrap(), c.retrieval_sources[0].0); } cs = v } } } else { out += "off" }
    out += &format!(" | {} | {}", cell(&mine), cell(&q));
    if ended { cs.extend(others); let h = reader::FollowingRepliedUsersHydrator;
      if h.enable(&q) { let rs = now(h.hydrate(&q, &cs)).unwrap(); assert_eq!(rs.len(), cs.len());
        for (c, r) in cs.iter_mut().zip(rs) { h.update(c, r.unwrap()); } out += " | on " } else { out += " | off " }
      for c in &cs { out += &format!("{}{}", c.tweet_id, list(&c.following_replied_user_ids)); }
      out += &format!(" | {}", cell(&q)); }
    println!("{out}"); } }
"""


def body(text, boxed=False):
    """A file without its imports and tests. If not `boxed`, also without the attribute of the `async_trait` crate, as Rust
    has `async fn` in traits."""
    text = re.sub(r"^use [^;]*;\n", "", untested(text), flags=re.M | re.S) + "\n"
    return text if boxed else text.replace("#[async_trait]\n", "")


def cell_text(files):
    cell = files[CELL].replace("#[derive(Clone, Debug, Serialize)]", "#[derive(Clone, Debug)]")
    return body(cell[:cell.index("pub fn serialize_in_network_replies")])


def program(files):
    return RUST.replace("@FIELD@", NAMED[QUERY][0]).replace("@CELL@", cell_text(files)).replace("@THUNDER@", body(files[THUNDER])).replace("@READER@", body(files[READER]))


def build(folder, files):
    folder.mkdir()
    (folder / "main.rs").write_text(program(files))
    RunnerComposition.run(["rustc", "--edition", "2021", "-Awarnings", "-o", "main", "main.rs"], folder)
    return folder / "main"


# The two components in X's runner. `PIPE_DRIVER` has the same other components.
PIPE = r"""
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
pub const SPAN_LEVEL: tracing::Level = tracing::Level::INFO;
use candidate_pipeline::*; use filter::*; use hydrator::*; use query_hydrator::*; use scorer::*; use selector::*; use side_effect::*; use source::*;
type Q = ScoredPostsQuery; type C = PostCandidate;
static NONE: xai_feature_switches::Params = xai_feature_switches::Params;
impl PipelineQuery for Q { fn params(&self) -> &xai_feature_switches::Params { &NONE } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
pub mod cached { use super::*; use tonic::async_trait;
@CACHED@
}
/// Mutes one more account. What it answered has a cell too, which `update` leaves behind, as the published ones do.
struct Mute(i64);
#[tonic::async_trait] impl QueryHydrator<Q> for Mute {
  async fn hydrate(&self, _: &Q) -> Result<Q, String> { let q = Q::default(); let _ = q.in_network_replies.set(vec![InNetworkReply { author_id: 5, in_reply_to_tweet_id: 1 }]); Ok(q) }
  fn update(&self, q: &mut Q, _: Q) { q.user_features.muted_user_ids.push(self.0) } }
/// Another source, which waits for a while.
struct Other(u64, Vec<C>);
#[tonic::async_trait] impl Source<Q, C> for Other { async fn source(&self, _: &Q) -> Result<Vec<C>, String> { Wait(self.0).await; Ok(self.1.clone()) } }
/// Writes fields that the two components do not share.
struct Late(u64);
#[tonic::async_trait] impl Hydrator<Q, C> for Late { async fn hydrate(&self, _: &Q, cs: &[C]) -> Vec<Result<C, String>> { cs.iter().map(|c| if c.tweet_id % 3 == self.0 { Err("down".into()) } else { Ok(c.clone()) }).collect() }
  fn update(&self, c: &mut C, h: C) { c.ancestors = h.ancestors; c.retweeted_user_id = Some(self.0) } }
/// Drops the posts whose id is this modulo 5.
struct Drop5(u64);
impl Filter<Q, C> for Drop5 { fn filter(&self, _: &Q, cs: Vec<C>) -> FilterResult<C> { FilterResult::partition(cs, |c| c.tweet_id % 5 != self.0) } }
/// Backwards, and the first few.
struct Cut(usize);
impl Selector<Q, C> for Cut { fn score(&self, _: &C) -> f64 { 0.0 }
  fn select(&self, _: &Q, mut cs: Vec<C>) -> SelectResult<C> { cs.reverse(); let non_selected = cs.split_off(self.0.min(cs.len())); SelectResult { selected: cs, non_selected } } }
struct Pipe { query: Vec<Box<dyn QueryHydrator<Q>>>, sources: Vec<Box<dyn Source<Q, C>>>, filters: Vec<Box<dyn Filter<Q, C>>>, selector: Cut,
  post: Vec<Box<dyn Hydrator<Q, C>>>, late: Vec<Box<dyn Filter<Q, C>>>, size: usize }
impl CandidatePipeline<Q, C> for Pipe {
  fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &self.query } fn sources(&self) -> &[Box<dyn Source<Q, C>>] { &self.sources }
  fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &[] } fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { &self.filters }
  fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { &[] } fn selector(&self) -> &dyn Selector<Q, C> { &self.selector }
  fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.post } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { &self.late }
  fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { Arc::new(vec![]) } fn result_size(&self) -> usize { self.size } }
/// Polls until the future is ready, or cannot be.
fn go<T>(f: impl Future<Output = T>) -> Option<T> { let mut f = Box::pin(f);
  for _ in 0..40 { if let Poll::Ready(x) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { return Some(x) } } None }
@HELP@
fn main() { std::panic::set_hook(Box::new(|_| {}));
  for line in std::io::stdin().lines() { let line = line.unwrap(); let mut i = In(line.split(' ').map(|x| x.parse().unwrap()).collect::<Vec<i128>>().into_iter());
    let mut q = Q { user_id: 9, has_cached_posts: i.b(), decider: Some(Decider(true)), ..Default::default() };
    q.params = params::Params { switch: i.b(), min: i.n() as i64, max: i.n() as i64 };
    q.user_features = UserFeatures { follower_count: i.o(), followed_user_ids: vec![], blocked_user_ids: i.l(|i| i.n() as i64), muted_user_ids: i.l(|i| i.n() as i64) };
    if i.b() { let rs = i.l(|i| InNetworkReply { author_id: i.n() as u64, in_reply_to_tweet_id: i.n() as u64 }); let _ = q.in_network_replies.set(rs); } else { i.l(|i| { i.n(); i.n() }); }
    let (how, wait, slow, mute, first, last, cut, size) = (i.n(), i.n() as u64, i.n() as u64, i.n() as i64, i.n() as u64, i.n() as u64, i.n() as usize, i.n() as usize);
    tokio::REVERSED.set(i.b());
    let posts = i.l(|i| LightPost { post_id: i.n() as i64, author_id: i.n() as i64, in_reply_to_post_id: i.o(), ..Default::default() });
    let one = |i: &mut In| C { tweet_id: i.n() as u64, author_id: i.n() as u64, in_reply_to_tweet_id: i.o().map(|x| x as u64), following_replied_user_ids: i.l(|i| i.n() as u64), ..Default::default() };
    q.cached_posts = i.l(one); let others = i.l(one);
    let remote = Remote { how, wait, posts };
    let thunder = thunder::ThunderSource { thunder_client: Arc::new(ThunderClient(None)), thunder_capi_client: Some(Arc::new(remote)) };
    let p = Pipe { query: vec![Box::new(Mute(mute))], sources: vec![Box::new(thunder), Box::new(Other(slow, others)), Box::new(cached::CachedPostsSource)], filters: vec![Box::new(Drop5(first))],
      selector: Cut(cut), post: vec![Box::new(Late(0)), Box::new(reader::FollowingRepliedUsersHydrator), Box::new(Late(1))], late: vec![Box::new(Drop5(last))], size };
    // As scored_posts_source.rs does for Phoenix.
    let mine = q; let q = mine.clone();
    let out = match catch_unwind(AssertUnwindSafe(|| go(p.execute_stages(q)))) { Err(_) => "panic".into(), Ok(None) => "never".into(),
      Ok(Some(r)) => format!("{} | {}", r.selected_candidates.iter().map(|c| format!("{} {} {} {}", c.tweet_id, c.author_id, opt(c.in_reply_to_tweet_id), list(&c.following_replied_user_ids))).collect::<Vec<_>>().join("/"), cell(&r.query)) };
    tokio::SPAWNED.with(|s| s.borrow_mut().clear());
    println!("{out} | {}", cell(&mine)); } }
"""
FETCH, POST = "self.fetch_candidates(&hydrated_query)", ".hydrate_post_selection(&hydrated_query, "
# Programs that are not the release's: what they change, whether the results must change, and the texts.
LINKS = {
    "the sources get a clone": (True, RUNNER, [(FETCH, "self.fetch_candidates(&hydrated_query.clone())")]),
    "the late stage gets a clone made before the join": (True, RUNNER, [("let candidates = " + FETCH, "let early = hydrated_query.clone();\n        let candidates = " + FETCH), (POST, ".hydrate_post_selection(&early, ")]),
    "clones share the cell": (True, QUERY, [("pub in_network_replies: InNetworkReplies,", "pub in_network_replies: Arc<InNetworkReplies>,")]),
    "no write": (True, THUNDER, [(WRITE, "")]),
    "the late stage gets a clone made after the write": (False, RUNNER, [(POST, ".hydrate_post_selection(&hydrated_query.clone(), ")]),
}


def between(text, first, last):
    return text[ServerPath.once(text, first, "RUST"):ServerPath.once(text, last, "RUST")]


def pipe_program(up, runner, files):
    """X's crate, the three published components and the types of `RUST`."""
    texts = {f: body(files[f], boxed=True) for f in (THUNDER, READER, CACHED)}
    field = next(x for x in files[QUERY].split("\n") if "pub in_network_replies:" in x)
    rust = RUST.replace("@FIELD@", field + "\npub cached_posts: Vec<PostCandidate>,").replace("@CELL@", cell_text(files))
    rust = ServerPath.swap(rust, "pub struct Remote { how: i128, ", "pub struct Remote { how: i128, wait: u64, ")
    rust = ServerPath.swap(rust, "  match self.how { ", "  Wait(self.wait).await; match self.how { ")
    rust = ServerPath.swap(rust, "add(r.user_id as i128);", "if self.wait < 100 { return Ok(Posts { posts: self.posts }) } add(r.user_id as i128);")
    rust = ServerPath.swap(rust, "struct Never;", "pub struct Wait(u64); impl Future for Wait { type Output = (); fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> { if self.0 == 0 { Poll::Ready(()) } else { self.0 -= 1; Poll::Pending } } }\nstruct Never;")
    head = rust[:ServerPath.once(rust, "pub trait Source<Q, C> {", "RUST")] + between(rust, "use cell::*;", "fn now<T>")
    head = head.replace("use super::params::*;", "use super::params::*; use tonic::async_trait;")
    pipe = PIPE.replace("@HELP@", between(rust, "struct In(", "fn main()")).replace("@CACHED@", texts[CACHED])
    return (head.replace("@THUNDER@", texts[THUNDER]).replace("@READER@", texts[READER]) + pipe).replace("@RUNNER@", runner.as_posix()).replace(
        "@UP@", (up / "candidate-pipeline").as_posix() + "/")


def pipe_stubs(tmp):
    """The stand-ins of checks/StageRunner.py, with a `join_all` that polls every future in each round."""
    old = "_ => return Poll::Pending } } }"
    stubs = StageRunner.STUBS
    try:
        StageRunner.STUBS = ServerPath.swap(ServerPath.swap(stubs, old, "_ => waits = true } } }\n        if waits { return Poll::Pending }"), "let n = me.0.len();", "let n = me.0.len(); let mut waits = false;")
        return StageRunner.build_stubs(tmp)
    finally:
        StageRunner.STUBS = stubs


def build_pipe(up, base, out, files, runner=None):
    out.mkdir()
    path = up / RUNNER
    if runner is not None:
        path = out / "candidate_pipeline.rs"
        path.write_bytes(runner.encode())
    (out / "main.rs").write_text(pipe_program(up, path, files))
    externs = [x for c in StageRunner.CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]
    RunnerComposition.run(["rustc", "--edition", "2024", "-Awarnings", "-L", base, *externs, "-o", "main", "main.rs"], out)
    return out / "main"


# --- Lean ---------------------------------------------------------------------------

READ = r"""
abbrev R := StateM (List Int)
def n : R Int := modifyGet fun xs => (xs.headD 0, xs.tail)
def b : R Bool := return (← n) == 1
def o : R (Option Int) := do let b ← b; let x ← n; return if b then some x else none
def l {α : Type} (f : R α) : R (List α) := do let k ← n; (List.range k.toNat).mapM fun _ => f

"""
DRIVER = "import ReplyProof.Gate\nopen ReplyProof Bridge\n" + READ + r"""
structure Case where
  q : Asked
  switch : Bool
  min : Int
  max : Int
  capi : Bool
  via : Bool
  channel : Bool
  how : Int
  cell : Option (List Reply)
  posts : List Light

def case : R Case := do
  let (user, only, cached) := (← n, ← b, ← b)
  let (decider, via) := (← b, ← b)
  let (capi, channel, how) := (← b, ← b, ← n)
  let (switch, min, max) := (← b, ← n, ← n)
  let (followers, followed, blocked, muted) := (← o, ← l n, ← l n, ← l n)
  let seen ← l n
  let set ← b
  let replies ← l (return (⟨← n, ← n⟩ : Reply))
  let posts ← l (return ({ post := ← n, author := ← n, replyTo := ← o, conversation := ← o, sourcePost := ← o, sourceUser := ← o } : Light))
  return ⟨{ user, followed, blocked, muted, seen, decider, inNetworkOnly := only, followers, cached }, switch, min, max, capi, via, channel, how, if set then some replies else none, posts⟩

def plain : World := {}

/-- The texts, by the names of the items. -/
abbrev Texts := String → Rs
def texts : Texts
  | "source" => Src.source | "hydrate" => Src.hydrate | "buildReplyAuthorMap" => Src.buildReplyAuthorMap | "capiDecider" => Src.capiDecider
  | "viewerThreshold" => Src.viewerThreshold | "facepileMaxUsers" => Src.facepileMaxUsers | "ThunderSource" => Activation.Src.ThunderSource
  | "FollowingRepliedUsersHydrator" => Activation.Src.FollowingRepliedUsersHydrator | _ => HydrationProof.Published.followingRepliedUsersUpdate

def asInts' : Val → List Int | .list vs => vs.map (fun v => match v with | .int n => n | _ => -1) | _ => [-1]
def digest (capi : Bool) : Val → Int
  | .struct _ [(_, .int user), (_, followed), (_, .int most), (_, seen), (_, .str alg), (_, .bool d), (_, .bool v), (_, limits)] =>
    let add (h x : Int) := (h * 31 + x) % 1000003
    let all := fun h (xs : List Int) => xs.foldl add (add h xs.length)
    let h := add (all (add (all (add (if capi then 7 else 3) user) (asInts' followed)) most) (asInts' seen)) alg.length
    add (add (add h (if d then 1 else 0)) (if v then 1 else 0)) (match limits with | .none => 0 | _ => 1)
  | _ => -1

def Case.outside (c : Case) : Outside where
  maxResults := .int 1200
  algorithm := .str "default"
  quality v := match v with | .int n => .int (n / 2 + 1) | v => v
  viaCapi := c.via
  channel := c.channel
  rpc capi r := if c.how = 1 then .refused (.str "down") else if c.how = 2 then .panics else if c.how = 3 then .never else
    .posts (c.posts ++ [{ post := digest capi r, author := 1, replyTo := some 2 }])

def commas (xs : List String) : String := ",".intercalate xs
def list (v : Val) : String := "[" ++ commas ((asInts' v).map toString) ++ "]"
def opt : Option Val → String | some .none => "-" | some (.some (.int n)) => toString n | _ => "?"
def num : Option Val → String | some (.int n) => toString n | _ => "?"
def served : Val → String | .tag "ServedType::ForYouInNetwork" => "ForYouInNetwork" | .tag "ServedType::RankedFollowing" => "RankedFollowing" | _ => "?"
def cellText : Option Val → String
  | none => "unset"
  | some (.list vs) => commas (vs.map fun | .struct _ [(_, .int a), (_, .int t)] => s!"{a}>{t}" | _ => "?") ++ ";"
  | _ => "?"
def fields : Val → List (String × Val) | .struct _ fs => fs | _ => []
def candidate (v : Val) : String :=
  let f (x : String) := lookup x (fields v)
  let s := match f "served_type", f "retrieval_sources" with | some (.some s), some (.list [.app _ [r]]) => s!"{served s} {served r}" | _, _ => "?"
  s!"{num (f "tweet_id")} {num (f "author_id")} {opt (f "in_reply_to_tweet_id")} {opt (f "retweeted_tweet_id")} {opt (f "retweeted_user_id")} {list ((f "ancestors").getD .unit)} {s}/"

/-- `hydrating` with the texts `t`. -/
def hydrates (t : Texts) (min max : Int) : World := { hydrating min max with
  const := constant (t "facepileMaxUsers")
  own := fun f vs => if f = "Self::build_reply_author_map" then
      (match ReplyProof.run plain (t "buildReplyAuthorMap") vs none with | .gave v _ => some v | _ => none)
    else none }

def Case.run (c : Case) (t : Texts) : String := Id.run do
  let self := thunder c.capi
  let start := cellV c.cell
  let on := match ReplyProof.run plain (t "ThunderSource") [self, c.q.val] start with | .gave (.bool b) _ => some b | _ => none
  let some on := on | return "stuck"
  let mut (out, cs, cell, ended) := ("off", ([] : List Val), start, true)
  if on then
    let W : World := { c.outside.world with const := constant (t "capiDecider") }
    match ReplyProof.run W (t "source") [self, c.q.val] start with
    | .gave (.ok (.list vs)) x => (out, cs, cell) := (String.join (vs.map candidate), vs, x)
    | .gave (.err e) x => (out, cell) := (match e with | .app _ [.str _] => "capi error" | .app _ _ => "error" | _ => "no channel", x)
    | .panicked x => (out, cell, ended) := ("panic", x, false)
    | .never x => (out, cell, ended) := ("never", x, false)
    | _ => return "stuck"
  out := s!"{out} | {cellText start} | {cellText cell}"
  if !ended then return out
  cs := cs ++ c.posts.map fun p => (⟨u64 p.post, u64 p.author, none⟩ : Seen).val
  let G : World := { gate c.switch with const := constant (t "viewerThreshold") }
  let on := match ReplyProof.run G (t "FollowingRepliedUsersHydrator") [.unit, c.q.val] cell with | .gave (.bool b) _ => some b | _ => none
  let some on := on | return "stuck"
  let W := hydrates t c.min c.max
  if on then
    match ReplyProof.run W (t "hydrate") [.unit, c.q.val, .list cs] cell with
    | .gave (.list rs) x =>
      cell := x
      let some new := (cs.zip rs).mapM (fun (c, r) => match r with | .ok d => updated plain (t "followingRepliedUsersUpdate") .unit c d | _ => none) | return "stuck"
      if new.length ≠ rs.length then return "stuck"
      cs := new
    | _ => return "stuck"
  let shown := cs.map fun c => num (lookup "tweet_id" (fields c)) ++ list ((lookup "following_replied_user_ids" (fields c)).getD (.list []))
  return s!"{out} | {if on then "on" else "off"} {String.join shown} | {cellText cell}"

def main (args : List String) : IO Unit := do
  let file :: names := args | throw (.userError "arguments")
  let mut runs : List Texts := []
  for a in names do
    if a = "-" then runs := runs ++ [texts] else
      let [name, path] := a.splitOn "=" | throw (.userError a)
      let text ← IO.FS.readFile path
      let some tree := PathProof.parseItem text <|> Bridge.parseItem text | throw (.userError s!"{path} does not parse")
      runs := runs ++ [fun x => if x = name then tree else texts x]
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (· ≠ "")
  for t in runs do for l in lines do
    IO.println ((case.run ((l.splitOn " ").map String.toInt!)).1.run t)
"""

# `Pair.fetches` and `Pair.part` are what `ReplyContext.met` puts into a server. Here they are in a small pipeline.
PIPE_DRIVER = "import ReplyProof.Example\nopen ReplyProof\n" + READ + r"""
open WiringProof (Built Wiring Works)
open ReplyProof.Example (Post)
structure Case where
  q : Asked
  switch : Bool
  min : Int
  max : Int
  cell : Option (List Reply)
  how : Int
  mute : Int
  first : Int
  last : Int
  cut : Nat
  size : Nat
  posts : List Light
  old : List Post
  others : List Post

def word : Int → UInt64 := Example.word
def post : R Post := return { tweet := word (← n), author := word (← n), replyTo := (← o).map word, faces := (← l n).map word }
def case : R Case := do
  let (cached, switch, min, max) := (← b, ← b, ← n, ← n)
  let (followers, blocked, muted) := (← o, ← l n, ← l n)
  let set ← b
  let replies ← l (return (⟨← n, ← n⟩ : Reply))
  let (how, _, _, mute) := (← n, ← n, ← n, ← n)
  let (first, last, cut, size) := (← n, ← n, ← n, ← n)
  let _ ← b
  let posts ← l (return ({ post := ← n, author := ← n, replyTo := ← o } : Light))
  return ⟨{ user := 9, blocked, muted, decider := true, followers, cached }, switch, min, max, if set then some replies else none, how, mute, first, last,
    cut.toNat, size.toNat, posts, ← l post, ← l post⟩

def made (t : String) : Built := .made t "" .nil
def Case.wiring (c : Case) : Wiring where
  name := "Pipe"
  query := [made "Mute"]
  dependent := []
  sources := [made "ThunderSource", made "Other", made "CachedPostsSource"]
  hydrators := []
  spawned := none
  filters := [made "first"]
  scorers := []
  selector := made "Cut"
  post := [made "Late0", made "FollowingRepliedUsersHydrator", made "Late1"]
  postFilters := [made "last"]
  effects := []
  size := c.size
  retain := .always

/-- The published components are on when their texts say so. The others are on. -/
def Case.works (c : Case) : Works Asked Post where
  store q := Example.store q.cached c.switch
  other _ q _ := .ofBool (q.followers.any (fun n => decide (1000 ≤ n)))
  on k q := (Example.text q.cached c.switch (q.followers.any (fun n => decide (1000 ≤ n))) k).getD true
  on_text k c' q b h e := by simp only [Example.text, h, Option.bind_some, e, Option.getD_some]
  flag f q := f == "has_cached_posts" && q.cached
  flag_store f q b h := by injection h with h; injection h
  query _ := { hydrate := fun q => some (.ok q), update := fun q _ => { q with muted := q.muted ++ [c.mute] } }
  part _ := .one { hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
  source k _ := some (if k.type = "CachedPostsSource" then c.old else c.others)
  filter k _ cs := cs.partition fun p => Example.int p.tweet % 5 != (if k.type = "first" then c.first else c.last)
  score _ _ cs := cs.map some
  update _ c _ := c
  select _ _ cs := cs.reverse.splitAt c.cut

def Case.pair (c : Case) : Pair Asked Post where
  asked := id
  start _ := c.cell
  capi := true
  outside _ _ := { viaCapi := true, rpc := fun _ _ => if c.how = 1 then .refused (.str "down") else if c.how = 2 then .panics else if c.how = 3 then .never else .posts c.posts }
  switch _ := c.switch
  min _ := c.min
  max _ := c.max
  fields := Post.fields
  read := Post.read
  update c d := { c with faces := d.faces }

def cellText : Option Val → String
  | none => "unset"
  | some (.list vs) => ",".intercalate (vs.map fun | .struct _ [(_, .int a), (_, .int t)] => s!"{a}>{t}" | _ => "?") ++ ";"
  | _ => "?"
def Post.show (p : Post) : String := s!"{p.tweet} {p.author} {(p.replyTo.map toString).getD "-"} [{",".intercalate (p.faces.map toString)}]"

def Case.show (c : Case) : String :=
  let (P, W, w, start) := (c.pair, c.works, c.wiring, cellV c.cell)
  let ran := match StageProof.run (RunnerProof.composed (w.leaves W.flag W.leaves) (w.fetches (P.fetches W)) (w.crew (fun _ => W.queryComp) (P.part W) (PathProof.calmRun W).sched fun _ => false))
      StageProof.Src.executeStages [.self, .query c.q] [] with
    | .ok (.struct _ [_, _, (_, .cands cs), _], _) t => s!"{"/".intercalate (cs.map Post.show)} | {cellText (P.cell [] start t)}"
    | .panic _ => "panic"
    | .never _ => "never"
    | _ => "stuck"
  s!"{ran} | {cellText start}"

def main (args : List String) : IO Unit := do
  for l in ((← IO.FS.readFile args.head!).splitOn "\n").filter (· ≠ "") do
    IO.println ((case.run ((l.splitOn " ").map String.toInt!)).1.show)
"""

FORGED = r"""import ReplyProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``ReplyProof.Src.@NAME@
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``PathProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


def replay_forged(lib, texts):
    """The kernel must accept the claim about each published text, and reject it about an altered one."""
    for name, edit in (("source", "rootTarget"), ("hydrate", "wrongLimit")):
        for text, ok in [(texts[name], True), (ServerPath.swap(texts[name], *EDITS[edit][1:]), False)]:
            module = f"Forged{name}{'' if ok else 'Other'}"
            (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
            RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
            done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
            need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Cases --------------------------------------------------------------------------

def requests():
    """Small ids meet often. A few are negative or as large as the type allows."""
    r = random.Random(20261223)
    big = [-1, -2, 2**63 - 1, -2**63]
    num = lambda: r.choice(big) if r.random() < .06 else r.randrange(1, 8)
    maybe = lambda p: [1, num()] if r.random() < p else [0, 0]
    some = lambda k, f: (lambda m: [m] + [x for _ in range(m) for x in f()])(r.randrange(k))
    flag = lambda p: int(r.random() < p)
    out = []
    for _ in range(CASES):
        followers = r.choice([[0, 0], [1, 999], [1, 1000], [1, 1000], [1, 1001], [1, 5000], [1, 5000], [1, -5]])
        xs = [r.randrange(1, 2**64) if r.random() < .1 else r.randrange(1, 9), flag(.3), flag(.1), flag(.6), flag(.6), flag(.6), flag(.92),
              r.choice([0] * 12 + [1, 1, 2, 3]), flag(.85), r.choice([-3, 0, 1, 1, 1, 2]), r.choice([-1, 0, 1, 2, 3, 9]), *followers,
              *some(4, lambda: [num()]), *some(3, lambda: [num()]), *some(3, lambda: [num()]), *some(3, lambda: [r.randrange(1, 9)]),
              flag(.12), *some(4, lambda: [r.randrange(1, 8), r.randrange(1, 8)]),
              *some(12, lambda: [num(), num(), *maybe(.6), *maybe(.5), *maybe(.2), *maybe(.2)])]
        out.append(" ".join(map(str, xs)))
    return out


def pipe_requests():
    """Lines for the pipeline, with some of their parts by name."""
    r = random.Random(20261224)
    out = []
    ids = lambda k: [r.randrange(1, 7) for _ in range(r.randrange(k))]
    flat = lambda xs: [len(xs), *(x for y in xs for x in (y if isinstance(y, list) else [y]))]
    maybe = lambda p, k=9: [1, r.randrange(1, k)] if r.random() < p else [0, 0]
    for _ in range(RUNS):
        c = dict(cached=int(r.random() < .2), switch=int(r.random() < .8), min=r.choice([0, 1, 1, 2]), max=r.choice([0, 1, 1, 3, 9, 9, 9]), followers=r.choice([[0, 0], [1, 999], *[[1, 1000]] * 4, [1, 5000]]))
        c |= dict(blocked=ids(2), muted=ids(2), set=int(r.random() < .1), start=[[r.randrange(1, 7), r.randrange(1, 9)] for _ in range(r.randrange(4))],
                  how=r.choice([0] * 14 + [1, 1, 2, 3]), wait=r.randrange(4), slow=r.randrange(4), mute=r.randrange(1, 7), first=r.randrange(7), last=r.randrange(7),
                  cut=r.choice([2, 8, 20]), size=r.choice([1, 3, 20]), reversed=r.randrange(2))
        c["posts"] = [[r.randrange(1, 8), r.randrange(1, 7), *maybe(.65, 8)] for _ in range(r.choice([0, 1, 4, 8, 12, 16]))]
        c["old"] = [[r.randrange(1, 9), r.randrange(1, 7), *maybe(.2), *flat(ids(3))] for _ in range(r.randrange(1, 4))]
        c["others"] = [[r.randrange(1, 12), r.randrange(1, 7), *maybe(.2), 0] for _ in range(r.randrange(3))]
        line = []
        for k, v in c.items():
            line += v if k == "followers" else flat(v) if isinstance(v, list) else [v]
        out.append((" ".join(map(str, line)), c))
    return out


def pipe_posts(answer):
    """(id, author, user ids) of the selected posts."""
    return [(int(t), int(a), [int(x) for x in ids[1:-1].split(",") if x]) for t, a, _, ids in (p.split(" ") for p in answer.split(" | ")[0].split("/") if p)] if answer.count(" | ") == 2 else []


def reader_on(c):
    return c["switch"] and c["followers"][0] and c["followers"][1] >= 1000


# What the requests must reach.
PIPE_REACHED = {
    "ids after a write": lambda c, a: not c["set"] and any(p[2] for p in pipe_posts(a)) and reader_on(c),
    "the same with Thunder last": lambda c, a: not c["set"] and c["wait"] > c["slow"] and any(p[2] for p in pipe_posts(a)) and reader_on(c),
    "ids on a post of another source": lambda c, a: any(p[2] and p[0] not in {x[0] for x in c["posts"]} for p in pipe_posts(a)) and not c["cached"],
    "an id whose reply was dropped": lambda c, a: not c["set"] and not c["cached"] and any(
        all(x[0] not in {q[0] for q in pipe_posts(a)} for x in c["posts"] if x[1] == i and x[2] and x[3] == p[0]) for p in pipe_posts(a) for i in p[2]),
    "a post before it took the slot without ids": lambda c, a: c["min"] == 0 and c["max"] == 1 and reader_on(c) and not c["cached"] and c["how"] == 0 and bool(pipe_posts(a)) and not any(p[2] for p in pipe_posts(a)) and any(x[2] and x[3] in {p[0] for p in pipe_posts(a)} for x in c["posts"]),
    "cached ids that stay": lambda c, a: c["cached"] and not reader_on(c) and any(p[2] for p in pipe_posts(a)),
    "cached ids that the hydrator removes": lambda c, a: c["cached"] and not c["set"] and reader_on(c) and any(x[4] and any(p[0] == x[0] for p in pipe_posts(a)) for x in c["old"]) and not any(p[2] for p in pipe_posts(a)),
    "an error of Thunder": lambda c, a: c["how"] == 1 and not c["cached"] and a.endswith(" | unset | unset"),
    "panic": lambda c, a: a.startswith("panic"), "a dropped request": lambda c, a: a.startswith("never"),
}

# What the answers must show at least once: predicates on case and answer.
def parts(answer):
    return answer.split(" | ")


REACHED = {
    "faces after a write": lambda a: len(a) == 5 and a[1] == "unset" and a[2] != "unset" and a[3].startswith("on ") and re.search(r"\[\d", a[3]),
    "three faces": lambda a: len(a) == 5 and re.search(r"\[\d+,\d+,\d+\]", a[3]),
    "a set cell keeps its content": lambda a: len(a) == 5 and a[1] != "unset" and a[1] == a[2] and a[0].endswith("/"),
    "an error with an empty cell": lambda a: "error" in a[0] and a[2] == "unset",
    "an error with a set cell, which the hydrator reads": lambda a: "error" in a[0] and a[2] != "unset" and re.search(r"\[\d", a[3]),
    "no channel": lambda a: a[0] == "no channel", "capi error": lambda a: a[0] == "capi error", "panic": lambda a: a[0] == "panic" and len(a) == 3,
    "a dropped request": lambda a: a[0] == "never" and len(a) == 3, "cached posts": lambda a: a[0] == "off",
    "the hydrator is off with a full cell": lambda a: len(a) == 5 and a[3].startswith("off ") and a[2] not in ("unset", ";"),
    "a wrapped id in the cell": lambda a: ">18446744073709551615" in a[2],
}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = rust_files(up), embedded()
    need(not (bad := problems(files, have)), "\n".join(bad))
    texts, edited = upstream(files), items_of("ReplyProof/Edited.lean")
    need(list(edited) == list(EDITS)[:6], f"ReplyProof/Edited.lean holds {list(edited)}")
    for name, text in edited.items():
        need(text == ServerPath.swap(texts[EDITS[name][0]], *EDITS[name][1:]), f"ReplyProof.Edited.{name} is not upstream with one edit")
    noticed = altered(files, have)
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {noticed} altered copies are noticed")

    RunnerComposition.TOP = "ReplyProof.Example"
    os.environ["LEAN_NUM_THREADS"] = "1"
    cases, file_of = requests(), {n: f for n, _, f, _ in ITEMS}
    with TemporaryDirectory(prefix="reply-context-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        rust = [pool.submit(build, tmp / "published", files)]
        for i, (item, old, new) in enumerate(EDITS.values()):
            file = file_of[item]
            rust.append(pool.submit(build, tmp / f"edit{i}", {**files, file: files[file].replace(texts[item], ServerPath.swap(texts[item], old, new))}))
        base = pool.submit(pipe_stubs, tmp)
        RunnerComposition.compile_all(pool, lib)
        base, whole = base.result(), files[RUNNER]
        pipes = [pool.submit(build_pipe, up, base, tmp / "pipe", files)]
        for i, (_, file, swaps) in enumerate(LINKS.values()):
            text = StageRunner.edited(files[file], swaps)
            pipes.append(pool.submit(build_pipe, up, base, tmp / f"link{i}", files if file == RUNNER else {**files, file: text}, text if file == RUNNER else None))
        (lib / "Driver.lean").write_text(DRIVER)
        (lib / "Pipe.lean").write_text(PIPE_DRIVER)
        asked = pipe_requests()
        for k in range(2):
            (lib / f"runs{k}").write_text("\n".join(x for x, _ in asked[k::2]))
        for i, (item, old, new) in enumerate(EDITS.values()):
            (lib / f"text{i}.rs").write_text(ServerPath.swap(texts[item], old, new))
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
        (lib / "some").write_text("\n".join(cases[:EDIT_CASES]))
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}", "-") for k in range(WORKERS)]
        names = [f"{item}=text{i}.rs" for i, (item, _, _) in enumerate(EDITS.values())]
        edits = [pool.submit(lean, "some", *names[k::WORKERS]) for k in range(WORKERS)]
        forged = pool.submit(replay_forged, lib, texts)
        piped = [pool.submit(lambda k: RunnerComposition.run(["lean", "--run", "Pipe.lean", f"runs{k}"], lib, LEAN_PATH=str(lib)).splitlines(), k) for k in range(2)]

        ask = lambda exe, lines: RunnerComposition.run([exe], tmp, "\n".join(lines) + "\n").splitlines()
        real = ask(rust[0].result(), cases)
        model = [None] * len(cases)
        for k, job in enumerate(jobs):
            model[k::WORKERS] = job.result()
        RunnerComposition.agree("published", cases, real, model)
        counts = {n: sum(bool(f(parts(a))) for a in real) for n, f in REACHED.items()}
        need(all(counts.values()), f"never reached: {counts}")
        need(all(parts(a)[1] == parts(a)[2] or parts(a)[1] == "unset" for a in real), "a write replaced another one")
        print(f"ok    {len(cases)} random cases give the same posts, faces and cells in compiled Rust and in Lean. In {counts['faces after a write']} of them the "
              f"hydrator shows a reply that the source had just saved in the clone, while the cell of the first query stayed empty. Reached: "
              + ", ".join(f"{n} {c}" for n, c in counts.items() if n != "faces after a write"))

        followed = [None] * len(EDITS)
        for k, job in enumerate(edits):
            lines = job.result()
            for j, i in enumerate(range(len(EDITS))[k::WORKERS]):
                followed[i] = lines[j * EDIT_CASES:(j + 1) * EDIT_CASES]
        shown = {}
        for i, name in enumerate(EDITS):
            out = ask(rust[i + 1].result(), cases[:EDIT_CASES])
            shown[name] = sum(a != b for a, b in zip(real, out))
            need(shown[name], f"{name}: compiled Rust does not change")
            RunnerComposition.agree(name, cases[:EDIT_CASES], out, followed[i])
        print(f"ok    {len(EDITS)} edits of the texts change answers of compiled Rust, and Lean follows each: " + ", ".join(f"{n} {c}" for n, c in shown.items()) + f" of {EDIT_CASES}")
        lines = [x for x, _ in asked]
        model = [None] * len(lines)
        for k, job in enumerate(piped):
            model[k::2] = job.result()
        real = ask(pipes[0].result(), lines)
        RunnerComposition.agree("in the pipeline", lines, real, model)
        counts = {n: sum(bool(f(c, a)) for (_, c), a in zip(asked, real)) for n, f in PIPE_REACHED.items()}
        need(all(counts.values()), f"never reached in the pipeline: {counts}")
        print(f"ok    inside X's execute_stages {len(lines)} requests give the same posts, user ids and cells as the runner of the theorems. Reached: "
              + ", ".join(f"{n} {c}" for n, c in counts.items()))
        shown = {}
        for i, (name, (breaks, _, _)) in enumerate(LINKS.items()):
            shown[name] = sum(a != b for a, b in zip(real, ask(pipes[i + 1].result(), lines)))
            need(bool(shown[name]) == breaks, f"{name}: {shown[name]} requests change")
        print("ok    programs with another link between the two: " + ", ".join(f"{n} changes {c}" for n, c in shown.items()))
        forged.result()
        print("ok    the kernel accepts that the published texts of `source` and `hydrate` parse to the trees, and rejects a forged proof about an altered one")
    print(f"PASS in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
