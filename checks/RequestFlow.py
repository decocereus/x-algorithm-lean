"""Check RequestFlow.lean against the pinned Home Mixer source.

usage: python3 -B checks/RequestFlow.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. The entry,
filter, retrieval and middle-stage models have their own checks. This one covers what
RequestFlow.lean adds between them:

1. Every upstream file read here has the pinned digest.
2. RequestFlow.lean and its imports compile without warnings and use only the
   standard axioms.
3. Sources, hydrators and feed sources are wired in the Lean order, and the
   switch defaults are the published ones.
4. Each hydrator's `apply` writes the fields that the Lean `write` changes, and
   the hydrators that a used cache turns off are the Lean ones.
5. No released Home Mixer code outside tests sets the opt-out, the muted words
   or the seen IDs after the query is built, other than the lines listed below.
6. X's own `enable` methods, cache rule, follow rule and served-history update
   run on random queries and must return what the Lean definitions return. The
   method text is taken from the pinned files and compiled against small
   stand-ins for the query and switch types.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
IMPORTS = ["Entry", "Filters", "Retrieval", "FilterComposition"]
SEED = 20261222
CASES = 6000
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = r"\b(sorry|axiom|native_decide|implemented_by|extern|csimp|opaque|unsafe|partial)\b"
DIGESTS = {
    "home-mixer/candidate_hydrators/author_engagement_counts_hydrator.rs":
        "ba1e2aa306c81cf7224d50343cc644ddf4f73c2514e55561a22563461e1486cf",
    "home-mixer/candidate_hydrators/bidirectional_follow_hydrator.rs":
        "9474c2b071d7e93baa4f49cdd396c8dcd983f31bcdea38214889c79542c4da85",
    "home-mixer/candidate_hydrators/blocked_by_hydrator.rs":
        "e5cbb68b3adcb3ec91a30265eb93a392e1a5a7115906fee82b3404091da1c1cf",
    "home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs":
        "15c73c305e7bdc39553365be0a6ceda3cdbac2445d0a013c65b633efeaa0d00c",
    "home-mixer/candidate_hydrators/engagement_counts_hydrator.rs":
        "88e56520dfe8a20f91c55db8a2a05e422137fb44a1c5f2888913ca928f406c20",
    "home-mixer/candidate_hydrators/filtered_topics_hydrator.rs":
        "a71c6ac2786004c16f709eddc9b6d1b65332a056651d38c07f30c0c837e39e82",
    "home-mixer/candidate_hydrators/gizmoduck_hydrator.rs":
        "5702a68418642ea41f18f3d2eae54d2e008ebc4080cf256df08529ade333ba27",
    "home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs":
        "3ea1206a0ff5fa7b05535ee527322d92997c5d320ec1c5a3872b8dd6b42849e1",
    "home-mixer/candidate_hydrators/language_code_hydrator.rs":
        "a6d448a3c29800baad7ebc6f995266f05df98c61dd673079380d853f94accd40",
    "home-mixer/candidate_hydrators/media_info_hydrator.rs":
        "fa4f61f888d637bed3c804901ab2d4af5fa901bddde3723158155c14c6fa4d70",
    "home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs":
        "3692ae893f31c1a0601fef08ba498586aaf2d359f543700d54a2ec78d1151869",
    "home-mixer/candidate_hydrators/post_engagers_hydrator.rs":
        "d8b7f13379942d4854f38cfaf5b5bb6be10980e7bf34844085d5abef8d5e0ec3",
    "home-mixer/candidate_hydrators/quote_hydrator.rs":
        "03e347889af98c16bd8e4e029b736a5959a50cbbe015b9fe4f3d327d679a6d16",
    "home-mixer/candidate_hydrators/semantic_id_hydrator.rs":
        "5c97862b31e0e49ce5faf14e58b5c745a0d419f59c02acc7b4175103d1c42da3",
    "home-mixer/candidate_hydrators/soft_nsfw_label_hydrator.rs":
        "363ae870818c951e5a7d8e4fd9297d61b934a10e09ec3d5d1a938cd2353d6b5e",
    "home-mixer/candidate_hydrators/subscription_hydrator.rs":
        "71f5282647d6208fc1e7d55b77a373298faf6d6ceaa9414e4d89582f00b0066c",
    "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs":
        "50c53370c419cb30892d6d6f2c079afd0c813bbc6976cf896904da2585a8914e",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/params/config.rs":
        "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/query_hydrators/cached_posts_query_hydrator.rs":
        "11893f8bd5bde8dc3238d22b6671a56552c8b5c67a0de2a5df38fb467469b917",
    "home-mixer/query_hydrators/served_history_query_hydrator.rs":
        "4e3f1981b20906506efee68321ac1b5256139842a9bf3df838d272391486307e",
    "home-mixer/server.rs":
        "74daf4798b32e3e1da668478eb8380ce8e11d619b1597ab951d04d3d737f61eb",
    "home-mixer/sources/cached_posts_source.rs":
        "d50d9b7fc814452497921c9264989d25810aa752ee927e4989a174fcfe200bbe",
    "home-mixer/sources/phoenix_moe_source.rs":
        "d5fdb24abdc912df6837794691a38d8d4a5bc3db2ce0fbbde540ccd317587d35",
    "home-mixer/sources/phoenix_source.rs":
        "07471d2ffc38d2c1fe3e781d405a61fdfe7dea89d92b0cd0937dce3367d18f0c",
    "home-mixer/sources/phoenix_topics_source.rs":
        "7eb75244d95149c96162751fd32a5101f211cb147a61445dfb12aac4deb6b79e",
    "home-mixer/sources/popular_posts_source.rs":
        "c194047540fe8c649258cc799594d026a1edf4f4209c6ec0f38872b317b6a991",
    "home-mixer/sources/popular_video_source.rs":
        "ae8b32507da09b2b50af8a8186befe9f1db55c7702eb4d9cd83e04c222302d2f",
    "home-mixer/sources/push_to_home_source.rs":
        "bf02d665cf2c297dcd34e179f32a592b3fd4eaeecacd18ce9d6536787fe903b4",
    "home-mixer/sources/scored_posts_source.rs":
        "e3d611f13d520a370210bbe1364e2f44efbbf03a0b481c31c6b74def9c158332",
    "home-mixer/sources/sid_source.rs":
        "f7f8054e9fdc77c5b96c19692e32a938e9fc52880dd4ed19818b98f0c48c6a0d",
    "home-mixer/sources/simclusters_source.rs":
        "2f7b90746ed138c5fa0064db047eb58a233bb2e8e2ef8171f27b6fefb4215599",
    "home-mixer/sources/thunder_source.rs":
        "44e39821f15bcf5194ea7c92c8a0607426991fcd1ce35d633219a3d37cdcadd9",
    "home-mixer/sources/tweet_mixer_source.rs":
        "38c143dbf28c9b7d1a3e98c8ac7e692233d484e2535f312f1c0eebe3eec6ac25",
    "home-mixer/util/video_carousel.rs":
        "7fd8d07ddee32548c2a5e91c0ebe8d5287d0542daa26101498eb58f7212633da",
}

# Lean hydrator, its file, and the PostCandidate fields that the filters read.
HYDRATORS = {
    "quote": "quote_hydrator",
    "coreData": "core_data_candidate_hydrator",
    "phoenixReplyAncestors": "phoenix_reply_ancestors_hydrator",
    "bidirectionalFollow": "bidirectional_follow_hydrator",
    "subscription": "subscription_hydrator",
    "mediaInfo": "media_info_hydrator",
    "blockedBy": "blocked_by_hydrator",
    "filteredTopics": "filtered_topics_hydrator",
    "gizmoduck": "gizmoduck_hydrator",
    "languageCode": "language_code_hydrator",
    "engagementCounts": "engagement_counts_hydrator",
    "authorEngagementCounts": "author_engagement_counts_hydrator",
    "semanticId": "semantic_id_hydrator",
    "postEngagers": "post_engagers_hydrator",
    "softNsfwLabel": "soft_nsfw_label_hydrator",
    "inNetwork": "in_network_candidate_hydrator",
}
# Rust field to the Lean fields that stand for it.
FIELDS = {
    "tweet_id": ["id"], "author_id": ["author"], "tweet_text": ["text"],
    "in_reply_to_tweet_id": ["replyTo"], "retweeted_tweet_id": ["retweetOf"],
    "retweeted_user_id": ["retweetUser"], "quoted_tweet_id": ["quoted"],
    "quoted_user_id": ["quotedUser"], "quoted_tweet_text": ["quotedText"],
    "quoted_author_blocks_viewer": ["quotedBlocksViewer"],
    "quoted_max_video_duration_ms": ["quotedMaxVideoMs"], "ancestors": ["ancestors"],
    "ancestor_users": ["ancestorUsers"], "conversation_id": ["conversation"],
    "subscription_author_id": ["subscription"], "has_video": ["hasVideo"],
    "media_count": ["mediaCount"], "min_video_duration_ms": ["minVideoMs"],
    "author_blocks_viewer": ["authorBlocksViewer"], "filtered_topic_ids": ["topics"],
    "unfiltered_topic_ids": ["rawTopics"], "nsfw_author": ["nsfwAuthor"], "fav_count": ["favs"],
    "reply_count": ["replies"], "repost_count": ["reposts"], "quote_count": ["quotes"],
    "view_count": ["views"], "post_engagement_counts": ["reports", "notInterested"],
    "semantic_ids": ["semanticIds"], "soft_nsfw": ["softNsfw"], "in_network": ["inNetwork"],
    "served_type": ["served"], "retrieval_sources": ["sources"], "score": ["score"],
    "visibility_reason": ["visibility"], "drop_ancillary_posts": ["dropAncillary"],
    "ancestor_has_video": ["ancestorVideo"], "brand_safety_verdict": ["brand"],
    "carousel_extra": ["carouselExtra"],
}
# Written by these hydrators and read by no filter.
UNREAD = {
    "quoted_video_duration_ms", "quoted_has_media", "quoted_has_photo", "quoted_has_video",
    "quoted_media_count", "quoted_content_media", "is_mutual_follow_author", "author_follows_viewer",
    "has_media", "has_photo", "max_video_duration_ms", "content_media", "author_followers_count",
    "author_screen_name", "retweeted_screen_name", "nsfw_author_ads", "nsfw_author_phoenix",
    "language_code", "view_count_on_home", "bookmark_count", "author_engagement_counts",
    "post_engagers",
}
SOURCES = ["thunder", "popular_posts", "tweet_mixer", "simclusters", "phoenix", "phoenix_topics",
           "phoenix_moe", "popular_video", "sid", "cached_posts"]
FEED_SOURCES = ["scored_posts", "ads", "who_to_follow", "prompts", "push_to_home", "jetfuel_frame",
                "jetfuel_direct_frame", "feed_survey"]
# Lean setting, Rust parameter, published default.
SWITCHES = [
    ("phoenix", "EnablePhoenixSource", "true"), ("moe", "EnablePhoenixMOESource", "false"),
    ("sid", "EnableSidSource", "false"), ("mixer", "EnableTweetMixerSource", "false"),
    ("popular", "EnablePopularPostsSource", "true"),
    ("popularVideo", "EnableVideoCarouselPopularVideoSource", "false"),
    ("carouselMoe", "EnableVideoCarouselMoeSource", "false"),
    ("cachedPosts", "EnableCachedPosts", "true"),
    ("skipCacheOnRefresh", "SkipCachedPostsOnExplicitRefresh", "false"),
    ("servedHistory", "EnableUrtMigrationComponents", "true"),
    ("adsOnly", "EnableAdsOnlyTimeline", "false"),
    ("filters.enableSimclustersSource", "EnableSimclustersSource", "true"),
    ("filters.enableVideoCarousel", "EnableVideoCarousel", "false"),
]
# Every assignment to a query field that the request theorems rely on.
WRITES = {
    "in_network_only": {("home-mixer/server.rs", "query.in_network_only = true;")},
    "muted_keywords": set(),
    "seen_ids": set(),
    "user_id": set(),
    "served_ids": {("home-mixer/query_hydrators/served_history_query_hydrator.rs",
                    "query.served_ids = hydrated.served_ids;")},
    "push_to_home_post_id": set(),
}


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAILED: {message}")


def run(*args, stdin=None, **env):
    done = subprocess.run([str(a) for a in args], text=True, input=stdin, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env={**os.environ, **env})
    need(done.returncode == 0, f"{' '.join(map(str, args))[:200]}\n{done.stdout[-5000:]}")
    return done.stdout


def flat(text):
    return " ".join(text.split())


def balanced(text, head):
    """The one item that starts with `head`, through its closing brace."""
    need(text.count(head) == 1, f"found {head!r} {text.count(head)} times")
    start = text.index(head)
    depth = 0
    for i in range(text.index("{", start), len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return text[start:i + 1]
    raise SystemExit("FAILED: unbalanced braces")


def shipped(text):
    """Rust text before its test module."""
    return re.split(r"^#\[cfg\(test\)\]\s*\n(?:pub )?mod ", text, flags=re.M)[0]


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(w.capitalize() for w in rest)


class Source:
    def __init__(self, root):
        self.root = Path(root).resolve()
        for path, digest in DIGESTS.items():
            file = self.root / path
            need(file.is_file(), f"no {path} under {root}")
            need(sha256(file.read_bytes()).hexdigest() == digest, f"{path} is not the pinned file")

    def text(self, path):
        need(path in DIGESTS, f"{path} is not pinned")
        return shipped((self.root / path).read_text())


# ---------------------------------------------------------------- source text

def listed(text, name):
    found = re.findall(rf"let {name}: Vec<[^=]*> = vec!\[(.*?)\n        \];", text, re.S)
    need(found and len(set(map(flat, found))) == 1, f"{len(found)} lists named {name}")
    # Entries sit at one indent. Nested arguments sit deeper.
    entries = re.split(r"\n            (?=\w)", found[0])
    return [flat(e) for e in entries if e.strip()]


def check_wiring(src, lean):
    inner = src.text("home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs")
    outer = src.text("home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs")
    need([e.rstrip(",") for e in listed(inner, "sources")] == [s + "_source" for s in SOURCES],
         "the inner sources changed")
    need(lean["sources"] == [camel(s) for s in SOURCES], "Lean lists other inner sources")
    names = []
    for entry in listed(inner, "hydrators"):
        kind = re.search(r"(\w+Hydrator)\b|(core_data_hydrator)", entry)
        need(kind, f"no hydrator in {entry[:80]}")
        names.append(re.sub(r"(Candidate)?Hydrator$", "", kind[1]) if kind[1] else "CoreData")
    need([n[0].lower() + n[1:] for n in names] == list(HYDRATORS) == lean["hydrators"],
         f"hydrator order differs: {names}")
    found = [re.search(r"Box::new\((\w+)Source", e)[1] for e in listed(outer, "sources")]
    need([n[0].lower() + n[1:] for n in found] == [camel(s) for s in FEED_SOURCES] == lean["feed"],
         f"feed source order differs: {found}")
    need(re.findall(r"Box::new\((\w+)", " ".join(listed(outer, "filters"))) ==
         ["OrganicSameAuthorAdFilter", "PushToHomeDedupFilter"], "the feed filters changed")
    hydrators = [re.search(r"(\w+QueryHydrator)", e)[1] for e in listed(outer, "query_hydrators")]
    need(hydrators == ["ServedHistoryQueryHydrator", "PastRequestTimestampsQueryHydrator",
                       "FrameDismissalQueryHydrator", "UnderTheHoodSettingQueryHydrator",
                       "AdsUserStateQueryHydrator"], f"outer query hydrators changed: {hydrators}")
    size = src.text("home-mixer/params/config.rs")
    const = {n: v for n, v in re.findall(r"pub const (\w+): usize =\s*([^;]+);", size)}
    total = sum(int(const[n.strip()]) for n in flat(const["FOR_YOU_MAX_RESULT_SIZE"]).split("+"))
    need([total, int(const["RESULT_SIZE"])] == lean["sizes"][:2], "result sizes differ")
    cached = src.text("home-mixer/query_hydrators/cached_posts_query_hydrator.rs")
    need(f"MIN_CACHED_POSTS_THRESHOLD: usize = {lean['sizes'][2]};" in cached, "cache threshold differs")
    params = src.text("home-mixer/params/param.rs")
    for (setting, param, default), found in zip(SWITCHES, lean["defaults"], strict=True):
        text = re.search(rf"param!\(\s*{param},\s*bool,\s*\"[^\"]+\",\s*(\w+)\s*\);", params)
        need(text and text[1] == default == found, f"default of {param} is not {setting} in Lean")


def check_writes(src, lean):
    """Fields that `apply` assigns, and the gates that a used cache closes."""
    for name, file in HYDRATORS.items():
        text = src.text(f"home-mixer/candidate_hydrators/{file}.rs")
        body = balanced(text, "    fn apply(")
        need("candidate" in body and "*candidate" not in body and "mem::" not in body,
             f"{name}: apply writes in a way this check cannot read")
        fields = set(re.findall(r"candidate\.(\w+)\s*(?:=(?!=)|[|&+]=)", body))
        need(fields, f"{name}: no writes found")
        need(not fields - set(FIELDS) - UNREAD, f"{name}: unknown fields {fields - set(FIELDS) - UNREAD}")
        wanted = {f for r in fields - UNREAD for f in FIELDS[r]}
        need(wanted == lean["writes"][name], f"{name} writes {sorted(wanted)}, Lean {sorted(lean['writes'][name])}")
        gate = flat(balanced(text, "    fn enable("))
        skips = re.search(r"(\{ |&& )!query\.has_cached_posts( &&| \})", gate) is not None
        need("||" not in gate or not skips, f"{name}: gate is not a plain conjunction")
        need(skips == lean["skips"][name], f"{name}: cache gate differs")


def check_assignments(src):
    """Reads all of Home Mixer. The digest list pins only the files that matter."""
    seen = {k: set() for k in WRITES}
    files = sorted((src.root / "home-mixer").rglob("*.rs"))
    need(len(files) > 300, "home-mixer is incomplete")
    for file in files:
        for line in shipped(file.read_text()).splitlines():
            for field in WRITES:
                if re.search(rf"query\.(user_features\.)?{field}\s*([|&]?=)(?!=)", line):
                    seen[field].add((str(file.relative_to(src.root)), line.strip()))
            need(not re.search(r"query\.user_features\s*=(?!=)", line), f"{file.name} replaces user_features")
    need(seen == WRITES, f"query fields are written elsewhere: {seen}")
    server = src.text("home-mixer/server.rs")
    need(server.count("query.in_network_only = true;") == 4, "in-network handlers changed")
    need("let in_network_only = proto_query.in_network_only || "
         "viewer_data.allow_for_you_recommendations == Some(false);" in flat(server), "the opt-out rule changed")
    push = flat(balanced(src.text("home-mixer/sources/push_to_home_source.rs"), "    async fn source("))
    need("in_network_only" not in push and "tweet_id: focal_tweet_id," in push, "the pushed post changed")
    core = flat(balanced(src.text("home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs"), "    fn apply("))
    need("if candidate.author_id == 0 && value.author_id != 0 { candidate.author_id = value.author_id; }" in core,
         "core data overwrites an author")
    thunder = flat(src.text("home-mixer/sources/thunder_source.rs"))
    for text in ("let following_list = &query.user_features.followed_user_ids;",
                 "following_list.iter().map(|&id| id as u64).collect();",
                 "tweet_id: post.post_id as u64, author_id: post.author_id as u64,"):
        need(text in thunder, f"thunder_source.rs no longer has {text}")
    need("Ok(query.cached_posts.clone())" in src.text("home-mixer/sources/cached_posts_source.rs"),
         "CachedPostsSource changed")


# ------------------------------------------------------------------- both sides

STUBS = """
#![allow(dead_code, unused, non_camel_case_types)]
use std::collections::{HashMap, HashSet, HashSet as FxHashSet};
use std::io::BufRead;
pub trait Param { type V; fn read(p: &Params) -> Self::V; }
#[derive(Default)] pub struct Params { on: HashSet<&'static str>, viewers: Vec<u64> }
impl Params { pub fn get<P: Param>(&self, _: P) -> P::V { P::read(self) } }
pub struct AdsOnlyTimelineViewerIds;
impl Param for AdsOnlyTimelineViewerIds { type V = Vec<u64>; fn read(p: &Params) -> Vec<u64> { p.viewers.clone() } }
pub struct Decider(bool);
impl Decider { fn enabled(&self, _: &str) -> bool { self.0 } }
const PHOENIX_MOE_SOURCE_KILL_SWITCH_DECIDER: &str = "";
#[derive(Default, PartialEq, Clone, Copy)] pub enum RequestType { #[default] ForYou, Following }
pub enum RequestContext { PullToRefresh, ManualRefresh, Other }
impl RequestContext { fn parse(s: &str) -> Self { match s {
    "pull" => Self::PullToRefresh, "manual" => Self::ManualRefresh, _ => Self::Other } } }
#[derive(Default)] pub struct UserFeatures { followed_user_ids: Vec<i64> }
#[derive(Default, Clone)] pub struct PostCandidate { author_id: u64, carousel_only: bool }
#[derive(Default)] pub struct ScoredPostsQuery {
    params: Params, decider: Option<Decider>, user_id: u64, in_network_only: bool,
    has_cached_posts: bool, topic_ids: Vec<i64>, request_type: RequestType, is_bottom_request: bool,
    video_carousel_eligible: bool, video_carousel_hidden: bool, user_features: UserFeatures,
    push_to_home_post_id: Option<u64>, request_context: String, served_ids: Vec<u64>,
    served_history: Vec<u8>, who_to_follow_eligible: bool, feed_survey_eligible: bool,
    explicit_engagement_signals: Option<HashMap<u8, Vec<u8>>>,
    implicit_engagement_signals: Option<HashMap<u8, Vec<u8>>>,
}
"""
MAIN = """
fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let v: Vec<i64> = line.split(' ').map(|x| x.parse().unwrap()).collect();
        let b = |i: usize| v[i] != 0;
        let mut q = ScoredPostsQuery::default();
        let names = [NAMES];
        for (i, n) in names.iter().enumerate() { if b(i) { q.params.on.insert(n); } }
        let k = names.len();
        q.user_id = 9;
        q.params.viewers = vec![9];
        q.in_network_only = b(k);
        q.topic_ids = vec![1; v[k + 1] as usize];
        q.request_type = if b(k + 2) { RequestType::ForYou } else { RequestType::Following };
        q.is_bottom_request = b(k + 3);
        q.video_carousel_hidden = b(k + 4);
        if b(k + 5) {
            let lists = HashMap::from([(1u8, if b(k + 6) { vec![1u8] } else { vec![] })]);
            if v[k + 5] == 1 { q.explicit_engagement_signals = Some(lists) } else { q.implicit_engagement_signals = Some(lists) }
        }
        q.decider = match v[k + 7] { 0 => None, x => Some(Decider(x == 2)) };
        let stored = v[k + 8];
        let hidden = v[k + 9];
        q.request_context = ["", "pull", "manual"][v[k + 10] as usize].into();
        q.push_to_home_post_id = if b(k + 11) { Some(700) } else { None };
        q.user_features.followed_user_ids = vec![v[k + 12], v[k + 13]];
        let author = v[k + 14] as u64;
        q.served_ids = vec![100, 101];
        let history = v[k + 15];
        let eligible = b(k + 16);
        let served = ServedHistoryQueryHydrator;
        if served.enable(&q) && history >= 0 {
            served.update(&mut q, ScoredPostsQuery {
                served_ids: (0..history as u64).collect(), video_carousel_eligible: eligible, ..Default::default() });
        }
        q.video_carousel_eligible |= b(k + 17);
        if CachedPostsQueryHydrator.enable(&q) && stored >= 0 {
            let cached_posts: Vec<PostCandidate> = (0..stored + hidden)
                .map(|i| PostCandidate { author_id: 1, carousel_only: i >= stored }).collect();
            CACHE_RULE
            q.has_cached_posts = has_cached_posts;
        }
        let followed = InNetworkCandidateHydrator
            .fetch(&q, &[PostCandidate { author_id: author, carousel_only: false }]).unwrap();
        let gates = [GATES, followed[0]];
        let bits: String = gates.iter().map(|&g| if g { '1' } else { '0' }).collect();
        println!("{} {} {:?}", q.has_cached_posts as u8, bits, q.served_ids);
    }
}
"""


def build_rust(src, out):
    """X's method text inside small types. Only `async` is removed."""
    parts = [STUBS]
    names = [p for _, p, _ in SWITCHES]
    for name in names:
        parts.append(f"pub struct {name};\nimpl Param for {name} {{ type V = bool; "
                     f"fn read(p: &Params) -> bool {{ p.on.contains(\"{name}\") }} }}")
    query = src.text("home-mixer/models/query.rs")
    parts.append("impl ScoredPostsQuery {\n" + "\n".join(
        balanced(query, f"    pub fn {f}(") for f in ("is_topic_request", "is_bulk_topic_request",
                                                     "is_ads_only_timeline")) + "\n}")
    carousel = src.text("home-mixer/util/video_carousel.rs")
    parts.append("mod video_carousel { use super::*;\n" + "\n".join(
        balanced(carousel, f"pub(crate) fn {f}(") for f in ("is_enabled", "is_wanted")) + "\n}")
    parts.append(balanced(src.text("home-mixer/sources/sid_source.rs"), "pub fn sid_source_enabled("))
    parts.append(balanced(src.text("home-mixer/sources/simclusters_source.rs"), "pub(crate) fn has_post_signals("))
    gates = []
    for name in SOURCES + ["scored_posts", "push_to_home"]:
        kind = "Gate_" + name
        body = balanced(src.text(f"home-mixer/sources/{name}_source.rs"), "    fn enable(")
        parts.append(f"pub struct {kind};\nimpl {kind} {{\n{body}\n}}")
        gates.append(f"{kind}.enable(&q)")
    cached = src.text("home-mixer/query_hydrators/cached_posts_query_hydrator.rs")
    parts.append(re.search(r"const MIN_CACHED_POSTS_THRESHOLD: usize = \d+;", cached)[0])
    parts.append(balanced(cached, "fn is_explicit_refresh("))
    parts.append("pub struct CachedPostsQueryHydrator;\nimpl CachedPostsQueryHydrator {\n"
                 + balanced(cached, "    fn enable(") + "\n}")
    rule = re.search(r"let has_cached_posts = cached_posts\b.*?;", cached, re.S)[0]
    served = src.text("home-mixer/query_hydrators/served_history_query_hydrator.rs")
    parts.append("pub struct ServedHistoryQueryHydrator;\nimpl ServedHistoryQueryHydrator {\n"
                 + balanced(served, "    fn enable(") + balanced(served, "    fn update(") + "\n}")
    network = src.text("home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs")
    fetch = balanced(network, "    async fn fetch(").replace("async fn", "fn", 1)
    parts.append("pub struct InNetworkCandidateHydrator;\nimpl InNetworkCandidateHydrator {\n" + fetch + "\n}")
    main = MAIN.replace("NAMES", ", ".join(f'"{n}"' for n in names)).replace("GATES", ", ".join(gates))
    file = out / "gates.rs"
    file.write_text("\n".join(parts) + main.replace("CACHE_RULE", rule))
    run("rustc", "--edition=2024", "-O", "-o", out / "gates", file)
    return out / "gates"


PROBE = """import RequestFlow
open ForYou RequestFlow XFilters
open Retrieval.Pipeline (sourceOrder enabled)

def last (s : String) : String := (s.splitOn ".").getLast!
def before : Cand := { id := 1, author := 0 }
def after : Cand := {
  id := 2, author := 2, text := "x", replyTo := some 2, retweetOf := some 2, retweetUser := some 2
  quoted := some 2, quotedUser := some 2, quotedText := some "x", ancestorTexts := ["x"]
  served := some .phoenix, sources := [.phoenix], inNetwork := some true, ancestors := [2]
  ancestorUsers := [2], conversation := some 2, ancestorVideo := some true, minVideoMs := some 2
  quotedMaxVideoMs := some 2, score := some .nan, visibility := some .drop, dropAncillary := some true
  subscription := some 2, authorBlocksViewer := some true, quotedBlocksViewer := some true
  topics := some [2], rawTopics := some [2], favs := some 2, replies := some 2, reposts := some 2
  quotes := some 2, views := some 2, reports := some 2, notInterested := some 2
  nsfwAuthor := some true, softNsfw := some true, carouselExtra := true, hasVideo := some true
  mediaCount := some 2, openScore := some .nan, aspect := some .nan, mediaId := some 2
  md5 := some ["x"], semanticIds := some [2], brand := some .high, labels := [2] }
def changed (c : Cand) : List String := [#CHANGED#].filterMap id

def bit (b : Bool) : String := if b then "1" else "0"

def answerLine (line : String) (pool : List Cand) : String :=
  let v := (line.splitOn " ").map String.toInt!
  let b i := v.getD i 0 != 0
  let n i := (v.getD i 0).toNat
  let k := #K#
  let s : Settings := #SETTINGS#
  let ctx := ["", "pull", "manual"].getD (n (k + 10)) ""
  let cfg : Config := { settings := fun _ => s, explicitRefresh := (["pull", "manual"].contains ·)
                        carouselOnly := (·.carouselExtra) }
  let q : Entry.Query := { queryOf { viewerId := 9 } .failed with
    inNetworkOnly := b k, topicIds := List.replicate (n (k + 1)) 1
    requestType := if b (k + 2) then .forYou else .following, isBottomRequest := b (k + 3)
    requestContext := ctx, pushToHomePostId := if b (k + 11) then some 700 else none
    servedIds := [100, 101] }
  let stored := v.getD (k + 8) 0
  let a : Answers := {
    carouselHidden := b (k + 4), signals := b (k + 5) && b (k + 6), moeKilled := n (k + 7) == 2
    cached := if stored < 0 then none else
      some (pool.take stored.toNat ++ List.replicate (n (k + 9)) { id := 1, author := 1, carouselExtra := true })
    followed := some [Int64.ofInt (v.getD (k + 12) 0), Int64.ofInt (v.getD (k + 13) 0)]
    servedHistory := if v.getD (k + 15) 0 < 0 then none else some (List.range (n (k + 15)), b (k + 16))
    carouselTapped := b (k + 17) }
  let q := outerQuery cfg a q
  let gates := sourceOrder.map (enabled (flags cfg a q)) ++
    [feedSourceOn cfg q .scoredPosts, feedSourceOn cfg q .pushToHome,
     follows (innerQuery cfg a q) (Int64.ofInt (v.getD (k + 14) 0)).toUInt64]
  s!"{bit (hasCached cfg a q)} {String.join (gates.map bit)} {q.servedIds}"

def main (args : List String) : IO Unit := do
  if args == ["facts"] then
    let s : Settings := {}
    IO.println s!"sources {" ".intercalate (sourceOrder.map fun s => last (reprStr s))}"
    IO.println s!"feed {" ".intercalate (feedSources.map fun s => last (reprStr s))}"
    IO.println s!"hydrators {" ".intercalate (hydratorOrder.map fun s => last (reprStr s))}"
    IO.println s!"sizes {feedSize} {resultSize} {cacheThreshold}"
    IO.println s!"defaults #DEFAULTS#"
    for h in hydratorOrder do
      IO.println s!"writes {last (reprStr h)} {" ".intercalate (changed (write h before after))}"
      IO.println s!"skips {last (reprStr h)} {skipsCached h}"
  else
    let pool := List.replicate 600 { id := 1, author := 1 }
    for line in (← (← IO.getStdin).readToEnd).splitOn "\\n" do
      if line != "" then IO.println (answerLine line pool)
"""

def build_lean(out):
    for module in IMPORTS + ["RequestFlow"]:
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", (ROOT / f"{module}.lean").read_text(), flags=re.S)
        need(module in IMPORTS or not re.search(FORBIDDEN, text), f"forbidden word in {module}.lean")

    def one(module):
        run("lean", "-R", ROOT, "-DwarningAsError=true", "-o", out / f"{module}.olean", ROOT / f"{module}.lean",
            LEAN_PATH=str(out))
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(one, IMPORTS[:3]))
    one("FilterComposition")
    one("RequestFlow")
    fields = sorted({f for fs in FIELDS.values() for f in fs} |
                    {"ancestorTexts", "openScore", "aspect", "mediaId", "md5", "labels"})
    changed = ", ".join(f'if c.{f} = before.{f} then none else some "{f}"' for f in fields)
    direct = [(i, s) for i, (s, _, _) in enumerate(SWITCHES) if "." not in s]
    nested = [(i, s.split(".")[1]) for i, (s, _, _) in enumerate(SWITCHES) if "." in s]
    settings = "{ " + ", ".join(f"{s} := b {i}" for i, s in direct) + ", filters := { " + \
        ", ".join(f"{s} := b {i}" for i, s in nested) + " } }"
    probe = PROBE.replace("#CHANGED#", changed).replace("#K#", str(len(SWITCHES)))
    probe = probe.replace("#SETTINGS#", settings).replace(
        "#DEFAULTS#", " ".join(f"{{s.{s}}}" for s, _, _ in SWITCHES))
    (out / "Probe.lean").write_text(probe)
    with ThreadPoolExecutor(2) as pool:
        audit = pool.submit(run, "lean", "--run", ROOT / "Inventory/Audit.lean", "RequestFlow", *IMPORTS,
                            LEAN_PATH=str(out))
        facts = pool.submit(run, "lean", "--run", out / "Probe.lean", "facts", LEAN_PATH=str(out))
        audit, facts = json.loads(audit.result()), facts.result()
    need(not audit["forbidden"] and not audit["swapped"] and set(audit["axioms"]) <= ALLOWED_AXIOMS,
         f"axioms: {audit['axioms']} {audit['forbidden']} {audit['swapped']}")
    lean = {"writes": {}, "skips": {}}
    for line in facts.splitlines():
        kind, *words = line.split()
        if kind == "writes":
            lean[kind][words[0]] = set(words[1:])
        elif kind == "skips":
            lean[kind][words[0]] = words[1] == "true"
        else:
            lean[kind] = [int(w) for w in words] if kind == "sizes" else words
    # The audit also lists contract fields such as Stages.mid_selects, which are not theorems here.
    written = re.findall(r"^theorem (\S+)", (ROOT / "RequestFlow.lean").read_text(), re.M)
    need({f"ForYou.RequestFlow.{t}" for t in written} <= set(audit["theorems"]), "a theorem is missing")
    return lean, len(written)


def cases():
    rng = random.Random(SEED)
    for _ in range(CASES):
        flags = [int(rng.random() < 0.7) for _ in SWITCHES]
        a, b = rng.sample([1, 2, 3, -5], 2)
        yield " ".join(map(str, flags + [
            int(rng.random() < 0.3), rng.choice([0, 0, 1, 6, 7]), int(rng.random() < 0.8),
            int(rng.random() < 0.2), int(rng.random() < 0.2), rng.choice([0, 1, 2]), int(rng.random() < 0.8),
            rng.choice([0, 1, 1, 2]), rng.choice([-1, 0, 3, 499, 500, 501]), rng.choice([0, 0, 2]),
            rng.choice([0, 1, 2]), rng.randrange(2), a, b, rng.choice([1, 2, 3, 4, 9, -5]),
            rng.choice([-1, 0, 2]), int(rng.random() < 0.8), int(rng.random() < 0.3)]))


def compare(rust, out):
    text = "\n".join(cases()) + "\n"
    with ThreadPoolExecutor(2) as pool:
        theirs = pool.submit(run, rust, stdin=text)
        ours = pool.submit(run, "lean", "--run", out / "Probe.lean", "cases", stdin=text, LEAN_PATH=str(out))
        theirs, ours = theirs.result().splitlines(), ours.result().splitlines()
    need(len(theirs) == len(ours) == CASES, f"{len(theirs)} and {len(ours)} answers")
    for line, x, y in zip(text.splitlines(), theirs, ours):
        need(x == y, f"case {line}\n  Rust {x}\n  Lean {y}")
    columns = list(zip(*(x.split(" ")[0] + x.split(" ")[1] for x in theirs)))
    for name, column in zip(["cache used"] + SOURCES + ["scored_posts", "push_to_home", "followed"], columns, strict=True):
        rare = min(column.count("0"), column.count("1"))
        need(rare >= 20, f"{name} takes one of its values only {rare} times")
    need({x.split(" ", 2)[2] for x in theirs} == {"[100, 101]", "[]", "[0, 1]"}, "served IDs were not varied")


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    src = Source(sys.argv[1])
    check_assignments(src)
    with TemporaryDirectory() as directory:
        out = Path(directory).resolve()
        with ThreadPoolExecutor(1) as pool:
            rust = pool.submit(build_rust, src, out)
            lean, theorems = build_lean(out)
            rust = rust.result()
        check_wiring(src, lean)
        check_writes(src, lean)
        compare(rust, out)
    print(f"ok  RequestFlow.lean: {theorems} theorems, standard axioms only")
    print(f"ok  wiring, defaults, {len(HYDRATORS)} hydrator write sets and cache gates match {len(DIGESTS)} pinned files")
    print(f"ok  no other Home Mixer code sets {', '.join(WRITES)}")
    print(f"ok  X's gates, cache rule, follow rule and served-history update agree on {CASES} random queries")


if __name__ == "__main__":
    main()
