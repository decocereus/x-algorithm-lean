"""Check Delivery.lean, then compare it with the pinned Rust.

usage: python3 -B checks/Delivery.py UPSTREAM_ROOT

Needs lean and rustc on PATH, plus the Python standard library. X's files are
compiled unmodified against small stand-ins for crates that are external or
absent from the release. Everything is built in a private temporary directory.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SEED = 20261222
CHUNKS, CASES = 6, 4200
WORKERS = max(2, min(6, (os.cpu_count() or 2) // 2))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|csimp|opaque|unsafe|partial)\b"

# Compiled into the comparison program, together with X's own module tree.
COMPILED = {
    "candidate-pipeline/candidate_pipeline.rs":
        "f85a47c175c4d12b5e8a88e9222ba6de3198a7535d4f74d4ffcd43951c05c15f",
    "candidate-pipeline/filter.rs":
        "d6b17cc6d4576a3ed5edc907c34ae1a0450417fb743514ce809d30e636139d12",
    "candidate-pipeline/hydrator.rs":
        "5eef7ea22d1c1a48a6818213663dca0d459064a1b3104762cb91b5da76331b2f",
    "candidate-pipeline/lib.rs":
        "d11e110baa53b4e61851f6b2885097e19e08868ce3d8b381d96f8700374810b1",
    "candidate-pipeline/pipeline_summary.rs":
        "0fee190721f3f8dc7e130aa8461527a66583ba389c8cb68e2c5e3a06c23118a9",
    "candidate-pipeline/query_hydrator.rs":
        "c736f9f086ff74d21518c89e1275969a85c9172066c2dd2b8180885a2bd8b8de",
    "candidate-pipeline/scorer.rs":
        "73b338f21634d09cc0247a788ffe96d675e1a385921eb6a8dbcb4961ac17e7a6",
    "candidate-pipeline/selector.rs":
        "a2a19a2f18b9fee5041f95ece674bf38c36ecea4dc8e46027630721fcd5b1b9e",
    "candidate-pipeline/side_effect.rs":
        "8bec5f17504a63ff6a0b411aed0f9f53d0e7284654fc1efb646b9f3346f2f859",
    "candidate-pipeline/source.rs":
        "8647cb0a179b1e2eaae283a8568b55bb51b631eefa71e344ee654169533d02b8",
    "candidate-pipeline/util.rs":
        "8f61c5ea4f3807b8b70e74a022fb36c4037989a9959ddd498ddf32d50a49435f",
    "home-mixer/ads/drops.rs":
        "09f48a85c828ea175cf0dcc82308b6d168b02bae84e40d1cf68ca599089f15e2",
    "home-mixer/ads/following_ad_blender.rs":
        "05fb2171eb10d39d662ed576a9e78c08a6aacac33c87b5c54124eaa5f4c4b988",
    "home-mixer/ads/health_metrics.rs":
        "61346e4c4d22eb9d61a0ccb311ec05747fe0aed2e3e089591279504684d460bb",
    "home-mixer/ads/least_movement_blender.rs":
        "c9a7e79ac78245d4dbf801512c5ae0b7bd48e99e5a8839edf9196ded69424a8e",
    "home-mixer/ads/mod.rs":
        "ac79f88fcd999964db38f86783cc6bbe33e28a711094bf51c3d1096b188ece2f",
    "home-mixer/ads/multi_risk_blender.rs":
        "b51920fdabbcc57cf66d2d0c51f139911d8cc2218a03d83b3c3cef3d6e162b21",
    "home-mixer/ads/neighbours.rs":
        "f910e0644816e465e28c02e1c855bc84c3ed6d919e052ac41a3212e06389e420",
    "home-mixer/ads/partition_organic_blender.rs":
        "c2902942895e9350d5b6c881fed96353e622d1e4fb55311d83622c40fe94ff5f",
    "home-mixer/ads/safe_gap_blender.rs":
        "5ae7c8b8afe5a2bd75df187bce19cf0e905157a5d610d925edc49bbcec683e2d",
    "home-mixer/ads/slot_spread_blender.rs":
        "a8fd839b15027be8eaa4a567519351a573feef9cc84aff0dba02075ad0d14e49",
    "home-mixer/ads/time_gap_blender.rs":
        "19db136b8dc9e640edc78c3e57f459724c04723f4617eb5327db7c4320fe540d",
    "home-mixer/ads/user_load.rs":
        "66ac49bae9f23e7555f4f3537de734e8ee2a0330081b3c98bf31b3182e324c62",
    "home-mixer/ads/util.rs":
        "42c85b271fa78136f99fa7f862fb386b6997fd20433d0cbf7d423bcf641f89a1",
    "home-mixer/filters/ad_adjacent_served_filter.rs":
        "80f4aeebd5c14f440fd139455e7e88576868047342003d0e5315661a31adc40e",
    "home-mixer/filters/dedup_conversation_filter.rs":
        "cadf2a57f9e88b842179184641221672344582089f62afcc7c9f1f28e6fb3d30",
    "home-mixer/filters/invalid_conversation_module_filter.rs":
        "5e6a97cb677f1dde26464fae9c59e67533bccee553b2b2a1c39386c40536f8c5",
    "home-mixer/filters/organic_same_author_ad_filter.rs":
        "7ee5552b7afa59374922fdec9ce31d92055927688e2cab27cdc114df33e23a72",
    "home-mixer/filters/push_to_home_dedup_filter.rs":
        "d1c4b879cd645bfcbfc181578b31fb4eadb753c1c8ba196627e2094b630ac888",
    "home-mixer/filters/video_carousel_filter.rs":
        "28a1ae1337cf7e151d9f663ecc665d24d63f4a6dd6909d636244983dcf108820",
    "home-mixer/frames/catalog.rs":
        "9bf38c52c30027d1c379456b8e2bdc2c090749ec2bce2191756392d163d130c0",
    "home-mixer/frames/mod.rs":
        "2e46964df6226115af314e8cf86da42a77f3f6811cc4e7816a47fc3868703e34",
    "home-mixer/frames/placement.rs":
        "19f872d7cb70bab4b01f9807a92b5616dbd709962aab15cb94e13491818220bd",
    "home-mixer/frames/plan.rs":
        "9ff986e39e56077962c4bcd80afb4c067775aa620eae62490e457b196a0143fd",
    "home-mixer/frames/request.rs":
        "efe0ea558f7dd7de1711ff7ba921a866eb859ead157ad64f3cf2f8d5b667b28e",
    "home-mixer/frames/served.rs":
        "381b0e9826dc4872b7a541b2d366a65cbb0f623e719d1d0c539dd22c8597f303",
    "home-mixer/models/candidate.rs":
        "1bdc70147687dc5a11b91f9cd6a04fda4d75cfbb7e1842f36a396ade43845ed3",
    "home-mixer/params/config.rs":
        "0845ead222edf2608fc3bfe484217ca4641c6a3eddc6e579a32421f5be3259c1",
    "home-mixer/params/mod.rs":
        "67931dbdf90c1636e371c8f1da13e2e454954c88e89135aa287663a9d16a2096",
    "home-mixer/params/param.rs":
        "688e95662af47f9d064b20f89b5afbf74c071396f362a574e128bde84b7b33f0",
    "home-mixer/selectors/blender_selector.rs":
        "24598a805da18b8a44a2ea0ff9679327aa553d728062410696ea30fe5e4abfe5",
    "home-mixer/selectors/following_blender_selector.rs":
        "82554f5dc29839e099a27a46d7dc68dbb96cf55f31436c4b1b387783a6b54957",
    "home-mixer/selectors/mod.rs":
        "dc44fde40aa2a0b0780d845080ff2eeff4271d0ff92010ef9e60b53ef858f039",
    "home-mixer/selectors/passthrough_selector.rs":
        "aa9264fc13b1b8c17b784fc53bf735fa146050144260648363f9e06b2afacb89",
    "home-mixer/selectors/top_k_score_selector.rs":
        "fa94e7289bb2ef56ac6b420dc3f560b914132949e94f5529e14bec4beddfd98a",
    "home-mixer/sources/following_night_owl_source.rs":
        "cb46b763372bfe06174f80d7384893ccb29f5c05c8cc7bed2105b5eac8b50f6b",
    "home-mixer/util/conversation_grouping.rs":
        "0c917f05be3b15429bc1318065e9323751c676927101cf75721f2112f78d7dbf",
    "home-mixer/util/urt/cursors.rs":
        "a88db8c968f4bf37f527f6d0ea3a01cfe908c7198619b67fc84cab1c456a6caf",
    "home-mixer/util/urt/reverse_chron_following/cursors.rs":
        "903dbb1fe5d5f6e9ec2bae42ac43604d6dbb604b4a1124640e171873c5fdb2b7",
    "home-mixer/util/video_carousel.rs":
        "7fd8d07ddee32548c2a5e91c0ebe8d5287d0542daa26101498eb58f7212633da",
}
# Not compiled. `check_source` compares their structure with the model.
READ = {
    "home-mixer/candidate_pipeline/following_candidate_pipeline.rs":
        "9dd5eaaa3024088dd195f0077716b6917e77e19ea959740bb633a2d7ee27622c",
    "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs":
        "50c53370c419cb30892d6d6f2c079afd0c813bbc6976cf896904da2585a8914e",
    "home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs":
        "414fea0e9fbe7ecfa35867490c70ba29f168e81e124fd80d473c8dbee620d288",
    "home-mixer/candidate_pipeline/ranked_following_candidate_pipeline.rs":
        "937315062b699ff4a78b2c0cb2bc7d8967771440f389aaec99a1ba4571617d5d",
    "home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs":
        "259f19202e7396da4ee64f534cb7200712c999a38a67b2f1b9220b34f19c0d46",
    "home-mixer/following_feed_server.rs":
        "ea7363a39cbc73253f1b6f9a476c5f7df1f46cc074e3caee844f6b2135934863",
    "home-mixer/for_you_server.rs":
        "f786f64f84b65de154572b9acb0e30d6916495569082dcddd7f6f6af161285d7",
    "home-mixer/models/query.rs":
        "63511ea0db01670ed6c808f0a52e2b7c60b209050214d9e4f316f9fe52885611",
    "home-mixer/ranked_following_feed_server.rs":
        "512cfce7a55f892df596e20e3264eca42b7ef9178a32dc1f4919012b1940dfda",
    "home-mixer/sources/ads_source.rs":
        "9aef85076868a6587b8dd4f66423803e0e43dc269f8b139783e2007ca13ed22d",
    "home-mixer/sources/reverse_chron_posts_source.rs":
        "74b001887b9fbd61798ce943395af9c65b716efd523738cc35aa345a8390a3f8",
    "home-mixer/sources/scored_posts_source.rs":
        "e3d611f13d520a370210bbe1364e2f44efbbf03a0b481c31c6b74def9c158332",
    "home-mixer/util/heads_card.rs":
        "ae5f9562e919d42929c259a5f4612b96e118e19b02d4c2f5b238aa9e90ccea38",
}

# Stage lists of the published pipelines, in order. An empty list is asserted too.
STAGES = {
    "for_you_candidate_pipeline": {
        "sources": ["ScoredPostsSource", "AdsSource", "WhoToFollowSource", "PromptsSource", "PushToHomeSource",
                    "JetfuelFrameSource", "JetfuelDirectFrameSource", "FeedSurveySource"],
        "hydrators": [], "scorers": [], "post_selection_hydrators": [],
        "filters": ["OrganicSameAuthorAdFilter", "PushToHomeDedupFilter"],
        "post_selection_filters": ["AdAdjacentServedFilter"],
        "selector": "BlenderSelector", "result_size": "params::FOR_YOU_MAX_RESULT_SIZE"},
    "ranked_following_candidate_pipeline": {
        "sources": ["ScoredPostsSource", "AdsSource"],
        "hydrators": [], "scorers": [], "post_selection_hydrators": [],
        "filters": ["OrganicSameAuthorAdFilter"], "post_selection_filters": [],
        "selector": "BlenderSelector", "result_size": "params::RANKED_FOLLOWING_MAX_RESULT_SIZE"},
    "following_candidate_pipeline": {
        "sources": ["ReverseChronPostsSource", "AdsSource", "WhoToFollowSource", "PromptsSource"],
        "hydrators": [], "scorers": [], "post_selection_hydrators": [],
        "filters": ["OrganicSameAuthorAdFilter", "InvalidConversationModuleFilter"], "post_selection_filters": [],
        "selector": "FollowingBlenderSelector", "result_size": "params::FOLLOWING_PIPELINE_RESULT_SIZE"},
    "reverse_chron_posts_pipeline": {
        "sources": ["FollowingNightOwlSource"],
        "hydrators": ["CoreDataCandidateHydrator", "ConversationGapAncestorHydrator", "QuotedPostTextHydrator"],
        "scorers": [],
        "filters": ["FollowingRetweetDeduplicationFilter", "FollowingViewerMutedKeywordFilter", "SelfReplyChainFilter"],
        "post_selection_hydrators": ["FollowingBlockedByHydrator", "VFFollowingCandidateHydrator",
                                     "AdsBrandSafetyVfHydrator", "TweetTypeMetricsHydrator"],
        "post_selection_filters": ["AuthorSocialgraphFilter", "VFFilter", "AncillaryVFFilter"],
        "selector": "PassthroughSelector", "result_size": "FOLLOWING_POST_FETCH_SIZE"},
    "phoenix_candidate_pipeline": {
        "post_selection_filters": ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter",
                                   "VideoCarouselFilter"],
        "selector": "TopKScoreSelector", "result_size": "params::RESULT_SIZE"},
}

# Lean constant, and the Rust constant it copies.
CONSTANTS = {"topK": "TOP_K_CANDIDATES_TO_SELECT", "resultSize": "RESULT_SIZE", "carouselMax": "VIDEO_CAROUSEL_MAX_VIDEOS",
             "carouselMin": "VIDEO_CAROUSEL_MIN_VIDEOS", "maxFrames": "MAX_JETFUEL_FRAMES_PER_RESPONSE",
             "followingAdLimit": "FOLLOWING_MAX_RESULT_SIZE", "pageSize": "FOLLOWING_POST_FETCH_SIZE",
             "forYouSize": "FOR_YOU_MAX_RESULT_SIZE", "rankedFollowingSize": "RANKED_FOLLOWING_MAX_RESULT_SIZE",
             "followingSize": "FOLLOWING_PIPELINE_RESULT_SIZE"}

# Single rule changes. The comparison must notice each one.
CHANGES = [
    ("candidate-pipeline/candidate_pipeline.rs", "results.sort_unstable_by_key(|(i, _, _)| *i)",
     "()"),
    ("candidate-pipeline/candidate_pipeline.rs", "non_selected_candidates.extend(truncated_candidates)",
     "drop(truncated_candidates)"),
    ("candidate-pipeline/scorer.rs", "scored.len() == expected_len",
     "true"),
    ("candidate-pipeline/hydrator.rs", "hydrated.len() == expected",
     "true"),
    ("home-mixer/selectors/top_k_score_selector.rs", "candidate.score.unwrap_or(f64::NEG_INFINITY)",
     "candidate.score.unwrap_or(0.0)"),
    ("home-mixer/selectors/blender_selector.rs", "(slot + already_inserted)",
     "slot"),
    ("home-mixer/selectors/blender_selector.rs", "video_carousel.filter(|_| wtf_modules.is_empty())",
     "video_carousel"),
    ("home-mixer/selectors/following_blender_selector.rs", "input_post_count > FOLLOWING_WHO_TO_FOLLOW_MIN_POSTS",
     "input_post_count >= FOLLOWING_WHO_TO_FOLLOW_MIN_POSTS"),
    ("home-mixer/ads/util.rs", "requested >= MIN_REQUESTED_GAP",
     "true"),
    ("home-mixer/ads/util.rs", "score >= 1.0",
     "score > 1.0"),
    ("home-mixer/ads/util.rs", "post.quoted_user_id",
     "0"),
    ("home-mixer/ads/neighbours.rs", "(posts - 2) / spacing",
     "(posts - 1) / spacing"),
    ("home-mixer/ads/neighbours.rs", "truncate_recording_drops(&mut items, result_size, drops)",
     "truncate_recording_drops(&mut items, result_size + 1, drops)"),
    ("home-mixer/ads/slot_spread_blender.rs", "k >= slots - remainder",
     "k < remainder"),
    ("home-mixer/ads/slot_spread_blender.rs", "safe_free + low_free < 2",
     "safe_free < 2"),
    ("home-mixer/ads/user_load.rs", "kept.max(planned.min(1))",
     "kept"),
    ("home-mixer/ads/partition_organic_blender.rs", "safe_count / 2",
     "safe_count / 3"),
    ("home-mixer/ads/multi_risk_blender.rs", "medium_count / 2",
     "medium_count / 3"),
    ("home-mixer/ads/safe_gap_blender.rs", "ideal - below <= above - ideal",
     "ideal - below < above - ideal"),
    ("home-mixer/ads/time_gap_blender.rs", "self.t_sec * spacing.requested as f64",
     "self.t_sec * spacing.min as f64"),
    ("home-mixer/ads/following_ad_blender.rs", "b.ancestors.contains(&a.tweet_id)",
     "false"),
    ("home-mixer/ads/following_ad_blender.rs", "first.clamp(1, spacing)",
     "first.max(1)"),
    ("home-mixer/ads/least_movement_blender.rs", "matches!(fit, Fit::Compatible)",
     "true"),
    ("home-mixer/ads/least_movement_blender.rs", "Layout::new(n, spacing, compatible)",
     "Layout::new(n, 1, compatible)"),
    ("home-mixer/frames/plan.rs", "(*slot, frame.occurrence)",
     "(*slot, 0)"),
    ("home-mixer/frames/placement.rs", "slot <= feed_len",
     "slot < feed_len"),
    ("home-mixer/filters/organic_same_author_ad_filter.rs", "[post.author_id, post.retweeted_user_id]",
     "[post.author_id, 0]"),
    ("home-mixer/filters/push_to_home_dedup_filter.rs", "post.retweeted_tweet_id != push_to_home_id",
     "true"),
    ("home-mixer/filters/ad_adjacent_served_filter.rs", "right.into_iter().chain(left).collect()",
     "left.into_iter().chain(right).collect()"),
    ("home-mixer/filters/dedup_conversation_filter.rs", "score > *best_score",
     "score >= *best_score"),
    ("home-mixer/filters/video_carousel_filter.rs", "!drop_high_risk && !drop_medium_risk",
     "true"),
    ("home-mixer/util/video_carousel.rs", "videos.len() < VIDEO_CAROUSEL_MIN_VIDEOS",
     "videos.is_empty()"),
    ("home-mixer/util/video_carousel.rs", "post.video_media_id == Some(id)",
     "false"),
    ("home-mixer/util/conversation_grouping.rs", "(*focal).max(post.tweet_id)",
     "(*focal).min(post.tweet_id)"),
    ("home-mixer/util/urt/reverse_chron_following/cursors.rs", "pagination_meta.response_truncated && has_post",
     "has_post"),
    ("home-mixer/util/urt/cursors.rs", "top_sort_index + TOP_CURSOR_OFFSET",
     "top_sort_index"),
    ("home-mixer/sources/following_night_owl_source.rs", "posts.sort_by_key(|b| std::cmp::Reverse(b.tweet_id))",
     "posts.sort_by_key(|b| b.tweet_id)"),
]
LEAST = "home-mixer/ads/least_movement_blender.rs"

# --- Stand-ins. `macros` boxes async functions, `stubs` replaces external crates,
# --- `pipeline` re-exports X's engine crate and `main` reads cases and calls X's code.

MACROS = r'''extern crate proc_macro;
use proc_macro::{Delimiter, Group, TokenStream, TokenTree as T};
#[proc_macro_attribute] pub fn receive_stats(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute] pub fn instrument(_: TokenStream, item: TokenStream) -> TokenStream { item }

// `async fn f(&self, x: &X) -> R { b }` becomes a method returning a boxed future, as the async-trait crate does.
#[proc_macro_attribute] pub fn async_trait(_: TokenStream, item: TokenStream) -> TokenStream {
    let mut v: Vec<T> = item.into_iter().collect();
    if let Some(T::Group(g)) = v.pop() { v.push(T::Group(Group::new(Delimiter::Brace, methods(g.stream())))); }
    v.into_iter().collect()
}
fn is(t: Option<&T>, s: &str) -> bool { t.is_some_and(|t| t.to_string() == s) }
fn parse(s: &str) -> TokenStream { s.parse().unwrap() }
fn methods(s: TokenStream) -> TokenStream {
    let v: Vec<T> = s.into_iter().collect(); let mut out = TokenStream::new(); let mut i = 0;
    while i < v.len() {
        if !(is(v.get(i), "async") && is(v.get(i + 1), "fn")) { out.extend([v[i].clone()]); i += 1; continue; }
        out.extend([v[i + 1].clone(), v[i + 2].clone()]); i += 3; out.extend(parse("<'at>"));
        let T::Group(args) = &v[i] else { panic!("generic async method") };
        out.extend([T::Group(Group::new(Delimiter::Parenthesis, borrow(args.stream())))]); i += 1;
        let mut ret = TokenStream::new();
        if is(v.get(i), "-") { i += 2; while !is(v.get(i), ";") && !matches!(&v[i], T::Group(g) if g.delimiter() == Delimiter::Brace) { ret.extend([v[i].clone()]); i += 1; } }
        else { ret = parse("()"); }
        out.extend(parse(&format!("-> ::std::pin::Pin<Box<dyn ::std::future::Future<Output = {ret}> + Send + 'at>>")));
        match &v[i] {
            T::Group(g) => { let mut b = parse("async move"); b.extend([T::Group(g.clone())]); let mut c = parse("Box::pin");
                c.extend([T::Group(Group::new(Delimiter::Parenthesis, b))]); out.extend([T::Group(Group::new(Delimiter::Brace, c))]); }
            semi => out.extend([semi.clone()]) }
        i += 1;
    }
    out
}
fn borrow(s: TokenStream) -> TokenStream {
    let mut out = TokenStream::new();
    for t in s { match t {
        T::Group(g) => out.extend([T::Group(Group::new(g.delimiter(), borrow(g.stream())))]),
        T::Punct(p) if p.as_char() == '&' => { out.extend([T::Punct(p)]); out.extend(parse("'at")) }
        t => out.extend([t]) } }
    out
}
#[proc_macro_derive(IntoStaticStr)] pub fn into_static_str(item: TokenStream) -> TokenStream {
    let v: Vec<T> = item.into_iter().collect(); let n = v.iter().position(|t| t.to_string() == "enum").unwrap() + 1;
    let T::Group(g) = v.last().unwrap() else { panic!() };
    let arms: String = g.stream().into_iter().filter_map(|t| match t { T::Ident(i) => Some(format!("{0}::{i} => \"{i}\",", v[n])), _ => None }).collect();
    parse(&format!("impl From<{0}> for &'static str {{ fn from(x: {0}) -> &'static str {{ match x {{ {arms} }} }} }}", v[n]))
}
'''

STUBS = r'''#![allow(dead_code, async_fn_in_trait)]
// Data types and inert services. No delivery rule lives here.
pub use macros::{async_trait, instrument, receive_stats, IntoStaticStr};

// xai_home_mixer_proto
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum BrandSafetyVerdict { #[default] Unspecified = 0, Safe = 1, LowRisk = 2, MediumRisk = 3, HighRisk = 4 }
impl From<BrandSafetyVerdict> for i32 { fn from(x: BrandSafetyVerdict) -> i32 { x as i32 } }
impl BrandSafetyVerdict { pub fn as_str_name(&self) -> &'static str { "" } }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ServedType { #[default] Undefined = 0, ForYouPhoenixRetrievalPopularVideo = 1, ForYouPhoenixRetrievalMoe = 2, FollowingInNetwork = 3 }

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ScoredPost {
    pub tweet_id: u64, pub author_id: u64, pub retweeted_tweet_id: u64, pub retweeted_user_id: u64,
    pub quoted_user_id: u64, pub in_reply_to_tweet_id: u64, pub ancestors: Vec<u64>,
    pub ancestor_users: Vec<u64>, pub score: f32, pub brand_safety_verdict: i32,
    pub sfa_score: Option<f32>, pub predicted_dwell_sec: Option<f32>, pub tweet_text: String,
}
impl ScoredPost {
    pub fn brand_safety_verdict(&self) -> BrandSafetyVerdict {
        match self.brand_safety_verdict { 1 => BrandSafetyVerdict::Safe, 2 => BrandSafetyVerdict::LowRisk,
            3 => BrandSafetyVerdict::MediumRisk, 4 => BrandSafetyVerdict::HighRisk, _ => BrandSafetyVerdict::Unspecified }
    }
}
#[derive(Clone, Debug, Default, PartialEq)] pub struct WhoToFollowModule { pub id: u64 }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Prompt { pub id: u64 }
#[derive(Clone, Debug, Default, PartialEq)] pub struct PushToHomePost { pub id: u64 }
#[derive(Clone, Debug, Default, PartialEq)] pub struct FeedSurvey { pub id: u64 }
#[derive(Clone, Debug, Default, PartialEq)] pub struct VideoCarouselModule { pub ids: Vec<u64> }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Frame { pub payload: String, pub height: i32, pub is_dismissible: bool, pub placement_id: i64,
    pub route: String, pub occurrence: u32, pub fetch_route: String }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FeedItem { pub position: i32, pub item: Option<feed_item::Item> }
pub mod feed_item {
    #[derive(Clone, Debug, PartialEq)]
    pub enum Item { Post(super::ScoredPost), Ad(super::AdIndexInfo), WhoToFollow(super::WhoToFollowModule),
        Prompt(super::Prompt), PushToHome(super::PushToHomePost), Frame(super::Frame),
        FeedSurvey(super::FeedSurvey), VideoCarousel(super::VideoCarouselModule) }
}

// xai_recsys_proto
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BrandSafetyRiskLevel { #[default] BsrUnknown = 0, BsrLow = 1, BsrIas = 2, BsrNormal = 3, BsrHigh = 4 }
impl From<BrandSafetyRiskLevel> for i32 { fn from(x: BrandSafetyRiskLevel) -> i32 { x as i32 } }
impl BrandSafetyRiskLevel { pub fn as_str_name(&self) -> &'static str { "" } }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct AdAdjacencyControl { pub brand_safety_risk: i32, pub handles: Vec<i64>, pub keywords: Vec<String> }
impl AdAdjacencyControl { pub fn brand_safety_risk(&self) -> BrandSafetyRiskLevel {
    use BrandSafetyRiskLevel::*; match self.brand_safety_risk { 1 => BsrLow, 2 => BsrIas, 3 => BsrNormal, 4 => BsrHigh, _ => BsrUnknown } } }
#[derive(Clone, Debug, Default, PartialEq)]
pub struct AdIndexInfo { pub account_id: i64, pub line_item_id: i64, pub campaign_id: i64, pub line_item_objective: i32,
    pub insert_position: i32, pub ad_adjacency_control: Option<AdAdjacencyControl>, pub post_id: i64,
    pub impression_id: i64, pub funnel_traced: bool, pub author_id: i64 }

// xai_ads_injection_proto
pub mod ads_injected_timeline {
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub enum AdDropReason { #[default] Unknown = 0, TooFewPosts = 1, SpacingCap = 2, NoEligibleNeighbours = 3,
        LowRiskNeighbour = 4, ExcludedHandle = 5, ExcludedKeyword = 6, Truncated = 7, ServedNeighbour = 8 }
    impl From<AdDropReason> for i32 { fn from(x: AdDropReason) -> i32 { x as i32 } }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct DroppedAd { pub tweet_id: u64, pub impression_id: u64, pub drop_reason: i32,
        pub ad_info: Option<super::AdIndexInfo>, pub blocking_tweet_id: u64, pub matched_user_id: u64, pub matched_keyword: String }
    impl DroppedAd { pub fn drop_reason(&self) -> AdDropReason { use AdDropReason::*;
        [Unknown, TooFewPosts, SpacingCap, NoEligibleNeighbours, LowRiskNeighbour, ExcludedHandle, ExcludedKeyword, Truncated, ServedNeighbour][self.drop_reason as usize] } }
}

// xai_post_text: whitespace words, so a one-word keyword matches exactly the posts that hold it
#[derive(Clone, Debug, Default)] pub struct TokenSequence(Vec<String>);
impl TokenSequence {
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn token(&self, i: usize) -> &str { &self.0[i] }
    pub fn token_matches(a: &str, b: &str) -> bool { a == b }
    pub fn contains_keyword_sequence(&self, k: &TokenSequence) -> bool {
        !k.is_empty() && self.0.windows(k.len()).any(|w| w == &k.0[..]) }
}
pub struct TweetTokenizer;
impl TweetTokenizer { pub fn new() -> Self { Self }
    pub fn tokenize(&self, s: &str) -> TokenSequence { TokenSequence(s.split_whitespace().map(String::from).collect()) } }

// xai_stats_receiver
pub enum HistogramBuckets { Bucket0To50 }
pub struct Receiver;
impl Receiver {
    pub fn incr(&self, _: &str, _: &[(&str, &str)], _: u64) {}
    pub fn observe(&self, _: &str, _: &[(&str, &str)], _: f64, _: HistogramBuckets) {}
    pub fn observe_vm(&self, _: &str, _: &[(&str, &str)], _: f64) {}
}
pub fn with_scoped_metric_labels<F>(_: Vec<(String, String)>, f: F) -> F { f }
pub fn global_stats_receiver() -> Option<&'static Receiver> { None }

// rustc_hash
#[derive(Clone, Copy, Debug, Default)] pub struct FxBuildHasher;
impl std::hash::BuildHasher for FxBuildHasher { type Hasher = std::hash::DefaultHasher;
    fn build_hasher(&self) -> Self::Hasher { std::hash::DefaultHasher::new() } }
pub type FxHashMap<K, V> = std::collections::HashMap<K, V, FxBuildHasher>;

// xai_core_entities
pub mod entities { #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum SubscriptionLevel { Basic, Premium, PremiumPlus } }

// xai_feature_switches
pub trait Param { type V: Clone + Send + Sync + 'static; fn default() -> Self::V; }
#[derive(Clone, Default)]
pub struct Params(std::collections::HashMap<std::any::TypeId, std::sync::Arc<dyn std::any::Any + Send + Sync>>);
impl std::fmt::Debug for Params { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Params") } }
impl Params {
    pub fn get<P: Param + 'static>(&self, _: P) -> P::V {
        self.0.get(&std::any::TypeId::of::<P>()).and_then(|v| v.downcast_ref::<P::V>()).cloned().unwrap_or_else(P::default) }
    pub fn set<P: Param + 'static>(&mut self, _: P, v: P::V) { self.0.insert(std::any::TypeId::of::<P>(), std::sync::Arc::new(v)); }
}
#[macro_export] macro_rules! param {
    ($n:ident, String, $k:literal, $d:expr) => { #[derive(Clone, Copy)] pub struct $n;
        impl xai_feature_switches::Param for $n { type V = String; fn default() -> String { String::from($d) } } };
    ($n:ident, $t:ty, $k:literal, $d:expr) => { #[derive(Clone, Copy)] pub struct $n;
        impl xai_feature_switches::Param for $n { type V = $t; fn default() -> $t { $d } } };
}

// xai_decider, tracing, xai_x_thrift, xai_safety_label_store, xai_value_model
pub struct Decider;
#[derive(Clone, Copy)] pub struct Level; impl Level { pub const DEBUG: Level = Level; pub const INFO: Level = Level; }
#[macro_export] macro_rules! warn { ($($t:tt)*) => {{ }}; }
pub mod field { pub struct Empty; }
#[macro_export] macro_rules! info { ($($t:tt)*) => {{ }}; }
#[macro_export] macro_rules! error { ($($t:tt)*) => {{ }}; }
pub trait Instrument: Sized { fn instrument(self, _: Span) -> Self { self } } impl<F: std::future::Future> Instrument for F {}
pub struct Span; impl Span { pub fn current() -> Span { Span } pub fn record<T>(&self, _: &str, _: T) {} }
pub mod served_history {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum EntityIdType { ENTRY_POINT_PIVOT, OTHER }
    #[derive(Clone, Debug)] pub struct Ids { pub impression_id: Option<String> }
    #[derive(Clone, Debug)] pub struct Entry { pub entity_type: EntityIdType, pub item_ids: Option<Vec<Ids>> }
    #[derive(Clone, Debug)] pub struct ServedHistory { pub entries: Vec<Entry> }
}
pub mod tweet_safety_label { #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct SafetyLabelType(pub i32); }
pub mod types { use super::tweet_safety_label::SafetyLabelType;
    pub struct Meta { pub ident: &'static str, pub label_type: SafetyLabelType }
    pub fn safety_label_metas() -> &'static [Meta] { &[Meta { ident: "l0", label_type: SafetyLabelType(0) },
        Meta { ident: "l1", label_type: SafetyLabelType(1) }, Meta { ident: "l2", label_type: SafetyLabelType(2) }] } }
pub const VALUE_MODEL_MULTIPLICATIVE: u32 = 0;
#[derive(Clone, Debug, Default)] pub struct ValueModelWeights { pub cont_dwell_time: f64, pub video_continuation: f64 }
impl ValueModelWeights { pub fn set_multiplicative(&mut self, _: u32, _: f64, _: f64, _: f64) {} }

// xai_urt_thrift
pub mod operation {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct CursorType(pub i32);
    impl CursorType { pub const TOP: Self = Self(1); pub const BOTTOM: Self = Self(2); pub const GAP: Self = Self(3); }
    #[derive(Clone, Debug)] pub struct TimelineCursor { pub value: String, pub cursor_type: CursorType, pub display_treatment: Option<()>,
        pub stop_on_empty_response: Option<bool>, pub cursor_info: Option<()>, pub url: Option<String> }
    #[derive(Clone, Debug)] pub enum TimelineOperation { Cursor(TimelineCursor) }
}
pub mod cursor {
    #[derive(Clone, Debug)] pub struct UrtOrderedCursor { pub initial_sort_index: i64, pub id: Option<i64>,
        pub cursor_type: Option<super::operation::CursorType>, pub gap_boundary_id: Option<i64> }
    impl UrtOrderedCursor { pub fn new(i: i64, id: Option<i64>, t: Option<super::operation::CursorType>, g: impl Into<Option<i64>>) -> Self {
        Self { initial_sort_index: i, id, cursor_type: t, gap_boundary_id: g.into() } } }
    pub enum RequestCursor { UrtOrderedCursor(UrtOrderedCursor) }
}
pub mod entry {
    #[derive(Clone, Debug)] pub enum TimelineEntryContent { Operation(super::operation::TimelineOperation) }
    #[derive(Clone, Debug)] pub struct TimelineEntry { pub entry_id: String, pub sort_index: i64, pub content: TimelineEntryContent, pub expiry_time: Option<i64> }
}
pub fn cursor_to_string(c: &cursor::RequestCursor) -> Result<String, String> { let cursor::RequestCursor::UrtOrderedCursor(c) = c;
    let n = |x: Option<i64>| x.map_or("-".to_string(), |x| x.to_string());
    Ok(format!("{},{},{},{}", c.initial_sort_index, n(c.id), c.cursor_type.map_or(0, |t| t.0), n(c.gap_boundary_id))) }

// night_owl_proto, bytes, tonic
#[derive(Clone, Debug, Default)] pub struct Bytes(pub String);
impl From<String> for Bytes { fn from(s: String) -> Self { Bytes(s) } }
#[derive(Clone, Debug, Default)] pub struct FromSize { pub from: u32, pub size: u32 }
#[derive(Clone, Debug, Default)] pub struct FreshSince { pub size: u32, pub cursor: Bytes }
#[derive(Clone, Debug, Default)] pub struct SearchAfter { pub size: u32, pub cursor: Bytes, pub other: () }
pub mod pagination { #[derive(Clone, Debug)] pub enum Kind { FromSize(super::FromSize), FreshSince(super::FreshSince), SearchAfter(super::SearchAfter) } }
#[derive(Clone, Debug, Default)] pub struct Pagination { pub kind: Option<pagination::Kind> }
#[derive(Clone, Copy)] pub enum SearchTarget { Realtime = 1 }
#[derive(Clone, Debug, Default)] pub struct RecencyRanking { pub field: String }
pub mod ranking { #[derive(Clone, Debug)] pub enum Kind { Recency(super::RecencyRanking) } }
#[derive(Clone, Debug, Default)] pub struct Ranking { pub kind: Option<ranking::Kind> }
#[derive(Clone, Debug, Default)] pub struct Collector { pub timeout_ms: u32, pub track_total_hits: bool, pub explain: bool, pub profile: bool, pub other: () }
#[derive(Clone, Debug, Default)] pub struct SearchRequest { pub old_query: String, pub target: i32, pub pagination: Option<Pagination>,
    pub ranking: Option<Ranking>, pub collector: Option<Collector>, pub return_full_source: bool, pub include_debug: bool,
    pub enable_archive: bool, pub from_user_ids: Vec<i64>, pub reply_to_user_ids: Vec<i64>, pub other: () }
#[derive(Clone, Debug, Default)] pub struct Doc { pub author_id: Option<i64>, pub in_reply_to_status_id: Option<i64>, pub retweet_of_status_id: Option<i64>,
    pub retweeted_user_id: Option<i64>, pub quoted_tweet_id: Option<i64>, pub quoted_user_id: Option<i64>, pub conversation_id: Option<i64>, pub text: Option<String> }
#[derive(Clone, Debug, Default)] pub struct SearchHit { pub doc_id: u64, pub doc: Option<Doc> }
#[derive(Clone, Debug, Default)] pub struct SearchResponse { pub hits: Vec<SearchHit> }

// futures, tokio, xai_x_rpc: one thread, polled in the least helpful order
use std::{cell::RefCell, future::{poll_fn, Future}, panic::{catch_unwind, AssertUnwindSafe}, pin::Pin, task::{Context, Poll, Waker}};
pub mod future { pub use super::join_all; }
pub struct JoinAll<F: Future>(Vec<(Pin<Box<F>>, Option<F::Output>)>);
impl<F: Future> Unpin for JoinAll<F> {}
impl<F: Future> Future for JoinAll<F> { type Output = Vec<F::Output>;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context) -> Poll<Self::Output> { let mut done = true;
        for (f, r) in self.0.iter_mut().rev() { if r.is_none() { match f.as_mut().poll(cx) { Poll::Ready(x) => *r = Some(x), Poll::Pending => done = false } } }
        if done { Poll::Ready(std::mem::take(&mut self.0).into_iter().map(|x| x.1.unwrap()).collect()) } else { Poll::Pending } } }
pub fn join_all<I: IntoIterator<Item: Future>>(i: I) -> JoinAll<I::Item> { JoinAll(i.into_iter().map(|f| (Box::pin(f), None)).collect()) }
pub fn block_on<T>(f: impl Future<Output = T>) -> T { let mut f = std::pin::pin!(f);
    loop { if let Poll::Ready(x) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { return x; } } }
pub fn spawn<F: Future<Output: Send> + Send + 'static>(f: F) { block_on(f); }
pub mod task { pub use super::JoinSet; }
pub struct JoinError(Box<dyn std::any::Any + Send>);
impl JoinError { pub fn is_panic(&self) -> bool { true } pub fn into_panic(self) -> Box<dyn std::any::Any + Send> { self.0 } }
pub struct JoinSet<T>(Vec<Pin<Box<dyn Future<Output = T> + Send>>>);
impl<T: Send + 'static> JoinSet<T> { pub fn new() -> Self { Self(vec![]) }
    pub fn spawn(&mut self, f: impl Future<Output = T> + Send + 'static) { self.0.push(Box::pin(f)); }
    pub async fn join_next(&mut self) -> Option<Result<T, JoinError>> { poll_fn(|cx| { if self.0.is_empty() { return Poll::Ready(None); }
        for i in (0..self.0.len()).rev() { match catch_unwind(AssertUnwindSafe(|| self.0[i].as_mut().poll(cx))) {
            Ok(Poll::Pending) => {} Ok(Poll::Ready(x)) => { drop(self.0.remove(i)); return Poll::Ready(Some(Ok(x))); }
            Err(e) => { drop(self.0.remove(i)); return Poll::Ready(Some(Err(JoinError(e)))); } } }
        Poll::Pending }).await } }
pub struct LocalKey<T: 'static>(pub &'static std::thread::LocalKey<RefCell<Option<T>>>);
impl<T> LocalKey<T> {
    pub fn try_with<R>(&'static self, f: impl FnOnce(&T) -> R) -> Result<R, ()> { self.0.with(|c| c.borrow().as_ref().map(f).ok_or(())) }
    pub fn with<R>(&'static self, f: impl FnOnce(&T) -> R) -> R { self.try_with(f).unwrap() }
    pub async fn scope<F: Future>(&'static self, value: T, f: F) -> F::Output { let mut f = Box::pin(f); let mut slot = Some(value);
        poll_fn(move |cx| { let outer = self.0.with(|c| c.replace(slot.take())); let r = f.as_mut().poll(cx);
            slot = self.0.with(|c| c.replace(outer)); r }).await } }
#[macro_export] macro_rules! task_local { ($(#[$m:meta])* static $n:ident: $t:ty;) => {
    static $n: tokio::LocalKey<$t> = { std::thread_local! { static CELL: std::cell::RefCell<Option<$t>> = const { std::cell::RefCell::new(None) }; } tokio::LocalKey(&CELL) }; }; }
pub fn current_deadline() -> Option<std::time::Instant> { None }
#[derive(Clone, Copy)] pub struct CallContext { pub deadline: Option<std::time::Instant> }
impl CallContext { pub fn scope<F>(self, f: F) -> F { f } }
// Used only by the binary that switches single rules.
pub fn changed(rule: usize) -> bool { static ON: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("CHANGE").ok().map(|x| x.parse().unwrap())) == Some(rule) }
'''

PIPELINE = r'''#![allow(unused)]
// X's whole candidate-pipeline crate, plus two helpers whose module is not in the release.
pub use engine::*;
pub mod component_library { pub mod utils {
    pub fn current_time_to_id() -> i64 { 1_000_000 }
    pub fn time_from_id(id: u64) -> std::time::SystemTime { std::time::UNIX_EPOCH + std::time::Duration::from_millis(id) }
    pub mod client_utils { #[derive(Debug)] pub enum RequestContext { PullToRefresh, Launch, Signup, ForegroundTruncate, Gap, Other }
        impl RequestContext { pub fn parse(_: &str) -> Self { Self::Other } } } } }
'''

MAIN = r'''#![allow(dead_code, unused, async_fn_in_trait)]
#[path = "@U@/home-mixer/ads/mod.rs"] mod ads;
#[path = "@U@/home-mixer/frames/mod.rs"] mod frames;
#[path = "@U@/home-mixer/params/mod.rs"] mod params;
#[path = "@U@/home-mixer/selectors/mod.rs"] mod selectors;
mod util {
    #[path = "@U@/home-mixer/util/conversation_grouping.rs"] pub mod conversation_grouping;
    #[path = "@U@/home-mixer/util/video_carousel.rs"] pub mod video_carousel;
    pub mod video_carousel_ctr_model { #[derive(Debug)] pub struct CtrModel;
        impl CtrModel { pub fn score(&self, a: f64, _: Option<&[f32]>) -> f64 { a } } }
    #[path = "@U@/home-mixer/util/urt/cursors.rs"] mod page_cursors;
    #[path = "@U@/home-mixer/util/urt/reverse_chron_following/cursors.rs"] mod following_cursors;
    pub use xai_urt_thrift::entry::{TimelineEntry, TimelineEntryContent}; use xai_urt_thrift::operation::*;
    fn value(e: &TimelineEntry) -> String { let TimelineEntryContent::Operation(TimelineOperation::Cursor(c)) = &e.content; format!("{}:{}", e.sort_index, c.value) }
    fn entry(i: i64) -> TimelineEntry { TimelineEntry { entry_id: String::new(), sort_index: i, expiry_time: None,
        content: TimelineEntryContent::Operation(TimelineOperation::Cursor(TimelineCursor { value: String::new(), cursor_type: CursorType::TOP,
            display_treatment: None, stop_on_empty_response: None, cursor_info: None, url: None })) } }
    pub fn pages(n: usize, ids: &[u64], cursor: Option<&xai_urt_thrift::cursor::UrtOrderedCursor>, meta: &crate::models::query::FollowingPaginationMeta) -> [String; 2] {
        let items: Vec<_> = ids.iter().map(|&tweet_id| xai_home_mixer_proto::FeedItem { position: 0, item: Some(xai_home_mixer_proto::feed_item::Item::Post(
            xai_home_mixer_proto::ScoredPost { tweet_id, ..Default::default() })) }).collect();
        let (top, bottom) = (ids.first().map(|&i| i as i64), ids.last().map(|&i| i as i64));
        let first = page_cursors::initial_sort_index(cursor);
        let entries: Vec<_> = (0..n).map(|i| entry(first - i as i64)).collect();
        let (a, b) = page_cursors::build_cursors(&entries, first, top, bottom);
        let first = following_cursors::initial_sort_index(cursor);
        let (c, d) = following_cursors::build_cursors(&entries, first, top, bottom, cursor, &items, meta);
        [format!("{} {}", value(&a), value(&b)), format!("{} {}", value(&c), value(&d))]
    }
}
mod filters {
    #[path = "@U@/home-mixer/filters/ad_adjacent_served_filter.rs"] pub mod served;
    #[path = "@U@/home-mixer/filters/organic_same_author_ad_filter.rs"] pub mod author;
    #[path = "@U@/home-mixer/filters/push_to_home_dedup_filter.rs"] pub mod push;
    #[path = "@U@/home-mixer/filters/invalid_conversation_module_filter.rs"] pub mod module;
    #[path = "@U@/home-mixer/filters/dedup_conversation_filter.rs"] pub mod dedup;
    #[path = "@U@/home-mixer/filters/video_carousel_filter.rs"] pub mod carousel;
}
mod scorers { pub mod value_model { use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery}; use xai_value_model::ValueModelWeights;
    pub fn weights_for(_: &ScoredPostsQuery) -> ValueModelWeights { Default::default() }
    pub fn weighted_score(_: &ScoredPostsQuery, _: &ValueModelWeights, _: &PostCandidate) -> f64 { 0.0 } } }
mod sources { pub mod sid_source { pub fn sid_source_enabled(q: &crate::models::query::ScoredPostsQuery) -> bool { q.sid } }
    #[path = "@U@/home-mixer/sources/following_night_owl_source.rs"] pub mod following_night_owl_source; }
mod clients { pub mod night_owl_client { use night_owl_proto::*; pub const REQUEST_TIMEOUT_MS: u64 = 0;
    pub trait NightOwlClient: Send + Sync { fn search(&self, r: SearchRequest, t: u64) -> std::future::Ready<Result<SearchResponse, String>>; } } }
mod models {
    pub mod brand_safety { pub use xai_home_mixer_proto::BrandSafetyVerdict; }
    pub mod candidate {
        use super::brand_safety::BrandSafetyVerdict; use xai_home_mixer_proto::ServedType;
        #[derive(Clone, Debug, Default)] pub struct RetrievalSource { pub served_type: ServedType }
        impl RetrievalSource { pub fn from_served_type(served_type: ServedType) -> Self { Self { served_type } } }
        #[derive(Clone, Debug, Default)] pub struct PhoenixScores { pub video_open_score: Option<f64>, pub home_video_continuation_secs: Option<f64>, pub not_interested_score: Option<f64> }
        #[derive(Clone, Debug, Default)] pub struct ImmersiveScores { pub vqv_score: Option<f64>, pub dwell_time: Option<f64> }
        #[derive(Clone, Debug)] pub struct SafetyLabel { pub label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType }
        #[derive(Clone, Debug, Default)] pub struct PostCandidate {
            pub tweet_id: u64, pub author_id: u64, pub score: Option<f64>, pub weighted_score: Option<f64>, pub carousel_only: bool, pub video_carousel_extra: bool,
            pub retrieval_sources: Vec<RetrievalSource>, pub has_video: Option<bool>, pub media_count: Option<u32>, pub in_reply_to_tweet_id: Option<u64>,
            pub phoenix_scores: PhoenixScores, pub immersive_scores: Option<ImmersiveScores>, pub video_aspect_ratio: Option<f32>, pub video_media_id: Option<u64>,
            pub video_md5_hashes: Option<Vec<String>>, pub video_embedding: Option<Vec<f32>>, pub semantic_ids: Option<Vec<i32>>, pub quoted_tweet_id: Option<u64>,
            pub quoted_user_id: Option<u64>, pub retweeted_tweet_id: Option<u64>, pub retweeted_user_id: Option<u64>, pub ancestors: Vec<u64>,
            pub brand_safety_verdict: Option<BrandSafetyVerdict>, pub safety_labels: Vec<SafetyLabel>, pub in_network: Option<bool>, pub tweet_text: String,
            pub served_type: Option<ServedType>, pub rest: [u64; 32] }
        // same bodies as models/candidate.rs
        pub trait CandidateHelpers { fn get_original_tweet_id(&self) -> u64; fn get_original_author_id(&self) -> u64; fn semantic_id_prefix(&self, levels: usize) -> Option<&[i32]>; }
        impl CandidateHelpers for PostCandidate { @HELPERS@ }
    }
    pub mod query {
        use std::collections::{HashMap, HashSet}; use std::sync::{Arc, OnceLock}; use crate::params::*;
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] pub enum RequestType { #[default] ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
        #[derive(Clone, Debug, Default)] pub struct Demographics { pub user_state: i32 }
        #[derive(Clone, Debug, Default)] pub struct UserFeatures { pub followed_user_ids: Vec<i64> }
        #[derive(Clone, Debug, Default)] pub struct FollowingPaginationMeta { pub response_truncated: bool, pub bottom_tweet_id: Option<u64> }
        #[derive(Clone, Default)] pub struct ScoredPostsQuery {
            pub params: xai_feature_switches::Params, pub request_type: RequestType, pub is_bottom_request: bool, pub is_polling: bool, pub user_id: u64, pub request_id: u64,
            pub subscription_level: Option<xai_core_entities::entities::SubscriptionLevel>, pub user_demographics: Option<Demographics>, pub ad_drops: Arc<crate::ads::drops::AdDrops>,
            pub served_ids: Vec<u64>, pub request_context: String, pub push_to_home_post_id: Option<u64>, pub seen_carousel_video_ids: HashSet<u64>, pub video_carousel_eligible: bool,
            pub video_carousel_hidden: bool, pub video_carousel: Arc<OnceLock<Vec<super::candidate::PostCandidate>>>, pub video_carousel_ctr_model: OnceLock<Arc<crate::util::video_carousel_ctr_model::CtrModel>>,
            pub topic_ids: Vec<i64>, pub in_network_only: bool, pub frame_dismissals: Option<HashMap<String, i64>>, pub request_time_ms: i64,
            pub served_history: Vec<xai_x_thrift::served_history::ServedHistory>, pub user_features: UserFeatures, pub cursor: Option<xai_urt_thrift::cursor::UrtOrderedCursor>, pub sid: bool }
        impl std::fmt::Debug for ScoredPostsQuery { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Query") } }
        impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for ScoredPostsQuery { fn params(&self) -> &xai_feature_switches::Params { &self.params } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
        impl ScoredPostsQuery { pub fn is_topic_request(&self) -> bool { !self.topic_ids.is_empty() }
            pub fn is_ads_only_timeline(&self) -> bool { self.params.get(EnableAdsOnlyTimeline) && self.params.get(AdsOnlyTimelineViewerIds).contains(&self.user_id) } }
    }
}
use models::{candidate::*, query::*}; use params::*; use xai_candidate_pipeline::{candidate_pipeline::PipelineStage, filter::Filter, selector::Selector};
use xai_home_mixer_proto::{feed_item::Item, *}; use xai_recsys_proto::*;

struct In<'a>(std::str::SplitAsciiWhitespace<'a>);
impl In<'_> {
    fn i(&mut self) -> i64 { self.0.next().expect("short line").parse().unwrap() }
    fn u(&mut self) -> u64 { self.i() as u64 }
    fn b(&mut self) -> bool { self.i() != 0 }
    fn list(&mut self) -> Vec<i64> { let n = self.i(); (0..n).map(|_| self.i()).collect() }
    fn us(&mut self) -> Vec<u64> { self.list().into_iter().map(|x| x as u64).collect() }
    fn opt(&mut self) -> Option<u64> { let x = self.i(); (x >= 0).then_some(x as u64) }
    fn quarter(&mut self) -> Option<f64> { let x = self.i(); (x > -1000).then_some(x as f64 / 4.0) }
    fn items(&mut self) -> Vec<FeedItem> { let n = self.i(); (0..n).map(|_| FeedItem { position: 0, item: Some(self.item()) }).collect() }
    fn item(&mut self) -> Item { match self.i() {
        0 => Item::Post(ScoredPost { tweet_id: self.u(), author_id: self.u(), retweeted_tweet_id: self.u(), retweeted_user_id: self.u(), quoted_user_id: self.u(),
            in_reply_to_tweet_id: self.u(), score: self.quarter().unwrap() as f32, brand_safety_verdict: self.i() as i32, sfa_score: self.quarter().map(|x| x as f32),
            predicted_dwell_sec: self.quarter().map(|x| x as f32), ancestors: self.us(), ancestor_users: self.us(), tweet_text: words(self.list()).join(" ") }),
        1 => Item::Ad(AdIndexInfo { impression_id: self.i(), post_id: self.i(), author_id: self.i(), insert_position: 0, ad_adjacency_control: Some(AdAdjacencyControl {
            brand_safety_risk: self.i() as i32, ..Default::default() }), ..Default::default() }).finish(self),
        2 => Item::WhoToFollow(WhoToFollowModule { id: self.u() }), 3 => Item::Prompt(Prompt { id: self.u() }), 4 => Item::PushToHome(PushToHomePost { id: self.u() }),
        5 => Item::Frame(Frame { route: ROUTES[self.u() as usize].to_string(), occurrence: self.u() as u32, ..Default::default() }),
        6 => Item::FeedSurvey(FeedSurvey { id: self.u() }), _ => Item::VideoCarousel(VideoCarouselModule { ids: self.us() }) } }
    fn cand(&mut self) -> PostCandidate { PostCandidate { tweet_id: self.u(), author_id: self.u(), score: self.quarter(), weighted_score: self.quarter(), carousel_only: self.b(),
        retrieval_sources: self.list().into_iter().map(|x| RetrievalSource { served_type: match x { 0 => ServedType::ForYouPhoenixRetrievalPopularVideo, 1 => ServedType::ForYouPhoenixRetrievalMoe, _ => ServedType::Undefined } }).collect(),
        has_video: self.opt().map(|x| x == 1), media_count: self.opt().map(|x| x as u32), in_reply_to_tweet_id: self.opt(),
        phoenix_scores: PhoenixScores { video_open_score: self.quarter(), ..Default::default() }, retweeted_tweet_id: self.opt(), retweeted_user_id: self.opt(), ancestors: self.us(),
        video_aspect_ratio: self.quarter().map(|x| x as f32), video_media_id: self.opt(), video_md5_hashes: Some(words(self.list())),
        semantic_ids: { let v = self.list(); (!v.is_empty()).then(|| v.into_iter().map(|x| x as i32).collect()) }, quoted_tweet_id: self.opt(),
        brand_safety_verdict: { use BrandSafetyVerdict::*; [None, Some(Unspecified), Some(Safe), Some(LowRisk), Some(MediumRisk), Some(HighRisk)][self.u() as usize] },
        safety_labels: self.list().into_iter().map(|x| SafetyLabel { label_type: xai_x_thrift::tweet_safety_label::SafetyLabelType(x as i32) }).collect(), ..Default::default() } }
}
trait Finish { fn finish(self, _: &mut In) -> Self; }
impl Finish for Item { fn finish(mut self, r: &mut In) -> Self { if let Item::Ad(a) = &mut self { a.insert_position = r.i() as i32;
    let c = a.ad_adjacency_control.as_mut().unwrap(); c.handles = r.list(); c.keywords = words(r.list()); } self } }
fn words(v: Vec<i64>) -> Vec<String> { v.iter().map(|k| format!("w{k}")).collect() }
const ROUTES: [&str; 7] = ["/grokbot/black_friday", "/grokbot/suggested_tasks", "/cards/soccer/timelineCarousel", "/cards/nfl/timeline/pinned", "/cards/mlb/timelineCarousel", "/cards/nfl/timeline/card", "/unknown"];
fn show(items: &[FeedItem]) -> String { items.iter().map(|x| match x.item.as_ref().unwrap() { Item::Post(p) => format!("p{}", p.tweet_id), Item::Ad(a) => format!("a{}", a.impression_id),
    Item::WhoToFollow(m) => format!("w{}", m.id), Item::Prompt(m) => format!("q{}", m.id), Item::PushToHome(m) => format!("h{}", m.id), Item::Frame(f) => format!("f{}:{}", ROUTES.iter().position(|r| *r == f.route).unwrap(), f.occurrence),
    Item::FeedSurvey(m) => format!("s{}", m.id), Item::VideoCarousel(m) => format!("c{:?}", m.ids).replace(' ', "") }).collect::<Vec<_>>().join(" ") }
fn drops(q: &ScoredPostsQuery) -> String { q.ad_drops.read(|d| d.iter().map(|d| format!("{}:{}:{}:{}{}", d.impression_id, d.drop_reason, d.blocking_tweet_id, d.matched_user_id,
    if d.matched_keyword.is_empty() { String::new() } else { format!(":{}", &d.matched_keyword[1..]) })).collect::<Vec<_>>().join(" ")) }
fn ids(v: &[PostCandidate]) -> String { v.iter().map(|c| c.tweet_id.to_string()).collect::<Vec<_>>().join(" ") }
struct Owl(std::sync::Mutex<String>, Vec<u64>);
impl clients::night_owl_client::NightOwlClient for Owl { fn search(&self, r: night_owl_proto::SearchRequest, _: u64) -> std::future::Ready<Result<night_owl_proto::SearchResponse, String>> {
    use night_owl_proto::pagination::Kind::*; let id = |b: &bytes::Bytes| b.0.split('"').nth(1).unwrap().to_string(); let max = r.old_query.split("max_id:").nth(1).unwrap_or("-").to_string();
    *self.0.lock().unwrap() = match r.pagination.unwrap().kind.unwrap() { FromSize(s) => format!("first {} {}", s.from, s.size), FreshSince(s) => format!("since {} {} {}", id(&s.cursor), max, s.size), SearchAfter(s) => format!("after {} {}", id(&s.cursor), s.size) };
    std::future::ready(Ok(night_owl_proto::SearchResponse { hits: self.1.iter().map(|&doc_id| night_owl_proto::SearchHit { doc_id, doc: None }).collect() })) } }
use stubs::block_on as now;

fn run(line: &str) -> String {
    let mut words = line.split_ascii_whitespace(); let cmd = words.next().unwrap(); let r = &mut In(words); let mut q = ScoredPostsQuery::default();
    match cmd {
        "F" => { // For You
            let blender = r.u() as usize; q.params.set(AdsBlenderType, ["slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "time_gap", "least_movement", "?"][blender].to_string());
            let (spacing, first, keep, even, protect, seed) = (r.u(), r.u(), r.u(), r.b(), r.b(), r.u());
            if spacing > 0 { q.params.set(AdsUserStateSpacing, vec![spacing]); } if first > 0 { q.params.set(AdsUserStateFirstAdAfterPosts, vec![first + 1]); }
            if keep < 100 { q.params.set(AdsUserStateKeepPct, vec![keep]); } q.params.set(AdsUserLoadEvenSpread, even); if protect { q.params.set(AdsLaterKeepPct, 99); }
            q.user_demographics = Some(Demographics { user_state: 0 }); q.request_id = seed;
            q.params.set(AdsTimeGapMinOrganicGap, r.u() as u32); q.params.set(VideoCarouselPosition, r.u() as u32);
            if r.b() { q.params.set(EnableAdsOnlyTimeline, true); q.params.set(AdsOnlyTimelineViewerIds, vec![0]); }
            feed(selectors::BlenderSelector::new().run(&q, r.items(), PipelineStage::Selector), &q) }
        "V" => { q.params.set(AdsBlenderType, "least_movement".to_string()); q.user_demographics = Some(Demographics { user_state: 0 }); let xs = r.items(); feed(selectors::BlenderSelector::new().run(&q, xs, PipelineStage::Selector), &q) }
        "G" => { q.request_type = RequestType::Following; q.params.set(AdsFollowingMinPosts, r.u() as u32); feed(selectors::FollowingBlenderSelector::new().run(&q, r.items(), PipelineStage::Selector), &q) }
        "S" => { q.served_ids = r.us(); let o = filters::served::AdAdjacentServedFilter.filter(&q, r.items()); format!("{} | {}", show(&o.kept), show(&o.removed)) }
        "A" => { let o = filters::author::OrganicSameAuthorAdFilter.filter(&q, r.items()); format!("{} | {}", show(&o.kept), show(&o.removed)) }
        "H" => { q.push_to_home_post_id = Some(r.u()); let o = filters::push::PushToHomeDedupFilter.filter(&q, r.items()); format!("{} | {}", show(&o.kept), show(&o.removed)) }
        "M" => { let o = filters::module::InvalidConversationModuleFilter.filter(&q, r.items()); format!("{} | {}", show(&o.kept), show(&o.removed)) }
        "P" => { // Phoenix selection, conversation dedup, carousel
            let carousel = r.b(); q.params.set(EnableVideoCarousel, carousel); q.video_carousel_eligible = true; q.params.set(VideoCarouselExtraCandidates, r.u() as usize);
            q.params.set(EnableVideoCarouselMoeSource, r.b()); q.params.set(EnablePhoenixMOESource, r.b()); q.sid = r.b(); q.params.set(EnableVideoCarouselMoeOnly, r.b()); q.params.set(EnableVideoCarouselPopularOnly, r.b());
            q.params.set(EnableVideoCarouselTakeFromFeed, r.b()); q.params.set(VideoCarouselPosition, r.u() as u32); q.params.set(EnableVideoCarouselHighRiskFilter, r.b()); q.params.set(EnableVideoCarouselMediumRiskFilter, r.b());
            q.params.set(EnableVideoCarouselAuthorDedupe, r.b()); q.params.set(VideoCarouselSemanticIdDedupeLevels, r.u() as u32); q.params.set(VideoCarouselExcludedSafetyLabels, vec!["l1".to_string()]);
            q.params.set(VideoCarouselVideoOpenWeight, 1.0); q.params.set(VideoCarouselWeightedScoreWeight, 1.0); q.params.set(EnableVideoCarouselEmbeddingDedupe, false);
            for f in [0] { q.params.set(VideoCarouselImmersiveVqvWeight, 0.0); q.params.set(VideoCarouselOpenTimesImmersiveDwellWeight, 0.0); q.params.set(VideoCarouselVideoContinuationWeight, 0.0); q.params.set(VideoCarouselNotInterestedWeight, 0.0); q.params.set(VideoCarouselValueModelWeight, 0.0); }
            q.seen_carousel_video_ids = r.us().into_iter().collect(); let n = r.i(); let c: Vec<_> = (0..n).map(|_| r.cand()).collect();
            let s = selectors::TopKScoreSelector.run(&q, c, PipelineStage::Selector); let d = filters::dedup::DedupConversationFilter.filter(&q, s.selected.clone());
            let (k, g) = if carousel { let v = filters::carousel::VideoCarouselFilter.filter(&q, d.kept.clone()); (v.kept, v.removed) } else { (d.kept.clone(), vec![]) };
            format!("{} | {} | {} | {} | {} | {} | {}", ids(&s.selected), ids(&s.non_selected), ids(&d.kept), ids(&d.removed), ids(&k), ids(&g), ids(q.video_carousel.get().map_or(&[], |v| v))) }
        "U" => { // cursors and the Night Owl request
            use xai_urt_thrift::{cursor::UrtOrderedCursor, operation::CursorType}; let kind = r.i(); let c = UrtOrderedCursor { initial_sort_index: r.i(), id: r.opt().map(|x| x as i64), cursor_type: (kind > 0).then_some(CursorType(kind as i32)), gap_boundary_id: r.opt().map(|x| x as i64) };
            let c = (kind >= 0).then_some(c); let meta = FollowingPaginationMeta { response_truncated: r.b(), bottom_tweet_id: r.opt() }; let n = r.u() as usize; let posts = r.us();
            let [a, b] = util::pages(n, &posts, c.as_ref(), &meta); q.cursor = c; let owl = std::sync::Arc::new(Owl(Default::default(), posts));
            use xai_candidate_pipeline::source::Source; let got = now(sources::following_night_owl_source::FollowingNightOwlSource { client: owl.clone() }.source(&q));
            let req = owl.0.lock().unwrap().clone(); format!("{a} | {b} | {}", match got { Ok(v) => format!("{req} > {}", ids(&v)), Err(_) => "error".into() }) }
        "T" => toy::run(r), "E" => home(r), "N" => { // Following posts through X's engine, source and selector
            let hits = r.us(); let (m, k) = (r.u(), r.u()); q.user_features.followed_user_ids = vec![1]; let owl = std::sync::Arc::new(Owl(Default::default(), hits));
            let line = Line { sources: vec![Box::new(sources::following_night_owl_source::FollowingNightOwlSource { client: owl })], filters: vec![Box::new(ByRest(m))], selector: Box::new(selectors::PassthroughSelector),
                post: vec![Box::new(ByRest(k))], size: FOLLOWING_POST_FETCH_SIZE, lost: Default::default() };
            let o = now(xai_candidate_pipeline::candidate_pipeline::CandidatePipeline::execute(&line, q)); format!("{} | {} | {}", ids(&o.retrieved_candidates), ids(&o.filtered_candidates), ids(&o.selected_candidates)) }
        _ => unreachable!(),
    }
}
use std::sync::{Arc, Mutex}; use xai_candidate_pipeline::{candidate_pipeline::{CandidatePipeline, SharedHydrators}, filter::FilterResult, hydrator::Hydrator, query_hydrator::QueryHydrator, scorer::Scorer, selector::SelectResult, side_effect::{SideEffect, SideEffectInput}, source::Source};
struct ByRest(u64); impl Filter<ScoredPostsQuery, PostCandidate> for ByRest { fn filter(&self, _: &ScoredPostsQuery, c: Vec<PostCandidate>) -> FilterResult<PostCandidate> {
    let (kept, removed) = c.into_iter().partition(|c| self.0 == 0 || c.tweet_id % self.0 != 0); FilterResult { kept, removed } } }
struct Keep<C>(Arc<Mutex<Vec<C>>>);
#[stubs::async_trait] impl<C: Clone + Send + Sync + 'static> SideEffect<ScoredPostsQuery, C> for Keep<C> { async fn side_effect(&self, i: Arc<SideEffectInput<ScoredPostsQuery, C>>) -> Result<(), String> { *self.0.lock().unwrap() = i.non_selected_candidates.clone(); Ok(()) } }
// The stage lists of X's pipelines, with sources that replay the case. Every default method is X's.
struct Line<C> { sources: Vec<Box<dyn Source<ScoredPostsQuery, C>>>, filters: Vec<Box<dyn Filter<ScoredPostsQuery, C>>>, selector: Box<dyn Selector<ScoredPostsQuery, C>>, post: Vec<Box<dyn Filter<ScoredPostsQuery, C>>>, size: usize, lost: Arc<Mutex<Vec<C>>> }
impl<C: Clone + Send + Sync + 'static> CandidatePipeline<ScoredPostsQuery, C> for Line<C> {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] { &[] } fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, C>>] { &self.sources }
    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, C>>] { &[] } fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, C>>] { &self.filters } fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, C>>] { &[] }
    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, C> { &*self.selector } fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, C>>] { &[] }
    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, C>>] { &self.post } fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, C>>>> { Arc::new(vec![Box::new(Keep(self.lost.clone()))]) }
    fn result_size(&self) -> usize { self.size } }
struct Replay(Vec<FeedItem>, u64);
#[stubs::async_trait] impl Source<ScoredPostsQuery, FeedItem> for Replay { async fn source(&self, _: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> { toy::wait(self.1).await; if self.0.is_empty() { Err("no answer".into()) } else { Ok(self.0.clone()) } } }
fn home(r: &mut In) -> String {
    let kind = r.u(); let mut q = ScoredPostsQuery::default(); q.params.set(EnableOrganicSameAuthorAdFilter, r.b()); q.push_to_home_post_id = r.opt(); q.params.set(EnableAdAdjacentServedFilter, r.b()); q.served_ids = r.us();
    q.params.set(AdsFollowingMinPosts, r.u() as u32); q.params.set(VideoCarouselPosition, r.u() as u32); let xs = r.items(); q.user_demographics = Some(Demographics { user_state: 0 });
    let slot = |x: &FeedItem| match x.item.as_ref().unwrap() { Item::Post(_) => 0, Item::VideoCarousel(_) => 0, Item::Ad(_) => 1, Item::WhoToFollow(_) => 2, Item::Prompt(_) => 3, Item::PushToHome(_) => 4, Item::Frame(_) => 5, Item::FeedSurvey(_) => 7 };
    let sources = (0..8).map(|s| Box::new(Replay(xs.iter().filter(|x| slot(x) == s).cloned().collect(), s * 5 % 7)) as Box<dyn Source<_, _>>).collect();
    let mut filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![Box::new(filters::author::OrganicSameAuthorAdFilter)]; let mut post: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![];
    if kind == 0 { filters.push(Box::new(filters::push::PushToHomeDedupFilter)); post.push(Box::new(filters::served::AdAdjacentServedFilter)); } if kind == 2 { filters.push(Box::new(filters::module::InvalidConversationModuleFilter)); q.request_type = RequestType::Following; }
    let selector: Box<dyn Selector<ScoredPostsQuery, FeedItem>> = if kind == 2 { Box::new(selectors::FollowingBlenderSelector::new()) } else { Box::new(selectors::BlenderSelector::new()) };
    let line = Line { sources, filters, selector, post, size: [FOR_YOU_MAX_RESULT_SIZE, RANKED_FOLLOWING_MAX_RESULT_SIZE, FOLLOWING_PIPELINE_RESULT_SIZE][kind as usize], lost: Default::default() };
    let o = now(line.execute(q)); let lost = line.lost.lock().unwrap(); let blank = |x: &&FeedItem| matches!(&x.item, Some(Item::Post(p)) if p.tweet_id == 0);
    let shown: Vec<_> = lost.iter().filter(|x| !blank(x)).cloned().collect();
    format!("{} | {} | {} {}", show(&o.selected_candidates), show(&o.filtered_candidates), lost.iter().filter(blank).count(), show(&shown)) }
mod toy { // every kind of stage, with results that depend on order, on snapshots and on failures
    use super::*; const M: u64 = 1_000_003;
    #[derive(Clone)] pub struct C { id: u64, val: u64, pad: [u64; 32] }
    #[derive(Clone)] pub struct Q { val: u64, params: xai_feature_switches::Params }
    impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for Q { fn params(&self) -> &xai_feature_switches::Params { &self.params } fn decider(&self) -> Option<&xai_decider::Decider> { None } }
    pub async fn wait(mut n: u64) { std::future::poll_fn(|_| if n == 0 { std::task::Poll::Ready(()) } else { n -= 1; std::task::Poll::Pending }).await }
    pub struct S { on: u64, a: u64, b: u64, wait: u64 }
    impl S { fn on(&self, q: &Q) -> bool { self.on == 0 || q.val % self.on != 0 } fn hit(&self, c: &C) -> Result<C, String> { if (c.id + self.b) % 5 == 0 { Err("no".into()) } else { Ok(C { val: (c.val * 3 + self.a) % M, ..c.clone() }) } }
        fn put(&self, c: &mut C, h: C) { c.val = (c.val * 7 + h.val) % M; } fn all(&self, cs: &[C]) -> Vec<Result<C, String>> { cs.iter().take(cs.len() - (self.b == 9 && !cs.is_empty()) as usize).map(|c| self.hit(c)).collect() } }
    pub struct QH(S); pub struct Src(S); pub struct H(S); pub struct H2(S); pub struct F(S); pub struct Sco(S); pub struct Sel(S); pub struct Side(Arc<Mutex<Vec<C>>>);
    #[stubs::async_trait] impl QueryHydrator<Q> for QH { fn enable(&self, q: &Q) -> bool { self.0.on(q) } async fn hydrate(&self, q: &Q) -> Result<Q, String> { wait(self.0.wait).await; if self.0.b == 9 { Err("no".into()) } else { Ok(Q { val: (q.val * 5 + self.0.a) % M, ..q.clone() }) } }
        fn update(&self, q: &mut Q, h: Q) { q.val = (q.val * 7 + h.val) % M; } }
    #[stubs::async_trait] impl Source<Q, C> for Src { fn enable(&self, q: &Q) -> bool { self.0.on(q) } async fn source(&self, q: &Q) -> Result<Vec<C>, String> { wait(self.0.wait).await;
        if self.0.b == 99 { Err("no".into()) } else { Ok((0..self.0.b).map(|i| C { id: self.0.a * 100 + i, val: (q.val + i * i) % M, pad: [0; 32] }).collect()) } } }
    #[stubs::async_trait] impl Hydrator<Q, C> for H { fn enable(&self, q: &Q) -> bool { self.0.on(q) } async fn hydrate(&self, _: &Q, c: &[C]) -> Vec<Result<C, String>> { wait(self.0.wait).await; self.0.all(c) } fn update(&self, c: &mut C, h: C) { self.0.put(c, h) } }
    #[stubs::async_trait] impl xai_candidate_pipeline::hydrator::TwoPhaseHydrator<Q, C> for H2 { type Fetched = u64; fn enable(&self, q: &Q) -> bool { self.0.on(q) }
        async fn fetch(&self, _: &Q, c: &[C]) -> Result<u64, String> { wait(self.0.wait).await; if self.0.b == 9 { Err("no".into()) } else { Ok(c.iter().map(|c| c.val).sum::<u64>() % M) } }
        fn apply(&self, _: &Q, c: &mut [C], f: u64) { for (i, c) in c.iter_mut().enumerate() { c.val = (c.val * 7 + f * i as u64) % M; } } fn merge(&self, c: &mut C, h: C) { self.0.put(c, h) } }
    impl Filter<Q, C> for F { fn enable(&self, q: &Q) -> bool { self.0.on(q) } fn filter(&self, _: &Q, c: Vec<C>) -> FilterResult<C> { let (kept, removed) = c.into_iter().partition(|c| c.val % self.0.a != self.0.b); FilterResult { kept, removed } } }
    #[stubs::async_trait] impl Scorer<Q, C> for Sco { fn enable(&self, q: &Q) -> bool { self.0.on(q) } async fn score(&self, _: &Q, c: &[C]) -> Vec<Result<C, String>> { wait(self.0.wait).await; self.0.all(c) } fn update(&self, c: &mut C, h: C) { self.0.put(c, h) } }
    impl Selector<Q, C> for Sel { fn enable(&self, q: &Q) -> bool { self.0.on(q) } fn score(&self, c: &C) -> f64 { (c.val % 17) as f64 } fn size(&self) -> Option<usize> { (self.0.a < 500).then_some(self.0.a as usize) } }
    #[stubs::async_trait] impl SideEffect<Q, C> for Side { async fn side_effect(&self, i: Arc<SideEffectInput<Q, C>>) -> Result<(), String> { *self.0.lock().unwrap() = i.non_selected_candidates.clone(); Ok(()) } }
    struct P { qh: Vec<Box<dyn QueryHydrator<Q>>>, dq: Vec<Box<dyn QueryHydrator<Q>>>, src: Vec<Box<dyn Source<Q, C>>>, h: Arc<Vec<Box<dyn Hydrator<Q, C>>>>, f: Vec<Box<dyn Filter<Q, C>>>, sco: Vec<Box<dyn Scorer<Q, C>>>, sel: Sel,
        ph: Vec<Box<dyn Hydrator<Q, C>>>, pf: Vec<Box<dyn Filter<Q, C>>>, size: usize, spawned: bool, retain: bool, cut: usize, lost: Arc<Mutex<Vec<C>>> }
    impl CandidatePipeline<Q, C> for P { fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &self.qh } fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &self.dq } fn sources(&self) -> &[Box<dyn Source<Q, C>>] { &self.src }
        fn hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.h } fn spawned_hydrators(&self, _: &Q) -> Option<SharedHydrators<Q, C>> { self.spawned.then(|| self.h.clone()) } fn filters(&self) -> &[Box<dyn Filter<Q, C>>] { &self.f }
        fn scorers(&self) -> &[Box<dyn Scorer<Q, C>>] { &self.sco } fn selector(&self) -> &dyn Selector<Q, C> { &self.sel } fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, C>>] { &self.ph } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, C>>] { &self.pf }
        fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, C>>>> { Arc::new(vec![Box::new(Side(self.lost.clone()))]) } fn result_size(&self) -> usize { self.size } fn retain_retrieved_candidates(&self, _: &Q) -> bool { self.retain }
        fn finalize(&self, _: &Q, c: &mut Vec<C>) { c.drain(..self.cut.min(c.len())); } }
    fn hyd(s: (u64, S)) -> Box<dyn Hydrator<Q, C>> { if s.0 == 0 { Box::new(H(s.1)) } else { Box::new(H2(s.1)) } }
    pub fn run(r: &mut In) -> String {
        fn st(r: &mut In) -> S { S { on: r.u(), a: r.u(), b: r.u(), wait: r.u() } } fn many<T>(r: &mut In, f: impl Fn(&mut In) -> T) -> Vec<T> { let n = r.u(); (0..n).map(|_| f(r)).collect() }
        let q = Q { val: r.u(), params: Default::default() };
        let p = P { qh: many(r, |r| Box::new(QH(st(r))) as _), dq: many(r, |r| Box::new(QH(st(r))) as _), src: many(r, |r| Box::new(Src(st(r))) as _), h: Arc::new(many(r, |r| hyd((r.u(), st(r))))), f: many(r, |r| Box::new(F(st(r))) as _),
            sco: many(r, |r| Box::new(Sco(st(r))) as _), sel: Sel(st(r)), ph: many(r, |r| hyd((r.u(), st(r)))), pf: many(r, |r| Box::new(F(st(r))) as _), size: r.u() as usize, spawned: r.b(), retain: r.b(), cut: r.u() as usize, lost: Default::default() };
        let s = |v: &[C]| v.iter().map(|c| format!("{}:{}", c.id, c.val)).collect::<Vec<_>>().join(" "); let o = now(p.execute(q)); let lost = p.lost.lock().unwrap();
        format!("{} | {} | {} | {} | {}", o.query.val, s(&o.retrieved_candidates), s(&o.filtered_candidates), s(&o.selected_candidates), s(&lost)) }
}
fn feed(o: xai_candidate_pipeline::selector::SelectResult<FeedItem>, q: &ScoredPostsQuery) -> String {
    let lost = o.non_selected.iter().filter(|x| matches!(x.item, Some(Item::Post(_)))).count(); let ads: Vec<_> = o.non_selected.into_iter().filter(|x| matches!(x.item, Some(Item::Ad(_)))).collect();
    format!("{} | {} | {} | {}", show(&o.selected), lost, show(&ads), drops(q)) }
fn main() { std::panic::set_hook(Box::new(|_| {})); let mut s = String::new(); std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap();
    for l in s.lines() { println!("{}", std::panic::catch_unwind(|| run(l)).unwrap_or("PANIC".into())); } }
'''

# --- The same cases, answered by the definitions in Delivery.lean.

DRIVER = r'''import Delivery
open Delivery

abbrev R := StateM (List Int)
def int : R Int := modifyGet fun | x :: xs => (x, xs) | [] => (0, [])
def nat : R Nat := return (← int).toNat
def flag : R Bool := return (← int) != 0
def many {α} (r : R α) : R (List α) := do (List.range (← nat)).mapM fun _ => r
def opt : R (Option Nat) := do let x ← int; return if x < 0 then none else some x.toNat
def optI : R (Option Int) := do let x ← int; return if x < 0 then none else some x
def quarter : R (Option Rat) := do let x ← int; return if x ≤ -1000 then none else some (mkRat x 4)
def verdicts : List Verdict := [.unspecified, .safe, .low, .medium, .high]
def routes : List String := ["/grokbot/black_friday", "/grokbot/suggested_tasks", "/cards/soccer/timelineCarousel",
  "/cards/nfl/timeline/pinned", "/cards/mlb/timelineCarousel", "/cards/nfl/timeline/card", "/unknown"]

def item : R Item := do
  match ← nat with
  | 0 => return .post {
      id := ← nat, author := ← nat, rtId := ← nat, rtUser := ← nat, quotedUser := ← nat, inReplyTo := ← nat
      score := (← quarter).getD 0, verdict := verdicts.getD (← nat) .unspecified, sfa := ← quarter, dwell := ← quarter
      ancestors := ← many nat, ancestorUsers := ← many nat, words := ← many nat }
  | 1 =>
    let id ← nat; let postId ← nat; let author ← int; let risk ← nat; let pos ← int
    return .ad {
      id, postId, author, pos, risk := [Risk.unknown, .low, .ias, .medium, .high].getD risk .unknown
      handles := ← many nat, keywords := ← many nat }
  | 2 => return .wtf (← nat)
  | 3 => return .prompt (← nat)
  | 4 => return .push { id := ← nat }
  | 5 => let r ← nat; return .frame (routes.getD r "") (← nat)
  | 6 => return .survey (← nat)
  | _ => return .carousel (← many nat)

def cand : R (Cand × Rat) := do
  let id ← nat; let author ← nat; let score ← quarter; let w ← quarter; let carouselOnly ← flag
  let sources := (← many nat).map fun | 0 => Origin.popularVideo | 1 => .moe | _ => .other
  let hasVideo := (← opt).map (· == 1); let mediaCount ← opt; let inReplyTo ← opt; let videoOpen ← quarter
  let retweetOf ← opt; let retweetUser ← opt; let ancestors ← many nat; let aspect ← quarter; let mediaId ← opt
  let hashes ← many nat; let sids ← many int; let quoted ← opt; let v ← nat; let labels ← many nat
  return ({ id, author, score, sources, carouselOnly, hasVideo, mediaCount, inReplyTo, videoOpen, retweetOf, retweetUser
            ancestors, aspect, mediaId, hashes, sids := if sids.isEmpty then none else some sids, quoted, labels
            verdict := if v = 0 then none else verdicts[v-1]? }, w.getD 0)

def showItem : Item → String
  | .post p => s!"p{p.id}" | .ad a => s!"a{a.id}" | .wtf i => s!"w{i}" | .prompt i => s!"q{i}" | .push p => s!"h{p.id}"
  | .frame r o => s!"f{routes.idxOf r}:{o}" | .survey i => s!"s{i}" | .carousel v => s!"c{v}".replace " " ""
def join (xs : List String) : String := " ".intercalate xs
def showItems (xs : List Item) : String := join (xs.map showItem)
def showDrop : Drop → String
  | (a, w) => s!"{a.id}:" ++ match w with
    | .tooFewPosts => "1:0:0" | .spacingCap => "2:0:0" | .noEligible => "3:0:0" | .truncated => "7:0:0" | .served => "8:0:0"
    | .lowRisk p => s!"4:{p}:0" | .handle p u => s!"5:{p}:{u}" | .keyword p k => s!"6:{p}:0:{k}"
def showSel : Option Selected → String
  | none => "PANIC"
  | some s => s!"{showItems s.items} | {s.lostPosts} | {join (s.lostAds.map fun a => s!"a{a.id}")} | {join (s.drops.map showDrop)}"
def showPair (x : List Item × List Item) : String := s!"{showItems x.1} | {showItems x.2}"
def showIds (xs : List Cand) : String := join (xs.map fun c => toString c.id)

def unitHash (seed slot : UInt64) : Float :=
  let z := seed ^^^ ((slot + 1) * 0x9E3779B97F4A7C15)
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  (z >>> 11).toFloat / ((1 : UInt64) <<< 53).toFloat

def loadOf (spacing first keep : Nat) (even protect : Bool) (seed : Nat) : Load :=
  let keep := if spacing = 0 ∧ first = 0 ∧ keep ≥ 100 ∧ protect then 99 else keep
  let rate := (max keep 50).toFloat / 100
  { spacing := if spacing = 0 then none else some (max spacing 3), even, first
    kept := fun n => if keep ≥ 100 then n else
      let e := n.toFloat * rate
      let k := min (e.floor.toUInt64.toNat + if unitHash (UInt64.ofNat seed) 0xFFFFFFFFFFFFFFFF < e - e.floor then 1 else 0) n
      if protect then max k (min n 1) else k
    keep := fun k => keep ≥ 100 || (protect && k == 0) || unitHash (UInt64.ofNat seed) (UInt64.ofNat k) < rate }

def showCursor (x : Int × Cursor) : String :=
  let n := fun (i : Option Int) => match i with | some i => toString i | none => "-"
  let k := match x.2.kind with | none => 0 | some .top => 1 | some .bottom => 2 | some .gap => 3
  s!"{x.1}:{x.2.sort},{n x.2.id},{k},{n x.2.boundary}"

def showAsk : Ask → String
  | .newest => s!"first 0 {pageSize}"
  | .before i => s!"after {i} {pageSize}"
  | .since i none => s!"since {i} - {pageSize}"
  | .since i (some m) => s!"since {i} {m - 1} {pageSize}"

/-! The mixed-stage pipeline: `(id, val)` candidates and a numeric query. -/
structure Tune where (on a b : Nat)
abbrev TC := Nat × Nat
def tune : R Tune := do let on ← nat; let a ← nat; let b ← nat; let _wait ← nat; return ⟨on, a, b⟩
def M := 1000003
def Tune.live (t : Tune) (q : Nat) : Bool := t.on == 0 || q % t.on != 0
def Tune.all (t : Tune) (cs : List TC) : List (Option TC) :=
  (cs.take (cs.length - if t.b == 9 && !cs.isEmpty then 1 else 0)).map fun c =>
    if (c.1 + t.b) % 5 = 0 then none else some (c.1, (c.2 * 3 + t.a) % M)
def put (c h : TC) : TC := (c.1, (c.2 * 7 + h.2) % M)
def toyQH : R (QueryHydrator Nat) := do
  let t ← tune
  return { enable := t.live, run := fun q => if t.b = 9 then none else some ((q * 5 + t.a) % M), update := fun q h => (q * 7 + h) % M }
def toySource : R (Source Nat TC) := do
  let t ← tune
  return { enable := t.live, run := fun q => if t.b = 99 then none else some ((List.range t.b).map fun i => (t.a * 100 + i, (q + i * i) % M)) }
def toyHydrator (x : Bool × Tune) : Hydrator Nat TC :=
  let t := x.2
  if x.1 then
    { enable := t.live, Out := Option Nat,
      fetch := fun _ cs => if t.b = 9 then none else some ((cs.map (·.2)).sum % M)
      apply := fun _ cs o => match o with | none => cs | some f => cs.zipIdx.map fun (c, i) => (c.1, (c.2 * 7 + f * i) % M)
      len := fun _ cs o => by cases o <;> simp }
  else Hydrator.standard t.live (fun _ => t.all) put
def toyHyds : R (List (Bool × Tune)) := many do return (← flag, ← tune)
def toyFilter : R (Delivery.Filter Nat TC) := do let t ← tune; return .pred t.live fun _ c => c.2 % t.a != t.b
def toyScorer : R (Scorer Nat TC) := do let t ← tune; return { enable := t.live, score := fun _ => t.all, update := put }
def toyKey (c : TC) : Sc := .fin (c.2 % 17 : Nat)
def toySelector : R (Selector Nat TC) := do
  let t ← tune
  return { enable := t.live, run := fun _ cs => if t.a < 500 then takeTop toyKey t.a cs else (sortDesc toyKey cs, []) }
def toy : R String := do
  let q ← nat
  let p : Pipeline Nat TC := {
    queryHydrators := ← many toyQH, dependentQueryHydrators := ← many toyQH, sources := ← many toySource, hydrators := (← toyHyds).map toyHydrator
    filters := ← many toyFilter, scorers := ← many toyScorer, selector := ← toySelector, postHydrators := (← toyHyds).map toyHydrator
    postFilters := ← many toyFilter, resultSize := (fun n _ => n) (← nat) }
  let _spawned ← flag; let keep ← flag; let cut ← nat
  let r := { p with retain := fun _ => keep, finalize := fun _ cs => cs.drop cut }.execute q
  let s := fun (cs : List TC) => join (cs.map fun c => s!"{c.1}:{c.2}")
  return s!"{r.query} | {s r.retrieved} | {s r.filtered} | {s r.selected} | {s r.nonSelected}"

def run (cmd : String) : R String := do
  match cmd with
  | "F" =>
    let b ← nat; let sp ← nat; let first ← nat; let keep ← nat; let even ← flag; let protect ← flag; let seed ← nat
    let minOrganic ← nat; let carouselPosition ← nat; let adsOnly ← flag
    let blender := match b with
      | 0 => .slotSpread (loadOf sp first keep even protect seed)
      | 2 => .multiRisk | 3 => .safeGap | 4 => .timeGap { minOrganic } | _ => .partitionOrganic
    return showSel (forYouSelect { blender, carouselPosition, adsOnly } (← many item))
  | "G" => let m ← nat; return showSel (some (followingSelect { followingMinPosts := m } (← many item)))
  | "S" => let s ← many nat; return showPair (adjacentServed s (← many item))
  | "A" => return showPair (sameAuthorFilter (← many item))
  | "H" => let i ← nat; return showPair (Delivery.split (pushKeep i) (← many item))
  | "M" => return showPair (conversationFilter (← many item))
  | "T" => toy
  | "E" =>
    let kind ← nat; let dropSameAuthorAds ← flag; let pushId ← opt; let avoidServed ← flag; let served ← many nat
    let followingMinPosts ← nat; let carouselPosition ← nat; let xs ← many item; let m := modulesOf xs
    let q : FeedQuery := { dropSameAuthorAds, pushId, avoidServed, served, followingMinPosts, carouselPosition }
    let i : Fetched := { posts := postsOf xs, ads := adsOf xs, carousel := m.carousel, wtf := m.wtf, prompts := m.prompts
                         push := m.push, frames := m.frames.take 2, directFrames := m.frames.drop 2, survey := m.survey }
    let r := ((match kind with | 0 => forYou i | 1 => rankedFollowing i | _ => followingFeed i).execute q)
    let blank := fun x => match x with | Item.post p => p.id == 0 | _ => false
    return s!"{showItems r.selected} | {showItems r.filtered} | {r.nonSelected.countP blank} {showItems (r.nonSelected.filter (!blank ·))}"
  | "N" =>
    let hits := (← many nat).map fun id => ({ id, score := some 0 } : Cand); let by_ := fun (m : Nat) =>
      Filter.pred (fun _ => true) fun (_ : Unit) (c : Cand) => m == 0 || c.id % m != 0
    let a ← nat; let b ← nat; let r := (reverseChron (some hits) [] [by_ a] [] [by_ b]).execute ()
    return s!"{showIds r.retrieved} | {showIds r.filtered} | {showIds r.selected}"
  | "V" =>  -- any-plan contract, on what the Rust `least_movement` blender returned
    let xs ← many item; let out ← many (do let k ← nat; let i ← nat; return (k, i)); let dropped ← many nat
    let ps := postsOf xs; let ads := adsOf xs
    let items := out.filterMap fun (k, i) => if k = 0 then (ps.find? (·.id == i)).map Item.post else (ads.find? (·.id == i)).map Item.ad
    let rec good : Option Post → List Item → Bool
      | _, [] => true | _, .post p :: ys => good (some p) ys
      | some p, .ad a :: .post r :: ys => compatible a p && compatible a r && good (some r) ys | _, _ => false
    let rec apart (n : Nat) : Nat → List Item → Bool
      | _, [] => true | k, .ad _ :: ys => k == 0 && apart n n ys | k, _ :: ys => apart n (k - 1) ys
    let n := (adsOf items).length
    return if items.length = out.length ∧ out.eraseDups = out ∧ good none items ∧ apart (requested ads) 0 items ∧ (out.length ≤ resultSize ∨ n = 0)
        ∧ ((adsOf items).map (·.id) ++ dropped).mergeSort = (ads.map (·.id)).mergeSort then s!"ok {n}" else "BROKEN"
  | "P" =>
    let carousel ← flag; let extras ← nat; let moeCarousel ← flag; let moeHome ← flag; let sid ← flag; let moeOnly ← flag
    let popularOnly ← flag; let takeFromFeed ← flag; let carouselPosition ← nat; let dropHigh ← flag; let dropMedium ← flag
    let authorDedupe ← flag; let sidLevels ← nat; let seenVideos ← many nat; let cs ← many cand
    let q : PQuery := { carousel, extras, moeCarousel, moeHome, sid, moeOnly, popularOnly, takeFromFeed, carouselPosition, dropHigh
                        dropMedium, authorDedupe, sidLevels, seenVideos, excludedLabels := [1]
                        carouselScore := fun c => c.videoOpen.getD 0 + ((cs.find? (·.1.id == c.id)).map Prod.snd).getD 0 }
    let s := selectTopK q (cs.map Prod.fst); let d := dedupConversation s.1
    let v := if carousel then videoCarouselFilter q d.1 else (d.1, [])
    return " | ".intercalate ([s.1, s.2, d.1, d.2, v.1, v.2, if carousel then carouselOf q d.1 else []].map showIds)
  | _ =>
    let k ← int; let sort ← int; let id ← optI; let boundary ← optI
    let c : Option Cursor := if k < 0 then none else some { sort, id, boundary, kind := match k with | 1 => some .top | 2 => some .bottom | 3 => some .gap | _ => none }
    let m : PageMeta := { truncated := ← flag, bottomId := ← optI }; let n ← nat; let ids ← many nat
    let first := firstSort 1000000 c; let s := cursorSorts n first
    let top := ids.head?.map Int.ofNat; let bottom := ids.getLast?.map Int.ofNat
    let a := rankedCursors n first top bottom; let b := followingCursors n first top bottom c (!ids.isEmpty) m
    let ask := (askFor c).map showAsk
    let got := match ask with | none => "error" | some a => s!"{a} > {join ((newestFirst ids).map toString)}"
    return s!"{showCursor (s.1, a.1)} {showCursor (s.2, a.2)} | {showCursor (s.1, b.1)} {showCursor (s.2, b.2)} | {got}"

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  match (l.trimAscii.toString.splitOn " ").filter (· ≠ "") with
  | c :: xs => IO.println ((run c).run (xs.map fun x => x.toInt?.getD 0)).1
  | [] => IO.println ""
  loop h

def main : IO Unit := do loop (← IO.getStdin)
'''

AUDIT = r'''import Lean
import Delivery
open Lean
run_cmd do
  let env ← getEnv
  let some home := env.getModuleIdx? `Delivery | throwError "no module"
  let mut theorems := 0
  let mut seen : NameSet := {}
  for info in env.header.moduleData[home]!.constants do
    if let .thmInfo _ := info then theorems := theorems + 1
    for a in ← Lean.collectAxioms info.name do seen := seen.insert a
  IO.println ("\n".intercalate (s!"theorems {theorems}" :: seen.toList.map fun a => s!"axiom {a}"))
'''

# --- Cases ---------------------------------------------------------------------

NAMES = {"F": "For You blending", "G": "Following blending", "S": "served-neighbour filter", "A": "same-author ads",
         "H": "push dedup", "M": "conversation modules", "P": "Phoenix selection and carousel",
         "U": "cursors", "T": "generic pipelines", "E": "whole feeds", "N": "Following posts", "V": "least_movement contract"}


def gen(n, seed=7):
    r = random.Random(seed); out = []
    lst = lambda xs: [len(xs), *xs]
    def some(k, hi): return lst([r.randint(1, hi) for _ in range(r.choice(k))])
    def post(i, risky, small):
        v = r.choice(risky); hi = 12 if small else 40
        reply = r.random() < .2
        return [0, i, r.randint(1, hi), r.choice([0]*6+[r.randint(1, 60)]), r.choice([0]*4+[r.randint(1, hi)]), r.choice([0]*4+[r.randint(1, hi)]),
                r.randint(1, 60) if reply else 0, r.randint(-8, 40), v, r.choice([-1000, 0, 3, 4, 5]), r.choice([-1000, -1000, 0, 4, 8, 16, 30, 90]),
                *(some([1, 1, 2, 3], 60) if reply else [0]), *some([0, 0, 1, 2], hi), *some([0, 0, 1, 2], 9)]
    def ad(i, hard):
        x = r.random() < hard
        return [1, i, 500+i, r.choice([-3, 0, r.randint(1, 60), 900+i]), r.choice([0, 1, 1, 2, 3, 4, 4]), r.choice([0, 3*i, 5*i, r.randint(-2, 30)]),
                *(some([0, 1, 3], 12) if x else [0]), *(some([0, 1, 2], 9) if x else [0])]
    def feed(modules, np=None, unique=False):
        np = r.choice([0, 1, 3, 4, 5, 6, 8, 12, 20, 30, 35, 35, 35, 40]) if np is None else np
        risky = r.choice([[1], [0, 1, 2], [1, 1, 2, 3, 4], [2], [3, 4], [1, 3], [3], [1, 1, 1, 2]])
        ids = r.sample(range(1, 200), np) if unique or r.random() < .9 else [r.randint(1, 60) for _ in range(np)]
        small = r.random() < .5
        xs = [post(i, risky, small) for i in ids] + [ad(i, r.choice([0, .3, 1])) for i in range(1, r.choice([0, 1, 2, 3, 5, 9, 14])+1)]
        if modules:
            for k in (2, 3, 4, 6):
                xs += [[k, i] for i in range(1, r.choice([0, 0, 1, 1, 2, 4])+1)]
            xs += [[7, *lst([i, i+1, i+2])] for i in range(1, r.choice([0, 1, 2])+1)]
            xs += [[5, r.randint(0, 6), r.randint(0, 5)] for _ in range(r.choice([0, 0, 1, 4, 12]))]
        if r.random() < .3: r.shuffle(xs)
        return [len(xs), *[y for x in xs for y in x]]
    def cand(i, neg):
        q = lambda p, lo, hi: r.randint(lo, hi) if r.random() < p else -1000
        o = lambda p, hi: r.randint(1, hi) if r.random() < p else -1
        vid = r.random() < .7
        return [i, r.randint(1, 90), q(.95, -8 if neg else 0, 60), q(.8, 0, 12), int(r.random() < .05), *lst([r.choice([0, 0, 1, 2]) for _ in range(r.choice([0, 1, 1, 1, 2]))]),
                r.choice([1, 1, 1, 0, -1]) if vid else 0, r.choice([-1, 1, 1, 1, 2]), o(.1, 90), q(.9 if vid else .2, 0, 30), o(.15, 150), o(.15, 90), *some([0, 0, 0, 1, 2], 90),
                q(.9, 1, 5), o(.7, 400), *some([0, 0, 1], 300), *some([0, 0, 2, 3, 4], 3), o(.1, 50), r.choice([1, 2, 2, 2, 2, 3, 0, 4, 5]), *lst([r.choice([0, 0, 1, 2]) for _ in range(r.choice([0, 0, 0, 1]))])]
    for k in range(n):
        b = lambda p=.5: int(r.random() < p)
        t = k % 21
        if t < 7:
            blend = [0, 0, 0, 1, 2, 3, 4][t]; tune = blend == 0 and b(.6)
            head = [r.choice([0, 0, 1, 4, 7]), r.choice([0, 0, 1, 3, 9]), r.choice([100, 100, 50, 73, 90]), b(), b(), r.getrandbits(62)] if tune else [0, 0, 100, 0, 0, 0]
            out.append(["F", blend, *head, r.choice([0, 1, 3, 5]), r.choice([0, 1, 6, 9, 50]), b(.03), *feed(b(.7))])
        elif t == 7: out.append(["G", r.choice([0, 1, 2, 5]), *feed(b(.6), r.choice([None, 10, 101]))])
        elif t == 8:
            f = feed(0); out.append(["S", *lst(sorted({r.randint(1, 200) for _ in range(r.choice([0, 5, 60, 150]))})), *f])
        elif t == 9: out.append(["A", *feed(1)])
        elif t == 10: out.append(["H", r.randint(1, 60), *feed(1)])
        elif t == 11: out.append(["M", *feed(1)])
        elif t == 12:
            m = r.choice([0, 1, 5, 20, 63, 64, 70, 120]); neg = b(); ids = r.sample(range(1, 200), m)
            out.append(["P", b(.85), r.choice([0, 3, 30]), b(), b(), b(.2), b(.15), b(.15), b(), r.choice([0, 1, 6, 9]), b(), b(), b(.7), r.choice([0, 1, 3]),
                        *lst(r.sample(range(1, 200), r.choice([0, 3, 30]))), m, *[y for i in ids for y in cand(i, neg)]])
        elif t == 13:
            i = lambda: r.choice([-1, 0, r.randint(1, 999)])
            out.append(["U", r.choice([-1, 0, 1, 2, 3, 3]), r.randint(1, 10**6), i(), i(), b(), i(), r.choice([0, 1, 5, 40]), *lst(r.sample(range(1, 999), r.choice([0, 1, 5, 40])))])
        elif t < 17:
            def st(a, b): return [r.choice([0, 0, 0, 0, 2, 3]), r.choice(a), r.choice(b), r.randint(0, 5)]
            def many(k, f): n = r.choice(k); return [n] + [y for _ in range(n) for y in f()]
            step = lambda: st([1, 5, 11], [0, 1, 2, 3, 9]); hyd = lambda: [b(.35), *step()]; cut = lambda: st([2, 3, 5, 7], [0, 1])
            out.append(["T", r.randint(0, 999), *many([0, 1, 3], step), *many([0, 0, 1, 2], step), *many([0, 1, 2, 3, 4], lambda: st(range(1, 9), [0, 1, 3, 12, 40, 70, 99])),
                        *many([0, 1, 2, 5], hyd), *many([0, 1, 2, 3], cut), *many([0, 1, 2], step), *st([0, 3, 20, 50, 80, 500], [0]), *many([0, 1, 2], hyd), *many([0, 1, 2], cut),
                        r.choice([0, 5, 35, 200]), b(), b(.7), r.choice([0, 0, 1, 3])])
        elif t < 19:
            f = feed(1); f = f if r.random() < .5 else feed(1, 35)
            out.append(["E", r.choice([0, 0, 0, 1, 2]), b(.7), r.choice([-1, r.randint(1, 200)]), b(), *lst(sorted({r.randint(1, 200) for _ in range(r.choice([0, 5, 60]))})), r.choice([0, 2, 5]), r.choice([1, 6, 9]), *f])
        elif t == 19: out.append(["N", *lst(r.sample(range(1, 999), r.choice([0, 1, 20, 63, 64, 101, 140]))), r.choice([0, 2, 3, 7]), r.choice([0, 0, 2, 5])])
        else: out.append(["V", *feed(0, None, True)])
    return "\n".join(" ".join(map(str, x)) for x in out) + "\n"


# --- Steps --------------------------------------------------------------------

def run(args, cwd, timeout=300, **kw):
    done = subprocess.run([str(a) for a in args], cwd=cwd, text=True, capture_output=True, timeout=timeout, **kw)
    if done.returncode:
        raise SystemExit(f"FAIL  {' '.join(map(str, args))[:200]}\n{(done.stdout + done.stderr)[:6000]}")
    return done.stdout


def need(ok, message):
    if not ok:
        raise SystemExit(f"FAIL  {message}")


def braces(text, start, open_, close):
    """The bracketed text that begins at or after `start`, without its brackets."""
    first = i = text.index(open_, start)
    depth = 0
    while True:
        depth += (text[i] == open_) - (text[i] == close)
        if depth == 0:
            return text[first + 1:i]
        i += 1


def stage(text, name):
    """Component types in `let NAME: Vec<..> = vec![..]`, or [] when the method returns &[]."""
    if re.fullmatch(r"\s*&\[\]\s*", braces(text, re.search(rf"fn {name}\(&self\)", text).end(), "{", "}")):
        return []
    body = braces(text, text.index("vec![", re.search(rf"let {name}: ", text).end()), "[", "]")
    parts, depth, word = [], 0, ""
    for c in body + ",":
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            if word.strip():
                parts.append(re.match(r"Box::new\(\s*(\w+)", word.strip()).group(1))
            word = ""
        else:
            word += c
    return parts


def check_source(up):
    for name, digest in {**COMPILED, **READ}.items():
        path = up / name
        need(path.is_file(), f"{name} is missing from {up}")
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"{name} differs from the pinned release")
    mixer = up / "home-mixer"
    for name, want in STAGES.items():
        text = (mixer / f"candidate_pipeline/{name}.rs").read_text().split("#[cfg(test)]")[0]
        for part, value in want.items():
            if part == "selector":
                got = re.search(r"^\s*selector: (\w+),", text, re.M).group(1)
            elif part == "result_size":
                got = braces(text, text.index("fn result_size(&self)"), "{", "}").strip()
            else:
                got = stage(text, part)
            need(got == value, f"{name} {part}: {got}, expected {value}")
    # Hooks the model leaves out must have no published override.
    texts = {p.relative_to(up).as_posix(): p.read_text() for top in ("home-mixer", "candidate-pipeline")
             for p in sorted((up / top).rglob("*.rs"))}
    users = lambda pattern: sorted(n for n, t in texts.items() if re.search(pattern, t))
    engine, pipes = "candidate-pipeline/candidate_pipeline.rs", "home-mixer/candidate_pipeline/"
    need(users(r"fn finalize\b") == users(r"fn result_size_for\b") == [engine], "a pipeline overrides finalize or result_size_for")
    phoenix = pipes + "phoenix_candidate_pipeline.rs"
    need(users(r"fn spawned_hydrators\b") == users(r"fn retain_retrieved_candidates\b") == [engine, phoenix], "spawned hydrators changed")
    need(users(r"fn dependent_query_hydrators\b") == [engine, pipes + "for_you_candidate_pipeline.rs"], "dependent query hydrators changed")
    # The ad cap that Following page arithmetic relies on is never applied to an ad list.
    need(users(r"\bFOLLOWING_ADS_TOP_K\b") == ["home-mixer/params/config.rs"], "FOLLOWING_ADS_TOP_K is now used")
    flat = {n: re.sub(r"\s+", "", texts["home-mixer/" + n]) for n in
            ("sources/scored_posts_source.rs", "sources/reverse_chron_posts_source.rs", "sources/ads_source.rs")}
    for name, text in [
            ("sources/scored_posts_source.rs", "Ok(posts.chain(video_carousel).collect())"),
            ("sources/ads_source.rs", "response.ad_info.into_iter().map(|ad|FeedItem{position:0,item:Some(feed_item::Item::Ad(ad)),}).collect();"),
            ("sources/reverse_chron_posts_source.rs", "result.retrieved_candidates.len()>=FOLLOWING_POST_FETCH_SIZE;"),
            ("sources/reverse_chron_posts_source.rs", "result.selected_candidates.iter().map(|c|c.tweet_id).filter(|&id|id>0).min();"),
            ("sources/reverse_chron_posts_source.rs", ".unwrap_or(BrandSafetyVerdict::MediumRisk)asi32,")]:
        need(text in flat[name], f"{name} no longer contains {text}")
    # The engine retains retrieved_candidates by default. Only Phoenix overrides that setting.
    need(users(r"fn retain_retrieved_candidates\b") == [engine, phoenix], "retain_retrieved_candidates changed")
    config, known = texts["home-mixer/params/config.rs"], {}
    for name, value in re.findall(r"pub const (\w+): usize =\s*([^;]+);", config):
        known[name] = eval(value, {"__builtins__": {}}, known)  # digits, names, + and - (digest checked above)
    lean = (ROOT / "Delivery.lean").read_text()
    for name, rust in CONSTANTS.items():
        got = re.search(rf"^def {name} : Nat := (\d+)$", lean, re.M)
        need(got and int(got.group(1)) == known[rust], f"Lean {name} is not Rust {rust}")
    return len(COMPILED) + len(READ)


def check_lean(tmp):
    text = (ROOT / "Delivery.lean").read_text()
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", text, flags=re.S)
    need(not re.search(FORBIDDEN, code), "Delivery.lean uses a forbidden word")
    need(re.findall(r"^import (.*)$", text, re.M) == ["Std"], "Delivery.lean must import only Std")
    run(["lean", "-R", ROOT, "-DwarningAsError=true", "-o", tmp / "Delivery.olean", ROOT / "Delivery.lean"], tmp)
    (tmp / "Audit.lean").write_text(AUDIT)
    theorems, axioms = 0, set()
    for line in run(["lean", "Audit.lean"], tmp, env={**os.environ, "LEAN_PATH": str(tmp)}).splitlines():
        kind, _, rest = line.partition(" ")
        if kind == "theorems":
            theorems = int(rest)
        elif kind == "axiom":
            axioms.add(rest)
    named = len(re.findall(r"^theorem ", text, re.M))
    need(theorems >= named > 0, f"audit saw {theorems} theorems, the file states {named}")
    need(axioms <= ALLOWED_AXIOMS, f"unexpected axioms {axioms - ALLOWED_AXIOMS}")
    return named, axioms


RUSTC = ["rustc", "--edition", "2024", "-A", "warnings"]
CRATES = """xai_home_mixer_proto xai_recsys_proto xai_ads_injection_proto xai_post_text xai_stats_receiver rustc_hash
xai_core_entities xai_feature_switches xai_decider tracing xai_x_thrift xai_safety_label_store xai_value_model
xai_urt_thrift night_owl_proto bytes tonic xai_stats_macro futures tokio xai_x_rpc strum""".split()


def externs(base):
    return [x for c in CRATES for x in ("--extern", f"{c}={base}/libstubs.rlib")]


def build_base(up, tmp):
    base = tmp / "base"
    base.mkdir()
    for name, text in (("macros", MACROS), ("stubs", STUBS), ("pipeline", PIPELINE)):
        (base / f"{name}.rs").write_text(text)
    run([*RUSTC, "--crate-type", "proc-macro", "--crate-name", "macros", "macros.rs"], base)
    (macros,) = (p for p in base.glob("*macros.*") if p.suffix in (".so", ".dylib", ".dll"))
    run([*RUSTC, "-O", "--crate-type", "rlib", "--crate-name", "stubs", "--extern", f"macros={macros}", "stubs.rs"], base)
    build_engine(up, base, base)
    build_main(up, base, base, base)
    used = set()
    for deps in ("engine.d", "harness.d"):
        used |= {Path(p).resolve() for p in (base / deps).read_text().replace("\\ ", "\0").split() if p.endswith(".rs")}
    root = up.resolve()
    used = {p.relative_to(root).as_posix() for p in used if p.is_relative_to(root)}
    need(used <= set(COMPILED), f"compiled files without a digest: {sorted(used - set(COMPILED))}")
    return base


def build_engine(up, base, out):
    run([*RUSTC, "-O", "-C", "debug-assertions", "--crate-type", "rlib", "--emit", "link,dep-info", "-L", base, "--crate-name",
         "engine", *externs(base), up / "candidate-pipeline/lib.rs"], out)
    run([*RUSTC, "--crate-type", "rlib", "-L", base, "--crate-name", "xai_candidate_pipeline", "--extern",
         f"engine={out}/libengine.rlib", base / "pipeline.rs"], out)


def build_main(up, base, engine, out):
    text = (up / "home-mixer/models/candidate.rs").read_text()
    start = text.index("    fn get_original_tweet_id(&self) -> u64 {")
    helpers = text[start:text.index("    fn as_score_info_no_prediction_scores(", start)]
    (out / "main.rs").write_text(MAIN.replace("@U@", up.as_posix()).replace("@HELPERS@", helpers))
    # Overflow checks stay on: an unexpected wrap becomes a panic, which the comparison reports.
    run([*RUSTC, "-O", "-C", "debug-assertions", "--emit", "link,dep-info", "--crate-name", "harness", *externs(base), "--extern",
         f"xai_candidate_pipeline={engine}/libxai_candidate_pipeline.rlib", "--extern", f"stubs={base}/libstubs.rlib",
         "-L", engine, "-L", base, "main.rs"], out)


def rust(binary, text):
    return run([binary], binary.parent, input=text).splitlines()


def lean_input(case, answer):
    """`least_movement` is checked against its contract, so Lean also reads what Rust returned."""
    if case[0] != "V" or answer == "PANIC":
        return case
    parts = answer.split(" | ")
    shown = parts[0].split()
    lost = [t.split(":")[0] for t in parts[3].split()] if len(parts) > 3 else []
    return " ".join([case, str(len(shown)), *(f"{'pa'.index(t[0])} {t[1:]}" for t in shown), str(len(lost)), *lost])


def lean(tmp, cases, answers):
    text = "\n".join(map(lean_input, cases, answers)) + "\n"
    return run(["lean", "--run", "Driver.lean"], tmp, input=text, env={**os.environ, "LEAN_PATH": str(tmp)}).splitlines()


def agree(case, answer, model):
    return answer != "PANIC" and (model.startswith("ok") if case[0] == "V" else model == answer)


def compare(tmp, harness, chunk, proofs):
    cases = gen(CASES, SEED + chunk).splitlines()
    answers = rust(harness, "\n".join(cases) + "\n")
    proofs.result()  # Lean needs the compiled module
    model = lean(tmp, cases, answers)
    need(len(cases) == len(answers) == len(model), f"chunk {chunk}: {len(cases)} cases, {len(answers)} Rust, {len(model)} Lean")
    for case, a, b in zip(cases, answers, model):
        need(agree(case, a, b), f"Rust and Lean differ\n  case {case[:900]}\n  rust {a[:900]}\n  lean {b[:900]}")
    return cases, answers, model


def build_changed(up, base, tmp):
    """One binary holding every rule in CHANGES. `CHANGE=n` switches on number n; without it X's rules apply."""
    work = tmp / "changed"
    tree = work / "x"
    for name in COMPILED:
        (tree / name).parent.mkdir(parents=True, exist_ok=True)
        text = (up / name).read_text()
        for number, (target, old, new) in enumerate(CHANGES):
            if target == name:
                need(old in text, f"rule missing in {name}: {old}")
                text = text.replace(old, f"(if ::tokio::changed({number}) {{ {new} }} else {{ {old} }})", 1)
        (tree / name).write_text(text)
    build_engine(tree, base, work)
    build_main(tree, base, work, work)
    return work / "harness"


def noticed(tmp, binary, number, results):
    """Differing cases in the first batch that has any, with rule `number` changed. `None` changes nothing."""
    env = {**os.environ, **({} if number is None else {"CHANGE": str(number)})}
    for cases, _, model in results:
        answers = run([binary], tmp, input="\n".join(cases) + "\n", env=env).splitlines()
        need(len(cases) == len(answers), f"changed rule {number} lost answers")
        if number is not None and CHANGES[number][0] == LEAST:
            pages = [(c, a) for c, a in zip(cases, answers) if c[0] == "V" and a != "PANIC"]
            count = sum(not m.startswith("ok") for m in lean(tmp, *zip(*pages)))
        else:
            count = sum(not agree(*row) for row in zip(cases, answers, model))
        if count:
            return count
    return 0


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up = Path(sys.argv[1]).resolve()
    files = check_source(up)
    print(f"source: {files} pinned files, {len(STAGES)} pipelines wired as modelled, {len(CONSTANTS)} constants equal")
    with TemporaryDirectory(prefix="delivery-") as name, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(name).resolve()
        (tmp / "Driver.lean").write_text(DRIVER)
        proofs, building = pool.submit(check_lean, tmp), pool.submit(build_base, up, tmp)
        base = building.result()
        changing = pool.submit(build_changed, up, base, tmp)
        comparing = [pool.submit(compare, tmp, base / "harness", k, proofs) for k in range(CHUNKS)]
        theorems, axioms = proofs.result()
        print(f"lean: {theorems} theorems, axioms used: {', '.join(sorted(axioms))}")
        results = [c.result() for c in comparing]
        kinds = Counter(c[0] for r in results for c in r[0])
        need(sum(m > "ok 0" for r in results for c, m in zip(r[0], r[2]) if c[0] == "V") > 100, "too few least_movement pages show ads")
        print(f"rust: {sum(kinds.values())} cases agree ({', '.join(f'{NAMES[k]} {n}' for k, n in sorted(kinds.items()))})")
        binary = changing.result()
        control = pool.submit(noticed, tmp, binary, None, results)
        counts = list(pool.map(lambda i: noticed(tmp, binary, i, results), range(len(CHANGES))))
        need(control.result() == 0, "the switchable binary differs with every switch off")
        missed = [CHANGES[i][:2] for i, n in enumerate(counts) if n == 0]
        need(not missed, f"the comparison did not notice these changes: {missed}")
        print(f"sensitivity: all {len(counts)} single rule changes were noticed, and none when nothing was changed")


if __name__ == "__main__":
    main()
