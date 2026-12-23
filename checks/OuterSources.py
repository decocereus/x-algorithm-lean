#!/usr/bin/env python3
"""Check OuterSources.lean and OuterSourceProof/ against an upstream checkout.

    python3 -B checks/OuterSources.py /path/to/x-algorithm

1. The 22 texts that the theorems run must equal upstream byte for byte, `Source::run` and the two `enable` texts of the pushed post too. What the
   theorems take from the text around them must hold: the names, the constructor's order, the imports of `warn!`, and that nothing else in these files
   gives an item. Each of a list of altered copies must be noticed. The texts of OuterSourceProof/Edited.lean must be upstream with one edit each.
2. Upstream's seven source files, the two of `frames/` that they call, `params`, the first two filters and the candidate-pipeline crate are compiled with
   stand-ins for the clients and the generated types. For random queries and answers of the clients, which may fail, panic or never come, the program gives
   what each source asks, what `source` and `Source::run` give, and how they end. Lean runs the parsed texts on the same cases. All must agree. A source that
   panics makes no further calls in Rust, and there only the calls up to the panic are compared.
3. All eight sources go through upstream's own `execute_stages` with their own `enable` and the first two filters. The first source is made up. Lean gives
   `early` of what the texts give. The kept and the removed items must agree, also when the pushed post cannot be looked up.
4. Compiled Rust and Lean must also agree on edited texts. Two programs share 25 edits, and each edit must change some case of its source alone.
5. A forged proof that an altered text parses to the published tree must fail when the kernel replays it.

This tests the reading of Rust and does not prove it. The generated types, `frames::eligible`, `RequestContext`, the serializer, the clients, the switches and
Tokio are stand-ins. The types of the requests are not in the release, so their fields without a value in the text are not compared.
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
CASES, EDIT_CASES, WORKERS = 6000, 1200, 4
HOME = "home-mixer/"
ADS, WHO, PROMPTS, PUSH, STRATO, DIRECT, SURVEY = (HOME + f"sources/{n}_source.rs" for n in ("ads", "who_to_follow", "prompts", "push_to_home", "jetfuel_frame", "jetfuel_direct_frame", "feed_survey"))
SOURCES = {ADS: "AdsSource", WHO: "WhoToFollowSource", PROMPTS: "PromptsSource", PUSH: "PushToHomeSource", STRATO: "JetfuelFrameSource", DIRECT: "JetfuelDirectFrameSource", SURVEY: "FeedSurveySource"}
REQUEST, CONFIG, CATALOG = HOME + "frames/request.rs", HOME + "params/config.rs", HOME + "frames/catalog.rs"
PIPELINE, FILTER, TRAIT = HOME + "candidate_pipeline/for_you_candidate_pipeline.rs", HOME + "filters/push_to_home_dedup_filter.rs", "candidate-pipeline/source.rs"
MINE, CONDITIONS, RUN = "OuterSourceProof/Source.lean", "Activation.lean", "PathProof/Source.lean"
SOURCE = "    async fn source("
# Name in Lean, Lean file, upstream file, how the item starts.
ITEMS = [
    ("adsSource", MINE, ADS, SOURCE),
    ("adsRequest", MINE, ADS, "fn build_ad_index_request("),
    ("maxWhoToFollow", MINE, WHO, "const MAX_WHO_TO_FOLLOW_USERS"),
    ("excludedLimit", MINE, WHO, "const EXCLUDED_USER_IDS_LIMIT"),
    ("whoSource", MINE, WHO, SOURCE),
    ("whoRequest", MINE, WHO, "fn build_wtf_request("),
    ("whoExcluded", MINE, WHO, "fn get_excluded_user_ids("),
    ("promptsSource", MINE, PROMPTS, SOURCE),
    ("promptsRequest", MINE, PROMPTS, "fn build_get_injections_request("),
    ("maxRepliers", MINE, PUSH, "const MAX_REPLIERS"),
    ("pushSource", MINE, PUSH, SOURCE),
    ("topRepliers", MINE, PUSH, "    async fn fetch_top_repliers("),
    ("frameSource", MINE, STRATO, SOURCE),
    ("viaStrato", MINE, STRATO, "fn via_strato("),
    ("directSource", MINE, DIRECT, SOURCE),
    ("viaJetfuel", MINE, DIRECT, "fn via_jetfuel("),
    ("jetfuelView", MINE, DIRECT, "pub(crate) fn view("),
    ("frameRequests", MINE, REQUEST, "pub fn requests("),
    ("collectFrames", MINE, REQUEST, "pub fn collect("),
    ("surveySource", MINE, SURVEY, SOURCE),
    ("surveyPosition", MINE, CONFIG, "pub const FEED_SURVEY_POSITION"),
    ("maxFrames", MINE, CONFIG, "pub const MAX_JETFUEL_FRAMES_PER_RESPONSE"),
    ("PushToHomeSource", CONDITIONS, PUSH, "    fn enable("),
    ("PushToHomeDedupFilter", CONDITIONS, FILTER, "    fn enable("),
    ("sourceRun", RUN, TRAIT, "    async fn run("),
]
FILE_OF = {n: f for n, _, f, _ in ITEMS}
FALLBACK = """            Some(Ok(None)) => {
                return Ok(vec![FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Post(ScoredPost {
                        tweet_id: focal_tweet_id,
                        ..Default::default()
                    })),
                }]);
            }
"""
# Text that must be there once, outside the tests.
AROUND = {
    **{file: [f"impl Source<ScoredPostsQuery, FeedItem> for {name} {{\n"] for file, name in SOURCES.items()},
    TRAIT: ["    async fn source(&self, query: &Q) -> Result<Vec<C>, String>;\n"],
    REQUEST: ["pub type FetchedPayload = Result<Option<(String, i32)>, String>;\n", "    pub occurrence: u32,\n", "const MAX_ORGANIC_FEED_LEN: usize = FOR_YOU_MAX_RESULT_SIZE - MAX_JETFUEL_FRAMES_PER_RESPONSE;\n"],
    CATALOG: ["pub enum Fetch {\n    Strato,\n    Jetfuel { height: i32 },\n}\n"],
    FILTER: ["impl Filter<ScoredPostsQuery, FeedItem> for PushToHomeDedupFilter {\n"],
}
AROUND[PUSH] = AROUND[PUSH] + ["use tracing::warn;\n"]
AROUND[REQUEST] = AROUND[REQUEST] + ["use tracing::warn;\n"]
# The variants of `feed_item::Item` that each file writes outside its tests.
WRITES = {ADS: ["Ad"], WHO: ["WhoToFollow"], PROMPTS: ["Prompt"], PUSH: ["PushToHome"], STRATO: [], DIRECT: [], REQUEST: ["Frame"], SURVEY: ["FeedSurvey"]}
# Edits that Rust and Lean both run: item, old text, new text. No two of a group are in one item, and those of a group go into one program. `Post` and `Fallback` are those of OuterSourceProof/Edited.lean.
GROUPS = [
    {"only the first ad": ("adsSource", "            .into_iter()\n            .map(|ad|", "            .into_iter()\n            .take(1)\n            .map(|ad|"),
     "no native signal": ("adsRequest", "!g.gsig_native.is_empty() ||", "g.gsig_native.is_empty() ||"),
     "two users": ("maxWhoToFollow", "= 3;", "= 2;"),
     "other modules excluded": ("whoExcluded", "entry.entity_type == EntityIdType", "entry.entity_type != EntityIdType"),
     "an empty device": ("promptsRequest", "if query.device_id.is_empty()", "if !query.device_id.is_empty()"),
     "a prompt further down": ("promptsSource", "position: 0,", "position: 5,"),
     "Fallback": ("pushSource", "            Some(Ok(None)) => return Ok(vec![]),\n", FALLBACK),
     "only the author": ("topRepliers", "id != author_id", "id == author_id"),
     "frames in another order": ("frameRequests", "let recurring = !matches!", "let recurring = matches!"),
     "empty payloads shown": ("collectFrames", "if !payload.is_empty()", "if payload.is_empty()"),
     "a view without its user": ("jetfuelView", "query.user_id != 0", "query.user_id == 0"),
     "the survey one down": ("surveySource", "FEED_SURVEY_POSITION as i32", "0"),
     # Then `let Fetch::Jetfuel { height } = .. else` takes its other way, which it never does with the published text.
     "frames of the other source": ("viaJetfuel", "matches!(", "!matches!("),
     "the other product": ("whoRequest", "RequestType::Following => (", "RequestType::ScoredPosts => (")},
    {"ads at position 1": ("adsSource", "position: 0,", "position: 1,"),
     "one surface": ("adsRequest", "RequestType::Following => ProductSurface::HomeTimelineLatest", "RequestType::Following => ProductSurface::HomeTimelineRanking"),
     "no limit of users": ("whoSource", "\n            .truncate(MAX_WHO_TO_FOLLOW_USERS);", "\n            .truncate(EXCLUDED_USER_IDS_LIMIT);"),
     "three users excluded": ("excludedLimit", "= 200;", "= 3;"),
     "the other timeline": ("promptsRequest", "RequestType::Following => DisplayLocation", "RequestType::RankedFollowing => DisplayLocation"),
     "repliers of replies": ("pushSource", "let is_root = core_data", "let is_root = !core_data"),
     "one replier": ("maxRepliers", "= 3;", "= 1;"),
     "two frames": ("maxFrames", "= 8;", "= 2;"),
     "the same card": ("frameRequests", "last_served.wrapping_add(1)", "last_served.wrapping_add(0)"),
     "frames that are not from Strato": ("viaStrato", "frame.fetch == Fetch::Strato", "frame.fetch != Fetch::Strato"),
     "one failure fails all": ("collectFrames", "    if items.is_empty() {\n        return Err", "    if !items.is_empty() {\n        return Err")},
]
KEPT = {"adsSource": ("Item::Ad(ad)", "Item::Post(ad)"), "pushSource": GROUPS[0]["Fallback"][1:]}


def fail(text):
    raise SystemExit(f"OuterSources: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def read_files(up):
    return {n: (up / n).read_bytes().decode() for n in {*FILE_OF.values(), *AROUND, PIPELINE}}


def outside_tests(text):
    return text.split("#[cfg(test)]")[0]


def upstream(files):
    return {name: ServerPath.grab(outside_tests(files[file]), start, file) for name, _, file, start in ITEMS}


def items_of(path, macro):
    text = (ROOT / path).read_bytes().decode()
    return dict(re.findall("^" + macro + r' (\w+) r##"(.*?)"##$', text, re.M | re.S))


def embedded():
    mine = items_of(MINE, "source_item")
    need(list(mine) == [n for n, file, _, _ in ITEMS if file == MINE], f"{MINE} does not hold the 22 items alone")
    rest = {CONDITIONS: items_of(CONDITIONS, "rust_item"), RUN: items_of(RUN, r"\w+_item")}
    return {**mine, **{n: rest[file].get(n) for n, file, _, _ in ITEMS if file != MINE}}


def problems(files, have):
    try:
        want = upstream(files)
    except (ValueError, SystemExit) as e:
        return [str(e)]
    bad = [f"{n} is not upstream's text" for n in want if have.get(n) != want[n]]
    for file, texts in AROUND.items():
        bad += [f"{file}: {t.strip()[:70]!r} is there {outside_tests(files[file]).count(t)} times" for t in texts if outside_tests(files[file]).count(t) != 1]
    for file, wanted in WRITES.items():
        found = re.findall(r"\bItem::(\w+)", outside_tests(files[file]))
        bad += [] if found == wanted else [f"{file} writes {found}"]
    # Only `source` and `enable` of the trait are given. So `run` is the default one.
    for file in SOURCES:
        head = f"impl Source<ScoredPostsQuery, FeedItem> for {SOURCES[file]} {{"
        if outside_tests(files[file]).count(head) != 1:
            bad.append(f"{file} has no {head!r}")
            continue
        body = ServerPath.grab(outside_tests(files[file]), head, file)
        found = re.findall(r"^    (?:async )?fn (\w+)", body, re.M)
        bad += [] if found == ["enable", "source"] else [f"{file} gives {found}"]
    order = re.findall(r"^            Box::new\((\w+Source)\b", outside_tests(files[PIPELINE]), re.M)
    bad += [] if order == ["ScoredPostsSource", *SOURCES.values()] else [f"the sources of For You are {order}"]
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
    more = [(PUSH, "impl PushToHomeSource {\n", "impl PushToHomeSource {\n    fn other() -> feed_item::Item { feed_item::Item::Post(ScoredPost::default()) }\n"),
            (SURVEY, "    async fn source(", "    async fn run(&self) {}\n\n    async fn source("),
            (PIPELINE, "Box::new(PromptsSource", "Box::new(OtherSource")]
    for file, old, new in more:
        need(files[file].count(old) >= 1 and problems({**files, file: files[file].replace(old, new, 1)}, have), f"{file}: {new[:60]!r} went unnoticed")
        count += 1
    return count


# --- Rust ---------------------------------------------------------------------------

def stand_ins():
    """The stand-ins of checks/Delivery.py, with the payloads and services that the seven sources use."""
    text = Delivery.STUBS
    def put(old, new):
        nonlocal text
        need(text.count(old) == 1, f"checks/Delivery.py: {old[:60]!r} is there {text.count(old)} times")
        text = text.replace(old, new)
    put("pub struct WhoToFollowModule { pub id: u64 }", """pub struct WhoToFollowModule { pub who_to_follow_response: Option<AccountRecommendationsMixerResponse> }
#[derive(Clone, Debug, Default, PartialEq)] pub struct UserRecommendation { pub user_id: i64 }
#[derive(Clone, Debug, Default, PartialEq)] pub struct AccountRecommendationsMixerResponse { pub user_recommendations: Vec<UserRecommendation>, pub rest: i64 }""")
    put("pub struct Prompt { pub id: u64 }", "pub struct Prompt { pub injection: Vec<i64> }")
    put("pub struct PushToHomePost { pub id: u64 }", "pub struct PushToHomePost { pub tweet_id: u64, pub author_id: u64, pub in_reply_to_tweet_id: u64, pub conversation_id: u64, pub facepile_user_ids: Vec<u64>, pub served_type: i32 }")
    put("pub struct FeedSurvey { pub id: u64 }", "pub struct FeedSurvey {}")
    put("FollowingInNetwork = 3 }", "FollowingInNetwork = 3, ForYouPushToHome = 9 }")
    text, n = re.subn(r"pub struct AdIndexInfo \{.*?\}", "pub struct AdIndexInfo { pub post_id: i64, pub author_id: i64 }", text, flags=re.S)
    need(n == 1, "checks/Delivery.py has another AdIndexInfo")
    put("pub fn global_stats_receiver() -> Option<&'static Receiver> { None }", """pub static STATS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub fn global_stats_receiver() -> Option<&'static Receiver> { STATS.load(std::sync::atomic::Ordering::Relaxed).then_some(&Receiver) }""")
    put("pub struct Decider;", "#[derive(Clone)] pub struct Decider(pub bool);\nimpl Decider { pub fn enabled(&self, name: &str) -> bool { assert_eq!(name, \"sr router\"); self.0 } }")
    put("pub enum EntityIdType { ENTRY_POINT_PIVOT, OTHER }", "pub enum EntityIdType { ENTRY_POINT_PIVOT, WHO_TO_FOLLOW, OTHER }")
    put("pub struct Ids { pub impression_id: Option<String> }", "pub struct Ids { pub impression_id: Option<String>, pub user_id: Option<i64> }")
    # Polled from the first to the last, as `join_all` of `futures` does. The clients count their calls.
    put("for (f, r) in self.0.iter_mut().rev() {", "for (f, r) in self.0.iter_mut() {")
    return text + r'''
#[derive(Clone, Debug, Default)] pub struct GoogleSdk { pub gsig_native: String, pub gsigs_native: Vec<String> }
#[derive(Clone, Debug, Default)] pub struct DspClientContext { pub google_sdk: Option<GoogleSdk>, pub rest: () }
#[derive(Clone, Copy)] pub enum ProductSurface { HomeTimelineRanking = 21, HomeTimelineLatest = 22, HomeTimelineRankedFollowing = 23 }
#[derive(Clone, Debug, Default)] pub struct ClientContext { pub user_id: i64, pub app_id: i64, pub country_code: String, pub language_code: String, pub ip_address: String, pub user_agent: String, pub user_roles: Vec<String>,
    pub device_id: String, pub mobile_device_id: String, pub mobile_device_ad_id: String, pub client_version: String, pub time_zone: String, pub rest: () }
#[derive(Clone, Debug, Default)] pub struct AdIndexRequest { pub user_id: i64, pub product_surface: i32, pub dsp_client_context: Option<DspClientContext>, pub client_seen_post_ids: Vec<i64>, pub feed_request_context: i32,
    pub feed_cursor_direction: i32, pub client_context: Option<ClientContext>, pub rest: () }
pub struct AdIndexResponse { pub ad_info: Vec<AdIndexInfo> }
pub trait GetTwitterContextViewer { fn get_viewer(&self) -> Option<TwitterContextViewer>; }
#[derive(Clone, Debug, Default)] pub struct TwitterContextViewer { pub user_id: i64 }
#[derive(Clone, Copy)] pub enum FeedRequestContext { C0 = 0, C1 = 1, C2 = 2, C3 = 3 }
'''


MIXER = r'''pub use stubs::{AccountRecommendationsMixerResponse, UserRecommendation};
#[derive(Clone, Debug, Default)] pub struct ClientContext { pub user_id: Option<i64>, pub app_id: Option<i64>, pub country_code: Option<String>, pub language_code: Option<String>, pub ip_address: Option<String>, pub user_agent: Option<String>, pub rest: () }
#[derive(Clone, Debug, Default)] pub struct WhoToFollowReactiveContext { pub excluded_user_ids: Vec<i64>, pub followed_user_id: Option<i64>, pub dismissed_user_id: Option<i64> }
#[derive(Clone, Debug, Default)] pub struct HomeWhoToFollowProductContext { pub wtf_reactive_context: Option<WhoToFollowReactiveContext> }
#[derive(Clone, Debug, Default)] pub struct HomeReverseChronWhoToFollowProductContext { pub wtf_reactive_context: Option<WhoToFollowReactiveContext> }
pub mod product_context { #[derive(Clone, Debug)] pub enum Context { HomeWhoToFollowProductContext(super::HomeWhoToFollowProductContext), HomeReverseChronWhoToFollowProductContext(super::HomeReverseChronWhoToFollowProductContext) } }
#[derive(Clone, Debug, Default)] pub struct ProductContext { pub context: Option<product_context::Context> }
#[derive(Clone, Copy)] pub enum Product { HomeWhoToFollow = 31, HomeReverseChronWhoToFollow = 32 }
#[derive(Clone, Debug, Default)] pub struct AccountRecommendationsMixerRequest { pub client_context: Option<ClientContext>, pub product: i32, pub debug_params: Option<()>, pub cursor: Option<()>, pub product_context: Option<ProductContext> }
'''
THRIFT = r'''pub fn serialize_binary(x: &injection_service::Injection) -> Result<Vec<i64>, String> { if x.bad { Err("down".into()) } else { Ok(vec![x.id]) } }
pub mod injection_service { use std::collections::BTreeSet;
    #[derive(Clone, Debug)] pub struct Injection { pub id: i64, pub bad: bool }
    #[derive(Clone, Debug, Default)] pub struct ClientContext { pub user_id: Option<i64>, pub client_application_id: Option<i64>, pub device_id: Option<String>, pub country_code: Option<String>, pub language_code: Option<String>, pub user_agent: Option<String>, pub ip_address: Option<String> }
    #[derive(Clone, Copy, Debug)] pub enum DisplayLocation { HOME_TIMELINE, HOME_LATEST_TIMELINE }
    #[derive(Clone, Debug)] pub struct DisplayContext { pub display_location: DisplayLocation, pub timeline_id: Option<i64> }
    #[derive(Clone, Debug)] pub struct RequestTargetingContext { pub ranking_disabler_with_latest_controls_avaliable: Option<bool>, pub is_empty_state: Option<bool>, pub is_first_request_after_signup: Option<bool>, pub is_end_of_timeline: Option<bool> }
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum PromptType { INLINE_PROMPT, FULL_COVER, HALF_COVER, RELEVANCE_PROMPT }
    #[derive(Clone)] pub struct GetInjectionsRequest { pub client_context: ClientContext, pub display_context: DisplayContext, pub request_targeting_context: Option<RequestTargetingContext>, pub user_roles: Option<Vec<String>>, pub supported_prompt_types: Option<BTreeSet<PromptType>> }
    impl std::fmt::Debug for GetInjectionsRequest { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.debug_struct("GetInjectionsRequest").field("client_context", &self.client_context).field("display_context", &self.display_context)
        .field("request_targeting_context", &self.request_targeting_context).field("user_roles", &self.user_roles).field("supported_prompt_types", &self.supported_prompt_types.as_ref().map(|s| s.iter().collect::<Vec<_>>())).finish() } } }
'''
# Two modules of the component library that are not in the release.
LIBRARY = r'''#![allow(unused)]
pub use engine::*;
pub mod component_library {
  pub mod clients { use stubs::{async_trait, TwitterContextViewer};
    pub struct ScoredReply { pub author_id: Option<i64> }
    #[async_trait] pub trait ReplyMixerClient: Send + Sync { async fn get_scored_replies(&self, viewer: u64, focal: u64, root: u64, author: u64) -> Result<Vec<ScoredReply>, String>; }
    #[async_trait] pub trait StratoClient { async fn get_jetfuel_payload(&self, route: &str, viewer: Option<&TwitterContextViewer>) -> Result<Option<(String, i32)>, String>; }
    #[derive(Clone, Debug, Default)] pub struct JetfuelView { pub client_app_id: i64, pub client_version: String, pub user_agent: String, pub locale: String, pub country_code: String, pub user_id: Option<u64>, pub rest: () }
    #[async_trait] pub trait JetfuelClient: Send + Sync { async fn fetch_payload(&self, route: &str, view: &JetfuelView) -> Result<Option<String>, String>; } }
  pub mod utils { pub fn current_time_to_id() -> i64 { 1_000_000 } pub fn time_from_id(id: u64) -> std::time::SystemTime { std::time::UNIX_EPOCH }
    pub mod client_utils { use stubs::FeedRequestContext;
        pub struct RequestContext(pub u8); impl RequestContext { pub fn parse(s: &str) -> Self { Self(s.strip_prefix("w").map_or(0, |k| k.parse::<u8>().unwrap())) } }
        impl From<RequestContext> for FeedRequestContext { fn from(c: RequestContext) -> Self { [Self::C0, Self::C1, Self::C2, Self::C3][c.0 as usize % 4] } }
        #[derive(Clone, Copy)] pub enum Direction { None = 40, Top = 41, Bottom = 42 }
        pub fn feed_cursor_direction(c: Option<&i64>) -> Direction { match c { None => Direction::None, Some(c) if c % 2 == 0 => Direction::Top, _ => Direction::Bottom } } } } }
'''

MAIN = r'''#![allow(dead_code, unused, async_fn_in_trait)]
#[path = "@CONFIG@"] mod config;
mod params { pub use crate::config::*; use xai_feature_switches::param; param!(EnableAdsSource, bool, "a", false); param!(EnableWhoToFollowModule, bool, "b", false); param!(EnablePrompts, bool, "c", false); param!(EnableFeedSurvey, bool, "d", false);
    param!(EnableOrganicSameAuthorAdFilter, bool, "e", true); }
mod filters { #[path = "@U@/home-mixer/filters/organic_same_author_ad_filter.rs"] pub mod author; #[path = "@U@/home-mixer/filters/push_to_home_dedup_filter.rs"] pub mod push; }
mod sources { #[path = "@ADS@"] pub mod ads; #[path = "@WHO@"] pub mod who; #[path = "@PROMPTS@"] pub mod prompts; #[path = "@PUSH@"] pub mod push; #[path = "@STRATO@"] pub mod strato; #[path = "@DIRECT@"] pub mod direct; #[path = "@SURVEY@"] pub mod survey; }
mod frames { #[path = "@REQUEST@"] pub mod request; #[path = "@U@/home-mixer/frames/placement.rs"] pub mod placement; #[path = "@U@/home-mixer/frames/served.rs"] pub mod served;
    pub mod catalog { use super::placement::Placement; use crate::models::query::ScoredPostsQuery; #[derive(Clone, Copy, Debug, PartialEq, Eq)] @FETCH@
        pub struct FrameDef { pub route: &'static str, pub fetch: Fetch, pub is_dismissible: bool, pub placement_id: i64, pub placement: Placement }
        pub fn eligible(q: &ScoredPostsQuery) -> impl Iterator<Item = &'static FrameDef> + '_ { q.frames.iter().copied() } }
    pub use catalog::*; pub use placement::Placement; pub use request::*; pub use served::*; }
mod clients { use stubs::*;
    pub mod ad_index_client { use stubs::*; pub const SR_ROUTER_DECIDER: &str = "sr router"; #[async_trait] pub trait AdIndexClient { async fn get_eligible_ads(&self, r: AdIndexRequest, router: bool) -> Result<AdIndexResponse, String>; } }
    pub mod who_to_follow_client { use stubs::*; use xai_account_recommendations_mixer_proto::AccountRecommendationsMixerRequest as R; #[async_trait] pub trait WhoToFollowClient { async fn get_wtf_recommendations(&self, r: R) -> Result<AccountRecommendationsMixerResponse, String>; } }
    pub mod prompts_client { use stubs::*; use xai_prompts_thrift::injection_service::*; #[async_trait] pub trait PromptsClient { async fn get_injections(&self, r: GetInjectionsRequest) -> Result<Vec<Injection>, String>; } }
    pub mod tweet_entity_service_client { use stubs::*; #[derive(Clone)] pub struct PureCoreData { pub author_id: u64, pub in_reply_to_tweet_id: Option<u64>, pub conversation_id: Option<u64> }
        #[async_trait] pub trait TESClient { async fn get_tweet_core_datas(&self, ids: Vec<u64>) -> std::collections::HashMap<u64, Result<Option<PureCoreData>, String>>; } } }
mod models { pub mod query { use stubs::*;
    #[derive(Clone, Copy, Default, PartialEq, Eq)] pub enum RequestType { #[default] ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores }
    #[derive(Clone, Default)] pub struct ScoredPostsQuery { pub user_id: u64, pub request_type: RequestType, pub client_app_id: i32, pub country_code: String, pub language_code: String, pub ip_address: String, pub user_agent: String, pub device_id: String, pub mobile_device_id: String,
        pub mobile_device_ad_id: String, pub client_version: String, pub time_zone_name: String, pub request_context: String, pub user_roles: Vec<String>, pub seen_ids: Vec<u64>, pub dsp_client_context: Option<DspClientContext>, pub decider: Option<Decider>, pub cursor: Option<i64>,
        pub served_history: Vec<served_history::ServedHistory>, pub push_to_home_post_id: Option<u64>, pub params: Params, pub is_preview: bool, pub who_to_follow_eligible: bool, pub feed_survey_eligible: bool, pub frames: Vec<&'static crate::frames::FrameDef> }
    impl std::fmt::Debug for ScoredPostsQuery { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Query") } }
    impl GetTwitterContextViewer for ScoredPostsQuery { fn get_viewer(&self) -> Option<TwitterContextViewer> { Some(TwitterContextViewer { user_id: self.user_id as i64 }) } }
    impl xai_candidate_pipeline::candidate_pipeline::PipelineQuery for ScoredPostsQuery { fn params(&self) -> &Params { &self.params } fn decider(&self) -> Option<&Decider> { None } }
} }
use models::query::{RequestType, ScoredPostsQuery as Q}; use params::*; use stubs::*; use feed_item::Item; use frames::{Fetch, FrameDef, Placement}; use clients::{ad_index_client::*, who_to_follow_client::*, prompts_client::*, tweet_entity_service_client::*};
use std::{collections::HashMap, sync::{Arc, Mutex, atomic::{AtomicUsize, Ordering::Relaxed}}, task::{Context, Poll, Waker}, future::Future}; use xai_candidate_pipeline::{candidate_pipeline::{CandidatePipeline, PipelineStage}, filter::Filter, hydrator::Hydrator, query_hydrator::QueryHydrator,
    scorer::Scorer, selector::{Selector, SelectResult}, side_effect::SideEffect, source::Source, component_library::clients::*};
use xai_account_recommendations_mixer_proto::AccountRecommendationsMixerRequest; use xai_prompts_thrift::injection_service::{GetInjectionsRequest, Injection};

struct In<'a>(std::str::SplitAsciiWhitespace<'a>);
impl In<'_> {
    fn n(&mut self) -> i128 { self.0.next().expect("short line").parse().unwrap() } fn u(&mut self) -> u64 { self.n().try_into().unwrap() } fn i(&mut self) -> i64 { self.n().try_into().unwrap() } fn b(&mut self) -> bool { self.n() != 0 }
    fn s(&mut self) -> String { match self.n() { 0 => String::new(), k => format!("w{k}") } }
    fn many<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Vec<T> { let n = self.n(); (0..n).map(|_| f(self)).collect() }
    fn opt<T>(&mut self, f: impl Fn(&mut Self) -> T) -> Option<T> { let some = self.b(); let x = f(self); some.then_some(x) }
}
/// How one call ends: 0 answers, 1 fails, 2 panics, 3 never comes back, 4 answers later.
async fn end<T>(how: u64, x: T) -> Result<T, String> { match how { 1 => return Err("down".into()), 2 => panic!("client"), 3 => std::future::pending::<()>().await,
    4 => { let mut waited = false; std::future::poll_fn(|_| if waited { Poll::Ready(()) } else { waited = true; Poll::Pending }).await } _ => {} } Ok(x) }
#[derive(Clone)] struct Clients { how: Vec<u64>, ads: Vec<AdIndexInfo>, users: Vec<UserRecommendation>, rest: i64, injections: Vec<Injection>, core: Vec<(u64, Result<Option<PureCoreData>, String>)>, replies: Vec<Option<i64>>, fetches: Vec<(u64, Option<(String, i32)>)>, calls: [Arc<AtomicUsize>; 2], log: Arc<Mutex<Vec<String>>> }
impl Clients { fn say(&self, s: String) { self.log.lock().unwrap().push(s) } fn fetch(&self, which: usize) -> (u64, Option<(String, i32)>) { self.fetches[self.calls[which].fetch_add(1, Relaxed) % self.fetches.len()].clone() } }
#[async_trait] impl AdIndexClient for Clients { async fn get_eligible_ads(&self, r: AdIndexRequest, router: bool) -> Result<AdIndexResponse, String> { self.say(format!("ads {router} {r:?}")); end(self.how[0], AdIndexResponse { ad_info: self.ads.clone() }).await } }
#[async_trait] impl WhoToFollowClient for Clients { async fn get_wtf_recommendations(&self, r: AccountRecommendationsMixerRequest) -> Result<AccountRecommendationsMixerResponse, String> { self.say(format!("who {r:?}")); end(self.how[1], AccountRecommendationsMixerResponse { user_recommendations: self.users.clone(), rest: self.rest }).await } }
#[async_trait] impl PromptsClient for Clients { async fn get_injections(&self, r: GetInjectionsRequest) -> Result<Vec<Injection>, String> { self.say(format!("prompts {r:?}")); end(self.how[2], self.injections.clone()).await } }
#[async_trait] impl TESClient for Clients { async fn get_tweet_core_datas(&self, ids: Vec<u64>) -> HashMap<u64, Result<Option<PureCoreData>, String>> { self.say(format!("core {ids:?}")); end(self.how[3], self.core.iter().cloned().collect()).await.unwrap() } }
#[async_trait] impl ReplyMixerClient for Clients { async fn get_scored_replies(&self, viewer: u64, focal: u64, root: u64, author: u64) -> Result<Vec<ScoredReply>, String> { self.say(format!("replies {viewer} {focal} {root} {author}")); end(self.how[4], self.replies.iter().map(|&author_id| ScoredReply { author_id }).collect()).await } }
#[async_trait] impl StratoClient for Clients { async fn get_jetfuel_payload(&self, route: &str, viewer: Option<&TwitterContextViewer>) -> Result<Option<(String, i32)>, String> { let f = self.fetch(0); self.say(format!("strato {route} {}", viewer.unwrap().user_id)); end(f.0, f.1).await } }
#[async_trait] impl JetfuelClient for Clients { async fn fetch_payload(&self, route: &str, view: &JetfuelView) -> Result<Option<String>, String> { let f = self.fetch(1); self.say(format!("jetfuel {route} {view:?}")); end(f.0, f.1.map(|p| p.0)).await } }

/// Poll until it is done. A future that is still pending after a hundred rounds never ends here.
fn drive<T>(f: impl Future<Output = T>) -> Option<Option<T>> { std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut f = std::pin::pin!(f); for _ in 0..100 { if let Poll::Ready(x) = f.as_mut().poll(&mut Context::from_waker(Waker::noop())) { return Some(x); } } None })).ok() }
fn item(x: &FeedItem) -> String { match &x.item { Some(Item::Post(p)) => format!("{}:P{},{},{}", x.position, p.tweet_id, p.author_id, p.retweeted_tweet_id), _ => format!("{x:?}") } }
fn items(xs: &[FeedItem]) -> String { xs.iter().map(item).collect::<Vec<_>>().join("; ") }
fn show(x: Option<Option<Result<Vec<FeedItem>, String>>>) -> String { match x { None => "PANIC".into(), Some(None) => "NEVER".into(), Some(Some(Ok(l))) => format!("Ok {}", items(&l)), Some(Some(Err(e))) => format!("Err {e}") } }

struct Give(Vec<FeedItem>); #[async_trait] impl Source<Q, FeedItem> for Give { async fn source(&self, _: &Q) -> Result<Vec<FeedItem>, String> { Ok(self.0.clone()) } }
struct Same; impl Selector<Q, FeedItem> for Same { fn score(&self, _: &FeedItem) -> f64 { 0.0 } fn select(&self, _: &Q, c: Vec<FeedItem>) -> SelectResult<FeedItem> { SelectResult { selected: c, non_selected: vec![] } } }
struct ForYou { sources: Vec<Box<dyn Source<Q, FeedItem>>>, filters: Vec<Box<dyn Filter<Q, FeedItem>>> }
impl CandidatePipeline<Q, FeedItem> for ForYou {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &[] } fn sources(&self) -> &[Box<dyn Source<Q, FeedItem>>] { &self.sources } fn hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] }
    fn filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &self.filters } fn scorers(&self) -> &[Box<dyn Scorer<Q, FeedItem>>] { &[] } fn selector(&self) -> &dyn Selector<Q, FeedItem> { &Same }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &[] }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, FeedItem>>>> { Arc::new(vec![]) } fn result_size(&self) -> usize { 10_000 } }

fn run(line: &str) -> String { let r = &mut In(line.split_ascii_whitespace()); let which = r.u() as usize;
    let mut q = Q { user_id: r.u(), request_type: [RequestType::ForYou, RequestType::RankedFollowing, RequestType::Following, RequestType::ScoredPosts, RequestType::PhoenixScores][r.u() as usize], client_app_id: r.i() as i32, country_code: r.s(), language_code: r.s(), ip_address: r.s(), user_agent: r.s(),
        device_id: r.s(), mobile_device_id: r.s(), mobile_device_ad_id: r.s(), client_version: r.s(), time_zone_name: r.s(), request_context: r.s(), user_roles: r.many(In::s), seen_ids: r.many(In::u), ..Default::default() };
    q.dsp_client_context = r.opt(|r| DspClientContext { google_sdk: r.opt(|r| GoogleSdk { gsig_native: r.s(), gsigs_native: r.many(In::s) }), rest: () });
    q.decider = match r.u() { 0 => None, k => Some(Decider(k == 2)) }; q.cursor = r.opt(In::i);
    q.served_history = r.many(|r| served_history::ServedHistory { entries: r.many(|r| served_history::Entry { entity_type: [served_history::EntityIdType::ENTRY_POINT_PIVOT, served_history::EntityIdType::WHO_TO_FOLLOW, served_history::EntityIdType::OTHER][r.u() as usize],
        item_ids: r.opt(|r| r.many(|r| served_history::Ids { user_id: r.opt(In::i), impression_id: r.opt(|r| format!("r{}?i={}", r.u(), r.u())) })) }) });
    q.push_to_home_post_id = r.opt(In::u);
    let c = Clients { how: r.many(In::u), ads: r.many(|r| AdIndexInfo { post_id: r.i(), author_id: r.i() }), users: r.many(|r| UserRecommendation { user_id: r.i() }), rest: r.i(), injections: r.many(|r| Injection { id: r.i(), bad: r.b() }),
        core: r.many(|r| (r.u(), { let kind = r.u(); let c = PureCoreData { author_id: r.u(), in_reply_to_tweet_id: r.opt(In::u), conversation_id: r.opt(In::u) }; match kind { 0 => Ok(None), 1 => Ok(Some(c)), _ => Err("down".into()) } })), replies: r.many(|r| r.opt(In::i)),
        fetches: vec![], calls: Default::default(), log: Default::default() };
    q.frames = r.many(|r| &*Box::leak(Box::new(FrameDef { route: Box::leak(format!("r{}", r.u()).into_boxed_str()), fetch: r.opt(In::i).map_or(Fetch::Strato, |h| Fetch::Jetfuel { height: h as i32 }), is_dismissible: r.b(), placement_id: r.i(),
        placement: { let (k, a, b, t) = (r.u(), r.u() as usize, r.u() as usize, r.b()); match k { 0 => Placement::Pinned { rank: a }, 1 => Placement::AtSlot { slot: a }, _ => Placement::EveryNItems { first_slot: a, interval: b, rotating: t } } } })));
    let c = Clients { fetches: r.many(|r| (r.u(), r.opt(|r| (r.s(), r.i() as i32)))), ..c };
    xai_stats_receiver::STATS.store(r.b(), Relaxed);
    let (ads, who, prompts, survey) = (r.b(), r.b(), r.b(), r.b()); q.params.set(EnableAdsSource, ads); q.params.set(EnableWhoToFollowModule, true); q.who_to_follow_eligible = who; q.params.set(EnablePrompts, prompts); q.params.set(EnableFeedSurvey, survey); q.feed_survey_eligible = true;
    let posts: Vec<_> = r.many(|r| FeedItem { position: 0, item: Some(Item::Post(ScoredPost { tweet_id: r.u(), author_id: r.u(), retweeted_tweet_id: r.u(), ..Default::default() })) });
    let max = FOR_YOU_MAX_RESULT_SIZE - MAX_JETFUEL_FRAMES_PER_RESPONSE;
    let table = q.frames.iter().map(|f| format!("{} {}", f.placement.occurrences(max), frames::resume_index(&q.served_history, f.route).map_or(-1, |n| n as i64))).collect::<Vec<_>>().join(" ");
    let all = |c: &Clients| -> Vec<Box<dyn Source<Q, FeedItem>>> { let c = Arc::new(c.clone()); vec![Box::new(sources::ads::AdsSource { ad_index_client: c.clone() }), Box::new(sources::who::WhoToFollowSource { who_to_follow_client: c.clone() }), Box::new(sources::prompts::PromptsSource { prompts_client: c.clone() }),
        Box::new(sources::push::PushToHomeSource { tes_client: c.clone(), reply_mixer_client: c.clone() }), Box::new(sources::strato::JetfuelFrameSource { strato_client: c.clone() }), Box::new(sources::direct::JetfuelDirectFrameSource { jetfuel_client: c.clone() }), Box::new(sources::survey::FeedSurveySource)] };
    let on = all(&c).iter().map(|s| if s.enable(&q) { '1' } else { '0' }).collect::<String>();
    let head = format!("{table} | {on}");
    if which < 7 {
        let one = show(drive(all(&c)[which].source(&q))); let asked = std::mem::take(&mut *c.log.lock().unwrap()).join(" & "); for n in &c.calls { n.store(0, Relaxed); }
        let two = show(drive(all(&c)[which].run(&q, PipelineStage::Source)));
        return format!("{head} | {asked} | {one} | {two}"); }
    let mut sources: Vec<Box<dyn Source<Q, FeedItem>>> = vec![Box::new(Give(posts))]; sources.extend(all(&c));
    let line = ForYou { sources, filters: vec![Box::new(filters::author::OrganicSameAuthorAdFilter), Box::new(filters::push::PushToHomeDedupFilter)] };
    match drive(line.execute(q)) { None => format!("{head} | PANIC"), Some(None) => format!("{head} | NEVER"), Some(Some(o)) => format!("{head} | {} > {}", items(&o.selected_candidates), items(&o.filtered_candidates)) } }
fn main() { std::panic::set_hook(Box::new(|_| {})); let mut s = String::new(); std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap(); for l in s.lines() { println!("{}", run(l)); } }
'''
MARKS = {"@ADS@": ADS, "@WHO@": WHO, "@PROMPTS@": PROMPTS, "@PUSH@": PUSH, "@STRATO@": STRATO, "@DIRECT@": DIRECT, "@SURVEY@": SURVEY, "@REQUEST@": REQUEST, "@CONFIG@": CONFIG}


def build_base(up, tmp):
    base = tmp / "base"
    base.mkdir()
    for name, text in (("macros", Delivery.MACROS), ("stubs", stand_ins()), ("pipeline", LIBRARY), ("mixer", MIXER), ("thrift", THRIFT)):
        (base / f"{name}.rs").write_text(text)
    Delivery.run([*Delivery.RUSTC, "--crate-type", "proc-macro", "--crate-name", "macros", "macros.rs"], base)
    macros = next(p for p in base.glob("*macros.*") if p.suffix in (".so", ".dylib", ".dll"))
    lib = [*Delivery.RUSTC, "-L", base, "--crate-type", "rlib", "--crate-name"]
    Delivery.run([*lib, "stubs", "--extern", f"macros={macros}", "stubs.rs"], base)
    Delivery.run([*lib, "xai_account_recommendations_mixer_proto", "--extern", f"stubs={base}/libstubs.rlib", "mixer.rs"], base)
    Delivery.run([*lib, "xai_prompts_thrift", "thrift.rs"], base)
    Delivery.run([*lib, "engine", *Delivery.externs(base), up / "candidate-pipeline/lib.rs"], base)
    Delivery.run([*lib, "xai_candidate_pipeline", "--extern", f"engine={base}/libengine.rlib", "--extern", f"stubs={base}/libstubs.rlib", "pipeline.rs"], base)
    return base


def build(up, base, out, files, texts=None):
    """The program with the seven sources. `texts` gives other text for some of their files."""
    out.mkdir()
    main = MAIN.replace("@FETCH@", AROUND[CATALOG][0])
    for mark, file in MARKS.items():
        path = up / file
        if texts and file in texts:
            path = out / Path(file).name
            path.write_bytes(texts[file].encode())
        main = main.replace(mark, path.as_posix())
    (out / "main.rs").write_text(main.replace("@U@", up.as_posix()))
    own = [x for c in ("xai_account_recommendations_mixer_proto", "xai_prompts_thrift", "xai_candidate_pipeline", "stubs") for x in ("--extern", f"{c}={base}/lib{c}.rlib")]
    Delivery.run([*Delivery.RUSTC, "--crate-name", "harness", *Delivery.externs(base), "--extern", f"xai_twittercontext_proto={base}/libstubs.rlib", *own, "-L", base, "main.rs"], out)
    return out / "harness"


# --- Lean ---------------------------------------------------------------------------

DRIVER = r'''import OuterSourceProof.Decode
import OuterFilterProof.Enable
open OuterSource ForYou
open ServerProof (FeedItem Item Query)
open Bridge (Rs)

abbrev In := StateM (List Int)
def int : In Int := modifyGet fun | x :: xs => (x, xs) | [] => (0, [])
def nat : In Nat := return (← int).toNat
def flag : In Bool := return (← int) != 0
def str : In String := return (match ← int with | 0 => "" | k => s!"w{k}")
def many {α} (r : In α) : In (List α) := do (List.range (← nat)).mapM fun _ => r
def opt {α} (r : In α) : In (Option α) := do let some_ ← flag; let x ← r; return if some_ then some x else none

/-! What Rust prints with `{:?}` -/

def last (s : String) : String := ((s.splitOn "::").getLast?).getD s
/-- The numbers that the stand-ins give to variants. -/
def number : Val → String
  | .tag "ProductSurface::HomeTimelineRanking" => "21" | .tag "ProductSurface::HomeTimelineLatest" => "22" | .tag "ProductSurface::HomeTimelineRankedFollowing" => "23"
  | .tag "Product::HomeWhoToFollow" => "31" | .tag "Product::HomeReverseChronWhoToFollow" => "32" | .tag "ServedType::ForYouPushToHome" => "9"
  | .app "FeedRequestContext::from" [.app "RequestContext::parse" [.str s]] => toString (((s.drop 1).toNat?.getD 0) % 4)
  | .app "feed_cursor_direction" [.none] => "40" | .app "feed_cursor_direction" [.some (.int n)] => if n % 2 == 0 then "41" else "42"
  | _ => "?"
partial def show_ : Val → String
  | .unit => "()" | .bool b => toString b | .int n => toString n | .str s => s!"\"{s}\"" | .none => "None" | .some v => s!"Some({show_ v})"
  | .tup vs => s!"({", ".intercalate (vs.map show_)})" | .list vs => s!"[{", ".intercalate (vs.map show_)}]"
  | .struct n [] => last n
  | .struct n fs => s!"{last n} \{ {", ".intercalate (fs.map fun (f, v) => if f == ".." then "rest: ()" else s!"{f}: {show_ v}")} }"
  | .tag n => last n | .app "as i32" [v] => number v
  | .app n vs => s!"{last n}({", ".intercalate (vs.map show_)})"
  | _ => "?"
def field (f : String) (fs : List (String × Val)) : Int := match fs.find? (·.1 == f) with | some (_, .int n) => n | _ => 0
def item (v : Val) : String := match v with
  | .struct _ [(_, .int p), (_, .some (.app "Item::Post" [.struct _ fs]))] => s!"{p}:P{field "tweet_id" fs},{field "author_id" fs},{field "retweeted_tweet_id" fs}"
  | v => show_ v
def items (vs : List Val) : String := "; ".intercalate (vs.map item)
/-- An error text. Every client fails with `down`. -/
def error (pushed : Nat) : Val → String
  | .app "format!" [.str s] => (s.replace "{e}" "down").replace "{focal_tweet_id}" (toString pushed)
  | .app "format!" [.str s, .app "join" [.list l, .str sep]] => s.replace "{}" (sep.intercalate (l.map fun | .str r => r | _ => "?"))
  | _ => "?"
def ended (pushed : Nat) : Done → String
  | .gave (.ok (.list l)) => s!"Ok {items l}" | .gave (.err e) => s!"Err {error pushed e}" | .panicked => "PANIC" | .never => "NEVER" | _ => "STUCK"

/-! The world of `Inputs.lean`, with other texts for some items -/

def published (n : String) : Rs := match n with
  | "adsSource" => Src.adsSource | "adsRequest" => Src.adsRequest | "maxWhoToFollow" => Src.maxWhoToFollow | "excludedLimit" => Src.excludedLimit | "whoSource" => Src.whoSource | "whoRequest" => Src.whoRequest
  | "whoExcluded" => Src.whoExcluded | "promptsSource" => Src.promptsSource | "promptsRequest" => Src.promptsRequest | "maxRepliers" => Src.maxRepliers | "pushSource" => Src.pushSource | "topRepliers" => Src.topRepliers
  | "frameSource" => Src.frameSource | "viaStrato" => Src.viaStrato | "directSource" => Src.directSource | "viaJetfuel" => Src.viaJetfuel | "jetfuelView" => Src.jetfuelView | "frameRequests" => Src.frameRequests
  | "collectFrames" => Src.collectFrames | "surveySource" => Src.surveySource | "surveyPosition" => Src.surveyPosition | _ => Src.maxFrames
def sourceText : List String := ["adsSource", "whoSource", "promptsSource", "pushSource", "frameSource", "directSource", "surveySource"]
def requestText : List String := ["adsRequest", "whoRequest", "promptsRequest", "", "", "jetfuelView", ""]

def editedWorld (T : String → Rs) (C : Clients) (a : Asked) : World :=
  let const (p : String) : Option Val := match p with
    | "MAX_WHO_TO_FOLLOW_USERS" => constant (T "maxWhoToFollow") | "EXCLUDED_USER_IDS_LIMIT" => constant (T "excludedLimit") | "MAX_REPLIERS" => constant (T "maxRepliers")
    | "FEED_SURVEY_POSITION" => constant (T "surveyPosition") | "MAX_JETFUEL_FRAMES_PER_RESPONSE" => constant (T "maxFrames") | p => consts p
  let leaf : World := { leaf C a with const, fn := fun f vs => match f with
    | "via_strato" => (run { const } (T "viaStrato") vs).value | "via_jetfuel" => (run { const } (T "viaJetfuel") vs).value | f => leafFn C f vs }
  let helper (f : String) (vs : List Val) : Option Val := match f with
    | "build_ad_index_request" => (run leaf (T "adsRequest") vs).value | "get_excluded_user_ids" => (run leaf (T "whoExcluded") vs).value | "build_get_injections_request" => (run leaf (T "promptsRequest") vs).value
    | "view" => (run leaf (T "jetfuelView") vs).value | "frames::requests" => (run leaf (T "frameRequests") vs).value | "frames::collect" => (run leaf (T "collectFrames") vs).value | f => leafFn C f vs
  let helped : World := { leaf with fn := helper, ask := fun n m v vs => match m, v with
    | "fetch_top_repliers", .tag "self" => (run leaf (T "topRepliers") (v :: vs)).future | m, v => clientAsk C a n m v vs }
  { helped with fn := fun f vs => match f with | "build_wtf_request" => (run helped (T "whoRequest") vs).value | f => helper f vs }

/-! One case -/

def call {α} (how : Nat) (x : α) : Call (Except Val α) := match how with | 1 => .gave (.error (.str "down")) | 2 => .panics | 3 => .never | _ => .gave (.ok x)
def core (how : Nat) (x : List (Nat × Except Val (Option Core))) : Call (List (Nat × Except Val (Option Core))) := match how with | 2 => .panics | 3 => .never | _ => .gave x
def kinds : List Kind := [.ads, .who, .prompts, .push, .strato, .direct, .survey]

def answer (T : Option (String → Rs)) (line table : String) : String := Id.run do
  let numbers := ((((table.splitOn " | ")[0]?).getD "").splitOn " ").filterMap String.toInt?
  let on := (((table.splitOn " | ")[1]?).getD "").toList.map (· == '1')
  let numbers := numbers.toArray
  let go : In String := do
    let which ← nat
    let userId ← nat; let kind ← nat; let app ← int
    let country ← str; let language ← str; let ip ← str; let agent ← str; let device ← str; let mobile ← str; let ad ← str; let version ← str; let zone ← str; let context ← str
    let roles ← many str; let seen ← many nat
    let dsp ← opt (do return ({ google := ← opt (do let g ← str; return (g, ← many str)) } : Dsp))
    let decider ← nat; let cursor ← opt int
    let history ← many (many (do
      let kind ← nat
      let users ← opt (many (do let u ← opt int; let _ ← opt (do let _ ← int; int); return u))
      return ({ kind := ["EntityIdType::ENTRY_POINT_PIVOT", "EntityIdType::WHO_TO_FOLLOW", "EntityIdType::OTHER"].getD kind "", users } : ServedEntry)))
    let pushed ← opt nat
    let how ← many nat
    let how i := how.getD i 0
    let ads ← many (do let p ← int; let a ← int; return Val.struct "AdIndexInfo" [("post_id", .int p), ("author_id", .int a)])
    let users ← many (do return Val.struct "UserRecommendation" [("user_id", .int (← int))])
    let rest ← int
    let injections ← many (do let id ← int; let bad ← flag; return Val.tup [.int id, .bool bad])
    let cores ← many (do
      let id ← nat; let kind ← nat; let author ← nat; let replyTo ← opt nat; let conversation ← opt nat
      return (id, match kind with | 0 => Except.ok none | 1 => .ok (some ({ author, replyTo, conversation } : Core)) | _ => .error (.str "down")))
    let replies ← many (opt int)
    let frames ← many (do
      let route ← nat; let height ← opt int; let dismissible ← flag; let placementId ← int; let k ← nat; let a ← nat; let b ← nat; let t ← flag
      return ({ route := s!"r{route}", height, dismissible, placementId, placement := match k with | 0 => .pinned a | 1 => .atSlot a | _ => .every a b t } : Frame))
    let fetches ← many (do let how ← nat; let p ← opt (do let p ← str; return (p, ← int)); return (how, p))
    let stats ← flag
    let _ ← flag; let _ ← flag; let _ ← flag; let _ ← flag
    let posts ← many (do let id ← nat; let author ← nat; let re ← nat; return ({ tweetId := id, authorId := author, retweetedTweetId := re } : Entry.Post))
    let fetch (i : Nat) := fetches.getD (i % fetches.length) (0, none)
    let places := (frames.map (·.placement)).zip (List.range frames.length)
    let routes := (frames.map (·.route)).zip (List.range frames.length)
    let C : Clients := {
      ads := fun _ _ => call (how 0) ads
      recommend := fun _ => call (how 1) (users, .int rest)
      injections := fun _ => call (how 2) injections
      serialize := fun | .tup [.int id, .bool false] => .ok (.list [.int id]) | _ => .error (.str "down")
      core := fun _ => core (how 3) cores
      replies := fun _ _ _ _ => call (how 4) replies
      strato := fun i _ _ => let (h, p) := fetch i; call h p
      jetfuel := fun i _ _ => let (h, p) := fetch i; call h (p.map (·.1))
      eligible := frames
      occurrences := fun p => match places.lookup p with | some i => (numbers.getD (2 * i) 0).toNat | none => 0
      resume := fun r => match routes.lookup r with | some i => let n := numbers.getD (2 * i + 1) (-1); if n < 0 then none else some n.toNat | none => none
      stats }
    let D : Reads Val := { hold := fun tag v => .app tag [v], post := fun _ => {}, dsp := fun _ => dsp.getD { google := none }, enabled := fun _ n => n == "SR_ROUTER_DECIDER" && decider == 2, cursor := fun c => .int c.initialSortIndex, history := fun _ => history }
    let q : Query Val := { OuterFilter.Small.queryOf .unit [] pushed with
      userId, requestType := [Entry.RequestType.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores].getD kind .forYou, clientAppId := app, countryCode := country, languageCode := language, ipAddress := ip, userAgent := agent
      deviceId := device, mobileDeviceId := mobile, mobileDeviceAdId := ad, clientVersion := version, timeZoneName := zone, requestContext := context, userRoles := roles, seenIds := seen, dspClientContext := dsp.map fun _ => 0
      decider := if decider == 0 then none else some ⟨.unit⟩, cursor := cursor.map fun n => ⟨n, none, none, none⟩ }
    let a := D.asked q
    let id := pushed.getD 0
    if which == 7 then
      -- What `Reads.runOf` gives for the sources that are on, joined as `join_all` does, and then the first two filters.
      let runs := (kinds.zip on).filterMap fun (k, b) => if b then some (k, D.runOf C k.text q []) else none
      if runs.any fun (_, r) => match r with | .panic _ => true | _ => false then return "PANIC"
      if runs.any fun (_, r) => match r with | .never _ => true | _ => false then return "NEVER"
      let given := runs.flatMap fun (_, r) => match r with | .ok (some l) _ => l | _ => []
      let stuck := runs.any fun (_, r) => match r with | .stuck => true | _ => false
      let R : OuterFilter.Reads Val := { ad := fun | .app "Item::Ad" [.struct _ fs] => some ⟨field "post_id" fs, field "author_id" fs⟩ | _ => none, avoid := fun _ => false, refuses := fun _ _ _ => false, flag := fun _ _ => true, context := fun s => s }
      let e := OuterFilter.early R q (posts.map (fun p => ⟨0, .post p⟩) ++ given)
      let shown (i : FeedItem Val) : String := match i.item with
        | .post p => s!"{i.position}:P{p.tweetId},{p.authorId},{p.retweetedTweetId}"
        | .other (.app tag [v]) => item (.struct "FeedItem" [("position", .int i.position), ("item", .some (.app tag [v]))])
        | .frame f => item (.struct "FeedItem" [("position", .int i.position), ("item", .some (.app "Item::Frame" [frameItemV f]))])
        | _ => "?"
      return s!"{if stuck then "STUCK " else ""}{"; ".intercalate (e.1.map shown)} > {"; ".intercalate (e.2.map shown)}"
    let W := match T with | none => world C a | some T => editedWorld T C a
    let k := kinds.getD which .survey
    let text := match T with | none => k.text | some T => T (sourceText.getD which "")
    -- The requests, from the texts that build them. The answers to them do not depend on them.
    let built := match requestText.getD which "" with | "" => "" | n => match run W ((T.getD published) n) [queryV a] with | .gave v => show_ v | _ => "STUCK"
    let asked : List String := match k with
      | .ads => [s!"ads {router a} {built}"] | .who => [s!"who {built}"] | .prompts => [s!"prompts {built}"] | .survey => []
      | .push => match pushed with | none => [] | some p => s!"core [{p}]" :: (match how 3, lookup p cores with
        | 2, _ | 3, _ => [] | _, some (.ok (some c)) => (match T with | none => if c.replyTo.isNone then [s!"replies {userId} {p} {p} {c.author}"] else [] | some _ => ["?"]) | _, _ => [])
      | .strato | .direct => match T with
        | none => (requests C (if k == .strato then (·.height.isNone) else (·.height.isSome))).map fun r => if k == .strato then s!"strato {r.route} {i64 userId}" else s!"jetfuel {r.route} {built}"
        | some _ => [built]
    let one := run W text [.tag "self", queryV a]
    match T with
    | some _ => return s!"{" & ".intercalate asked} | {ended id one}"
    | none =>
      let two := around C a text PathProof.Src.sourceRun
      let model := match k.reply C a with | .gave r => Done.gave (itemsV r) | .panics => .panicked | .never => .never
      let same := if ended id model == ended id one && (built == "" || built == show_ (match k with | .ads => OuterSource.adsRequest a | .who => OuterSource.whoRequest a | .prompts => OuterSource.promptsRequest a | _ => viewOf a)) then "" else " | THE MODEL DIFFERS"
      return s!"{" & ".intercalate asked} | {ended id one} | {ended id two}{same}"
  return (go.run ((line.splitOn " ").map String.toInt!)).1

/-- `Driver cases tables` and then `-`, or `name=file=sources` for each other text. After the answers with all of these texts there is a line for each: how many cases of its sources it changes alone. -/
def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let tables ← IO.FS.lines args[1]!
  let mut texts : List (String × Rs) := []
  let mut owners : List (String × String) := []
  for a in args.drop 2 do
    if a != "-" then
      let [n, f, o] := a.splitOn "=" | throw (.userError a)
      let some t := parseItem (← IO.FS.readFile f) | throw (.userError s!"{n} is outside the fragment")
      texts := (n, t) :: texts
      owners := (n, o) :: owners
  let T := if texts.isEmpty then none else some fun n => (texts.lookup n).getD (published n)
  let out ← IO.getStdout
  for (l, t) in lines.zip tables do out.putStrLn (answer T l t)
  for (n, t) in texts do
    let mine := (lines.zip tables).filter fun (l, _) => ((owners.lookup n).getD "").toList.contains (l.toList.headD (Char.ofNat 0))
    out.putStrLn s!"{n} {mine.countP fun (l, x) => answer (some fun m => if m == n then t else published m) l x != answer (some published) l x}"
'''

FORGED = r'''import OuterSourceProof.Source
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let tree := mkConst ``OuterSource.Src.@NAME@
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) tree
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``OuterSource.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
'''


def replay_forged(lib, name, text, ok):
    """The kernel must accept the claim about the published text, and reject it about an altered one."""
    module = f"Forged{name}{'' if ok else 'Other'}"
    (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##').replace("@NAME@", name))
    RunnerComposition.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, LEAN_PATH=str(lib))
    done = StageRunner.run(["leanchecker", module], lib, ok=False, LEAN_PATH=str(lib))
    need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-2000:]}")


# --- Cases --------------------------------------------------------------------------

def requests(count, seed):
    """One line for each case. The first number says which source runs, and 7 means all eight in the pipeline."""
    r = random.Random(seed)
    top = 2**64 - 1
    out = []
    for i in range(count):
        which = r.choice([0, 1, 2, 3, 3, 4, 4, 5, 5, 7, 7, 7]) if i % 60 else 6
        many = lambda k, f: (lambda n: [n, *[x for _ in range(n) for x in f()]])(r.randrange(k))
        maybe = lambda f, p=.5: [int(r.random() < p), *f()]
        word = lambda: [r.choice([0, 1, 2, 3, 4])]
        user = lambda: [r.choice([0, 1, 2, 3, 4, 5, 2**63, top]) if r.random() < .15 else r.randrange(1, 9)]
        author = lambda: [r.choice([0, -1, -2**63, 2**63 - 1]) if r.random() < .15 else r.randrange(1, 9)]
        post = lambda: r.choice([top, 0]) if r.random() < .04 else r.randrange(1, 7)
        # In the pipeline most calls answer, or little would be left to compare. The map of the post cache has an error for each post and none for the whole call.
        bad = .04 if which == 7 else .3
        how = lambda: r.choice([1, 1, 1, 2, 3]) if r.random() < bad else r.choice([0, 0, 4])
        ids = lambda: [r.choice([0, 0, 1, 1, 2]), *maybe(lambda: many(5, lambda: [*maybe(user_i, .8), *maybe(lambda: [r.randrange(1, 4), r.choice([0, 3, 7, 2**32 - 1])], .6)]), .8)]
        user_i = lambda: [r.randrange(-2, 30)]
        entries = lambda: many(4, ids)
        if which == 1 and r.random() < .1:  # more than 200 users to leave out
            entries = lambda: [3, *[x for _ in range(3) for x in [1, 1, 80, *[y for k in range(80) for y in [1, k, 0, 0, 0]]]]]
        def frame():
            k = r.choice([0, 1, 2, 2])
            return [r.randrange(1, 4), *maybe(lambda: [r.choice([0, 80, 120])]), int(r.random() < .5), r.randrange(-3, 9), k, r.choice([0, 1, 5, 40, 47, 90]), r.choice([0, 1, 7, 12, 20]), int(r.random() < .6)]
        fetch = lambda: [how(), *maybe(lambda: [r.choice([0, 1, 2, 3]), r.choice([0, 60, 200])], .8)]
        pushed = post()
        about = lambda: [pushed if r.random() < .8 else post(), r.choice([0, 1, 1, 1, 2]), *user(), *maybe(user, .4), *maybe(user)]
        cores = many(3, about)
        # A key of a map is there once.
        n, rows = cores[0], [cores[1 + 7 * k:8 + 7 * k] for k in range(cores[0])]
        rows = list({x[0]: x for x in rows}.values())
        case = [which, *user(), r.randrange(5), r.choice([0, 1, 258, -5, 2**31 - 1]), *[x for _ in range(10) for x in word()], *many(3, lambda: [r.randrange(1, 4)]), *many(4, user), *maybe(lambda: maybe(lambda: [*word(), *many(3, word)], .8), .7),
                r.randrange(3), *maybe(lambda: [r.randrange(-3, 9)]), *many(4, entries), *maybe(lambda: [pushed], .85), 5, how(), how(), how(), r.choice([2, 3]) if r.random() < bad / 2 else r.choice([0, 0, 4]), how(), *many(5, lambda: [pushed if pushed < 7 and r.random() < .15 else r.randrange(100, 105), *author()]), *many(6, lambda: [r.randrange(1, 40)]), r.randrange(9),
                *many(4, lambda: [r.randrange(9), int(r.random() < .12)]), len(rows), *[x for row in rows for x in row], *many(7, lambda: maybe(author, .8)), *many(5, frame), *(lambda n: [n, *[x for _ in range(n) for x in fetch()]])(r.randrange(1, 6)), int(r.random() < .5),
                *[int(r.random() < .8) for _ in range(4)], *many(6, lambda: [post(), *user(), post() if r.random() < .3 else 0])]
        out.append(" ".join(map(str, case)))
    return out


NAMES = ["ads", "who", "prompts", "push", "strato", "direct", "survey", "pipeline"]


def level(real, model):
    """Rust makes no more calls after one that panics. Lean gives those of the whole list, so only the first part of them is compared."""
    out = []
    for a, b in zip(real, model):
        (x, *one), (y, *two) = a.split(" | "), b.split(" | ")
        out.append(a if one == two and one[:1] == ["PANIC"] and y.startswith(x) else b)
    return out


def reached(case, answer):
    """Names of what happened in one case."""
    which = NAMES[int(case.split(" ", 1)[0])]
    parts = answer.split(" | ")
    if which != "pipeline":
        one = parts[3]
        seen = {f"{which} {one.split(' ', 1)[0]}"}
        if one == "Ok ": seen.add(f"{which} without items")
        if which == "push" and "faces" not in seen and re.search(r"facepile_user_ids: \[\d+, \d+, \d+\]", one): seen.add("three repliers")
        if which == "who" and one.count("UserRecommendation {") == 3: seen.add("three users")
        if one.count("Frame(") == 8: seen.add("eight frames")
        if "?i=" in one: seen.add("a rotating frame")
        if which == "direct" and one.startswith("Err") and "," in one: seen.add("two routes failed")
        if which == "who" and re.search(r"excluded_user_ids: \[([^,\]]*, ){199}[^,\]]*\]", parts[2]): seen.add("200 users excluded")
        return seen
    if parts[2] in ("PANIC", "NEVER"):
        return {f"pipeline {parts[2]}"}
    kept, gone = parts[2].split(" > ")
    seen = {"pipeline Ok"}
    push = parts[1][3] == "1"
    copies = [x for x in gone.split("; ") if ":P" in x]
    if push and "PushToHome(" in kept and copies: seen.add("a push item, and its copy removed")
    if push and "PushToHome(" not in kept and copies: seen.add("no push item, and the copy removed")
    if not push and ":P" in kept: seen.add("no pushed post")
    if push and "PushToHome(" not in kept and copies and re.search(r"\bpost_id: [1-6]\b", kept): seen.add("no push item, the copy removed, and an ad for the post kept")
    # Only the ID 0 takes out two posts with other IDs that are no reposts.
    if len({x.split(":P")[1].split(",")[0] for x in copies if x.endswith(",0")}) > 1: seen.add("the ID 0 removes ordinary posts")
    if all(x in kept for x in ("Ad(", "WhoToFollow(", "Prompt(", "Frame(", "FeedSurvey", ":P")): seen.add("items of six kinds")
    return seen


WANTED = {*(f"{n} {e}" for n in NAMES[:6] for e in ("Ok", "Err", "PANIC", "NEVER")), "survey Ok", *(f"{n} without items" for n in NAMES[:6]), "three repliers", "three users", "eight frames", "a rotating frame", "two routes failed", "200 users excluded",
          "pipeline Ok", "pipeline PANIC", "pipeline NEVER", "a push item, and its copy removed", "no push item, and the copy removed", "no pushed post", "items of six kinds", "no push item, the copy removed, and an ad for the post kept",
          "the ID 0 removes ordinary posts"}


def edited_files(files, texts, group):
    out = {}
    for item, old, new in group.values():
        file = FILE_OF[item]
        whole = out.get(file, files[file])
        need(whole.count(texts[item]) == 1, f"{item} is not in {file} once")
        out[file] = whole.replace(texts[item], ServerPath.swap(texts[item], old, new))
        if new == FALLBACK:
            out[file] = ServerPath.swap(out[file], "FeedItem, PushToHomePost, ServedType}", "FeedItem, PushToHomePost, ScoredPost, ServedType}")
    return out


# Which sources the items of a file belong to, as the first number of a case.
OWNERS = {**{f: str(i) for i, f in enumerate(SOURCES)}, REQUEST: "45", CONFIG: "45"}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    files, have = read_files(up), embedded()
    need(not (bad := problems(files, have)), "\n".join(bad))
    texts, edited = upstream(files), items_of("OuterSourceProof/Edited.lean", "source_item")
    need(edited == {n: ServerPath.swap(texts[n], *change) for n, change in KEPT.items()}, "OuterSourceProof/Edited.lean is not upstream with one edit in each text")
    print(f"ok    the {len(ITEMS)} texts equal upstream, and the text around them is as the theorems take it. {altered(files, have)} altered copies are noticed", flush=True)

    RunnerComposition.TOP = "Top"
    os.environ["LEAN_NUM_THREADS"] = "1"
    cases = requests(CASES, 20261224)
    # An edit is seen only in the cases of its source, so those with edits have no pipeline.
    some = [c for c in cases if c[0] != "7"][:EDIT_CASES]
    with TemporaryDirectory(prefix="outer-sources-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = build_base(up, tmp)
        rust = pool.submit(build, up, base, tmp / "published", files)
        others = [pool.submit(build, up, base, tmp / f"edit{i}", files, edited_files(files, texts, g)) for i, g in enumerate(GROUPS)]
        both = {}
        for top in ("OuterSourceProof.Decode", "OuterFilterProof.Enable"):
            RunnerComposition.TOP = top
            both.update(RunnerComposition.modules())
        plain, RunnerComposition.modules = RunnerComposition.modules, lambda: dict(both)
        RunnerComposition.compile_all(pool, lib)
        RunnerComposition.modules = plain
        (lib / "Driver.lean").write_text(DRIVER)
        ask = lambda exe, lines: Delivery.run([exe], tmp, timeout=60, input="\n".join(lines) + "\n").splitlines()
        real = ask(rust.result(), cases)
        need(len(real) == len(cases), "a case without an answer")
        head = lambda x: " | ".join(x.split(" | ")[:2])
        for k in range(WORKERS):
            (lib / f"cases{k}").write_text("\n".join(cases[k::WORKERS]))
            (lib / f"tables{k}").write_text("\n".join(map(head, real[k::WORKERS])))
        lean = lambda *args: RunnerComposition.run(["lean", "--run", "Driver.lean", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"cases{k}", f"tables{k}", "-") for k in range(WORKERS)]
        (lib / "some").write_text("\n".join(some))
        edits, changed = [], []
        for i, group in enumerate(GROUPS):
            changed.append(ask(others[i].result(), some))
            (lib / f"changed{i}").write_text("\n".join(map(head, changed[i])))
            for item, old, new in group.values():
                (lib / f"{item}{i}.rs").write_text(ServerPath.swap(texts[item], old, new))
            edits.append(pool.submit(lean, "some", f"changed{i}", *[f"{item}={item}{i}.rs={OWNERS[FILE_OF[item]]}" for item, _, _ in group.values()]))
        forged = [pool.submit(replay_forged, lib, n, text, ok) for n in ("pushSource", "adsSource") for text, ok in ((texts[n], True), (edited[n], False))]

        parts = [job.result() for job in jobs]
        model = [None] * len(cases)
        for k, part in enumerate(parts):
            model[k::WORKERS] = part
        cut = lambda lines: [x.split(" | ", 2)[2] for x in lines]
        need(all(len(m) == len(cases[k::WORKERS]) for k, m in enumerate(parts)), "a case without an answer in Lean")
        RunnerComposition.agree("published", cases, cut(real), level(cut(real), model))
        counts = Counter(n for c, a in zip(cases, real) for n in reached(c, a))
        need(WANTED <= set(counts), f"never reached: {WANTED - set(counts)}")
        print(f"ok    {len(cases)} random queries and answers of the clients give the same requests, items, errors, panics and endless calls in compiled Rust and in Lean, for each source alone, inside Source::run, "
              "and for all eight with the first two filters inside X's execute_stages. Reached: " + ", ".join(f"{n} {c}" for n, c in sorted(counts.items())), flush=True)

        shown = {}
        for i, group in enumerate(GROUPS):
            after = [x.split(" | ")[2:4] for x in changed[i]]
            lines = edits[i].result()
            need(len(lines) == len(some) + len(group), "an edit without its answers")
            follow = [x.split(" | ") for x in lines[:len(some)]]
            alone = dict(x.split(" ") for x in lines[len(some):])
            for c, a, b in zip(some, after, follow):
                # Lean gives the request that a text builds. The other calls are compared for the published texts only.
                same = a[1] == b[1] and (c[0] not in "012" or a[0] == b[0]) and (c[0] != "5" or not a[0] or b[0] in a[0])
                need(same, f"group {i}: Rust and Lean differ\n  request {c}\n  rust {a}\n  lean {b}")
            for name, (item, _, _) in group.items():
                shown[name] = int(alone[item])
                need(shown[name], f"the edit {name!r} changes nothing")
        print(f"ok    {len(shown)} edits of the texts, in {len(GROUPS)} programs, give the same results in compiled Rust and in Lean. Cases that each edit changes alone: " + ", ".join(f"{n} {c}" for n, c in shown.items()), flush=True)
        for job in forged:
            job.result()
        print("ok    the kernel rejects a forged parse of two altered texts, and accepts the same proof for the published ones")
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
