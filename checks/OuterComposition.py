#!/usr/bin/env python3
"""Check OuterComposition.lean and OuterCompositionProof/ against an upstream checkout.

    python3 -B checks/OuterComposition.py /path/to/x-algorithm

1. No text is new here. The texts of the eight sources, the three filters and the selector with its ads blenders must equal upstream, for seven sources and the rest by the checks of OuterSources, OuterFilters
   and BlenderPath.
   The numbers of the constructor and the runner that the theorem names must be upstream's: 35 and 48, and the order of the filters.
2. Upstream's eight source files, `frames/`, the three filters, `BlenderSelector`, all ads blenders and `params` are compiled into one program, and go through upstream's own `execute_stages`. Behind
   `ScoredPostsSource` is a made-up `ScoredPostsServer`, which gives random posts and a carousel, panics or never answers. The clients are made up too. Lean runs the same requests: each text of a source,
   then `early`, `runSelector`, `late` and the cut, all in one `World`. The response, the filtered items and what the side effects get must agree, with order, positions and payloads. Named situations must
   have been reached, such as a pushed post whose lookup failed, with and without another item that carries it, and an ad that was removed for a post that the response does not have.
3. Where the posts are from, in Rust alone: no post is in the response more often than the made-up server gave it to this request, in all fields that are printed. An edited blender that copies posts must
   break this, or the count would show nothing.
4. The situations of OuterCompositionProof/Requests.lean and Many.lean are run in Rust. The posts and ads that the kernel found or missed must be there or not, and the short feeds must be the same lists.
5. Edits of the texts, at least one in each part. Compiled Rust must change, and Lean must follow it. An edit of the cut must show too. Only the blender that copies posts has no run in Lean, which refuses it.

This tests the reading of Rust and does not prove it. The generated types, the clients, Phoenix, `RequestContext`, the matching of keywords, the switches and Tokio are stand-ins. `UserAdLoad::for_request`,
`frames::plan` and `frames::eligible` run in Rust alone, and Lean reads what they gave.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import random
import re
import shutil
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import BlenderPath  # noqa: E402
import Delivery  # noqa: E402
import OuterFilters  # noqa: E402
import OuterSources  # noqa: E402
import RunnerComposition  # noqa: E402
import ServerPath  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CASES, EDIT_CASES, WORKERS = 2400, 300, 3
SELECTOR, CONFIG, MODS = "home-mixer/selectors/blender_selector.rs", "home-mixer/params/config.rs", "home-mixer/selectors/mod.rs"
PIPELINE = "home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs"
SCORED, QUERY = "home-mixer/sources/scored_posts_source.rs", "home-mixer/models/query.rs"
COPIES = "the blender copies posts"
# Edits that both run: file, name of the text in Lean, old, new. The name of `cut` is no text: Lean takes the number.
EDITS = {
    "an ordinary post for a lost notification": (OuterSources.PUSH, "pushSource", *OuterSources.GROUPS[0]["Fallback"][1:]),
    "only authors lose their ads": (OuterFilters.ORGANIC, "organic", *OuterFilters.EDITS["organic"][1:]),
    "reposts of the pushed post stay": (OuterFilters.PUSH, "push", *OuterFilters.EDITS["push"][1:]),
    "old positions after the third filter": (OuterFilters.ADJACENT, "adjacent", *OuterFilters.EDITS["no new positions"][1:]),
    "the blender forgets the push item": (SELECTOR, "partitionFeedItems", "push_to_home = Some(pth)", "push_to_home = None"),
    COPIES: (SELECTOR, "partitionFeedItems", "feed_item::Item::Post(post)) => posts.push(post),", "feed_item::Item::Post(post)) => { posts.push(post.clone()); posts.push(post) },"),
    "the survey at its index": (SELECTOR, "insertFeedSurvey", "position: FEED_SURVEY_POSITION as i32", "position: insert_idx as i32"),
    "a cut at 40": (CONFIG, "cut", "    RESULT_SIZE + FEED_MODULE_SLOTS + MAX_JETFUEL_FRAMES_PER_RESPONSE;", "    40;"),
}


def fail(text):
    raise SystemExit(f"OuterComposition: {text}")


def need(ok, text):
    if not ok:
        fail(text)


# --- Text ---------------------------------------------------------------------------

def check_texts(up):
    count = 0
    for other in (OuterSources, OuterFilters):
        files, have = other.read_files(up), other.embedded()
        bad = other.problems(files, have)
        need(not bad, "\n".join(bad))
        count += len(have)
    count += BlenderPath.check_texts(up)
    # The text of the first source, which the theorem reaches through `Live.Sound`.
    first = re.findall(r'^path_item source r##"(.*?)"##', (ROOT / "PathProof/Source.lean").read_text(), re.S | re.M)
    need(len(first) == 1 and (up / SCORED).read_text().count(first[0]) == 1, f"PathProof/Source.lean has another {SCORED}")
    count += 1
    config, line = (up / CONFIG).read_text(), (up / PIPELINE).read_text().split("#[cfg(test)]")[0]
    sizes = {n: v for n, v in re.findall(r"pub const (\w+): usize =\s*([^;]+);", config)}
    total = lambda n: sum(total(x) for x in re.split(r"\s*\+\s*", sizes[n])) if not sizes[n].isdigit() else int(sizes[n])
    need((total("RESULT_SIZE"), total("FOR_YOU_MAX_RESULT_SIZE")) == (35, 48), "35 or 48 has changed")
    need(re.search(r"fn result_size\(&self\) -> usize \{\s*params::FOR_YOU_MAX_RESULT_SIZE\s*\}", line), "For You has another size")
    order = [line.index(x) for x in ("Box::new(OrganicSameAuthorAdFilter)", "Box::new(PushToHomeDedupFilter)", "BlenderSelector::new()", "Box::new(AdAdjacentServedFilter)")]
    need(order == sorted(order), "the parts of For You are in another order")
    return count


# --- Rust ---------------------------------------------------------------------------

def stand_ins():
    """The stand-ins of the sources, with the whole `AdIndexInfo` that the blenders read."""
    text = OuterSources.stand_ins()
    whole = re.search(r"pub struct AdIndexInfo \{.*?\}", Delivery.STUBS, re.S).group(0)
    small = "pub struct AdIndexInfo { pub post_id: i64, pub author_id: i64 }"
    need(text.count(small) == 1, "checks/OuterSources.py has another AdIndexInfo")
    return text.replace(small, whole)


def library():
    """`RequestContext` for the ads request and for the third filter."""
    old = 'pub struct RequestContext(pub u8); impl RequestContext { pub fn parse(s: &str) -> Self { Self(s.strip_prefix("w").map_or(0, |k| k.parse::<u8>().unwrap())) } }'
    text = OuterSources.LIBRARY
    need(text.count(old) == 1 and text.count("[Self::C0, Self::C1, Self::C2, Self::C3][c.0 as usize % 4]") == 1, "checks/OuterSources.py has another RequestContext")
    return text.replace(old, "#[derive(Debug)] pub enum RequestContext { PullToRefresh, Launch, Signup, ForegroundTruncate, Gap, Other }\n        " + OuterFilters.PARSE) \
        .replace("[Self::C0, Self::C1, Self::C2, Self::C3][c.0 as usize % 4]", "Self::C0")


FIELDS = """pub is_bottom_request: bool, pub is_polling: bool, pub request_id: u64, pub subscription_level: Option<xai_core_entities::entities::SubscriptionLevel>, pub user_demographics: Option<Demographics>,
        pub ad_drops: std::sync::Arc<crate::ads::drops::AdDrops>, pub served_ids: Vec<u64>, pub topic_ids: Vec<i64>, pub in_network_only: bool, pub frame_dismissals: Option<std::collections::HashMap<String, i64>>, pub request_time_ms: i64 }"""

# In front of X's `ScoredPostsSource`. What the release has here is Phoenix, and it has no path to an `Err`.
SERVER = r'''
mod scored_posts_server { use stubs::*; use crate::models::query::ScoredPostsQuery; pub struct PipelineOutput { pub scored_posts: Vec<ScoredPost>, pub video_carousel: Option<VideoCarouselModule> }
    pub struct ScoredPostsServer { pub how: u64, pub scored_posts: Vec<ScoredPost>, pub video_carousel: Option<VideoCarouselModule> }
    impl ScoredPostsServer { pub async fn run_pipeline(&self, _: ScoredPostsQuery) -> Result<PipelineOutput, String> { crate::end(self.how, PipelineOutput { scored_posts: self.scored_posts.clone(), video_carousel: self.video_carousel.clone() }).await } } }
'''

TAIL = r'''
/// X's selector. It also writes down what is outside its text in Lean: the load of the user, and where the frames go.
struct Watch(selectors::BlenderSelector, Arc<Mutex<String>>);
impl Selector<Q, FeedItem> for Watch { fn enable(&self, q: &Q) -> bool { self.0.enable(q) } fn score(&self, c: &FeedItem) -> f64 { self.0.score(c) }
    fn select(&self, q: &Q, xs: Vec<FeedItem>) -> SelectResult<FeedItem> {
        let frames: Vec<_> = xs.iter().filter_map(|x| match &x.item { Some(Item::Frame(f)) => Some(f.clone()), _ => None }).collect();
        let out = self.0.select(q, xs); let surveys = out.selected.iter().filter(|x| matches!(x.item, Some(Item::FeedSurvey(_)))).count(); let placed = out.selected.iter().filter(|x| matches!(x.item, Some(Item::Frame(_)))).count(); let len = out.selected.len() - placed - surveys; let plan = frames::plan(frames, len);
        *self.1.lock().unwrap() = format!("{} {len} {}{}", format!("{:?}", ads::user_load::UserAdLoad::for_request(q)).replace(' ', ""), plan.len(), plan.iter().map(|(s, f)| format!(" {s} {} {}", f.route, f.occurrence)).collect::<String>()); out } }
struct Keep(Arc<Mutex<Vec<FeedItem>>>);
#[async_trait] impl SideEffect<Q, FeedItem> for Keep { async fn side_effect(&self, i: Arc<xai_candidate_pipeline::side_effect::SideEffectInput<Q, FeedItem>>) -> Result<(), String> { *self.0.lock().unwrap() = i.non_selected_candidates.clone(); Ok(()) } }
struct ForYou { sources: Vec<Box<dyn Source<Q, FeedItem>>>, filters: Vec<Box<dyn Filter<Q, FeedItem>>>, selector: Watch, post: Vec<Box<dyn Filter<Q, FeedItem>>>, lost: Arc<Mutex<Vec<FeedItem>>> }
impl CandidatePipeline<Q, FeedItem> for ForYou {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] { &[] } fn sources(&self) -> &[Box<dyn Source<Q, FeedItem>>] { &self.sources } fn hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] }
    fn filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &self.filters } fn scorers(&self) -> &[Box<dyn Scorer<Q, FeedItem>>] { &[] } fn selector(&self) -> &dyn Selector<Q, FeedItem> { &self.selector }
    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<Q, FeedItem>>] { &[] } fn post_selection_filters(&self) -> &[Box<dyn Filter<Q, FeedItem>>] { &self.post }
    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<Q, FeedItem>>>> { Arc::new(vec![Box::new(Keep(self.lost.clone()))]) } fn result_size(&self) -> usize { FOR_YOU_MAX_RESULT_SIZE } }
fn dots(xs: &[u64]) -> String { xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(".") }
fn ids<T: ToString>(xs: &[T]) -> String { xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",") }
fn one(x: &FeedItem) -> String { format!("{}:{}", x.position, match &x.item { None => "N".into(),
    Some(Item::Post(p)) => format!("P{},{},{},{},{},{}", p.tweet_id, p.author_id, p.retweeted_tweet_id, p.retweeted_user_id, p.brand_safety_verdict, p.tweet_text.replace(' ', "_")) + &format!(",{},{}", dots(&p.ancestors), dots(&p.ancestor_users)), Some(Item::Ad(a)) => format!("A{},{},{}", a.post_id, a.author_id, a.impression_id),
    Some(Item::WhoToFollow(m)) => format!("W{}", ids(&m.who_to_follow_response.as_ref().unwrap().user_recommendations.iter().map(|u| u.user_id).collect::<Vec<_>>())), Some(Item::Prompt(m)) => format!("Q{}", ids(&m.injection)),
    Some(Item::PushToHome(m)) => format!("H{},{},{},{}", m.tweet_id, m.in_reply_to_tweet_id, m.conversation_id, ids(&m.facepile_user_ids)), Some(Item::Frame(f)) => format!("F{},{},{}", f.route, f.occurrence, f.payload), Some(Item::FeedSurvey(_)) => "S".into(), Some(Item::VideoCarousel(m)) => format!("V{}", ids(&m.ids)) }) }
fn list(xs: &[FeedItem]) -> String { xs.iter().map(one).collect::<Vec<_>>().join(" ") }
const TOPICS: [i64; 4] = [0, frames::NFL_TOPIC_ID, frames::SOCCER_TOPIC_ID, frames::MLB_TOPIC_ID];
fn run(line: &str) -> String { let r = &mut In(line.split_ascii_whitespace()); let mut q = Q { user_id: 5, ..Default::default() };
    q.params.set(AdsBlenderType, ["slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "least_movement", "?"][r.u() as usize].to_string());
    let (spacing, first, keep, even, protect, seed) = (r.u(), r.u(), r.u(), r.b(), r.b(), r.u());
    if spacing > 0 { q.params.set(AdsUserStateSpacing, vec![spacing]); } if first > 0 { q.params.set(AdsUserStateFirstAdAfterPosts, vec![first + 1]); } if keep < 100 { q.params.set(AdsUserStateKeepPct, vec![keep]); }
    q.params.set(AdsUserLoadEvenSpread, even); if protect { q.params.set(AdsLaterKeepPct, 99); } q.user_demographics = Some(models::query::Demographics { user_state: 0 }); q.request_id = seed;
    let (adjacent, organic) = (r.b(), r.b()); q.params.set(EnableAdAdjacentServedFilter, adjacent); q.params.set(EnableOrganicSameAuthorAdFilter, organic);
    q.is_bottom_request = r.b(); q.request_context = ["", "ptr", "launch", "signup", "truncate", "gap", "auto"][r.u() as usize].into(); q.push_to_home_post_id = r.opt(In::u); q.served_ids = r.many(In::u);
    let topic = r.u() as usize; if topic > 0 { q.topic_ids = vec![TOPICS[topic]]; } let framed = r.b();
    q.params.set(EnableJetfuelFrames, framed); q.params.set(EnableJetfuelFrameGrokbotSuggestedTasks, true); q.params.set(EnableJetfuelFrameSoccer, true); q.params.set(EnableJetfuelFrameNfl, true); q.params.set(EnableJetfuelFrameNflTimelinePinned, true);
    q.params.set(EnableJetfuelFrameNflTimelineRotation, true); q.params.set(EnableJetfuelFrameMlbCarousel, true);
    let (ads, who, prompts, survey) = (r.b(), r.b(), r.b(), r.b()); q.params.set(EnableAdsSource, ads); q.params.set(EnableWhoToFollowModule, true); q.who_to_follow_eligible = who; q.params.set(EnablePrompts, prompts); q.params.set(EnableFeedSurvey, survey); q.feed_survey_eligible = true;
    let c = Clients { how: r.many(In::u), ads: r.many(|r| AdIndexInfo { post_id: r.i(), author_id: r.i(), impression_id: r.i(), insert_position: r.i() as i32, ad_adjacency_control: Some(AdAdjacencyControl { brand_safety_risk: r.i() as i32, handles: r.many(In::i), keywords: r.many(In::s) }), ..Default::default() }),
        users: r.many(|r| UserRecommendation { user_id: r.i() }), rest: 0, injections: r.many(|r| Injection { id: r.i(), bad: r.b() }),
        core: r.many(|r| (r.u(), { let kind = r.u(); let c = PureCoreData { author_id: r.u(), in_reply_to_tweet_id: r.opt(In::u), conversation_id: r.opt(In::u) }; match kind { 0 => Ok(None), 1 => Ok(Some(c)), _ => Err("down".into()) } })), replies: r.many(|r| r.opt(In::i)),
        fetches: r.many(|r| (r.u(), r.opt(|r| (r.s(), r.i() as i32)))), calls: Default::default(), log: Default::default() };
    let scored_posts: Vec<_> = r.many(|r| ScoredPost { tweet_id: r.u(), author_id: r.u(), retweeted_tweet_id: r.u(), retweeted_user_id: r.u(), brand_safety_verdict: r.i() as i32, sfa_score: Some(3.0), tweet_text: r.many(In::s).join(" "), ancestors: r.many(In::u), ancestor_users: r.many(In::u), ..Default::default() });
    let ads_only = r.b(); q.params.set(EnableAdsOnlyTimeline, ads_only); q.params.set(AdsOnlyTimelineViewerIds, vec![5]); let how = r.u(); let video_carousel = r.opt(|r| VideoCarouselModule { ids: r.many(In::u) });
    let phoenix = Arc::new(scored_posts_server::ScoredPostsServer { how, scored_posts, video_carousel });
    let max = FOR_YOU_MAX_RESULT_SIZE - MAX_JETFUEL_FRAMES_PER_RESPONSE; let shown: Vec<_> = frames::eligible(&q).collect();
    let table = shown.iter().map(|f| format!(" {} {} {} {} {} {}", f.route, match f.fetch { Fetch::Strato => -1, Fetch::Jetfuel { height } => height }, f.is_dismissible as u8, f.placement_id,
        match f.placement { Placement::Pinned { rank } => format!("0 {rank} 0 0"), Placement::AtSlot { slot } => format!("1 {slot} 0 0"), Placement::EveryNItems { first_slot, interval, rotating } => format!("2 {first_slot} {interval} {}", rotating as u8) }, f.placement.occurrences(max))).collect::<String>();
    let c = Arc::new(c); let told = Arc::new(Mutex::new(String::new())); let lost = Arc::new(Mutex::new(vec![]));
    let sources: Vec<Box<dyn Source<Q, FeedItem>>> = vec![Box::new(sources::scored::ScoredPostsSource { scored_posts_server: phoenix }), Box::new(sources::ads::AdsSource { ad_index_client: c.clone() }), Box::new(sources::who::WhoToFollowSource { who_to_follow_client: c.clone() }), Box::new(sources::prompts::PromptsSource { prompts_client: c.clone() }),
        Box::new(sources::push::PushToHomeSource { tes_client: c.clone(), reply_mixer_client: c.clone() }), Box::new(sources::strato::JetfuelFrameSource { strato_client: c.clone() }), Box::new(sources::direct::JetfuelDirectFrameSource { jetfuel_client: c.clone() }), Box::new(sources::survey::FeedSurveySource)];
    let on = sources.iter().map(|s| if s.enable(&q) { "1 " } else { "0 " }).collect::<String>();
    let line = ForYou { sources, filters: vec![Box::new(filters::author::OrganicSameAuthorAdFilter), Box::new(filters::push::PushToHomeDedupFilter)], selector: Watch(selectors::BlenderSelector::new(), told.clone()), post: vec![Box::new(filters::served::AdAdjacentServedFilter)], lost: lost.clone() };
    let answer = match drive(line.execute(q)) { None => "PANIC".into(), Some(None) => "NEVER".into(), Some(Some(o)) => format!("{} > {} > {}", list(&o.selected_candidates), list(&o.filtered_candidates), list(&lost.lock().unwrap())) };
    let told = told.lock().unwrap(); format!("{on}{}{table} | {told} | {answer}", shown.len()) }
fn main() { std::panic::set_hook(Box::new(|_| {})); let mut s = String::new(); std::io::Read::read_to_string(&mut std::io::stdin(), &mut s).unwrap(); for l in s.lines() { println!("{}", run(l)); } }
'''


def program(tree):
    """The program of checks/OuterSources.py with more of X's files, and one run for a whole request."""
    text = OuterSources.MAIN
    def put(start, end, new):
        nonlocal text
        need(text.count(start) == 1, f"checks/OuterSources.py: {start[:60]!r} is there {text.count(start)} times")
        a = text.index(start)
        b = text.index(end, a + len(start)) + len(end)
        text = text[:a] + new + text[b:]
    put('#[path = "@CONFIG@"] mod config;', '"e", true); }\n', """#[path = "@U@/home-mixer/params/mod.rs"] mod params;
#[path = "@U@/home-mixer/ads/mod.rs"] mod ads;
#[path = "selectors.rs"] mod selectors;
""")
    put("mod filters { ", "", 'mod filters { #[path = "@U@/home-mixer/filters/ad_adjacent_served_filter.rs"] pub mod served; ')
    put("mod sources { ", "", 'mod sources { #[path = "@U@/home-mixer/sources/scored_posts_source.rs"] pub mod scored; ')
    put("mod frames { ", "pub use served::*; }\n", '#[path = "@U@/home-mixer/frames/mod.rs"] mod frames;\n')
    put("mod models { pub mod query { use stubs::*;", "", "mod models { pub mod brand_safety { pub use xai_home_mixer_proto::BrandSafetyVerdict; }\n    pub mod query { use stubs::*; #[derive(Clone, Debug, Default)] pub struct Demographics { pub user_state: i32 }")
    put("pub frames: Vec<&'static crate::frames::FrameDef> }", "", FIELDS)
    put("    impl GetTwitterContextViewer for ScoredPostsQuery", "", """    impl ScoredPostsQuery { pub fn is_topic_request(&self) -> bool { !self.topic_ids.is_empty() } @ADS_ONLY@ }
    impl GetTwitterContextViewer for ScoredPostsQuery""")
    whole = (tree / QUERY).read_text()
    head = "    pub fn is_ads_only_timeline(&self) -> bool {"
    need(whole.count(head) == 1, f"{QUERY} has another is_ads_only_timeline")
    only = whole[whole.index(head):whole.index("\n    }\n", whole.index(head))] + "\n    }"
    text = text.replace("@ADS_ONLY@", only.replace("EnableAdsOnlyTimeline", "crate::params::EnableAdsOnlyTimeline").replace("AdsOnlyTimelineViewerIds", "crate::params::AdsOnlyTimelineViewerIds"))
    text = text[:text.index("struct Give(")] + SERVER + TAIL
    for mark, file in OuterSources.MARKS.items():
        text = text.replace(mark, f"@U@/{file}")
    # `selectors/mod.rs` without the three selectors that For You does not use.
    mods = (tree / MODS).read_text().replace("mod blender_selector;", f'#[path = "{(tree / SELECTOR).as_posix()}"] mod blender_selector;')
    for name, kind in (("following_blender_selector", "FollowingBlenderSelector"), ("passthrough_selector", "PassthroughSelector"), ("top_k_score_selector", "TopKScoreSelector")):
        for line in (f"mod {name};\n", f"pub use {name}::{kind};\n"):
            need(mods.count(line) == 1, f"{MODS} has another {line!r}")
            mods = mods.replace(line, "")
    return text.replace("@U@", tree.as_posix()), mods


def build_base(up, tmp):
    plain = OuterSources.stand_ins, OuterSources.LIBRARY
    texts = stand_ins(), library()
    OuterSources.stand_ins, OuterSources.LIBRARY = (lambda: texts[0]), texts[1]
    try:
        return OuterSources.build_base(up, tmp)
    finally:
        OuterSources.stand_ins, OuterSources.LIBRARY = plain


def build(up, base, out, edit=None):
    out.mkdir()
    tree = up
    if edit:
        tree = out / "tree"
        shutil.copytree(up / "home-mixer", tree / "home-mixer")
        file, name, old, new = edit
        path = tree / file
        whole = path.read_text()
        need(whole.split("#[cfg(test)]")[0].count(old) == 1, f"{file} does not have {old[:60]!r} once")
        path.chmod(0o644)
        path.write_text(whole.replace(old, new, 1))
        if new == OuterSources.FALLBACK:
            path.write_text(ServerPath.swap(path.read_text(), "FeedItem, PushToHomePost, ServedType}", "FeedItem, PushToHomePost, ScoredPost, ServedType}"))
    main, mods = program(tree)
    (out / "main.rs").write_text(main)
    (out / "selectors.rs").write_text(mods)
    own = [x for c in ("xai_account_recommendations_mixer_proto", "xai_prompts_thrift", "xai_candidate_pipeline", "stubs") for x in ("--extern", f"{c}={base}/lib{c}.rlib")]
    Delivery.run([*Delivery.RUSTC, "--crate-name", "harness", *Delivery.externs(base), "--extern", f"xai_twittercontext_proto={base}/libstubs.rlib", *own, "-L", base, "main.rs"], out)
    return out / "harness"


# --- Lean ---------------------------------------------------------------------------

def slice_(text, start, end):
    need(text.count(start) == 1 and end in text, f"checks/BlenderPath.py has another {start!r}")
    return text[text.index(start):text.index(end, text.index(start))]


DRIVER = r"""import OuterCompositionProof.Reads
open ForYou BlenderProof
open ServerProof (FeedItem Item Query)
open Bridge (Rs)
abbrev W := OuterSource.Val
abbrev Value := Val W

abbrev R := StateM (List String)
def word : R String := modifyGet fun | x :: xs => (x, xs) | [] => ("", [])
def int : R Int := return (← word).toInt!
def natural : R Nat := return (← int).toNat
def flag : R Bool := return (← int) != 0
def many {α} (r : R α) : R (List α) := do (List.range (← natural)).mapM fun _ => r
def maybeOf {α} (r : R α) : R (Option α) := do let some_ ← flag; let x ← r; return if some_ then some x else none
def str : R String := return (match ← int with | 0 => "" | k => s!"w{k}")
@FLOATS@
def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
def tokens (ws : List String) : Value := .struct "TokenSequence" [("words", .list (ws.map .str))]
def hits (text word : Value) : Bool := match text with | .struct _ [(_, .list ws)] => ws.any (same word) | _ => false
@HASH@
/-! An item is its variant and what the source wrote. Every reader looks there. -/
def tagOf : W → String | .app t _ => t | _ => ""
def fields : W → List (String × W) | .app _ [.struct _ fs] => fs | _ => []
def number (x : W) (f : String) : Int := match OuterSource.lookup f (fields x) with | some (.int n) => n | _ => 0
def numbers (x : W) (f : String) : List Int := match OuterSource.lookup f (fields x) with | some (.list vs) => vs.filterMap (fun | .int n => some n | _ => none) | _ => []
def keywords (x : W) : List String := match OuterSource.lookup "keywords" (fields x) with | some (.list vs) => vs.filterMap (fun | .str s => some s | _ => none) | _ => []

def field (v : Value) (f : String) : Value := match v with
  | .load x => match f with
    | "insert_position" => .int (number x "insert_position") true
    | "impression_id" => .int (number x "impression_id") true
    | "ad_adjacency_control" => .some (.struct "Control" [("handles", .list ((numbers x "handles").map (.int · true))), ("keywords", .list ((keywords x).map .str)),
        ("risk", .tag s!"BrandSafetyRiskLevel::{["BsrUnknown", "BsrLow", "BsrIas", "BsrNormal", "BsrHigh"].getD (number x "risk").toNat "BsrUnknown"}")])
    | _ => .unit
  | .query _ => if f = "params" then .struct "Params" [] else .unit
  | _ => .unit

/-- What one request sets, and what Rust says of the functions that have no text in Lean. -/
structure Outside where
  blender : String
  adjacent : Bool
  organic : Bool
  adsOnly : Bool
  load : Value
  len : Nat
  plan : List (Nat × String × Nat)

def method (o : Outside) (m : String) (v : Value) (as : List Value) : Value := match m, v, as with
  | "brand_safety_verdict", .seen p, [] => .tag s!"BrandSafetyVerdict::{verdict p.brandSafetyVerdict}"
  | "brand_safety_risk", .struct _ fs, [] => (fieldOf "risk" fs).getD .unit
  | "get", .struct "Params" _, [.tag p] => match p with
    | "AdsBlenderType" => .str o.blender | "VideoCarouselPosition" => nat 6
    | "EnableAdAdjacentServedFilter" => .bool o.adjacent | "EnableOrganicSameAuthorAdFilter" => .bool o.organic | _ => .unit
  | "is_ads_only_timeline", _, [] => .bool o.adsOnly
  | "keywords", .struct _ fs, [] => match fieldOf "ad" fs with
    | .some (.load t) => if (keywords t).isEmpty then .none else .some (.struct "KeywordIndex" [("keywords", .list ((keywords t).map .str))])
    | _ => .unit
  | "first_match", .struct _ fs, [text] => match fieldOf "keywords" fs with | .some (.list ks) => BlenderProof.opt (ks.find? (hits text)) | _ => .unit
  | "contains_keyword_sequence", text, [k] => .bool (hits text k)
  | _, _, _ => .unit

def function (o : Outside) (f : String) (as : List Value) : Value := match f, as with
  | "tokenize_tweet_text", [.str t] => tokens (words t)
  | "ad_keywords", [.load t] => if (keywords t).isEmpty then .none else .some (.list ((keywords t).map fun k => .tup [.str k, .str k]))
  | "tokenize_ad_keywords", [.load t] => if (keywords t).isEmpty then .none else .some (.list ((keywords t).map .str))
  | "tokens_match_any_keyword", [text, .list ks] => .bool (ks.any (hits text))
  | "should_drop_keyword", [.load t, .some (.seen p), .none] => .bool ((keywords t).any (words p.tweetText).contains)
  | "UserAdLoad::for_request", _ => o.load
  | "frames::plan", [.list fs, .int n _] => if n = o.len then
      .list (o.plan.filterMap fun p => (fs.find? fun | .frame f => (f.route, f.occurrence) == p.2 | _ => false).map fun f => .tup [nat p.1, f]) else .str "another length"
  | "dropped_ad", _ | "adjacency_drop", _ => .tag "DroppedAd"
  | "serving_limitation", _ => .str ""
  | "unit_hash", [.int a _, .int b _] => .flt (f64 (unitHash (UInt64.ofNat a.toNat) (UInt64.ofNat b.toNat))) true
  | _, _ => .unit

def forms : OuterSource.Reads W := { hold := fun tag v => .app tag [v], post := fun | .struct _ ((_, .int n) :: _) => { tweetId := n.toNat } | _ => {}, dsp := fun _ => { google := none }, enabled := fun _ _ => false, cursor := fun _ => .unit, history := fun _ => [] }

def parse (s : String) : String := "RequestContext::" ++ match s with
  | "ptr" => "PullToRefresh" | "launch" => "Launch" | "signup" => "Signup" | "truncate" => "ForegroundTruncate" | "gap" => "Gap" | _ => "Other"

/-- One world for the three groups of texts, as the theorems ask. -/
def world (o : Outside) : OuterComposition.World forms where
  blender := {
    kind := tagOf, field, method := method o, function := function o
    literal := fun m e => f64 (Float.ofScientific m true e)
    float := fun op d a b => if d then f64 (arith Float.floor Float.ofNat of64 op a b) else f32 (arith Float32.floor Float32.ofNat of32 op a b)
    floatOrder := fun d a b => if d then ordered (of64 a) (of64 b) else ordered (of32 a) (of32 b)
    convert := fun up a => if up then f64 (of32 a).toFloat else f32 (of64 a).toFloat32
    finite := fun d a => if d then (of64 a).isFinite else (of32 a).isFinite
    truncate := fun d a => if d then (of64 a).toUInt64.toNat else (of32 a).toUInt64.toNat }
  ad x := ⟨number x "post_id", number x "author_id"⟩
  context := parse
  named _ _ := rfl

def dots (ns : List Nat) : String := ".".intercalate (ns.map toString)
def ids (ns : List Int) : String := ",".intercalate (ns.map toString)
def one (i : FeedItem W) : String := s!"{i.position}:" ++ match i.item with
  | .post p => s!"P{p.tweetId},{p.authorId},{p.retweetedTweetId},{p.retweetedUserId},{p.brandSafetyVerdict},{p.tweetText.replace " " "_"},{dots p.ancestors},{dots p.ancestorUsers}"
  | .frame f => s!"F{f.route},{f.occurrence},{f.payload}" | .unset => "N"
  | .other x => match tagOf x with
    | "Item::Ad" => s!"A{number x "post_id"},{number x "author_id"},{number x "impression_id"}"
    | "Item::WhoToFollow" => match OuterSource.lookup "who_to_follow_response" (fields x) with
      | some (.some (.struct _ ((_, .list us) :: _))) => s!"W{ids (us.map fun | .struct _ ((_, .int n) :: _) => n | _ => 0)}" | _ => "W?"
    | "Item::Prompt" => s!"Q{ids (numbers x "injection")}"
    | "Item::PushToHome" => s!"H{number x "tweet_id"},{number x "in_reply_to_tweet_id"},{number x "conversation_id"},{ids (numbers x "facepile_user_ids")}"
    | "Item::FeedSurvey" => "S" | "Item::VideoCarousel" => s!"V{ids (numbers x "ids")}" | _ => "?"
def list (xs : List (FeedItem W)) : String := " ".intercalate (xs.map one)

/-- As `BlenderProof.Left.item`, which is beside proofs. -/
def itemOf : Left X → FeedItem X
  | .post => ⟨0, .post { tweetId := 0 }⟩
  | .ad x => ⟨0, .other x⟩

/-- An edited text: its name and tree. `cut` has a number for a text. -/
structure Edit where
  name : String
  text : Rs := .nil
  size : Nat := 48

def call {α} (how : Nat) (x : α) : OuterSource.Call (Except W α) := match how with | 1 => .gave (.error (.str "down")) | 2 => .panics | 3 => .never | _ => .gave (.ok x)
def kinds : List OuterSource.Kind := [.ads, .who, .prompts, .push, .strato, .direct, .survey]
def blenderFn : String → String | "partitionFeedItems" => "partition_feed_items" | "insertFeedSurvey" => "insert_feed_survey" | _ => ""
def ran {α} : OuterFilter.Ran α → Option α | .gives a => some a | _ => none

def answer (e : Edit) (line outside : String) : String := Id.run do
  let ((asked, on, frames, loadValue, len, plan), _) := (do
    let asked ← flag
    let on := [← flag, ← flag, ← flag, ← flag, ← flag, ← flag, ← flag]
    let frames ← many (do
      let route ← word; let h ← int; let dismissible ← flag; let placementId ← int; let k ← natural; let a ← natural; let b ← natural; let t ← flag; let times ← natural
      return (({ route, height := if h < 0 then none else some h, dismissible, placementId, placement := match k with | 0 => .pinned a | 1 => .atSlot a | _ => .every a b t } : OuterSource.Frame), times))
    let keep ← natural; let spacing ← int; let even ← flag; let first ← natural; let protect ← flag; let seed ← natural
    let load : Value := .struct "UserAdLoad" [("keep_rate", .flt keep true), ("spacing", if spacing < 0 then .none else .some (nat spacing.toNat)), ("even_spread", .bool even), ("first_slot", nat first), ("protect_first", .bool protect),
      ("seed", nat seed), ("state", .none), ("page", .none)]
    let len ← natural
    let plan ← many (do return (← natural, ← word, ← natural))
    return (asked, on, frames, load, len, plan) : R _).run ((outside.splitOn " ").filter (· ≠ ""))
  let go : R String := do
    let blender := ["slot_spread", "partition_organic_low_risk", "multi_risk", "safe_gap", "least_movement", "?"].getD (← natural) "?"
    -- The settings of the ads load, which Rust reports.
    let _ ← int; let _ ← int; let _ ← int; let _ ← int; let _ ← int; let _ ← int
    let adjacent ← flag; let organic ← flag; let bottom ← flag
    let context := ["", "ptr", "launch", "signup", "truncate", "gap", "auto"].getD (← natural) ""
    let pushed ← maybeOf natural; let served ← many natural
    let _ ← int; let _ ← int; let _ ← int; let _ ← int; let _ ← int; let _ ← int
    let how ← many natural
    let how i := how.getD i 0
    let ads ← many (do
      let post ← int; let author ← int; let impression ← int; let place ← int; let risk ← int; let handles ← many int; let words ← many str
      return OuterSource.Val.struct "AdIndexInfo" [("post_id", .int post), ("author_id", .int author), ("impression_id", .int impression), ("insert_position", .int place), ("risk", .int risk), ("handles", .list (handles.map .int)), ("keywords", .list (words.map .str))])
    let users ← many (do return OuterSource.Val.struct "UserRecommendation" [("user_id", .int (← int))])
    let injections ← many (do let id ← int; let bad ← flag; return OuterSource.Val.tup [.int id, .bool bad])
    let cores ← many (do
      let id ← natural; let kind ← natural; let author ← natural; let replyTo ← maybeOf natural; let conversation ← maybeOf natural
      return (id, match kind with | 0 => .ok none | 1 => .ok (some ({ author, replyTo, conversation } : OuterSource.Core)) | _ => (.error (.str "down") : Except W (Option OuterSource.Core))))
    let replies ← many (maybeOf int)
    let fetches ← many (do let how ← natural; let p ← maybeOf (do let p ← str; return (p, ← int)); return (how, p))
    let posts ← many (do
      let id ← natural; let author ← natural; let repost ← natural; let reposted ← natural; let verdict ← int; let text ← many str; let ancestors ← many natural; let ancestorUsers ← many natural
      return ({ tweetId := id, authorId := author, retweetedTweetId := repost, retweetedUserId := reposted, brandSafetyVerdict := verdict, sfaScore := some (f32 3), tweetText := " ".intercalate text, ancestors, ancestorUsers } : Entry.Post))
    let adsOnly ← flag; let phoenixHow ← natural; let video ← maybeOf (many natural)
    if asked == adsOnly then return "THE FIRST SOURCE IS ON IN ANOTHER CASE"
    let fetch (i : Nat) := fetches.getD (i % fetches.length) (0, none)
    let places := frames.map fun (f, times) => (f.placement, times)
    let C : OuterSource.Clients := {
      ads := fun _ _ => call (how 0) ads, recommend := fun _ => call (how 1) (users, .unit), injections := fun _ => call (how 2) injections
      serialize := fun | .tup [.int id, .bool false] => .ok (.list [.int id]) | _ => .error (.str "down")
      core := fun _ => match how 3 with | 2 => .panics | 3 => .never | _ => .gave cores
      replies := fun _ _ _ _ => call (how 4) replies
      strato := fun i _ _ => let (h, p) := fetch i; call h p
      jetfuel := fun i _ _ => let (h, p) := fetch i; call h (p.map (·.1))
      eligible := frames.map (·.1), occurrences := fun p => (places.lookup p).getD 0 }
    let q : Query W := { OuterFilter.Small.queryOf .unit served pushed with userId := 5, isBottomRequest := bottom, requestContext := context }
    let w := world { blender, adjacent, organic, adsOnly, load := loadValue, len, plan }
    let F := w.filters
    let name (n : String) (t : Rs) : Rs := if e.name == n then e.text else t
    -- The join: one panic or endless call takes all with it.
    let runs := (kinds.zip on).filterMap fun (k, b) => if b then some (forms.runOf C (if k matches .push then name "pushSource" k.text else k.text) q []) else none
    if runs.any (· matches .panic _) || asked && phoenixHow == 2 then return "PANIC"
    if runs.any (· matches .never _) || asked && phoenixHow == 3 then return "NEVER"
    if runs.any (· matches .stuck) then return "STUCK"
    -- As `Site.items`: the posts of Phoenix, and then the carousel. The text of this source is run in `ForYouPath`.
    let phoenix : Option (List (FeedItem W)) := if asked then some (posts.map (fun p => ⟨0, .post p⟩) ++
      (video.map fun v => (⟨0, .other (.app "Item::VideoCarousel" [.struct "VideoCarouselModule" [("ids", .list (v.map fun i => .int (Int.ofNat i)))]])⟩ : FeedItem W)).toList) else none
    let given := List.flatMap (·.getD []) (phoenix :: runs.map fun | .ok r _ => r | _ => none)
    let texts : Texts := { published with function := fun file f => if f == blenderFn e.name then some ("selector", e.text) else published.function file f }
    let filter (on : Bool) (n : String) (t : Rs) (cs : List (FeedItem W)) := if on then ran (OuterFilter.runFilter OuterFilter.file F (name n t) (OuterFilter.enough cs) q cs) else some (cs, [])
    let some a := filter (OuterFilter.organicOn F q) "organic" OuterFilter.Src.organic given | return "STUCK"
    let some b := filter (OuterFilter.pushOn q) "push" OuterFilter.Src.push a.1 | return "STUCK"
    match runSelector texts w.blender 100000 q b.1 with
    | .error x => return s!"no answer: {repr x}"
    | .ok r =>
      let some l := filter (OuterFilter.adjacentOn F q) "adjacent" OuterFilter.Src.adjacent r.items | return "STUCK"
      -- The functions of the theorem must say the same for the published texts.
      let x := OuterFilter.early F q given
      let y := OuterFilter.late F q r.items
      let same := e.name != "" || (list x.1 == list b.1 && list x.2 == list (a.2 ++ b.2) && list y.1 == list l.1 && list y.2 == list l.2)
      return s!"{list (l.1.take e.size)} > {list (a.2 ++ b.2 ++ l.2)} > {list (r.left.map itemOf ++ l.1.drop e.size)}" ++ if same then "" else " | THE FUNCTIONS OF THE THEOREM DIFFER"
  return (go.run (line.splitOn " ")).1

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let tables ← IO.FS.lines args[1]!
  let e : Edit ← match args.drop 2 with
    | [] => pure { name := "" }
    | [n, f] => if n == "cut" then pure { name := n, size := f.toNat! } else do
      let text ← IO.FS.readFile f
      let some t := (if n == "pushSource" then OuterSource.parseItem text else if blenderFn n != "" then BlenderProof.parseItem text else OuterFilter.parseItem text) | throw (.userError s!"{n} is outside the fragment")
      pure { name := n, text := t }
    | _ => throw (.userError "usage")
  let out ← IO.getStdout
  for (l, t) in lines.zip tables do out.putStrLn (answer e l t)
"""


def outside(told):
    """What Rust said about the outside, as numbers and routes."""
    table, load, _ = told.split(" | ", 2)
    if not load:  # A source panicked or never came back, so the selector never ran.
        return f"{table} 0 -1 0 0 0 0 0 0"
    load, *rest = load.split(" ")
    need("page:None" in load, f"unreadable load: {load}")
    get = lambda name: re.search(rf"[{{,]{name}:([^,}}]+)", load).group(1)
    spacing = get("spacing")
    values = [BlenderPath.f64(get("keep_rate")), -1 if spacing == "None" else spacing[5:-1], int(get("even_spread") == "true"), get("first_slot"), int(get("protect_first") == "true"), get("seed")]
    return " ".join(map(str, [table, *values, *rest]))


# --- Cases --------------------------------------------------------------------------

def case(r=None, **fix):
    """One request. What `fix` names is as given, and the rest is random, or plain without `r`."""
    odds = lambda p: int(r is not None and r.random() < p)
    pick = lambda plain, *xs: r.choice(xs) if r else plain
    lst = lambda rows: [len(rows), *[x for row in rows for x in (row if isinstance(row, (list, tuple)) else [row])]]
    maybe = lambda x: [0, 0] if x is None else [1, x]
    f = {"blender": pick(0, 0, 0, 0, 1, 2, 3, 4, 5), "load": [0, 0, 100, 0, 0, 0], "adjacent": odds(.6), "organic": 1 - odds(.1), "bottom": odds(.15), "context": pick(0, 0, 0, 0, 1, 2, 5, 6), "topic": 0, "framed": odds(.7), "on": [1, 1, 1, 1],
         "how": [0, 0, 0, 0, 0], "fetches": [[0, 1, 1, 80]], "replies": [[1, 21], [1, 22]], "users": [31, 32, 33], "served": [], "ads_only": 0, "phoenix": 0, "video": [0, 0]}
    count = fix.get("count", pick(7, 0, 3, 5, 6, 9, 14, 20, 34, 35, 35, 35))
    if r:
        authors = r.choice([8, 40])
        pushed = r.randint(1, max(count, 1) + 1) if odds(.6) else None
        f["posts"] = [[i + 1, r.randint(1, authors), r.randint(1, count) if odds(.12) else 0, r.randint(1, authors) if odds(.15) else 0, r.choice([1, 1, 1, 2, 3, 4]), *lst([r.randint(1, 6) for _ in range(r.randint(0, 2))]),
                       *(lst([r.randint(1, count)]) if (up := odds(.12)) else [0]), *(lst([r.randint(1, authors)]) if up else [0])] for i in range(count)]
        # The same post twice, so that "no more often" is not only about being there.
        if count > 1 and odds(.1): f["posts"][-1] = f["posts"][0]
        f["ads_only"], f["phoenix"] = odds(.04), r.choice([2, 3]) if odds(.02) else r.choice([0, 0, 4])
        if odds(.3): f["video"] = [1, *lst([r.randint(1, max(count, 1) + 1) for _ in range(r.randint(3, 5))])]
        f["ads"] = [[100 + i, r.choice([-3, 0]) if odds(.1) else r.randint(1, authors), 500 + i, r.choice([0, 3 * i + 1, 5 * i + 2, r.randint(-2, 30)]), r.choice([1, 1, 3, 3, 4, 2]), *lst([r.randint(1, authors) for _ in range(r.choice([0, 0, 1, 3]))]),
                     *lst([r.randint(1, 6) for _ in range(r.choice([0, 0, 0, 1]))])] for i in range(r.choice([0, 1, 1, 2, 4, 7]))]
        f["pushed"], f["served"] = pushed, sorted(r.sample(range(1, count + 2), r.randint(0, min(6, count))))
        f["prompts"] = [[i + 1, odds(.05)] for i in range(r.choice([0, 1, 2, 4, 12, 16]))]
        f["core"] = [] if pushed is None or odds(.15) else [[pushed, r.choice([0, 1, 1, 1, 2]), r.randint(1, 9), *maybe(r.choice([None, None, 3])), *maybe(r.choice([None, 4]))]]
        f["load"] = [r.choice([0, 0, 4, 7]), r.choice([0, 0, 1, 3]), r.choice([100, 50, 73]), odds(.5), odds(.5), r.getrandbits(62)] if odds(.4) else f["load"]
        f["topic"], f["on"] = r.choice([0, 0, 0, 1, 1, 2, 3]), [1 - odds(.1), odds(.6), 1 - odds(.1), odds(.6)]
        bad = lambda: r.choice([1, 1, 1, 2, 3]) if odds(.05) else r.choice([0, 0, 4])
        f["how"] = [bad(), bad(), bad(), r.choice([2, 3]) if odds(.02) else 0, bad()]
        f["fetches"] = [[bad(), *([0, 0, 0] if odds(.1) else [1, r.randint(1, 4), r.choice([60, 80])])] for _ in range(r.randint(1, 5))]
        f["users"], f["replies"] = [r.randint(1, 40) for _ in range(r.choice([0, 2, 3, 5]))], [[1 - odds(.2), r.randint(1, 9)] for _ in range(r.randint(0, 5))]
    else:
        f |= {"posts": [[i + 1, 1001 + i, 0, 0, 1, 0, *([1, 6, 1, 1006] if i == 6 and fix.get("answers") else [0, 0])] for i in range(count)], "ads": [], "pushed": None, "prompts": [[1, 0]], "core": []}
    f |= {k: v for k, v in fix.items() if k not in ("count", "answers")}
    return " ".join(map(str, [f["blender"], *f["load"], f["adjacent"], f["organic"], f["bottom"], f["context"], *maybe(f["pushed"]), *lst(f["served"]), f["topic"], f["framed"], *f["on"], *lst(f["how"]), *lst(f["ads"]), *lst(f["users"]), *lst(f["prompts"]),
                              *lst(f["core"]), *lst(f["replies"]), *lst(f["fetches"]), *lst(f["posts"]), f["ads_only"], f["phoenix"], *f["video"]]))


# The situations of OuterCompositionProof/Requests.lean and Many.lean, with what must be there and what not. An ad: post, author, impression, place, risk, no handles, no keywords.
# A last entry is the whole feed as the kernel has it: the kind and the first ID of each item.
ad = lambda i, author, place: [i, author, i, place, 3, 0, 0]
PLAIN = dict(on=[1, 0, 1, 0], framed=0)
TWO = [ad(100, 900, 1), ad(101, 1003, 4)]
GONE = dict(PLAIN, pushed=6, core=[[6, 0, 0, 0, 0, 0, 0]])
WITHOUT = "Q P1 A100 P2 P3 P4 P5 P7"
NAMED = {
    "a pushed post that is found": (case(**PLAIN, pushed=6, core=[[6, 1, 12, 0, 0, 0, 0]], ads=TWO), ["H6,"], ["P6,", "A101,"], "H6 " + WITHOUT),
    "a pushed post that is not found": (case(**GONE, ads=TWO), [], ["H6,", "P6,", "A101,"], WITHOUT),
    "a pushed post that is left out": (case(**PLAIN, pushed=6, core=[], ads=TWO), [], ["H6,", "P6,", "A101,"], WITHOUT),
    "a pushed post whose lookup fails": (case(**PLAIN, pushed=6, core=[[6, 2, 0, 0, 0, 0, 0]], ads=TWO), [], ["H6,", "P6,", "A101,"], WITHOUT),
    "not found, and an ad for it": (case(**GONE, ads=[ad(6, 900, 1)]), ["A6,"], ["H6,", "P6,"], "Q P1 A6 P2 P3 P4 P5 P7"),
    "not found, and a carousel with it": (case(**GONE, ads=[], video=[1, 3, 6, 8, 9]), ["V6,"], ["H6,", "P6,"], "Q P1 P2 P3 P4 V6 P5 P7"),
    "not found, and an answer to it": (case(**GONE, ads=TWO, answers=1), ["P7,1007,0,0,1,,6,1006"], ["H6,", "P6,"], WITHOUT),
    "no pushed post": (case(**PLAIN, ads=TWO), ["P6,"], ["H6,", "A101,"], "Q P1 A100 P2 P3 P4 P5 P6 P7"),
    "35 posts, one ad gone and one there": (case(**PLAIN, count=35, ads=[ad(101, 1035, 4), ad(100, 900, 1)]), ["P34,", "A100,"], ["A101,", "P35,"], None),
    "35 posts, the only ad gone": (case(**PLAIN, count=35, ads=[ad(101, 1035, 4)]), ["P35,"], ["A101,"], None),
    "35 posts, the only ad gone, 13 prompts": (case(**PLAIN, count=35, ads=[ad(101, 1035, 4)], prompts=[[i, 0] for i in range(13)]), ["P35,"], ["A101,"], None),
    "35 posts, the only ad gone, 14 prompts": (case(**PLAIN, count=35, ads=[ad(101, 1035, 4)], prompts=[[i, 0] for i in range(14)]), ["P34,"], ["A101,", "P35,"], None),
}


def check_named(rows):
    for (name, (_, there, gone, whole)), row in zip(NAMED.items(), rows):
        response = " " + re.sub(r"(^| )-?\d+:", " ", row.split(" | ")[2].split(" > ")[0])
        need(all(f" {x}" in response for x in there) and not any(f" {x}" in response for x in gone), f"{name}: Rust gives{response}")
        short = " ".join("Q" if x[0] == "Q" else x.split(",")[0] for x in response.split())
        need(whole is None or short == whole, f"{name}: Rust gives {short}, and the kernel {whole}")


def given(line):
    """The posts that the made-up Phoenix gave, as `one` prints them. `None` if the first source was off."""
    xs = [int(x) for x in line.split(" ")]
    at = 0
    def take(n=1):
        nonlocal at
        at += n
        return xs[at - n:at]
    many = lambda f: [f() for _ in range(take()[0])]
    take(13), many(take), take(6), many(take)  # up to the pushed post, what was served, the topic and switches, and the clients' answers
    many(lambda: (take(5), many(take), many(take))), many(take), many(lambda: take(2)), many(lambda: take(7)), many(lambda: take(2)), many(lambda: take(4))
    dots = lambda f: ".".join(str(x[0]) for x in many(f))
    posts = many(lambda: ",".join([*map(str, take(5)), "_".join(f"w{x[0]}" for x in many(take)), dots(take), dots(take)]))
    ads_only, _ = take(2)
    return None if ads_only else ["P" + p for p in posts]


def strays(line, row):
    """Posts of the response that are there more often than Phoenix gave them."""
    answer = row.split(" | ")[2]
    if " > " not in answer:
        return {}
    return Counter(x.split(":", 1)[1] for x in answer.split(" > ")[0].split() if x.split(":", 1)[1][0] == "P") - Counter(given(line) or [])


def reached(line, row):
    """Names of what happened in one request."""
    answer = row.split(" | ")[2]
    if " > " not in answer:
        return {answer}
    response, filtered, lost = (part.split(" ") if part else [] for part in answer.split(" > "))
    bare = lambda xs: [x.split(":", 1)[1] for x in xs]
    a, f, l = bare(response), bare(filtered), bare(lost)
    seen = {"a response"}
    numbers = line.split(" ")
    pushed = numbers[12] if numbers[11] == "1" else None
    copies = [x for x in f if x[0] == "P" and pushed in (x[1:].split(",")[0], x.split(",")[2])] if pushed else []
    form = any(x.startswith(f"H{pushed},") for x in a)
    if copies: seen.add("a pushed post once" if form else "a pushed post neither as a push item nor as a post")
    if copies and not form:
        carriers = {"in a carousel": any(x[0] == "V" and pushed in x[1:].split(",") for x in a), "in an answer to it": any(x[0] == "P" and pushed in x.split(",")[6].split(".") for x in a)}
        seen |= {f"such a post {k}" for k, v in carriers.items() if v} or {"such a post in no item that is printed"}
    # An ad that the first filter took out for a post that the response does not have.
    posts = {x.split(",")[1] for x in a if x[0] == "P"} | {x.split(",")[3] for x in a if x[0] == "P"} | {u for x in a if x[0] == "P" for u in x.split(",")[7].split(".")}
    if any(x[0] == "A" and int(x.split(",")[1]) > 0 and x.split(",")[1] not in posts for x in f) and numbers[7] == "0": seen.add("an ad gone for a post that is not there")
    if len(a) == 48 and any(x[0] == "P" and x != "P0,0,0,0,0,,," for x in l): seen.add("the cut takes a post")
    if any(x == "P0,0,0,0,0,,," for x in l): seen.add("the blender takes a post")
    for k, what in (("A", "an ad"), ("W", "who to follow"), ("Q", "a prompt"), ("F", "a frame"), ("S", "a survey"), ("V", "a carousel")):
        if any(x[0] == k for x in a): seen.add(what)
    if sum(x[0] == "F" for x in a) > 2: seen.add("more than two frames")
    if any(n > 1 for n in Counter(x for x in a if x[0] == "P").values()): seen.add("a post twice, as Phoenix gave it")
    if given(line) is None and a: seen.add("ads only")
    if numbers[7] == "1" and any(x[0] == "A" for x in a) and all(int(x.split(":")[0]) == i for i, x in enumerate(response)): seen.add("new positions")
    return seen


WANTED = {"a response", "PANIC", "NEVER", "a pushed post once", "a pushed post neither as a push item nor as a post", "such a post in a carousel", "such a post in an answer to it", "such a post in no item that is printed", "a carousel", "ads only",
          "a post twice, as Phoenix gave it", "an ad gone for a post that is not there", "the cut takes a post", "the blender takes a post", "an ad", "who to follow", "a prompt", "a frame", "a survey",
          "more than two frames", "new positions"}


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    up, start = Path(sys.argv[1]).resolve(), time.monotonic()
    print(f"ok    {check_texts(up)} texts equal upstream, and the sizes and the order of For You are those of the theorem", flush=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    r = random.Random(20261225)
    cases = [c for c, *_ in NAMED.values()] + [case(r) for _ in range(CASES)]
    some = cases[:EDIT_CASES]
    with TemporaryDirectory(prefix="outer-composition-") as folder, ThreadPoolExecutor(WORKERS) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        base = build_base(up, tmp)
        rust = pool.submit(build, up, base, tmp / "published")
        edited = [pool.submit(build, up, base, tmp / f"edit{i}", e) for i, e in enumerate(EDITS.values())]
        RunnerComposition.TOP = "OuterCompositionProof.Reads"
        RunnerComposition.compile_all(pool, lib)
        driver = DRIVER.replace("@FLOATS@", slice_(BlenderPath.DRIVER, "def f64 (x : Float)", "def words (s")).replace("@HASH@", slice_(BlenderPath.DRIVER, "/-- `unit_hash`, which", "def function (o"))
        (lib / "Driver.lean").write_text(driver)
        ask = lambda exe, lines: Delivery.run([exe], tmp, timeout=120, input="\n".join(lines) + "\n").splitlines()
        real = ask(rust.result(), cases)
        need(len(real) == len(cases), "a request without an answer")
        check_named(real)
        bad = [(c, dict(x)) for c, a in zip(cases, real) if (x := strays(c, a))]
        need(not bad, f"a post that Phoenix did not give so often: {bad[:1]}")
        print(f"ok    {len(NAMED)} named situations in compiled Rust agree with the theorems of Requests.lean and Many.lean", flush=True)
        def lean(name, lines, rows, *args):
            (lib / f"{name}.cases").write_text("\n".join(lines))
            (lib / f"{name}.tables").write_text("\n".join(map(outside, rows)))
            return RunnerComposition.run(["lean", "--run", "Driver.lean", f"{name}.cases", f"{name}.tables", *args], lib, LEAN_PATH=str(lib)).splitlines()
        jobs = [pool.submit(lean, f"part{k}", cases[k::WORKERS], real[k::WORKERS]) for k in range(WORKERS)]
        last = lambda rows: [x.split(" | ", 2)[2] for x in rows]
        for k, job in enumerate(jobs):
            RunnerComposition.agree("published", cases[k::WORKERS], last(real[k::WORKERS]), job.result())
        counts = Counter(n for c, a in zip(cases, real) for n in reached(c, a))
        need(WANTED <= set(counts), f"never reached: {WANTED - set(counts)}")
        print(f"ok    {len(cases)} requests give the same response, filtered items and other items in compiled Rust and in Lean, and no post more often than Phoenix gave it, through X's eight sources, filters, selector and execute_stages. Reached: "
              + ", ".join(f"{n} {c}" for n, c in sorted(counts.items())), flush=True)
        def edit(i, what):
            file, name, old, new = EDITS[what]
            after = ask(edited[i].result(), some)
            if name == "cut":
                args = ["cut", new.strip(" ;")]
            else:
                whole = dict(OuterSources.embedded() if name == "pushSource" else OuterFilters.embedded() if file != SELECTOR else {n: t for _, n, _, t in BlenderPath.sources(lambda p: (up / p).read_text())})
                (lib / f"edit{i}.rs").write_text(ServerPath.swap(whole[name], old, new))
                args = [name, f"edit{i}.rs"]
            return after, lean(f"edit{i}", some, after, *args)
        jobs = [(what, pool.submit(edit, i, what)) for i, what in enumerate(EDITS)]
        shown = {}
        for what, job in jobs:
            after, ours = job.result()
            if what == COPIES:  # The evaluator refuses to copy a post. So Lean has no feed where Rust has one with copies.
                need(all(b.startswith("no answer") for c, a, b in zip(some, after, ours) if strays(c, a)), "Lean has a feed with a copied post")
            else:
                RunnerComposition.agree(what, some, last(after), ours)
            shown[what] = sum(a != b for a, b in zip(last(real), last(after)))
            need(shown[what], f"the edit {what!r} changes nothing")
            need(any(strays(c, a) for c, a in zip(some, after)) == (what == COPIES), f"the count of posts is wrong about the edit {what!r}")
        print(f"ok    {len(EDITS)} edits change compiled Rust. {len(EDITS) - 1} give the same results in Lean, and Lean refuses the one that copies posts. Of {len(some)} requests they change: " + ", ".join(f"{n} {c}" for n, c in shown.items()))
    print(f"done in {time.monotonic() - start:.0f} s")


if __name__ == "__main__":
    main()
