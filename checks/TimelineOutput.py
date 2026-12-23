#!/usr/bin/env python3
"""Check TimelineOutput.lean and OutputProof/ against an upstream checkout.

    python3 -B checks/TimelineOutput.py /path/to/x-algorithm

1. Every text in OutputProof/Source*.lean must equal upstream byte for byte, and so must the lines around the texts on
   which their meaning depends. Each of a list of altered copies must be noticed.
2. **Compiled Rust.** One program has upstream's scored_posts_server.rs, util/under_the_hood.rs and the marshallers of
   util/urt/, all as they are. Lean runs the parsed texts of `candidates_to_scored_posts` and `make_urt_timeline` in the
   worlds of the theorems. Whole posts and whole timelines must agree, field by field. Where the theorems leave a value
   open (client events, feedback strings, colours, images), Lean prints `?`, which agrees with any one value.
   The cases have scores at the edges of `f32`, missing and NaN scores, ties, every kind of item, covers and prompts that
   cannot be decoded, cursors of every type, nonces, sort indexes near the ends of `i64` and cursors that cannot be
   encoded. The program is built with overflow checks and without.
3. The same with edits of the texts. Compiled Rust must change on some case, and Lean must follow it on each.
4. **From a request to the reply, in compiled Rust.** The program of checks/ForYouPath.py, with upstream's handlers, both
   pipelines, the source between them and `run_pipeline`, here with components that make posts and items of all kinds. Its
   reply to a URT method is the timeline that its own `make_urt_timeline` made of its own posts. Lean runs the server of
   `TimelineOutput.answered`. Both replies must be equal, entry by entry, and both must panic for the same requests. The
   marshallers for ads and prompts are stand-ins in this part only, and no component makes an ad. Edits must show here too.
5. **Patterns.** Compiled Rust runs every function of `patterns_read` in OutputProof/Refused.lean on every value there and must
   give the listed answers. It takes the first arm for patterns of `patterns_refused` that leave the evaluator stuck, so going on
   to the next arm would be wrong.
6. Texts that the parser must refuse, and a forged proof that an edited text parses to the published tree, which must fail
   when the kernel replays it.

Needs Python 3, `lean`, `leanchecker` and `rustc`. The stand-ins for crates that are not published, and the functions of
util/urt/ whose text the theorems do not read, are in this file and in checks/Entry.py. Works in a temporary folder.
"""
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Entry  # noqa: E402
import ForYouPath  # noqa: E402
import ServerPath  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
URT = "home-mixer/util/urt/"
SERVER = "home-mixer/scored_posts_server.rs"
CANDIDATE = "home-mixer/models/candidate.rs"


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def swap(text, old, new):
    need(text.count(old) == 1, f"found {text.count(old)} times: {old[:90]!r}")
    return text.replace(old, new)


# --- 1. Texts -----------------------------------------------------------------------

# Lines on which the meaning of the texts depends, each of them once in its file.
AROUND = {
    URT + "mod.rs": ["use crate::util::heads_card::HEADS_CARD_ROUTE;\n", "use xai_home_mixer_proto::feed_item::Item as FeedItemKind;\n",
                     "use std::collections::BTreeMap;\n", *(f"mod {m};\n" for m in (
                         "ad_marshaller", "convo_marshaller", "cursors", "feed_survey_marshaller", "feedback", "frame_marshaller", "navigation", "new_tweets_pill",
                         "post_marshaller", "prompt_marshaller", "push_to_home_marshaller", "video_carousel_marshaller", "wtf_marshaller"))],
    URT + "cursors.rs": ["use xai_candidate_pipeline::component_library::utils::current_time_to_id;\n"],
    URT + "prompt_marshaller.rs": ["use tracing::warn;\n", "    RelevancePrompt as FlipRelevancePrompt, RelevancePromptDisplayType as FlipRelevanceDisplayType,\n"],
    URT + "ad_marshaller.rs": ["use super::client_event::ad_client_event_info;\n", "use super::post_marshaller::{make_tweet, make_tweet_item};\n"],
    URT + "convo_marshaller.rs": ["use super::post_marshaller::{make_tweet_helper, make_tweet_item, ENTRY_NAMESPACE_TWEET};\n"],
    URT + "push_to_home_marshaller.rs": ["use super::post_marshaller::{\n    make_tweet, make_tweet_helper, make_tweet_item, ENTRY_NAMESPACE_TWEET,\n};\n"],
    URT + "video_carousel_marshaller.rs": ["use super::post_marshaller::{make_tweet, make_tweet_item, ENTRY_NAMESPACE_TWEET};\n"],
    # The two enums that the text turns into numbers, and what the theorems know of the functions they do not read.
    "home-mixer/models/brand_safety.rs": ["    MediumRisk = 3,\n"],
    URT + "feedback.rs": ["pub(super) struct PostFeedback {\n    pub feedback_info: FeedbackInfo,\n    pub actions: BTreeMap<String, FeedbackAction>,\n}\n",
                          "    country: Option<&str>,\n) -> Option<PostFeedback> {\n    let is_retweet"],
    URT + "navigation.rs": ["    items: &[FeedItem],\n) -> Vec<TimelineInstruction> {\n"],
    URT + "new_tweets_pill.rs": ["    require_full_facepile: bool,\n) -> Option<TimelineInstruction> {\n"],
    URT + "client_event.rs": ["pub(super) fn ad_client_event_info(ad: &AdIndexInfo, request_type: RequestType) -> ClientEventInfo {\n",
                              "pub(super) fn served_type_component(st: i32) -> String {\n"],
    "home-mixer/util/under_the_hood.rs": ["    query.is_under_the_hood_request || heads_card::shows(query)\n"],
}


def grab(text, start, file):
    """A Rust item from its first line `start` to its end: `;` on the same line, or the closing brace below its indent."""
    need(text.count("\n" + start) == 1, f"{file}: {start[:80]!r} occurs {text.count(chr(10) + start)} times")
    at = text.index("\n" + start) + 1
    line = text[at:text.index("\n", at)]
    if line.endswith(";"):
        return line
    indent = re.match(" *", start)[0]
    return text[at:text.index("\n" + indent + "}\n", at) + len(indent) + 2]


def embedded():
    """The texts of the Lean files: name, upstream file and text. The line above each names the file."""
    out = {}
    for path in sorted((ROOT / "OutputProof").glob("Source?*.lean")):
        lean = path.read_bytes().decode()
        found = re.findall(r'^-- ([\w/.-]+)\noutput_item (\w+) r##"(.*?)"##$', lean, re.M | re.S)
        need(lean.count("\noutput_item ") == len(found), f"{path.name}: an item without its file")
        for file, name, text in found:
            need(name not in out, f"two items {name}")
            out[name] = (file, text)
    need(len(out) == 49, f"{len(out)} items")
    return out


def problems(files, have):
    out = []
    for name, (file, text) in have.items():
        try:
            if grab(files[file], text.split("\n")[0], file) != text:
                out.append(f"{name} is not upstream's text")
        except SystemExit as e:
            out.append(str(e))
    for file, texts in AROUND.items():
        out += [f"{file}: {t[:70]!r} occurs {files[file].count(t)} times" for t in texts if files[file].count(t) != 1]
    # `navigation` and `new_tweets_pill` build no entries and no covers.
    for file, kinds in (("navigation.rs", {"ClearCache", "Navigation"}), ("new_tweets_pill.rs", {"ShowAlert"})):
        text = files[URT + file].split("#[cfg(test)]")[0]
        if set(re.findall(r"TimelineInstruction::(\w+)", text)) != kinds:
            out.append(f"{file} builds other instructions")
    # A test module may use the same names. Outside it, each function has one definition in its file.
    return out


def altered(files, have):
    """Copies with one change each. All must be noticed."""
    changes = [(file, t, swap(t, w, w[:-1] + ("X" if w[-1] != "X" else "Y")) if t.count(w) == 1 else t.replace(w, w + "X", 1))
               for file, texts in AROUND.items() for t in texts for w in [max(re.findall(r"\w+", t), key=len)]]
    for name, (file, text) in have.items():
        w = re.findall(r"\w+", text)[-1]
        changes.append((file, text, text[::-1].replace(w[::-1], w[::-1].swapcase() if w.swapcase() != w else "7", 1)[::-1]))
    changes.append((URT + "navigation.rs", "TimelineInstruction::ClearCache(", "TimelineInstruction::AddEntries("))
    for file, old, new in changes:
        need(files[file].count(old) >= 1 and old != new, f"no change of {file}: {old[:80]!r}")
        need(problems({**files, file: files[file].replace(old, new, 1)}, have), f"a change to {file} is not noticed: {new[:90]!r}")
    return len(changes)


# --- 2. Rust ------------------------------------------------------------------------

# `xai_urt_thrift`. Shapes follow their uses. Each value prints as its Rust expression, which Lean's driver prints too.
THRIFT = r'''
pub mod xai_urt_thrift { use std::collections::{BTreeMap, BTreeSet};
  macro_rules! th { ($($n:ident { $($f:ident: $t:ty),* $(,)? })*) => { $(#[derive(Clone, Debug, PartialEq)] pub struct $n { $(pub $f: $t),* })* } }
  macro_rules! en { ($($n:ident { $($v:ident = $k:literal),* })*) => { $(#[derive(Clone, Copy, PartialEq, Eq)] pub struct $n(pub i32); impl $n { $(pub const $v: Self = Self($k);)* }
    impl std::fmt::Debug for $n { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { match self.0 { $($k => f.write_str(concat!(stringify!($n), "::", stringify!($v))),)* k => write!(f, "{}::other", stringify!($n)) } } } )* } }
  type No = Option<()>;
  pub mod color { en! { RosettaColor { TWITTER_BLUE = 0, WHITE = 1 } } }
  pub mod icon { en! { HorizonIcon { VIDEO_PLAYER_LIST = 0 } } }
  pub mod button { en! { ButtonStyle { DEFAULT = 0 } } }
  pub mod operation { en! { CursorType { TOP = 0, BOTTOM = 1, GAP = 2, SHOW_MORE = 3 } }
    th! { TimelineCursor { value: String, cursor_type: CursorType, display_treatment: super::No, stop_on_empty_response: super::No, cursor_info: super::No, url: super::No } }
    #[derive(Clone, Debug, PartialEq)] pub enum TimelineOperation { Cursor(TimelineCursor) } }
  pub mod cursor { use super::operation::CursorType;
    #[derive(Clone, Debug, PartialEq)] pub struct UrtOrderedCursor { pub initial_sort_index: i64, pub id: Option<i64>, pub cursor_type: Option<CursorType>, pub gap_boundary_id: Option<i64> }
    impl UrtOrderedCursor { pub fn new(s: i64, id: Option<i64>, t: Option<CursorType>, g: impl Into<Option<i64>>) -> Self { Self { initial_sort_index: s, id, cursor_type: t, gap_boundary_id: g.into() } } }
    #[derive(Clone, Debug)] pub enum RequestCursor { UrtOrderedCursor(UrtOrderedCursor) } }
  fn opt<T: ToString>(o: Option<T>) -> String { o.map_or("-".into(), |x| x.to_string()) }
  pub fn cursor_to_string(c: &cursor::RequestCursor) -> Result<String, String> { let cursor::RequestCursor::UrtOrderedCursor(c) = c;
    if !crate::ext::world(|w| w.encodes) { return Err("encoder".into()) }
    Ok(format!("C{},{},{},{}", c.initial_sort_index, opt(c.id), opt(c.cursor_type.map(|t| t.0)), opt(c.gap_boundary_id))) }
  pub mod cursor_utils { pub fn decode_ordered_cursor(_: &str) -> Result<Option<super::cursor::UrtOrderedCursor>, String> { unimplemented!() } }
  pub mod frame { #[derive(Clone, Debug, PartialEq)] pub struct Frame { pub payload: String, pub height: i16, pub is_dismissible: bool, pub placement_id: i64 }
    impl Frame { pub fn new(payload: String, height: i16, is_dismissible: bool, placement_id: i64) -> Self { Self { payload, height, is_dismissible, placement_id } } } }
  pub mod promoted { use super::{No, BTreeMap}; en! { UrlOverrideType { DCM = 1 } DynamicPrerollType { AMPLIFY = 0 } }
    #[derive(Clone, Debug, PartialEq)] pub struct DspId(pub i32); impl From<i32> for DspId { fn from(n: i32) -> Self { Self(n) } }
    #[derive(Clone, Debug, PartialEq)] pub struct BoostCtaActionText(pub i32);
    #[derive(Clone, Debug, PartialEq)] pub struct BoostCta(pub String, pub i64, pub Option<BoostCtaActionText>);
    impl BoostCta { pub fn new(url: String, by: i64, text: Option<BoostCtaActionText>) -> Self { Self(url, by, text) } }
    th! { PromotedMetadata { advertiser_id: i64, impression_id: Option<String>, disclosure_type: No, experiment_values: No, promoted_trend_id: No, promoted_trend_name: No,
        promoted_trend_query_term: No, ad_metadata_container: Option<AdMetadataContainer>, promoted_trend_description: No, impression_string: Option<String>,
        click_tracking_info: Option<ClickTrackingInfo>, advertiser_name: No, rtb_ad_metadata: Option<Box<RTBAdMetadata>> }
      RTBAdMetadata { dsp_id: Option<DspId>, response_content: Option<String> }
      ClickTrackingInfo { url_params: Option<BTreeMap<String, String>>, url_override: Option<String>, url_override_type: Option<UrlOverrideType> }
      AdMetadataContainer { remove_promoted_attribution_for_preroll: Option<bool>, video_analytics_scribe_passthrough: No, preroll: No, sponsorship_candidate: No, sponsorship_organization: No,
        sponsorship_organization_website: No, sponsorship_type: No, disclaimer_type: No, sk_ad_network_data_list: Option<Vec<SkAdNetworkData>>, sk_ad_network_data: Option<SkAdNetworkData>,
        unified_card_override: Option<String>, render_legacy_website_card: Option<bool>, render_sales_cta_website_card: Option<bool>, render_custom_cta_website_card: No, is_quick_promote: Option<bool>,
        destination_url_params: Option<BTreeMap<String, String>>, is_external_browser: Option<bool>, model_scores: No, likely_to_open_link: Option<bool>, promoted_by_id: Option<i64>,
        overlay_media: Option<super::api_media::ApiMediaKey>, show_overlay_on_first_card: Option<bool>, boost_cta: Option<BoostCta>, allow_spine_clicks: Option<bool> }
      SkAdNetworkData { version: Option<String>, src_app_id: Option<String>, dst_app_id: Option<String>, ad_network_id: Option<String>, campaign_id: Option<i64>, impression_time_in_millis: Option<i64>,
        nonce: Option<String>, signature: Option<String>, fidelity_type: Option<i64> }
      CallToAction { call_to_action_type: Option<String>, url: Option<String>, type_: No } VideoVariant { url: Option<String>, content_type: Option<String>, bitrate: Option<i32> }
      MediaInfo { uuid: Option<String>, publisher_id: Option<i64>, call_to_action: Option<CallToAction>, duration_millis: Option<i32>, video_variants: Option<Vec<VideoVariant>>,
        advertiser_name: Option<String>, render_ad_by_advertiser_name: Option<bool>, advertiser_profile_image_url: Option<String> }
      Preroll { preroll_id: Option<String>, dynamic_preroll_type: Option<DynamicPrerollType>, media_info: Option<MediaInfo> }
      PrerollMetadata { preroll: Option<Preroll>, video_analytics_scribe_passthrough: No, promoted_content: No } } }
  pub mod api_media { #[derive(Clone, Debug, PartialEq)] pub struct TweetImageKey(pub i64, pub i64); impl TweetImageKey { pub fn new(a: i64, b: i64) -> Self { Self(a, b) } }
    #[derive(Clone, Debug, PartialEq)] pub enum ApiMediaKey { TweetImage(TweetImageKey) } }
  pub mod contextual_refs { en! { SafetyLevel { TIMELINE_HOME_PROMOTED_HYDRATION = 0 } }
    th! { ContextualTweetRef { id: i64, hydration_context: Option<Box<TweetHydrationContext>> } TweetHydrationContext { safety_level_override: Option<SafetyLevel>, outer_tweet_context: super::No } } }
  pub mod ad { th! { RtbImageAd { promoted_metadata: super::promoted::PromotedMetadata, text: super::No, title: String, landing_url: super::metadata::Url, vanity_url: Option<String>,
    image: Option<super::metadata::ImageVariant>, creative_id: Option<String>, advertiser_name: super::No, advertiser_avatar_image_url: super::No, bundle: super::No } } }
  pub mod message { use super::{No, BTreeSet, metadata::*, richtext::RichText, social_context::SocialContext};
    th! { MessagePrompt { content: MessageContent, impression_callbacks: Option<Vec<Callback>> } MessageImage { image_variants: BTreeSet<ImageVariant>, background_color: No }
      MessageAction { dismiss_on_click: bool, url: Option<String>, client_event_info: Option<ClientEventInfo>, on_click_callbacks: Option<Vec<Callback>>, on_click_reactive_trigger: No }
      MessageTextAction { text: String, action: MessageAction }
      HeaderImagePrompt { header_image: MessageImage, header_text: Option<String>, body_text: Option<String>, primary_button_action: Option<MessageTextAction>, secondary_button_action: Option<MessageTextAction>,
        action: No, header_rich_text: Option<RichText>, body_rich_text: Option<RichText> }
      InlinePrompt { header_text: String, body_text: Option<String>, primary_button_action: Option<MessageTextAction>, secondary_button_action: Option<MessageTextAction>,
        header_rich_text: Option<RichText>, body_rich_text: Option<RichText>, social_context: Option<SocialContext>, user_facepile: Option<UserFacepile> }
      UserFacepile { user_ids: Vec<i64>, featured_user_ids: Vec<i64>, action: Option<MessageTextAction>, action_type: No, displays_featuring_text: Option<bool>, display_type: No } }
    #[derive(Clone, Debug, PartialEq)] pub enum MessageContent { HeaderImagePrompt(HeaderImagePrompt), InlinePrompt(InlinePrompt) } }
  pub mod cover { use super::{metadata::*, richtext::RichText}; en! { FullCoverDisplayType { COVER = 0 } HalfCoverDisplayType { COVER = 0, CENTER_COVER = 1 } ImageDisplayType { ICON = 0, FULL_WIDTH = 1, ICON_SMALL = 2 } ImageAnimationType { BOUNCE = 0 } }
    th! { CoverCta { text: String, cta_behavior: CoverCtaBehavior, callbacks: Option<Vec<Callback>>, client_event_info: Option<ClientEventInfo>, icon: Option<super::icon::HorizonIcon>, button_style: Option<super::button::ButtonStyle> }
      CoverBehaviorNavigate { url: Option<Url> } CoverBehaviorDismiss { feedback_message: Option<RichText> }
      CoverImage { image: ImageVariant, image_display_type: ImageDisplayType, image_animation_type: Option<ImageAnimationType> }
      FullCover { display_type: FullCoverDisplayType, primary_text: RichText, primary_cover_cta: CoverCta, secondary_cover_cta: Option<CoverCta>, secondary_text: Option<RichText>, image: Option<ImageVariant>,
        details: Option<RichText>, dismiss_info: Option<DismissInfo>, image_display_type: Option<ImageDisplayType>, impression_callbacks: Option<Vec<Callback>> }
      HalfCover { display_type: HalfCoverDisplayType, primary_text: RichText, primary_cover_cta: CoverCta, secondary_cover_cta: Option<CoverCta>, secondary_text: Option<RichText>, image: super::No,
        impression_callbacks: Option<Vec<Callback>>, dismissible: bool, cover_image: Option<CoverImage>, dismiss_info: Option<DismissInfo> } }
    #[derive(Clone, Debug, PartialEq)] pub enum CoverCtaBehavior { Navigate(CoverBehaviorNavigate), Dismiss(CoverBehaviorDismiss) }
    #[derive(Clone, Debug, PartialEq)] pub enum Cover { FullCover(FullCover), HalfCover(HalfCover) } }
  pub mod social_context { #[derive(Clone, Debug, PartialEq)] pub enum SocialContext { GeneralContext(super::metadata::GeneralContext) } }
  pub mod feedback { en! { FeedbackEngagementType { RELEVANCE_PROMPT = 0 } } #[derive(Clone, Debug, PartialEq)] pub enum FeedbackEntity { FeedbackId(i64) }
    th! { FeedbackMetadata { injection_type: super::No, engagement_type: Option<FeedbackEngagementType>, entity_ids: Option<Vec<FeedbackEntity>>, ttl_ms: Option<i64> } } }
  pub mod metadata { use super::{No, BTreeMap}; en! { ContextType { TOPIC = 0, LOCATION = 1, NEW_USER = 2, FOLLOW = 3 } UrlType { EXTERNAL_URL = 0, DEEP_LINK = 1, URT_ENDPOINT = 2 } }
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub struct ImageVariant { pub url: String, pub width: i32, pub height: i32, pub palette: No }
    th! { ClientEventInfo { component: Option<String>, element: Option<String>, details: Option<ClientEventDetails>, action: Option<String>, entity_token: No }
      TimelinesDetails { injection_type: Option<String>, controller_data: Option<String>, source_data: Option<String> } AdindexDetails { serialized_controller_data: Option<String> }
      FeedbackInfo { feedback_keys: Vec<String>, feedback_metadata: No, display_context: No, client_event_info: No } FeedbackAction { id: u64 } Callback { endpoint: String } DismissInfo { callbacks: Option<Vec<Callback>> }
      Url { url_type: UrlType, url: String, urt_endpoint_options: Option<UrtEndpointOptions> }
      UrtEndpointOptions { request_params: Option<BTreeMap<String, String>>, title: Option<String>, cache_id: Option<String>, subtitle: Option<String>, timeline_with_context: No }
      GeneralContext { context_type: ContextType, text: String, url: No, context_image_urls: No, landing_url: No }
      TweetContext { context_type: ContextType, text: String, context_image_urls: No, landing_url: Option<Url>, context: Option<TweetContextDetails>, icon: No }
      TopicFeedbackContext { topic: Option<String>, url: Option<Url>, topic_id: Option<String> } }
    #[derive(Clone, Debug, Default, PartialEq)] pub struct ClientEventDetails { pub timelines_details: Option<TimelinesDetails>, pub trends_details: No, pub search_request_details: No, pub search_result_details: No,
      pub moments_details: No, pub conversation_details: No, pub live_event_details: No, pub periscope_details: No, pub topic_details: No, pub news_details: No, pub guide_details: No, pub notification_details: No,
      pub article_details: No, pub commerce_details: No, pub ai_trend_details: No, pub spotlight_details: No, pub entry_point_pivot_details: No, pub adindex_details: Option<AdindexDetails> }
    #[derive(Clone, Debug, PartialEq)] pub enum TweetContextDetails { TopicFeedbackContext(TopicFeedbackContext) } }
  pub mod tweet { use super::No; en! { TweetDisplayType { TWEET = 0, MEDIA_SHORT = 1 } TweetFacepileDisplayType { MUTUAL_REPLIED = 0 } }
    #[derive(Clone, Debug, PartialEq)] pub struct TweetFacepile { pub user_ids: Vec<i64>, pub display_type: Option<TweetFacepileDisplayType> }
    impl TweetFacepile { pub fn new(user_ids: Vec<i64>, t: impl Into<Option<TweetFacepileDisplayType>>) -> Self { Self { user_ids, display_type: t.into() } } }
    th! { Tweet { id: i64, display_type: TweetDisplayType, promoted_metadata: Option<super::promoted::PromotedMetadata>, social_context: No, highlights: No, campaign_metadata: No, display_size: No,
        inner_tombstone_info: No, follow_prompt: No, tweet_composer: No, timelines_score_info: No, preroll_metadata: Option<super::promoted::PrerollMetadata>, quote_pivot: No, preview_metadata: No,
        min_spacing: No, reply_badge: No, has_moderated_replies: No, tweet_context: Option<super::metadata::TweetContext>, tweet_social_proof: No, forward_pivot: No, education_prompt: No, rux_context: No,
        inner_forward_pivot: No, reactive_triggers: No, topic_follow_prompt: No, conversation_annotation: No, contextual_tweet_ref: Option<super::contextual_refs::ContextualTweetRef>,
        reactive_triggers_v2: No, destination: No, ssp_metadata: No, tweet_facepile: Option<TweetFacepile>, supplementary_frame: Option<super::frame::Frame> } } }
  pub mod item_user { use super::No; en! { UserDisplayType { USER = 0, USER_COMPACT = 1 } }
    th! { User { id: i64, display_type: UserDisplayType, promoted_metadata: Option<super::promoted::PromotedMetadata>, social_context: Option<super::social_context::SocialContext>, highlights: No,
      enable_reactive_blending: Option<bool>, reactive_triggers: No, awards_given: No } } }
  pub mod relevance_prompt { use super::{No, metadata::Callback}; en! { RelevancePromptDisplayType { NORMAL = 0, COMPACT = 1, LARGE = 2 } }
    th! { RelevancePrompt { title: String, confirmation: String, is_relevant_text: String, not_relevant_text: String, is_relevant_callback: Callback, not_relevant_callback: Callback,
      reactive_triggers: No, display_type: Option<RelevancePromptDisplayType>, is_relevant_follow_up: No, not_relevant_follow_up: No, subtitle: Option<String>, neutral_text: Option<String>, neutral_callback: Option<Callback> } } }
  pub mod prompt { th! { Prompt { content: PromptContent, client_event_info: Option<super::metadata::ClientEventInfo>, impression_callbacks: Option<Vec<super::metadata::Callback>> } }
    #[derive(Clone, Debug, PartialEq)] pub enum PromptContent { RelevancePrompt(super::relevance_prompt::RelevancePrompt) } }
  pub mod item { use super::{No, metadata::*}; th! { TimelineItem { content: TimelineItemContent, client_event_info: Option<ClientEventInfo>, feedback_info: Option<FeedbackInfo>, prompt: No, reactive_triggers: No } }
    #[derive(Clone, Debug, PartialEq)] pub enum TimelineItemContent { Tweet(super::tweet::Tweet), User(super::item_user::User), Frame(super::frame::Frame), Prompt(super::prompt::Prompt),
      Message(super::message::MessagePrompt), RtbImageAd(super::ad::RtbImageAd) } }
  pub mod timeline_module { use super::{No, metadata::*}; en! { ModuleDisplayType { VERTICAL_CONVERSATION = 0, COMPACT_CAROUSEL = 1, VERTICAL = 2 } ModuleHeaderDisplayType { CLASSIC = 0 } ModuleFooterDisplayType { CLASSIC = 0 } }
    th! { TimelineModule { items: Vec<ModuleItem>, display_type: ModuleDisplayType, header: Option<ModuleHeader>, footer: Option<ModuleFooter>, client_event_info: Option<ClientEventInfo>,
        feedback_info: Option<FeedbackInfo>, metadata: Option<ModuleMetadata>, show_more_behavior: No }
      ModuleItem { entry_id: String, item: super::item::TimelineItem, dispensable: No, tree_display: No, pill_group: No }
      ModuleHeader { text: String, sticky: Option<bool>, context: No, social_context: No, icon: Option<super::icon::HorizonIcon>, button: No, custom_icon: No, display_type: Option<ModuleHeaderDisplayType>, landing_url: No }
      ModuleFooter { text: String, url: No, landing_url: Option<Url>, dismiss_after_interaction: No, display_type: Option<ModuleFooterDisplayType> }
      ModuleMetadata { ads_metadata: No, conversation_metadata: Option<ModuleConversationMetadata>, grid_carousel_metadata: No, vertical_metadata: No, pill_group_metadata: No, bento_metadata: No, classifier: No }
      ModuleConversationMetadata { all_tweet_ids: Option<Vec<i64>>, social_context: No, enable_deduplication: Option<bool> } } }
  pub mod entry { th! { TimelineEntry { entry_id: String, sort_index: i64, content: TimelineEntryContent, expiry_time: super::No } }
    #[derive(Clone, Debug, PartialEq)] pub enum TimelineEntryContent { Item(super::item::TimelineItem), TimelineModule(super::timeline_module::TimelineModule), Operation(super::operation::TimelineOperation) } }
  pub mod richtext { en! { RichTextFormat { PLAIN = 0, STRONG = 1 } RichTextAlignment { NATURAL = 0, CENTER = 1 } }
    th! { RichText { text: String, entities: Vec<RichTextEntity>, rtl: Option<bool>, alignment: Option<RichTextAlignment> } RichTextEntity { from_index: i32, to_index: i32, ref_: Option<ReferenceObject>, format: Option<RichTextFormat> }
      RichTextUser { id: i64 } RichTextMention { id: i64, screen_name: String } RichTextHashtag { text: String } RichTextCashtag { text: String } RichTextList { id: i64, url: String } }
    #[derive(Clone, Debug, PartialEq)] pub enum ReferenceObject { Url(super::metadata::Url), User(RichTextUser), Mention(RichTextMention), Hashtag(RichTextHashtag), Cashtag(RichTextCashtag), TwitterList(RichTextList) } }
  pub mod instruction { th! { AddEntries { entries: Vec<super::entry::TimelineEntry> } ClearCache { retain_viewport_items: Option<bool> } Navigation { start_at_top: Option<bool> } ShowAlert { user_ids: Option<Vec<i64>> }
      ShowCover { cover: super::cover::Cover, client_event_info: Option<super::metadata::ClientEventInfo> } }
    #[derive(Clone, Debug, PartialEq)] pub enum TimelineInstruction { AddEntries(AddEntries), ClearCache(ClearCache), Navigation(Navigation), ShowAlert(ShowAlert), ShowCover(ShowCover) } }
  pub mod response { use super::No; en! { TimelineState { OK = 0 } }
    th! { ResponseObjects { feedback_actions: Option<super::BTreeMap<String, super::metadata::FeedbackAction>>, immediate_reactions: No } TimelineResponse { state: TimelineState, timeline: Timeline }
      Timeline { id: String, instructions: Vec<super::instruction::TimelineInstruction>, response_objects: Option<ResponseObjects>, metadata: Option<TimelineMetadata> }
      TimelineMetadata { title: No, scribe_config: Option<TimelineScribeConfig>, reader_mode_config: No, display_type_config: No }
      TimelineScribeConfig { page: Option<String>, section: No, entity_token: No } } }
  pub fn serialize_binary(_: &response::TimelineResponse) -> Result<Vec<u8>, String> { unimplemented!() }
}

/// Prompts before the conversion. An encoded one is its number in `World::injections`.
pub mod xai_prompts_thrift {
  macro_rules! th { ($($n:ident { $($f:ident: $t:ty),* $(,)? })*) => { $(#[derive(Clone, Debug, Default)] pub struct $n { $(pub $f: $t),* })* } }
  macro_rules! en { ($($n:ident { $($v:ident = $k:literal),* })*) => { $(#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)] pub struct $n(pub i32); impl $n { $(pub const $v: Self = Self($k);)* })* } }
  pub fn deserialize_binary(b: &[u8]) -> Result<injection::Injection, String> { crate::ext::world(|w| w.injections[b[0] as usize].clone()).ok_or("decoder".into()) }
  pub mod callback { th! { Callback { endpoint: String } } }
  pub mod client_event_info { th! { ClientEventInfo { component: Option<String>, element: Option<String>, action: Option<String> } } }
  pub mod horizon_icon { en! { HorizonIcon { X = 0 } } }
  pub mod url { en! { UrlType { EXTERNAL_URL = 0, DEEP_LINK = 1, URT_ENDPOINT = 2 } } th! { Url { url_type: UrlType, url: String, urt_endpoint_options: Option<UrtEndpointOptions> }
    UrtEndpointOptions { request_params: Option<std::collections::BTreeMap<String, String>>, title: Option<String>, cache_id: Option<String>, subtitle: Option<String> } } }
  pub mod rich_text { en! { RichTextAlignment { NATURAL = 0, CENTER = 1 } RichTextFormat { PLAIN = 0, STRONG = 1 } } th! { RichText { text: String, entities: Vec<Entity>, rtl: Option<bool>, alignment: Option<RichTextAlignment> }
    Entity { from_index: i32, to_index: i32, ref_: Option<ReferenceObject>, format: Option<RichTextFormat> } User { id: i64 } Mention { id: i64, screen_name: String } Tag { text: String } List { id: i64, url: String } }
    #[derive(Clone, Debug)] pub enum ReferenceObject { Url(super::url::Url), User(User), Mention(Mention), Hashtag(Tag), Cashtag(Tag), TwitterList(List) } }
  pub mod action { en! { CtaButtonStyle { X = 0 } } th! { ButtonAction { text: String, button_behavior: ButtonBehavior, callbacks: Option<Vec<super::callback::Callback>>, client_event_info: super::client_event_info::ClientEventInfo,
      dismiss_on_click: Option<bool>, icon: Option<super::horizon_icon::HorizonIcon>, button_style: Option<CtaButtonStyle> } Navigate { url: super::url::Url } Dismiss { feedback_message: Option<super::rich_text::RichText> } }
    #[derive(Clone, Debug)] pub enum ButtonBehavior { Navigate(Navigate), Dismiss(Dismiss) } impl Default for ButtonBehavior { fn default() -> Self { Self::Dismiss(Dismiss::default()) } } }
  pub mod image { en! { ImageAnimationType { BOUNCE = 0 } ImageDisplayType { ICON = 0, FULL_WIDTH = 1, ICON_SMALL = 2 } } th! { Image { image: Variant, image_display_type: ImageDisplayType, image_animation_type: Option<ImageAnimationType> }
    Variant { url: String, width: i32, height: i32 } } }
  pub mod dismiss_info { th! { DismissInfo { callbacks: Option<Vec<super::callback::Callback>> } } }
  pub mod feedback_info { th! { FeedbackInfo { actions: Vec<FeedbackAction> } } #[derive(Clone, Debug)] pub enum FeedbackAction { DismissAction(()) } }
  pub mod prompt_user_facepile { th! { PromptUserFacepile { user_ids: Vec<i64>, featured_user_ids: Vec<i64>, action: Option<super::action::ButtonAction>, displays_featuring_text: Option<bool> } } }
  pub mod inline_prompt { use super::{action::ButtonAction, rich_text::RichText}; th! { InlinePrompt { injection_identifier: Option<String>, image: Option<super::image::Image>, header_text: RichText, body_text: Option<RichText>,
    primary_action: Option<ButtonAction>, secondary_action: Option<ButtonAction>, social_context: Option<RichText>, prompt_user_facepile: Option<super::prompt_user_facepile::PromptUserFacepile>,
    impression_callbacks: Option<Vec<super::callback::Callback>>, feedback_info: Option<super::feedback_info::FeedbackInfo> } } }
  pub mod relevance_prompt { en! { RelevancePromptDisplayType { NORMAL = 0, COMPACT = 1, LARGE = 2 } } th! { RelevancePrompt { injection_identifier: String, title: super::rich_text::RichText,
    is_relevant_button: super::action::ButtonAction, not_relevant_button: super::action::ButtonAction, display_type: RelevancePromptDisplayType, subtitle: Option<String>, impression_callbacks: Vec<super::callback::Callback> } } }
  pub mod cover_display_type { en! { HalfCoverDisplayType { COVER = 0, CENTER_COVER = 1 } } }
  pub mod cover { use super::{action::ButtonAction, rich_text::RichText, client_event_info::ClientEventInfo, dismiss_info::DismissInfo, callback::Callback, image::Image};
    th! { FullCover { primary_text: RichText, primary_button_action: ButtonAction, secondary_button_action: Option<ButtonAction>, secondary_text: Option<RichText>, image: Option<Image>, detail_text: Option<RichText>,
        dismiss_info: Option<DismissInfo>, impression_callbacks: Option<Vec<Callback>>, client_event_info: ClientEventInfo }
      HalfCover { display_type: Option<super::cover_display_type::HalfCoverDisplayType>, primary_text: RichText, primary_button_action: ButtonAction, secondary_button_action: Option<ButtonAction>, secondary_text: Option<RichText>,
        image: Option<Image>, dismiss_info: Option<DismissInfo>, impression_callbacks: Option<Vec<Callback>>, dismissible: bool, client_event_info: ClientEventInfo } } }
  pub mod injection { #[derive(Clone, Debug)] pub enum Injection { InlinePrompt(super::inline_prompt::InlinePrompt), RelevancePrompt(super::relevance_prompt::RelevancePrompt), FullCover(super::cover::FullCover), HalfCover(super::cover::HalfCover) } }
}
'''

ADS = r'''  pub use ads::*; pub mod ads { use std::collections::BTreeMap; macro_rules! msg { ($($n:ident { $($f:ident: $t:ty),* $(,)? })*) => { $(#[derive(Clone, Debug, Default)] pub struct $n { $(pub $f: $t),* })* } }
  msg! { AdIndexInfo { post_id: i64, impression_id: i64, author_id: i64, header_image_prompt_ad_info: Option<HeaderImagePromptAdInfo>, rtb_ad_metadata: Option<RtbAdMetadata>, url_params: BTreeMap<String, String>,
      click_tracking_url_override: String, click_tracking_url_override_type: i32, preroll_info: Option<PrerollInfo>, sk_ad_network_data: Vec<SkAdNetworkData>, unified_card_override: String,
      render_sales_cta_website_card: bool, is_quick_promote: bool, destination_url_params: BTreeMap<String, String>, is_external_browser: bool, promoted_by: Option<i64>, overlay_media_id: i64,
      overlay_on_first_card: bool, boost_cta: Option<BoostCtaInfo>, allow_spine_clicks: bool, action_probabilities: Vec<f32> }
    HeaderImagePromptAdInfo { image_url: String, image_width: i32, image_height: i32, dismiss_on_click: bool, button_text: String, landing_url: String, click_callback_endpoints: Vec<String>,
      secondary_button_text: String, secondary_landing_url: String, body_text: String, header_text: String, impression_callback_endpoints: Vec<String> }
    RtbAdMetadata { dsp_id: i32, response_content: String } BoostCtaInfo { action_url: String, boosted_by: Option<i64>, action_text: Option<i32> } Variant { url: String, content_type: String, bitrate: i32 }
    PrerollInfo { is_sponsorship: bool, cta_type: String, cta_url: String, video_variants: Vec<Variant>, creative_media_id: String, duration_millis: i32, advertiser_name: String, advertiser_profile_image_url: String }
    SkAdNetworkData { version: String, src_app_id: String, dst_app_id: String, ad_network_id: String, campaign_id: i64, impression_time_millis: i64, nonce: String, signature: String, fidelity_type: i64 } } }
'''

# Functions of util/urt/ that the theorems do not read. What they do here is made up, and `DRIVER` does the same.
UNREAD = {
    "util/urt/feedback.rs": r"""
use std::collections::BTreeMap; use xai_home_mixer_proto::ScoredPost; use xai_urt_thrift::{feedback::FeedbackMetadata, metadata::*};
pub(super) const FEEDBACK_TTL_MS: i64 = 0;
pub(super) struct PostFeedback { pub feedback_info: FeedbackInfo, pub actions: BTreeMap<String, FeedbackAction> }
fn some(key: String, id: u64) -> Option<PostFeedback> { Some(PostFeedback { feedback_info: FeedbackInfo { feedback_keys: vec![key.clone()], feedback_metadata: None, display_context: None, client_event_info: None },
  actions: BTreeMap::from([(key, FeedbackAction { id }), ("all".into(), FeedbackAction { id })]) }) }
pub(super) fn build_dont_like_feedback(p: &ScoredPost, viewer: u64, _: &str, _: Option<&str>) -> Option<PostFeedback> { if p.author_id % 2 == 0 { some(format!("k{}", p.author_id % 5), viewer / 2 + p.tweet_id / 2) } else { None } }
pub(super) fn build_video_carousel_feedback(language: &str, country: Option<&str>) -> Option<PostFeedback> { if language == "pt" { some("k1".into(), country.map_or(0, |c| c.len() as u64)) } else { None } }
pub(super) fn feedback_url(t: &str, _: &FeedbackMetadata) -> String { t.into() }
""",
    "util/urt/navigation.rs": r"""
use xai_home_mixer_proto::FeedItem; use xai_urt_thrift::instruction::*;
pub(super) fn build_navigation_instructions(context: &str, app: i32, items: &[FeedItem]) -> Vec<TimelineInstruction> { match context {
  "launch" => vec![TimelineInstruction::ClearCache(ClearCache { retain_viewport_items: Some(items.is_empty()) }), TimelineInstruction::Navigation(Navigation { start_at_top: Some(app == 1) })],
  "ptr" => vec![TimelineInstruction::Navigation(Navigation { start_at_top: None })], _ => vec![] } }
""",
    "util/urt/new_tweets_pill.rs": r"""
use xai_home_mixer_proto::FeedItem; use xai_urt_thrift::{cursor::UrtOrderedCursor, instruction::*};
pub(super) fn build_new_tweets_pill_instruction(context: &str, _: &[FeedItem], viewer: u64, cursor: Option<&UrtOrderedCursor>, _: &str, _: Option<&str>, full: bool) -> Option<TimelineInstruction> {
  (context == "ptr" && full).then(|| TimelineInstruction::ShowAlert(ShowAlert { user_ids: cursor.map(|c| vec![viewer as i64, c.initial_sort_index]) })) }
""",
}

MAIN = r'''
use ext::{*, xai_home_mixer_proto as pb, xai_recsys_proto as rec, xai_account_recommendations_mixer_proto as wtf, xai_prompts_thrift as flip}; use pb::feed_item::Item;
use models::{candidate::*, query::{ScoredPostsQuery, RequestType}, brand_safety::BrandSafetyVerdict}; use std::collections::{BTreeMap, HashMap};

/// A whole post, with the bits of its numbers.
trait D { fn d(&self) -> String; }
macro_rules! plain { ($($t:ty),*) => { $(impl D for $t { fn d(&self) -> String { format!("{self:?}") } })* } } plain!(u8, u32, u64, i32, i64, bool, String);
impl D for f64 { fn d(&self) -> String { if self.is_nan() { "f64(nan)".into() } else { format!("f64({})", self.to_bits()) } } }
impl D for f32 { fn d(&self) -> String { if self.is_nan() { "f32(nan)".into() } else { format!("f32({})", self.to_bits()) } } }
impl<T: D> D for Option<T> { fn d(&self) -> String { self.as_ref().map_or("None".into(), |x| format!("Some({})", x.d())) } }
impl<T: D> D for Vec<T> { fn d(&self) -> String { format!("[{}]", self.iter().map(D::d).collect::<Vec<_>>().join(", ")) } }
impl<K: D, V: D> D for HashMap<K, V> { fn d(&self) -> String { format!("{{{}}}", self.iter().map(|(k, v)| format!("{}: {}", k.d(), v.d())).collect::<Vec<_>>().join(", ")) } }
impl D for bytes::Bytes { fn d(&self) -> String { self.0.d() } }
impl D for pb::FilteredReason { fn d(&self) -> String { self.0.d() } }
macro_rules! show { ($($t:ident { $($f:ident)* })*) => { $(impl D for pb::$t { fn d(&self) -> String { let pb::$t { $($f),* } = self; format!("{} {{ {} }}", stringify!($t), [$(format!("{}: {}", stringify!($f), $f.d())),*].join(", ")) } })* } }
show! { ScoredPost { tweet_id author_id retweeted_tweet_id retweeted_user_id in_reply_to_tweet_id score in_network served_type last_scored_timestamp_ms prediction_request_id ancestors tombstone_ancestor_ids ancestor_users
    quoted_user_id screen_names visibility_reason tweet_type_metrics following_replied_user_ids brand_safety_verdict sfa_score safety_label_types tweet_text predicted_dwell_sec topic_feedback_topic topic_feedback_topic_id
    ai_trend_name ai_trend_id under_the_hood nsfw_author_ads supplementary_frame }
  UnderTheHoodScores { weighted_score value_model top_heads } HeadContribution { head contribution share }
  Frame { payload height is_dismissible placement_id route occurrence fetch_route } }

@READ@
  fn button(&mut self) -> flip::action::ButtonAction { use flip::{action::*, url::Url}; let text = self.s(); let url = self.o(R::s); ButtonAction { text, callbacks: self.o(R::calls),
    button_behavior: url.map_or(ButtonBehavior::default(), |url| ButtonBehavior::Navigate(Navigate { url: Url { url, ..Default::default() } })), ..Default::default() } }
  fn calls(&mut self) -> Vec<flip::callback::Callback> { self.l(|r| flip::callback::Callback { endpoint: r.s() }) }
  fn rich(&mut self) -> flip::rich_text::RichText { flip::rich_text::RichText { text: self.s(), ..Default::default() } }
  fn image(&mut self) -> flip::image::Image { flip::image::Image { image: flip::image::Variant { url: self.s(), width: 1, height: 2 }, ..Default::default() } }
  fn event(&mut self) -> flip::client_event_info::ClientEventInfo { flip::client_event_info::ClientEventInfo { component: self.o(R::s), ..Default::default() } }
  fn injection(&mut self) -> flip::injection::Injection { use flip::{injection::Injection as I, dismiss_info::DismissInfo}; match self.t().as_str() {
    "inline" => I::InlinePrompt(flip::inline_prompt::InlinePrompt { injection_identifier: self.o(R::s), image: self.o(R::image), header_text: self.rich(), body_text: self.o(R::rich), primary_action: self.o(R::button),
      secondary_action: self.o(R::button), social_context: self.o(R::rich), prompt_user_facepile: self.o(|r| flip::prompt_user_facepile::PromptUserFacepile { user_ids: r.l(R::i), ..Default::default() }),
      impression_callbacks: self.o(R::calls), feedback_info: self.o(|r| flip::feedback_info::FeedbackInfo { actions: r.l(|r| flip::feedback_info::FeedbackAction::DismissAction(drop(r.n()))) }) }),
    "relevance" => I::RelevancePrompt(flip::relevance_prompt::RelevancePrompt { injection_identifier: self.s(), title: self.rich(), is_relevant_button: self.button(), not_relevant_button: self.button(),
      display_type: flip::relevance_prompt::RelevancePromptDisplayType(self.i() as i32), subtitle: self.o(R::s), impression_callbacks: self.calls() }),
    "full" => I::FullCover(flip::cover::FullCover { primary_text: self.rich(), primary_button_action: self.button(), secondary_button_action: self.o(R::button), secondary_text: self.o(R::rich), image: self.o(R::image),
      detail_text: self.o(R::rich), dismiss_info: self.o(|r| DismissInfo { callbacks: r.o(R::calls) }), impression_callbacks: self.o(R::calls), client_event_info: self.event() }),
    "half" => I::HalfCover(flip::cover::HalfCover { display_type: self.o(|r| flip::cover_display_type::HalfCoverDisplayType(r.i() as i32)), primary_text: self.rich(), primary_button_action: self.button(),
      secondary_button_action: self.o(R::button), secondary_text: self.o(R::rich), image: self.o(R::image), dismiss_info: self.o(|r| DismissInfo { callbacks: r.o(R::calls) }), impression_callbacks: self.o(R::calls),
      dismissible: self.b(), client_event_info: self.event() }), x => panic!("{x}") } }
  fn pairs(&mut self) -> BTreeMap<String, String> { self.l(|r| (r.s(), r.s())).into_iter().collect() }
  fn ad(&mut self) -> rec::AdIndexInfo { rec::AdIndexInfo { post_id: self.i(), impression_id: self.i(), author_id: self.i(),
    header_image_prompt_ad_info: self.o(|r| rec::HeaderImagePromptAdInfo { image_url: r.s(), image_width: r.i() as i32, image_height: r.i() as i32, dismiss_on_click: r.b(), button_text: r.s(), landing_url: r.s(),
      click_callback_endpoints: r.l(R::s), secondary_button_text: r.s(), secondary_landing_url: r.s(), body_text: r.s(), header_text: r.s(), impression_callback_endpoints: r.l(R::s) }),
    rtb_ad_metadata: self.o(|r| rec::RtbAdMetadata { dsp_id: r.i() as i32, response_content: r.s() }), url_params: self.pairs(), click_tracking_url_override: self.s(), click_tracking_url_override_type: self.i() as i32,
    preroll_info: self.o(|r| rec::PrerollInfo { is_sponsorship: r.b(), cta_type: r.s(), cta_url: r.s(), video_variants: r.l(|r| rec::Variant { url: r.s(), content_type: r.s(), bitrate: r.i() as i32 }), creative_media_id: r.s(),
      duration_millis: r.i() as i32, advertiser_name: r.s(), advertiser_profile_image_url: r.s() }),
    sk_ad_network_data: self.l(|r| rec::SkAdNetworkData { version: r.s(), fidelity_type: r.i(), ..Default::default() }), unified_card_override: self.s(), render_sales_cta_website_card: self.b(), is_quick_promote: self.b(),
    destination_url_params: self.pairs(), is_external_browser: self.b(), promoted_by: self.o(R::i), overlay_media_id: self.i(), overlay_on_first_card: self.b(),
    boost_cta: self.o(|r| rec::BoostCtaInfo { action_url: r.s(), boosted_by: r.o(R::i), action_text: r.o(|r| r.i() as i32) }), allow_spine_clicks: self.b(), action_probabilities: vec![] } }
  fn persons(&mut self) -> wtf::WhoToFollowResponse { wtf::WhoToFollowResponse { header: self.o(|r| wtf::Header { title: r.o(R::s) }), footer: self.o(|r| wtf::Footer { action: r.o(|r| wtf::Action { title: r.s(), action_url: r.s() }) }),
    user_recommendations: self.l(|r| wtf::UserRecommendation { user_id: r.i(), social_text: r.o(R::s), context: r.n(), ad_impression: r.o(|r| wtf::AdImpression { impression_id: r.o(R::s) }), tracking_token: r.o(R::s) }) } }
  fn placed(&mut self) -> pb::FeedItem { let position = self.i() as i32; let item = match self.t().as_str() { "post" => Some(Item::Post(self.post())),
    "push" => Some(Item::PushToHome(pb::PushToHomePost { tweet_id: self.n(), in_reply_to_tweet_id: self.n(), conversation_id: self.n(), facepile_user_ids: self.l(R::n), served_type: self.i() as i32 })),
    "ad" => Some(Item::Ad(self.ad())), "wtf" => Some(Item::WhoToFollow(pb::WhoToFollowModule { who_to_follow_response: self.o(R::persons) })), "prompt" => Some(Item::Prompt(pb::Prompt { injection: vec![self.n() as u8] })),
    "frame" => Some(Item::Frame(self.frame())), "survey" => Some(Item::FeedSurvey(Default::default())), "carousel" => Some(Item::VideoCarousel(pb::VideoCarouselModule { videos: self.l(R::post) })), "unset" => None, x => panic!("{x}") };
    pb::FeedItem { position, item } }
}

fn main() { std::panic::set_hook(Box::new(|_| ()));
  for line in std::io::stdin().lines() { let line = line.unwrap(); let mut toks = R(line.split_ascii_whitespace()); let r = &mut toks; let edit = r.t();
    let out = match r.t().as_str() {
      "posts" => { let mut q = ScoredPostsQuery { is_under_the_hood_request: r.b(), ..Default::default() }; use params::*; use xai_feature_switches::Param;
        fn key<Q: Param>(_: Q) -> &'static str { Q::KEY } q.params = xai_feature_switches::Params(HashMap::from([(key(EnableRanking).to_string(), r.b().to_string())]));
        let cs = r.l(R::candidate); (match edit.as_str() { @POSTS@ _ => scored_posts_server::probe }(&q, &cs)).d() }
      "timeline" => { let (now_id, encodes) = (r.i(), r.b()); let injections = r.l(|r| r.o(R::injection)); world(|x| *x = World { now_id, encodes, injections, ..Default::default() });
        let cursor = r.o(|r| ext::xai_urt_thrift::cursor::UrtOrderedCursor { initial_sort_index: r.i(), id: r.o(R::i), cursor_type: r.o(|r| ext::xai_urt_thrift::operation::CursorType(r.i() as i32)), gap_boundary_id: r.o(R::i) });
        let (context, app, viewer, language, country, nonce) = (r.s(), r.i() as i32, r.n(), r.s(), r.o(R::s), r.o(R::n)); use RequestType::*;
        let ty = [ForYou, RankedFollowing, Following, ScoredPosts, PhoenixScores][r.n() as usize]; let (id, icon, less) = (r.n(), r.b(), r.b()); let items = r.l(R::placed);
        let make = match edit.as_str() { @URT@ _ => util::urt::make_urt_timeline };
        std::panic::catch_unwind(|| format!("{:?}", make(&items, cursor.as_ref(), &context, app, viewer, &language, country.as_deref(), nonce, ty, id, icon, less))).unwrap_or("panic".into()) }
      x => panic!("{x}") };
    assert!(r.0.next().is_none(), "unread tokens"); println!("{out}"); } }
'''


def between(text, start, end):
    need(text.count(start) == 1 and end in text[text.index(start):], f"cannot find {start!r} .. {end!r}")
    return text[text.index(start):text.index(end, text.index(start))]


def rust_sources(tmp, files, edits, env):
    """Write the program. Every edit of a marshaller is a copy of util/urt/ next to the original in the same crate."""
    ext = Entry.EXT
    ext = ext[:ext.index("\npub mod xai_urt_thrift {")] + THRIFT
    ext = swap(ext, "pub encodes: bool,\n", "pub encodes: bool, pub injections: Vec<Option<xai_prompts_thrift::injection::Injection>>,\n")
    ext = swap(ext, "  /// Only the entry ID that `marshal_ad` would give.\n  #[derive(Clone, Debug, Default)] pub struct AdIndexInfo { pub entry: String }\n", ADS)
    ext = swap(ext, "    PromptModule { kind: u64, entry: String } ", "    Prompt { injection: Vec<u8> } ")
    ext = swap(ext, "Prompt(PromptModule)", "Prompt(Prompt)")
    ext = swap(ext, "#[derive(PartialEq)] pub enum ContextType { Geo, NewUser, Other }", "pub enum ContextType { Geo, NewUser, Follow }")
    ext = swap(ext, "pub social_text: Option<String>, ", "pub social_text: Option<String>, pub context: u64, ")
    ext = swap(ext, "-> ContextType { ContextType::Other }", "-> ContextType { match self.context { 0 => ContextType::Geo, 1 => ContextType::NewUser, _ => ContextType::Follow } }")
    main = Entry.MAIN[:Entry.MAIN.index("\nuse ext::{*, xai_home_mixer_proto as pb")]
    read = between(Entry.MAIN, "// Reading.", "  fn item(&mut self)") + between(Entry.MAIN, "  fn candidate(&mut self)", "  fn trace(&mut self)")
    posts = [name for name, (item, _) in edits.items() if item == "candidatesToScoredPosts"]
    urts = [name for name in edits if name not in posts]
    main += swap(swap(swap(MAIN, "@READ@", read), "@POSTS@", "".join(f'"{n}" => scored_posts_server::{n}::probe, ' for n in posts)),
                 "@URT@", "".join(f'"{n}" => util::urt_{n}::make_urt_timeline, ' for n in urts))
    main = swap(main, "pub mod urt; ", "pub mod urt; " + "".join(f"pub mod urt_{n}; " for n in urts))
    start = "fn candidates_to_scored_posts("
    probe = "\npub fn probe(q: &ScoredPostsQuery, cs: &[PostCandidate]) -> Vec<ScoredPost> { candidates_to_scored_posts(q, cs) }\n"
    server = files[SERVER] + probe + "".join(f"pub mod {n} {{ use super::*;\n{edits[n][1]}\n{probe}}}\n" for n in posts)

    kept = {k: getattr(Entry, k) for k in ("EXT", "MAIN", "STUBS", "WHOLE", "run")}

    def helper_only(args, *rest):
        return "" if "src/main.rs" in args else kept["run"](args, *rest)
    try:
        Entry.EXT, Entry.MAIN, Entry.run = ext, main, helper_only
        Entry.STUBS = {**{k: v for k, v in kept["STUBS"].items() if k == "util/urt/controller_data.rs"}, **UNREAD}
        Entry.WHOLE = [w for w in kept["WHOLE"] if w not in UNREAD] + ["util/urt/ad_marshaller.rs", "util/urt/prompt_marshaller.rs"]
        labels = Entry.build_rust(tmp, {**files, SERVER: server}, env)
    finally:
        for k, v in kept.items():
            setattr(Entry, k, v)
    src = tmp / "src"
    need("use super::*;" in server or not posts, "no edits of the posts")
    have = embedded()
    for n in urts:
        item, text = edits[n]
        file, old = have[item]
        shutil.copytree(src / "util/urt", src / f"util/urt_{n}")
        path = src / f"util/urt_{n}" / file.removeprefix(URT)
        path.write_text(swap(path.read_text(), "\n" + old + "\n", "\n" + text + "\n"))
    need(start in server, "no function to probe")
    return labels


def build(tmp, name, checks, env):
    lib = next(p for p in tmp.iterdir() if p.name.startswith("libhelper"))
    Entry.run(["rustc", "--edition=2024", "-Copt-level=0", "-Cdebuginfo=0", f"-Coverflow-checks={'on' if checks else 'off'}",
               "--extern", f"helper={lib}", "-o", name, "src/main.rs"], tmp, env)


# --- 3. Lean ------------------------------------------------------------------------

DRIVER = r'''import OutputProof.Items
import OutputProof.Posts

/-! Reads the cases that main.rs reads, runs the parsed texts and prints whole values. -/
namespace Read
open ForYou.Entry
@READ@
end Read

open Bridge (Rs)
open ServerProof (V enc lookup wrap64)
open OutputProof ForYou

abbrev X := Nat

/-! ## Printing -/

def nan (top bits : Nat) : Bool := decide (top < bits % (2 * (2 ^ (Nat.log2 top + 1))))
/-- `?` is a value that the theorems leave open. A text that starts with `?` is one too. -/
partial def dump : V X → String
  | .unit => "()" | .bool b => toString b | .nat n => toString n | .int i => toString i | .str s => if s.startsWith "?" then "?" else s.quote
  | .tag t => t | .none => "None" | .some v => s!"Some({dump v})" | .ok v => s!"Ok({dump v})" | .err v => s!"Err({dump v})"
  | .list vs => "[" ++ ", ".intercalate (vs.map dump) ++ "]" | .tup vs => "(" ++ ", ".intercalate (vs.map dump) ++ ")"
  | .struct n fs => n ++ " { " ++ ", ".intercalate (fs.map fun p => p.1 ++ ": " ++ dump p.2) ++ " }"
  | .con "map" (.list ps) => "{" ++ ", ".intercalate (ps.map fun p => match p with | .tup [k, v] => dump k ++ ": " ++ dump v | _ => "!") ++ "}"
  | .con "f64 bits" (.nat b) => if 0x7FF0000000000000 < b % 2 ^ 63 then "f64(nan)" else s!"f64({b})"
  | .con "f32 bits" (.nat b) => if 0x7F800000 < b % 2 ^ 31 then "f32(nan)" else s!"f32({b})"
  | .con "TweetFacepile::new" (.tup [a, b]) => s!"TweetFacepile \{ user_ids: {dump a}, display_type: {dump b} }"
  | .con n (.tup vs) => n ++ "(" ++ ", ".intercalate (vs.map dump) ++ ")"
  | .con n v => n ++ "(" ++ dump v ++ ")"
  | .handle _ => "?" | .post p => dump (postV p) | _ => "!"

def answer : Ans X → String
  | .ok v => dump v
  | .panic => "panic"
  | .stuck => "stuck"

/-! ## Inputs -/

open Read in
section
def u : V X := .handle "input"
def str : R (V X) := do return .str (← s)
def button : R (V X) := do
  let t ← s
  let _ ← o s
  let _ ← o (l s)
  return .struct "ButtonAction" [("text", .str t)]
def calls : R (List (V X)) := l (do let _ ← s; return u)
def richR : R (Rich X) := do return ⟨.str (← s), u⟩
def richV : R (V X) := do return (← richR).v
def image : R (V X) := do let _ ← s; return u
def dismiss : R (V X) := do let _ ← o calls; return u
def relevantR : R (Rich X) := do match ← button with | .struct _ [(_, t)] => return ⟨t, u⟩ | _ => return ⟨u, u⟩
def coverR (half : Bool) : R (Cover X) := do
  let displayType ← if half then o (do let _ ← z; return u) else pure none
  let primaryText ← richV
  let primary ← button
  let secondary ← o button
  let secondaryText ← o richV
  let image ← o image
  let detailText ← if half then pure none else o richV
  let dismissInfo ← o dismiss
  let callbacks ← o calls
  let dismissible ← if half then V.bool <$> b else pure (.bool true)
  let _ ← o s
  return { displayType, primaryText, primary, secondary, secondaryText, image, detailText, dismissInfo, callbacks, dismissible, clientEvent := u }
def injectionR : R (Injection X) := do
  match ← t with
  | "inline" => return .inline {
      id := ← o s, image := ← o image, headerText := ← richR, bodyText := ← o richR, primary := ← o button, secondary := ← o button,
      socialContext := ← o richV, facepile := ← o (do let _ ← l z; return u), callbacks := ← o calls, feedback := ← o (do let _ ← l n; return u) }
  | "relevance" => return .relevance {
      id := ← s, title := ← richR, relevant := ← relevantR, notRelevant := ← relevantR,
      displayType := ([.normal, .compact, .large] : List Display).getD (← n) .other, subtitle := optV .str (← o s), callbacks := ← calls }
  | "full" => return .full (← coverR false)
  | _ => return .half (← coverR true)
def strs : R (V X) := do return .list ((← l s).map .str)
def pairs : R (List (V X × V X)) := l (do return (← str, ← str))
def intV : R (V X) := do return .int (← z)
def boolV : R (V X) := do return .bool (← b)
def adR : R (Ad X) := do
  let postId ← z
  let i ← z
  return {
    postId, impression := .int i, hex := String.ofList (Nat.toDigits 16 (i % 2 ^ 64).toNat), prints := rfl, authorId := ← intV,
    header := ← o (do return {
      imageUrl := ← str, imageWidth := ← intV, imageHeight := ← intV, dismissOnClick := ← boolV, buttonText := ← s, landingUrl := ← s, clickCallbacks := ← strs,
      secondaryButtonText := ← s, secondaryLandingUrl := ← s, bodyText := ← s, headerText := ← s, impressionCallbacks := ← strs }),
    rtb := ← o (do let _ ← z; let _ ← s; return u), urlParams := ← pairs, urlOverride := ← s, urlOverrideType := ← z,
    preroll := ← o (do return { isSponsorship := ← b, ctaType := ← s, ctaUrl := ← str, variants := ← l (do return (← str, ← str, ← intV)), mediaId := ← str, duration := ← intV, advertiser := ← str, advertiserImage := ← str }),
    skan := .list (← l (do let _ ← s; let _ ← z; return u)), unifiedCard := ← s, salesCta := ← boolV, quickPromote := ← boolV, destinationParams := ← pairs, externalBrowser := ← boolV, promotedBy := ← o z,
    overlayMediaId := ← z, overlayOnFirst := ← boolV, boost := ← o (do return (← str, ← o z, ← o intV)), spineClicks := ← boolV }
def persons : R (Persons X) := do return {
  header := ← o (o str), footer := ← o (o (do return (← str, ← str))),
  persons := ← l (do return { userId := ← z, socialText := ← o str, contextType := ([.geo, .newUser] : List Context).getD (← n) .other, impression := ← o (o str), trackingToken := ← o str }) }
def kind : R (Kind X) := do
  match ← t with
  | "post" => return .post (← post)
  | "push" => return .push { tweetId := ← n, inReplyToTweetId := ← n, conversationId := ← n, facepileUserIds := ← l n, servedType := ← z }
  | "ad" => return .ad (← adR)
  | "wtf" => return .persons (← o persons)
  | "prompt" => return .prompt (.ext (← n))
  | "frame" => return .frame (← frame)
  | "survey" => return .survey .unit
  | "carousel" => return .carousel (← l post)
  | _ => return .unset
end

/-! ## Worlds. An edit replaces one text. -/

section
variable (T : String → Rs → Rs) (O : Outside X)
@WORLDS@
end
/-- Without an edit this is the world of the theorems. -/
example (O : Outside X) : timelineFile (fun _ r => r) O = O.timelineFile := rfl

/-- `UNREAD` in checks/TimelineOutput.py, and the stand-ins for the clock, the encoder and the decoder. -/
def outside (checks encodes : Bool) (now : Int) (ps : List (Option (Injection X))) : Outside X where
  checks
  text _ := "?"
  content f _ := .handle f
  component _ := "?"
  adEvent _ := (.handle "", .some (.str "tweet"), .handle "")
  survey _ _ := "?"
  feedback
    | [.post p, .nat viewer, _, _] => if p.authorId % 2 = 0 then feedback s!"k{p.authorId % 5}" (viewer / 2 + p.tweetId / 2) else none
    | [.str language, country] => if language = "pt" then feedback "k1" (match country with | .some (.str c) => c.length | _ => 0) else none
    | _ => none
  android | [.int a] => a = 2 | _ => false
  navigation
    | [.str "launch", .int a, .list is] => [.clearCache (.struct "ClearCache" [("retain_viewport_items", .some (.bool is.isEmpty))]), .navigation (.struct "Navigation" [("start_at_top", .some (.bool (a = 1)))])]
    | .str "ptr" :: _ => [.navigation (.struct "Navigation" [("start_at_top", .none)])]
    | _ => []
  pill
    | [.str "ptr", _, .nat viewer, cursor, _, _, .bool true] => some (.alert (.struct "ShowAlert"
        [("user_ids", match cursor with | .some (.struct _ ((_, i) :: _)) => .some (.list [.int (wrap64 viewer), i]) | _ => .none)]))
    | _ => none
  now
  cursorText
    | .con _ (.struct _ [(_, .int i), (_, p), (_, t), (_, g)]) => if encodes then some s!"C{i},{num p},{num t},{num g}" else none
    | _ => none
  injection
    | .ext i => match ps.getD i none with | some p => .ok p | none => .error .unit
    | _ => .error .unit
where
  feedback (key : String) (id : Nat) : Option (Feedback X) :=
    let action : V X := .struct "FeedbackAction" [("id", .nat id)]
    some ⟨.struct "FeedbackInfo" [("feedback_keys", .list [.str key]), ("feedback_metadata", .none), ("display_context", .none), ("client_event_info", .none)],
      [.tup [.str key, action], .tup [.str "all", action]]⟩
  num : V X → String
    | .some (.int i) => toString i
    | .some (.nat n) => toString n
    | .some (.tag "CursorType::TOP") => "0"
    | .some (.tag "CursorType::BOTTOM") => "1"
    | _ => "-"

open Read in
def case (checks : Bool) (T : String → Rs → Rs) : R String := do
  match ← t with
  | "posts" =>
    let shown ← b
    let ranking ← b
    let cs ← l candidate
    let N : PostNeeds := { label := fun x => if 0 ≤ x ∧ x < @LABELS@ then some x else none, shown, model := if ranking then "vm_ranker" else "weighted" }
    return answer (run (N.full (X := X)) (T "candidatesToScoredPosts" Src.candidatesToScoredPosts) [.unit, .list (cs.map candV)])
  | _ =>
    let now ← z
    let encodes ← b
    let ps ← l (o injectionR)
    let cursor ← o (do return ({ initialSortIndex := ← z, id := ← o z, cursorType := ← o (do return ([.top, .bottom, .gap] : List Entry.CursorType).getD (← n) .other), gapBoundaryId := ← o z } : Entry.Cursor))
    let r : Asked := {
      cursor, context := ← s, app := ← z, viewer := ← n, language := ← s, country := ← o s, nonce := ← o n,
      type := ([.forYou, .rankedFollowing, .following, .scoredPosts, .phoenixScores] : List Entry.RequestType).getD (← n) .forYou, id := ← n, icon := ← b, seeLess := ← b }
    let items ← l (do return ({ position := ← z, kind := ← kind } : Placed X))
    return answer (run (timelineFile T (outside checks encodes now ps)) (T "makeUrtTimeline" Src.makeUrtTimeline) (r.args items))

/-- Arguments: whether sums are checked, the edits and the cases. A line of edits is a name, the item and its text in hexadecimal. -/
def main (as : List String) : IO Unit := do
  let [checks, edits, cases] := as | throw (IO.userError "arguments")
  let hex (s : String) : String := Id.run do
    let cs := s.toList.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
    let rec go : List Nat → List UInt8 | a :: b :: r => .ofNat (16 * a + b) :: go r | _ => []
    return String.fromUTF8! ⟨(go cs).toArray⟩
  let mut table : List (String × String × Rs) := []
  for line in ← IO.FS.lines edits do
    let [name, item, text] := line.splitOn " " | throw (IO.userError "edits")
    let some r := parseItem (hex text) | throw (IO.userError s!"{name}: refused")
    table := (name, item, r) :: table
  for line in ← IO.FS.lines cases do
    let toks := (line.splitOn " ").toArray
    let T (item : String) (r : Rs) : Rs := match table.lookup toks[0]! with | some (i, r') => if i = item then r' else r | none => r
    let (out, _, used) := (case (checks == "1") T).run (toks, 1)
    unless used == toks.size do throw (IO.userError s!"unread tokens: {used} of {toks.size}")
    IO.println out
'''


def driver(labels):
    """The driver, with the reader of checks/Entry.py and the worlds of the theorems, in which an edit can replace a text."""
    read = between(Entry.DRIVER, "abbrev R := StateM", "def itemBody") + between(Entry.DRIVER, "def source : R Source", "def component : R Component")
    worlds = []
    for module in ("Marshal", "Convo", "Pushed", "Ads", "People", "Prompts", "Frames", "Carousel", "Cursors", "Items"):
        text = (ROOT / f"OutputProof/{module}.lean").read_text()
        for m in re.finditer(r"^def (\w+) : (?:World X|List \(String × Rs × World X\)) :=.*?(?=\n\n)", text, re.M | re.S):
            worlds.append(re.sub(r"\bO\.(?!file\b)(\w+)", r"(\1 T O)", re.sub(r"\bSrc\.(\w+)", r'(T "\1" Src.\1)', m[0])))
    need(len(worlds) == 14, f"{len(worlds)} worlds")
    return DRIVER.replace("@READ@", read).replace("@WORLDS@", "\n".join(worlds)).replace("@LABELS@", str(labels))


# --- 4. Comparison ------------------------------------------------------------------

TOKEN = re.compile(r'\s*(?:("(?:[^"\\]|\\.)*")|(-?\d+)|([A-Za-z_][\w:]*)|(.))', re.S)


def parse(text):
    """A printed value as nested tuples. Names lose their path. A map has no order, and `{x}` is a set."""
    toks = [next((i, g) for i, g in enumerate(m.groups()) if g is not None) for m in TOKEN.finditer(text) if m[0].strip()]
    pos = 0

    def peek():
        return toks[pos][1] if pos < len(toks) else ""

    def take(want=None):
        nonlocal pos
        kind, tok = toks[pos]
        need(want is None or tok == want, f"expected {want} at {pos} in {text[:200]}")
        pos += 1
        return kind, tok

    def items(end):
        out = []
        while peek() != end:
            v = value()
            if peek() == ":":
                take()
                v = ("pair", v, value())
            out.append(v)
            if peek() == ",":
                take()
        take(end)
        return out

    def value():
        kind, tok = take()
        if kind == 0:
            return ("str", json.loads(tok))
        if kind == 1:
            return ("int", int(tok))
        if kind == 2:
            name = re.sub(r"::(new|from)$", "", tok).split("::")[-1]
            if peek() == "(":
                take()
                return ("con", name, items(")"))
            if peek() == "{":
                take()
                fields = {}
                while peek() != "}":
                    f = take()[1]
                    take(":") if not f.endswith(":") else None
                    f = f.rstrip(":")
                    need(f not in fields, f"field {f} twice")
                    fields[f] = value()
                    if peek() == ",":
                        take()
                take("}")
                return ("struct", name, fields)
            return ("name", name)
        if tok == "?":
            return ("any",)
        if tok == "[":
            return ("list", items("]"))
        if tok == "(":
            return ("list", items(")"))
        need(tok == "{", f"unexpected {tok!r} in {text[:200]}")
        inside = items("}")
        if all(i[0] == "pair" for i in inside):
            keys = [str(i[1]) for i in inside]
            need(len(set(keys)) == len(keys), f"a key twice: {text[:200]}")
            return ("map", {str(i[1]): i[2] for i in inside})
        return ("list", inside)
    v = value()
    need(pos == len(toks), f"more text after the value: {text[:200]}")
    return v


def differs(rust, lean, at=""):
    """Where the value of Rust is not one that Lean allows, or None."""
    if lean == ("any",):
        return None
    if rust[0] == "map" and lean[0] == "list":
        # `collect` keeps a list in Lean. The type of its place makes it a map, in which the last pair of a key stays.
        need(all(p[0] == "list" and len(p[1]) == 2 for p in lean[1]), f"{at}: no pairs")
        lean = ("map", {str(p[1][0]): p[1][1] for p in lean[1]})
    if rust[0] == lean[0] == "list":
        if len(rust[1]) != len(lean[1]):
            return f"{at}: {len(rust[1])} and {len(lean[1])} elements"
        return next((d for i, (r, x) in enumerate(zip(rust[1], lean[1])) if (d := differs(r, x, f"{at}[{i}]"))), None)
    if rust[0] == lean[0] == "con" and rust[1] == lean[1] and len(rust[2]) == len(lean[2]):
        return next((d for r, x in zip(rust[2], lean[2]) if (d := differs(r, x, f"{at}.{rust[1]}"))), None)
    if rust[0] == lean[0] and rust[0] in ("struct", "map"):
        (r, x) = (rust[-1], dict(lean[-1]))
        if rust[0] == "struct":
            if rust[1] != lean[1]:
                return f"{at}: {rust[1]} and {lean[1]}"
            # The theorems leave the rest of this struct open.
            if rust[1] == "ClientEventInfo" and "rest" in x:
                x.pop("rest")
                r = {k: v for k, v in r.items() if k in x}
        if set(r) != set(x):
            return f"{at}: fields {sorted(set(r) ^ set(x))}"
        return next((d for k in r if (d := differs(r[k], x[k], f"{at}.{k}"))), None)
    return None if rust == lean else f"{at}: {str(rust)[:150]} and {str(lean)[:150]}"


def opened(v):
    """How many values Lean leaves open."""
    if v == ("any",):
        return 1
    if isinstance(v, dict):
        return sum(map(opened, v.values()))
    return sum(map(opened, v)) if isinstance(v, (list, tuple)) else 0


# --- 5. Cases -----------------------------------------------------------------------

def f64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


# Around every place where `as f32` changes what it does.
EDGES = [0, 1, 2**52, *(b + d for b in (
    f64(1 + 2**-24), f64(1 + 3 * 2**-24), f64(1 - 2**-25), f64(2**-126), f64(2**-126 - 2**-150), f64(2**-149), f64(2**-150), f64(3 * 2**-150), f64(5 * 2**-150),
    0x47EFFFFFE0000000, 0x47EFFFFFF0000000, 0x7FEFFFFFFFFFFFFF) for d in (-1, 0, 1)), 0x7FF8000000000000, 0x7FF0000000000001, 0x7FFFFFFFFFFFFFFF, f64(0.1), f64(1e300), f64(1.0)]
EDGES += [b | 1 << 63 for b in EDGES]


class Cases(Entry.Cases):
    """Random cases as tokens."""

    def num(self):
        return [self.r.choice([*EDGES, self.r.getrandbits(64), f64(self.r.gauss(0, 9))])]

    def scored(self, score, dwell):
        return [self.r.randint(1, 9), 1, "-", "-", "-", *score, *["-"] * 4, 0, 0, 0, *["-"] * 6, 0, "-", "-", 0, "~", *dwell, *["-"] * 5, 0, *["-"] * 3, 0, 0, *["-"] * 3, 0, "-", 0, "-", "-"]

    def posts(self):
        return ["posts", self.flag(), self.flag(), *self.many(self.candidate, 4)]

    def words(self, *words):
        return lambda: self.word(*words)

    def whole(self, *numbers):
        return lambda: [self.r.choice(numbers)]

    def button(self):
        return [*self.word("yes", "no"), *self.opt(self.words("u")), *self.opt(self.calls)]

    def calls(self):
        return self.many(self.words("c1", "c2"), 2)

    def cover(self, half):
        w, o = self.words("a", "", "text"), self.opt
        return [*(o(self.whole(0, 1, 7)) if half else []), *w(), *self.button(), *o(self.button), *o(w), *o(w), *([] if half else o(w)), *o(lambda: o(self.calls)), *o(self.calls), *([self.flag()] if half else []), *o(w)]

    def injection(self):
        w, o, kind = self.words("a", "", "text"), self.opt, self.r.choice(["inline", "inline", "relevance", "relevance", "full", "half"])
        return [kind, *{"inline": lambda: [*o(self.words("hello", "p-1", "")), *o(w), *w(), *o(w), *o(self.button), *o(self.button), *o(w), *o(lambda: self.many(self.id, 2) and [1, 4]), *o(self.calls),
                                           *o(lambda: self.many(self.small, 2))],
                        "relevance": lambda: [*self.words("hello", "topic", "")(), *w(), *self.button(), *self.button(), self.r.randint(0, 3), *o(w), *self.calls()]}.get(kind, lambda: self.cover(kind == "half"))()]

    def signed(self):
        return [self.r.choice([0, 1, -1, 5, 77, 2**63 - 1, -2**63, self.r.getrandbits(60)])]

    def pairs(self):
        keys = sorted(self.r.sample("abcd", self.r.randint(0, 3)))
        return [len(keys), *(x for k in keys for x in ("~" + k, *self.word()))]

    def ad(self):
        w, o, z, small = self.word, self.opt, self.signed, lambda: [self.r.randint(-3, 900)]
        header = lambda: [*w(), *small(), *small(), self.flag(), *w(), *w(), *self.many(w, 2), *w("", "more"), *w(), *w("", "body"), *w(), *self.many(w, 2)]
        preroll = lambda: [self.flag(), *w("", "SHOP"), *w(), *self.many(lambda: [*w(), *w(), *small()], 2), *w(), *small(), *w(), *w()]
        return [*z(), *self.whole(0, 26, 255, -1, 2**63 - 1, self.r.getrandbits(62))(), *z(), *o(header, 0.2), *o(lambda: [*small(), *w()], 0.4), *self.pairs(), *w("", "over"), *self.whole(0, 1, 2)(), *o(preroll, 0.4),
                *self.many(lambda: [*w(), self.r.randint(0, 2)], 2), *w("", "card"), self.flag(), self.flag(), *self.pairs(), self.flag(), *o(self.whole(0, 8, 2**62)), *self.whole(0, 9)(), self.flag(),
                *o(lambda: [*w(), *o(self.whole(0, 7)), *o(self.whole(0, 2))]), self.flag()]

    def persons(self):
        w, o = self.word, self.opt
        return [*o(lambda: o(w)), *o(lambda: o(lambda: [*w(), *w()])), *self.many(lambda: [*self.signed(), *o(w), self.r.randint(0, 2), *o(lambda: o(w)), *o(w)], 3)]

    def placed(self, injections, kind=None):
        kind = kind or ("post" if self.flag(0.5) else self.r.choice(["push", "ad", "wtf", "prompt", "frame", "frame", "survey", "carousel", "unset"]))
        rest = {"post": self.post, "push": lambda: [*self.id(), *self.id(), *self.id(), *self.many(self.id, 2), self.r.randint(0, 9)], "ad": self.ad, "wtf": lambda: self.opt(self.persons, 0.8),
                "prompt": lambda: [self.r.randrange(injections)], "frame": self.frame, "carousel": lambda: self.many(self.post, 3)}.get(kind, list)()
        return [self.r.randint(-2, 40), kind, *rest]

    def timeline(self, items=None, now=None, cursor=None, encodes=None):
        injections = [x for _ in range(4) for x in self.opt(self.injection, 0.85)]
        now = now if now is not None else self.r.choice([1000, 1000, 1000, 0, -7, self.r.getrandbits(60)])
        cursor = cursor or self.opt(lambda: [*self.whole(988, 5000, -3)(), *self.opt(self.signed), *self.opt(lambda: [self.r.randint(0, 3)], 0.8), *self.opt(self.signed)])
        body = items or self.many(lambda: self.placed(4), 7)
        return ["timeline", now, int(self.flag(0.96)) if encodes is None else encodes, 4, *injections, *cursor, *self.word("", "launch", "ptr", "launch", "foreground"), self.r.randint(0, 3), *self.whole(5, 12, 2**64 - 1)(),
                *self.word("en", "pt", "ja"), *self.opt(self.words("br", "us")), *self.opt(self.whole(5, 7, 2**64 - 1), 0.4), self.r.randint(0, 4), self.r.randint(0, 99), self.flag(), self.flag(), *body]


def cases(labels):
    c = Cases(labels)
    some = lambda b: ["+", b]
    # Each edge as a score next to its neighbour, and as a dwell time.
    posts = [["posts", 0, 1, 3, *c.scored(some(b), "-"), *c.scored(some((b + 1) % 2**64), some(b)), *c.scored("-", "-")] for b in EDGES]
    posts += [["posts", 0, 1, 2, *c.scored(some(x), some(y)), *c.scored(some(y), some(x))] for x, y in ((c.r.getrandbits(64), c.r.getrandbits(64)) for _ in range(150))]
    posts += [c.posts() for _ in range(250)]
    kinds = ["post", "push", "ad", "wtf", "prompt", "frame", "survey", "carousel", "unset"]
    # Each kind alone, each kind twice in a row between posts, and any.
    lines = [c.timeline([1, *c.placed(4, k)], encodes=1) for k in kinds for _ in range(12)]
    for k in kinds:
        one = c.placed(4, k)
        lines += [c.timeline([4, *c.placed(4, "post"), *one, *one, *c.placed(4, "post")], encodes=1)]
    lines += [c.timeline() for _ in range(240)]
    # Sort indexes that leave `i64`, on both ends.
    lines += [c.timeline([n, *(x for _ in range(n) for x in c.placed(4, "post"))], now=base + d, cursor=["-"], encodes=1)
              for n in (1, 3) for base in (2**63 - 1, -2**63) for d in (0, 1, 2, 3, 4, 5, 9998, 10000, 10003) for d in [d if base < 0 else -d]]
    return [" ".join(map(str, x)) for x in posts], [" ".join(map(str, x)) for x in lines]


# --- 6. Edits -----------------------------------------------------------------------

# Name: item, old and new text. Lean parses and runs each.
EDITS = {
    "reversed": ("candidatesToScoredPosts", "        .iter()\n        .map(|candidate|", "        .iter()\n        .rev()\n        .map(|candidate|"),
    "author": ("candidatesToScoredPosts", "tweet_id: candidate.tweet_id,", "tweet_id: candidate.author_id,"),
    "weighted": ("candidatesToScoredPosts", "candidate.score.unwrap_or(0.0) as f32", "candidate.weighted_score.unwrap_or(0.0) as f32"),
    "infinite": ("candidatesToScoredPosts", "d.is_finite() && *d > 0.0", "*d > 0.0"),
    "ascending": ("makeUrtTimeline", "initial_sort_index - i as i64", "initial_sort_index + i as i64"),
    "nonce": ("makeUrtTimeline", 'format!("{}-{}", entry.entry_id, nonce)', 'format!("{}-{}", nonce, entry.entry_id)'),
    "anycard": ("makeUrtTimeline", "f.route == HEADS_CARD_ROUTE", "f.route != HEADS_CARD_ROUTE"),
    "bottom": ("cursorPostIds", "ids.next_back().or(top)", "ids.next_back()"),
    "root": ("marshalConversation", "parent_tweets.last().copied()", "parent_tweets.first().copied()"),
    "repost": ("asSourceTweet", "tweet_id: video.retweeted_tweet_id,", "tweet_id: video.tweet_id,"),
    "parent": ("allTweetIds", "post.in_reply_to_tweet_id != 0 && ", ""),
    "stale": ("initialSortIndex", "*ct == CursorType::TOP", "*ct == CursorType::BOTTOM"),
    "offset": ("buildCursors", "top_sort_index + TOP_CURSOR_OFFSET", "top_sort_index - TOP_CURSOR_OFFSET"),
    "ssp": ("marshalAd", "if ad.post_id == 0 && ad.rtb", "if ad.post_id != 0 && ad.rtb"),
    "anonymous": ("marshalInline", '"0".to_string()', '"1".to_string()'),
    "slug": ("frameEntryId", '"{ENTRY_NAMESPACE_FRAME}-{slug}-{page}-{}"', '"{ENTRY_NAMESPACE_FRAME}-{page}-{slug}-{}"'),
    "people": ("wtfNamespace", '"who-to-follow"', '"who-to-mute"'),
    "survey": ("surveyId", '"relevanceprompt-feed-survey-prompt"', '"relevanceprompt-feed-survey"'),
}
# What the parser must refuse: item, old and new text. Rust gives most of these a meaning that the evaluator does not have.
REFUSED = [
    ("frameEntryId", "{slug}-{post}", "{slug:?}-{post}"),
    ("frameEntryId", '{}", f.occurrence)', '{}{}", f.occurrence)'),
    ("frameEntryId", ", f.occurrence)", ", f.occurrence, 1)"),
    ("marshalPrompt", 'warn!("failed to deserialize injection: {e}")', 'warn!("failed", drop(e))'),
    ("makeUrtTimeline", "    let page = urt_page(request_type);\n", "    let page = unsafe { urt_page(request_type) };\n"),
    ("makeUrtTimeline", "    for (i, entry) in entries", "    while (i, entry) in entries"),
    ("getScreenNames", "self.author_screen_name.clone() {", "self.author_screen_name.clone() {{"),
]

FORGED = r"""import OutputProof.SourcePosts
import Lean
open Lean Elab Command
namespace Forged
def text : String := @TEXT@
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Bridge.Rs) (mkConst ``OutputProof.Src.candidatesToScoredPosts)
  let opt := mkApp (mkConst ``Option [0]) (mkConst ``Bridge.Rs)
  addDecl <| .thmDecl { name := `Forged.parses, levelParams := []
                        type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``OutputProof.parseItem) (mkConst ``text)) some'
                        value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
end Forged
"""


# --- 7. From a request to the timeline ----------------------------------------------

WHOLE_CASES, WHOLE_EDIT_CASES = 420, 100
# What a component makes depends on a number. `WHOLE_DRIVER` has the same functions.
DRESS = r"""
  /// A candidate whose fields follow from its ID. Scores are missing, tie as `f32`, are NaN or leave `f32`.
  fn dress(id: u64) -> PostCandidate { PostCandidate { tweet_id: id, author_id: id % 11, retweeted_tweet_id: (id % 5 == 0).then_some(id * 7 + 1),
    ancestors: if id % 4 == 1 { vec![id / 2 + 1, id / 3 + 1, id / 5 + 1] } else { vec![] },
    score: match id / 3 % 8 { 0 => None, 1 => Some(1.0), 2 => Some(1.0 + f64::EPSILON), 3 => Some(-1.0), 4 => Some(f64::NAN), 5 => Some(f64::MAX), 6 => Some(f64::from_bits(1)), _ => Some(id as f64) }, ..Default::default() } }
  /// An item that For You makes itself. Its position is its number.
  fn own(id: u64) -> Option<pb::feed_item::Item> { use pb::feed_item::Item as I; let prompt = |kind| I::Prompt(pb::PromptModule { kind, entry: format!("flip-prompt-message-p{id}") });
    Some(match id % 10 { 1 => prompt(1), 2 => prompt(2), 3 => return None, 4 => I::PushToHome(pb::PushToHomePost { tweet_id: id, conversation_id: id / 2, facepile_user_ids: vec![5], ..Default::default() }),
      5 => I::Frame(pb::Frame { payload: format!("f{id}"), route: (if id % 20 == 5 { crate::util::heads_card::HEADS_CARD_ROUTE } else { "/r/x" }).into(), occurrence: (id % 3) as u32, ..Default::default() }),
      6 => I::FeedSurvey(Default::default()), 7 | 8 => I::WhoToFollow(pb::WhoToFollowModule { who_to_follow_response: (id % 10 == 7).then(|| crate::ext::xai_account_recommendations_mixer_proto::WhoToFollowResponse {
        user_recommendations: vec![Default::default()], ..Default::default() }) }), _ => prompt(0) }) }
"""
# The stand-in for the encoder writes these lines. So the reply of the server is compared, not the arguments of a call.
LINES = r"""
fn joined<T: ToString>(v: &[T]) -> String { format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")) }
fn line_text(e: &urt::entry::TimelineEntry) -> String { use urt::{entry::TimelineEntryContent as C, item::{TimelineItem, TimelineItemContent as I}};
  let tweet = |i: &TimelineItem| match &i.content { I::Tweet(t) => Some(t.id), _ => None };
  let frame = |i: &TimelineItem| match &i.content { I::Tweet(t) => t.supplementary_frame.as_ref().map(|f| f.payload.clone()), I::Frame(f) => Some(f.payload.clone()), _ => None };
  let (tweets, all, frame, cursor) = match &e.content { C::Item(i) => (tweet(i).into_iter().collect(), vec![], frame(i), None),
    C::Operation(urt::operation::TimelineOperation::Cursor(c)) => (vec![], vec![], None, Some(c.value.clone())),
    C::TimelineModule(m) => (m.items.iter().filter_map(|i| tweet(&i.item)).collect::<Vec<i64>>(), m.metadata.as_ref().and_then(|m| m.conversation_metadata.as_ref()).and_then(|c| c.all_tweet_ids.clone()).unwrap_or_default(),
      m.items.last().and_then(|i| frame(&i.item)), None) };
  format!("{}@{}{}{}{}/{}", e.entry_id, e.sort_index, joined(&tweets), joined(&all), frame.unwrap_or("-".into()), cursor.unwrap_or("-".into())) }
pub fn lines_text(t: &urt::response::TimelineResponse) -> String { use urt::instruction::TimelineInstruction as T; let all = &t.timeline.instructions;
  let Some(T::AddEntries(a)) = all.last() else { panic!("no entries") };
  format!("{} covers={} {}", t.timeline.id, all.iter().filter(|i| matches!(i, T::ShowCover)).count(), a.entries.iter().map(line_text).collect::<Vec<_>>().join(" ")) }
"""
ONE = r"""  let post = |p: &pb::ScoredPost| format!("{} {} {} {} {}", p.tweet_id, p.author_id, p.retweeted_tweet_id, if p.score.is_nan() { "nan".into() } else { p.score.to_bits().to_string() }, joined(&p.ancestors));
  let one = |i: &pb::FeedItem| format!("{}:{}", i.position, match &i.item { Some(Item::Post(p)) => format!("post {}", post(p)),
    Some(Item::VideoCarousel(c)) => format!("carousel {}", c.videos.iter().map(post).collect::<Vec<_>>().join(" + ")), None => "unset".into(), _ => "own".into() });
"""
CURSOR = r'''match seed % 20 { 1 => format!("C{},7,{},-", i64::MIN + (seed / 20 % 40) as i64, seed % 4), 11 => format!("C{},7,{},-", i64::MAX - 9980 - (seed / 20 % 40) as i64, seed % 4),
      6 | 16 => format!("C{seed},7,{},-", seed % 4), _ => String::new() }'''


def whole_harness(joined):
    """The program of checks/ForYouPath.py: upstream's handlers, both pipelines, the source between them, `run_pipeline`, both
    conversions and most marshallers. Here components make candidates and items of all kinds, and what comes back is the reply."""
    nested = ForYouPath.nested_harness(joined)

    def harness(files):
        urt = files[URT + "mod.rs"]
        ext, main, files = nested(files)
        files = {**files, URT + "mod.rs": urt}  # Without the note that ForYouPath.py takes there.
        ext = swap(ext, "crate::timeline_text(t).into_bytes()", "crate::lines_text(t).into_bytes()")
        main = swap(main, "  impl One for PostCandidate {", DRESS + "  impl One for PostCandidate {")
        main = swap(main, "self.tweet_id = (self.tweet_id * 31 + by) % 100003 + 1", "*self = dress((self.tweet_id * 31 + by) % 100003 + 1)")
        main = swap(main, "PostCandidate { tweet_id: id, ..Default::default() }", "dress(id)")
        main = swap(main, "Some(pb::feed_item::Item::Prompt(p)) => p.kind, _ => 0 }", "_ => self.position as u64 }")
        main = swap(main, "FeedItem { position: (id % 5) as i32, item: Some(pb::feed_item::Item::Prompt(pb::PromptModule { kind: id, entry: String::new() })) }", "FeedItem { position: id as i32, item: own(id) }")
        main = swap(main, 'if t == "FollowingRepliedUsersHydrator" { c.bump(q.in_network_replies.get().map_or(0, |r| r.len() as u64)) } c', "c")  # No component here reads what another one left.
        # Items of For You also come after posts, as a heads card is named after the post before it.
        main = swap(main, "cs.reverse(); let (non_selected", "cs.reverse(); let half = cs.len() / 2; cs.rotate_left(half); let (non_selected")
        main = swap(main, "fn nest(r: &mut R) -> String {", LINES + "fn nest(r: &mut R) -> String {")
        main = swap(main, between(main, "  let one = |i: &pb::FeedItem|", "  let all = |v: &Vec<pb::FeedItem>|"), ONE)
        main = swap(main, 'if seed % 5 == 1 { format!("C{seed},7,{},-", seed % 4) } else { String::new() }', CURSOR)
        main = swap(main, between(main, "  let urt = |ok: bool|", "  let o = Default::default();"), '  macro_rules! urt { ($x:expr) => { $x.map_or("refused".into(), |x| String::from_utf8(x.0.urt.to_vec()).unwrap()) } }\n')
        for call in ("get_for_you_feed_urt", "get_debug_for_you_feed_urt"):
            part = between(main, f"urt(ForYouFeedService::{call}(", ".is_ok())")
            main = swap(main, part + ".is_ok())", "urt!(" + part[4:] + ")")
        return ext, swap(main, 'format!("{out} | {}", world(|w| w.effects.trim().to_string()))', "out"), files
    return harness


WHOLE_DRIVER = r"""import OutputProof.Linked
open PathProof ServerProof HandlerProof WiringProof RouteProof OutputProof OutputProof.Linked ForYou
open Bridge (Rs)

/-! The server of `TimelineOutput.answered`, with the components of the compiled program. -/

abbrev X := Held Nat
def key : X → Nat | .candidate c => c.tweetId | _ => 0
def dress (id : Nat) : X := .candidate {
  tweetId := id, authorId := id % 11, retweetedTweetId := if id % 5 = 0 then some (id * 7 + 1) else none
  ancestors := if id % 4 = 1 then [id / 2 + 1, id / 3 + 1, id / 5 + 1] else []
  score := match id / 3 % 8 with
    | 0 => none | 1 => some 0x3FF0000000000000 | 2 => some 0x3FF0000000000001 | 3 => some 0xBFF0000000000000 | 4 => some 0x7FF8000000000000
    | 5 => some 0x7FEFFFFFFFFFFFFF | 6 => some 1 | _ => some (Float.ofNat id).toBits.toNat }

def rich (t : String) : Rich X := ⟨.str t, .unit⟩
def kindOf (id : Nat) : Kind X := match id % 10 with
  | 4 => .push { tweetId := id, conversationId := id / 2, facepileUserIds := [5] }
  | 6 => .survey .unit
  | 7 => .persons (some { persons := [{ userId := 0 }] })
  | 8 => .persons none
  | _ => .prompt (.nat id)
def own (id : Nat) : FeedItem X := ⟨id, match id % 10 with
  | 3 => .unset
  | 5 => .frame { payload := s!"f{id}", route := if id % 20 = 5 then Entry.headsRoute else "/r/x", occurrence := id % 3, fetchRoute := "" }
  | _ => .other (.other id)⟩

@SHARED@

def num : V X → String | .some (.int i) => toString i | .none => "-" | .some (.tag "CursorType::TOP") => "0" | .some (.tag "CursorType::BOTTOM") => "1" | _ => "?"
def outside : Outside X where
  checks := true
  text p := p
  content f _ := .handle f
  component _ := ""
  adEvent _ := (.unit, .unit, .unit)
  survey _ f := f
  feedback _ := none
  android _ := false
  navigation _ := []
  pill _ := none
  now := 1000
  cursorText | .con _ (.struct _ [(_, .int i), (_, p), (_, t), (_, g)]) => some s!"C{i},{num p},{num t},{num g}" | _ => none
  injection
    | .nat id => if id % 10 = 1 then .ok (.full { primaryText := .unit, primary := .unit, dismissible := .bool true, clientEvent := .unit })
      else if id % 10 = 2 then .error .unit else .ok (.inline { id := some s!"p{id}", headerText := rich "" })
    | _ => .error .unit
def U : Rest Nat := { label := some, kind := kindOf, outside := fun _ => outside }

/-- The texts of both conversions. An edit replaces one. -/
structure Texts where
  posts : Rs := OutputProof.Src.candidatesToScoredPosts
  timeline : Rs := OutputProof.Src.makeUrtTimeline

/-- `Rest.converts` with another text. -/
def Texts.converts (T : Texts) : List (V X) → Ans X
  | is :: rest => match asItems is with
    | some is => OutputProof.run outside.timelineFile T.timeline (.list ((is.map U.reads.placed).map Placed.v) :: rest)
    | none => .stuck
  | [] => .stuck
example (T : Texts) (e : T.timeline = OutputProof.Src.makeUrtTimeline) (h : History X Built) (as : List (V X)) : T.converts as = U.converts h as := by
  cases as with
  | nil => rfl
  | cons is rest => simp only [Texts.converts, Rest.converts, e]; cases asItems is <;> rfl

/-- A post as the text made it, with the fields that show in this check. -/
def readPost (v : V X) : X := match OutputProof.fieldOf "tweet_id" v, OutputProof.fieldOf "author_id" v, OutputProof.fieldOf "retweeted_tweet_id" v, OutputProof.fieldOf "score" v, OutputProof.fieldOf "ancestors" v with
  | some (.nat id), some (.nat a), some (.nat r), some (.con _ (.nat s)), some (.list as) =>
    .post { tweetId := id, authorId := a, retweetedTweetId := r, score := s, ancestors := as.filterMap fun | .nat n => some n | _ => none }
  | _, _, _, _, _ => .post { tweetId := 10 ^ 9 }

/-- `linked` with other texts. The posts come from a run of theirs. -/
def follow (T : Texts) (s : Site X) : Site X :=
  let l := linked U s
  { l with servers := { l.servers with
      base := { l.servers.base with timeline := fun as _ => .timeline (match T.converts as with | .ok v => v | _ => .unit) }
      posts := fun q xs => match OutputProof.run (needsOf l.servers.base U.label q).full T.posts [queryV q, .list ((xs.map U.reads.candidate).map candV)] with
        | .ok (.list vs) => vs.map readPost
        | _ => [.post { tweetId := 10 ^ 9 + 1 }] } }

def Case.site (c : Case) (no : Memo (c.says false)) (yes : Memo (c.says true)) : Site X :=
  let outer := c.works no yes (fun i => match i.item with | .post p => p.tweetId | _ => i.position.toNat) (fun i _ => i) own
  let inner := c.works no yes key (fun x by' => dress ((key x * 31 + by') % 100003 + 1)) dress
  let x : X := .other 0
  let cursor := match c.seed % 20 with | 1 => -(2 ^ 63) + (c.seed / 20 % 40 : Nat) | 11 => 2 ^ 63 - 1 - 9980 - (c.seed / 20 % 40 : Nat) | _ => (c.seed : Int)
  { servers := { servers x with base := { base x with
        flags := fun _ => ⟨{ entryIdRandomHash := c.flag 1 }, c.flag 2, c.flag 3⟩
        cursor := fun _ => some (some ⟨cursor, some 7, some (cursorType (c.seed % 4)), none⟩)
        serialize := fun x => if c.seed % 9 == 4 then none else some x } }
    ads := ⟨fun _ => c.viewers.isSome, fun _ => c.viewers.getD []⟩
    post := fun _ => {}, carousel := fun _ => x
    outer := fun _ => outer, inner := fun _ => inner, outerRun := fun _ => calmRun outer, innerRun := fun _ => calmRun inner
    cells := fun _ _ t => cellsOf inner t }

def ids {α : Type} [ToString α] (v : List α) : String := "[" ++ ",".intercalate (v.map toString) ++ "]"
def nan (b : Nat) : Bool := 0x7F800000 < b % 2 ^ 31
def showPost (p : Entry.Post) : String := s!"{p.tweetId} {p.authorId} {p.retweetedTweetId} {if nan p.score then "nan" else toString p.score} {ids p.ancestors}"
def showItem (i : FeedItem X) : String := s!"{i.position}:" ++ match i.item with
  | .post p => s!"post {showPost p}" | .other (.carousel vs) => "carousel " ++ " + ".intercalate (vs.map showPost) | .unset => "unset" | _ => "own"
def showLine (l : Outside.Line) : String :=
  s!"{l.id}@{l.sort}{ids l.shows_.tweets}{ids l.shows_.conversation}{l.shows_.frame.getD "-"}/{l.shows_.cursor.getD "-"}"
def showTimeline (v : V X) : String := match v, OutputProof.Example.lines v with
  | .struct _ [_, (_, .struct _ ((_, .str page) :: (_, .list is) :: _))], some ls =>
    s!"{page} covers={(is.filter fun | .con "TimelineInstruction::ShowCover" _ => true | _ => false).length} " ++ " ".intercalate (ls.map showLine)
  | _, _ => "stuck"

/-- `settled`, with the text of `T`. -/
def settle {α : Type} (T : Texts) : Out (Event X Built) Empty α → Out (Event X Built) Empty α
  | .ok a t => match t.getLast? with
    | some (.call c) => if c.name = "urt::make_urt_timeline" then (match T.converts c.args with | .ok _ => .ok a t | .panic => .panic t | .stuck => .stuck) else .ok a t
    | _ => .ok a t
  | o => o

def Case.run (c : Case) (no : Memo (c.says false)) (yes : Memo (c.says true)) (T : Option Texts) : String :=
  let s := c.site no yes
  let S := (match T with | some T => follow T s | none => linked U s).running.server
  let done := ServerProof.run (S.world 6) c.method.text [S.server, requestV (.other 0) (some c.proto) (c.method.given [])] []
  match (match T with | some T => settle T done | none => settled U [] done) with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, v) :: _)) :: _)), _) _ => (match c.method, v with
    | .urt, .con "bytes" (.ext (.timeline v)) | .urtDebug, .con "bytes" (.ext (.timeline v)) => showTimeline v
    | .plain, v | .debug, v => (asItems v).elim "stuck" fun is => s!"[{", ".intercalate (is.map showItem)}]"
    | _, _ => "stuck")
  | .ok (.err _, _) _ => "refused"
  | .panic _ => "panic"
  | .never _ => "hangs"
  | _ => "stuck"

/-- `run FILE EDIT..`: the requests, on the server of the theorem and then with each edit. `posts:FILE` holds a text. -/
def main (args : List String) : IO Unit := do
  let file :: edits := args | throw (.userError "arguments")
  let edits ← edits.mapM fun e => do
    if e = "same" then return some {}
    let [which, f] := e.splitOn ":" | throw (.userError "edit")
    let some r := OutputProof.parseItem (← IO.FS.readFile f) | throw (.userError s!"{e}: refused")
    return some (if which = "posts" then { posts := r } else { timeline := r })
  for l in (← IO.FS.readFile file).splitOn "\n" do
    if let m :: viewer :: seed :: ads := (l.splitOn " ") then
      let c : Case := ⟨if m = "2" then .plain else if m = "3" then .urt else if m = "4" then .debug else .urtDebug, viewer.toNat!, seed.toNat!, ads.map String.toNat!⟩
      let (no, yes) := (Memo.of (c.says false) allTypes, Memo.of (c.says true) allTypes)
      let on := if c.ads.contains c.viewer then yes.list else no.list
      IO.println (" ".intercalate (on.filterMap fun (t, b) => if b.getD false then some t else none))
      unless on.all (·.2.isSome) do throw (.userError s!"a condition is open in {l}")
      for T in none :: edits do IO.println (c.run no yes T)
"""


def whole_driver():
    """The driver, with the conditions and the components of checks/ForYouPath.py, which do not depend on what an item is."""
    d = ForYouPath.DRIVER
    shared = between(d, "def code (t : String)", "def itemKey") + between(d, "/-- What `VideoCarouselFilter` left", "/-- How many replies")
    shared = swap(swap(shared, "Viewers", "Option (List Nat)"), "cs.reverse.partition", "(cs.reverse.drop (cs.length / 2) ++ cs.reverse.take (cs.length / 2)).partition")
    return swap(WHOLE_DRIVER, "@SHARED@", shared)


# Edits on the path of a request. Lean follows those that name one of the two texts.
CALL = "        let timeline_response = urt::make_urt_timeline(\n            &output.items,\n"
WHOLE_EDITS = {
    "reversed": ("posts", *EDITS["reversed"]), "author": ("posts", *EDITS["author"]), "ascending": ("timeline", *EDITS["ascending"]), "nonce": ("timeline", *EDITS["nonce"]),
    "the server passes the feed from last to first": (None, "home-mixer/for_you_server.rs", CALL, CALL.replace("&output.items", "&output.items.iter().rev().cloned().collect::<Vec<_>>()")),
}


def whole_requests():
    """Method, viewer, seed and the viewers with an ads-only feed. No task is cancelled and nothing hangs, as in `Site.running`."""
    viewers, ads = [5, 6, 7, 5, 6, 7, 5, 123, 6, 7, 5, 6, 0, 7], [[], [], [], [5], [], [], [6, 7]]
    seeds = [k for k in range(2 * WHOLE_CASES) if k % 8 not in (3, 6)][:WHOLE_CASES]
    # Three of four requests ask for a timeline.
    return [" ".join(map(str, [[3, 5, 3, 2, 5, 3, 5, 4][i % 8], viewers[i % len(viewers)], k, *ads[i % len(ads)]])) for i, k in enumerate(seeds)]


WHOLE_REACHED = {
    "a timeline with posts, a carousel and items of For You": lambda c, r: "tweet-" in r and "video-carousel-" in r and "flip-prompt" in r,
    "a conversation": lambda c, r: "home-conversation-" in r, "a repost in a carousel": lambda c, r: (m := re.search(r"carousel (.*?)(, |\])", r)) and re.search(r"(^|\+ )\d+ \d+ [1-9]", m[1]),
    "a cover": lambda c, r: re.search(r"covers=[1-9]", r), "a push": lambda c, r: "push-to-home-" in r, "a frame": lambda c, r: "@" in r and "frame-r-x-" in r,
    "a heads card named after a post": lambda c, r: re.search(r"heads-(tweet|home)", r), "a survey": lambda c, r: "feed-survey" in r, "people": lambda c, r: "who-to-follow-" in r,
    "two neighbours with the same f32 score": lambda c, r: re.search(r"post \d+ \d+ \d+ 1065353216 \[[\d,]*\], \S+post \d+ \d+ \d+ 1065353216 ", r), "a NaN": lambda c, r: " nan " in r,
    "an infinite score": lambda c, r: " 2139095040 " in r, "a post ID with a nonce": lambda c, r: re.search(r" tweet-\d+-\d+@", r), "a timeline without posts": lambda c, r: "@" in r and "tweet-" not in r,
    "a panic with a cursor near the end": lambda c, r: r == "panic" and int(c.split()[2]) % 20 in (1, 11) and int(c.split()[2]) % 8 != 5,
    "a timeline although the cursor is near the end": lambda c, r: re.search(r"@-?922337203685477\d{4}\[", r), "a refused request": lambda c, r: r == "refused", "a test user": lambda c, r: c.split()[1] == "123" and "@1001" in r,
}


def whole_path(pool, tmp, up, files, have, lib, env):
    """Compiled Rust and the parsed texts on the same requests. The answers are compared as text, whole."""
    joined, cases = ServerPath.joined_harness, whole_requests()
    files = {**files, **{k: v for k, v in ForYouPath.all_files(up).items() if k not in files}}
    ServerPath.joined_harness = whole_harness(joined)
    try:
        builds = [pool.submit(ServerPath.build_rust, tmp / "whole", files, env, False, True)]
        for i, (which, where, old, new) in enumerate(WHOLE_EDITS.values()):
            file = have[where][0] if which else where
            text = swap(files[file], have[where][1], swap(have[where][1], old, new)) if which else swap(files[file], old, new)
            if which:
                (lib / f"whole-text{i}").write_text(swap(have[where][1], old, new))
            builds.append(pool.submit(ServerPath.build_rust, tmp / f"whole{i}", {**files, file: text}, env, False, True))
        (lib / "Whole.lean").write_text(whole_driver())
        parts = 2
        for k in range(parts):
            (lib / f"whole-cases{k}").write_text("\n".join(cases[k::parts]))
        followed = [f"{which}:whole-text{i}" for i, (which, *_) in enumerate(WHOLE_EDITS.values()) if which]
        (lib / "whole-some").write_text("\n".join(cases[:WHOLE_EDIT_CASES]))
        jobs = [pool.submit(run, ["lean", "--run", "Whole.lean", f"whole-cases{k}", "same"], lib, env) for k in range(parts)]
        edited = pool.submit(run, ["lean", "--run", "Whole.lean", "whole-some", *followed], lib, env)
        given, answers = [None] * len(cases), [None] * len(cases)
        for k, job in enumerate(jobs):
            lines = job.result().stdout.splitlines()
            need(len(lines) == 3 * len(cases[k::parts]), f"{len(lines)} lines from Lean")
            for i, c in enumerate(cases[k::parts]):
                on, answer, again = lines[3 * i:3 * i + 3]
                need(answer == again, f"{c}: `linked` and a run of both texts differ\n  {answer}\n  {again}")
                method, viewer, seed, *ads = c.split()
                given[k + parts * i] = " ".join(["nest", method, viewer, seed, str(len(ads)), *ads, str(len(on.split())), on])
                answers[k + parts * i] = answer
        for b in builds:
            b.result()
    finally:
        ServerPath.joined_harness = joined
    rust = Entry.answers([tmp / "whole/pinned"], tmp, env, given)
    need(len(rust) == len(cases), f"{len(rust)} answers to {len(cases)} requests")
    for c, r, x in zip(cases, rust, answers):
        need(r == x, f"request {c}\n  rust {r}\n  lean {x}")
    missing = [n for n, f in WHOLE_REACHED.items() if not any(f(c, r) for c, r in zip(cases, rust))]
    need(not missing, f"never reached: {missing}")
    print(f"ok    {len(cases)} requests through the server, both pipelines and both conversions get the same reply in compiled Rust and in Lean. {sum('@' in r for r in rust)} replies are timelines, "
          f"compared entry by entry. {sum(r == 'panic' for r in rust)} requests panic, {sum(r == 'panic' and int(c.split()[2]) % 8 != 5 for c, r in zip(cases, rust))} of them in `make_urt_timeline`. {len(WHOLE_REACHED)} situations are there")
    theirs, shown = edited.result().stdout.splitlines(), {}
    step = 2 + len(followed)
    need(len(theirs) == step * WHOLE_EDIT_CASES, f"{len(theirs)} lines from Lean")
    for i, (name, (which, *_)) in enumerate(WHOLE_EDITS.items()):
        out = Entry.answers([tmp / f"whole{i}/pinned"], tmp, env, given[:WHOLE_EDIT_CASES])
        shown[name] = sum(a != b for a, b in zip(out, rust))
        need(shown[name], f"no request shows {name}")
        for c, r, x in zip(cases, out, theirs[2 + i::step] if which else out):
            need(r == x, f"{name}, request {c}\n  rust {r}\n  lean {x}")
    print(f"ok    {len(WHOLE_EDITS)} edits on this path change {', '.join(f'{n} {k}' for n, k in shown.items())} of {WHOLE_EDIT_CASES} replies. Lean follows the {len(followed)} that are in the two texts")


def run(args, cwd, env, ok=True):
    r = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True, capture_output=True)
    need(r.returncode == 0 or not ok, f"{' '.join(map(str, args))[:300]}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
    return r


def replay_forged(lib, have, env):
    """The kernel must accept the claim about the published text and reject it about an edited one."""
    text = have["candidatesToScoredPosts"][1]
    for module, text, ok in [("ForgedSame", text, True), ("ForgedOther", swap(text, *EDITS["author"][1:]), False)]:
        (lib / f"{module}.lean").write_text(FORGED.replace("@TEXT@", f'r##"{text}"##'))
        run(["lean", "-o", f"{module}.olean", f"{module}.lean"], lib, env)
        done = run(["leanchecker", module], lib, env, ok=False)
        need((done.returncode == 0) == ok and (ok or "Forged.parses" in done.stdout + done.stderr), f"kernel replay of {module}: exit {done.returncode}\n{done.stdout[-1500:]}{done.stderr[-1500:]}")


# Patterns of `patterns_refused` for which Rust takes the first arm: what they need, the type and the value.
UNREAD_PATTERNS = {**ServerPath.UNREAD, "(a, b, c)": ("", "(u8, u8, u8)", "(1, 2, 3)"), "Point { a, b }": ("", "Point", "Point { a: 1, b: 2 }")}


def patterns(tmp, env):
    """Compare the tables of OutputProof/Refused.lean with compiled Rust."""
    text = (ROOT / "OutputProof/Refused.lean").read_text()
    read, refused = (between(text, f"theorem {name} :", "\n\n") for name in ("patterns_read", "patterns_refused"))
    rows = re.findall(r'one "((?:[^"\\]|\\.)*)"\s+(\[.*?\]) =\s+(\[some .*?\])', read, re.S)
    need(len(rows) == read.count('one "'), "patterns_read has another form")
    code, calls, want = ["#![allow(warnings)]", "enum Kind { Ab, Cd, Ef(u8), low, with(u8) }", "struct Point { a: u8, b: u8 }"], [], []
    for i, (fn, values, answers) in enumerate(rows):
        code.append(f"mod row{i} {{ use super::*; pub {fn.replace(chr(92) + chr(34), chr(34))} }}")
        values, answers = ServerPath.rust_values(values), re.findall(r'some "(\d+)"', answers)
        need(len(values) == len(answers), f"patterns_read, row {i}: {len(values)} values and {len(answers)} answers")
        calls += [f'println!("{{}}", row{i}::f({v}));' for v in values]
        want += answers
    for i, (pattern, (needs, ty, value)) in enumerate(UNREAD_PATTERNS.items()):
        need(re.search(rf'one "{re.escape(pattern)}" .* = some "stuck"', refused), f"patterns_refused does not list {pattern}")
        scope = "use super::Point;" if ty == "Point" else ""
        code.append(f"mod unread{i} {{ {scope} {needs} fn f(x: {ty}) -> u8 {{ match x {{ {pattern} => 1, _ => 2 }} }} pub fn go() -> u8 {{ f({value}) }} }}")
        calls.append(f'println!("{{}}", unread{i}::go());')
        want.append("1")
    (tmp / "patterns.rs").write_text("\n".join([*code, "fn main() {", *calls, "}"]) + "\n")
    Entry.run(["rustc", "--edition", "2021", "-o", "patterns", "patterns.rs"], tmp, env)
    got = Entry.run([tmp / "patterns"], tmp, env).split()
    need(got == want, f"patterns: Rust gives {got}, OutputProof/Refused.lean says {want}")
    return len(want) - len(UNREAD_PATTERNS)


def compile_lean(pool, lib, env, tops):
    """Compile what the driver imports, in the order of the imports. Only definitions matter here, so proofs are skipped."""
    deps, todo = {}, list(tops)
    while todo:
        if (m := todo.pop()) not in deps:
            found = re.findall(r"^import ([\w.]+)$", (ROOT / (m.replace(".", "/") + ".lean")).read_text(), re.M)
            deps[m] = [d for d in found if (ROOT / (d.replace(".", "/") + ".lean")).exists()]
            todo += deps[m]
    while deps:
        ready = [m for m, d in deps.items() if not any(x in deps for x in d)]
        for m in ready:
            (lib / m.replace(".", "/")).parent.mkdir(parents=True, exist_ok=True)
        list(pool.map(lambda m: run(["lean", "-R", ROOT, "-Ddebug.byAsSorry=true", "-Ddebug.skipKernelTC=true", "-o", lib / (m.replace(".", "/") + ".olean"), ROOT / (m.replace(".", "/") + ".lean")], ROOT, env), ready))
        for m in ready:
            del deps[m]


def reached(timelines, answers):
    """What the cases must contain, so that agreement says something."""
    sees = {
        "a panic of a sum": lambda c, r: r == "panic" and c.split()[2] == "1", "a cursor that cannot be encoded": lambda c, r: r == "panic" and c.split()[2] == "0",
        "a cover": lambda c, r: "ShowCover(" in r and "FullCover(" in r, "a half cover": lambda c, r: "HalfCover(" in r, "a prompt entry": lambda c, r: '"flip-prompt-message-hello"' in r,
        "a prompt without ID": lambda c, r: '"flip-prompt-message-0"' in r, "a relevance prompt": lambda c, r: "onboarding_" in r, "a header ad": lambda c, r: '"header-image-prompt-ad-' in r,
        "an SSP ad": lambda c, r: '"rtb-image-ad-' in r, "a promoted post": lambda c, r: '"promoted-tweet-' in r, "a conversation": lambda c, r: '"home-conversation-' in r,
        "a conversation without a tombstone": lambda c, r: '"home-conversation-' in r and re.search(r"all_tweet_ids: Some\(\[-?\d+, -?\d+, -?\d+, -?\d+", r), "a push": lambda c, r: '"push-to-home-' in r,
        "a card below its post": lambda c, r: '"frame-cards-under_the_hood-heads-tweet-' in r, "a frame by number": lambda c, r: re.search(r'"frame-[\w-]*-\d+-\d"', r),
        "a carousel": lambda c, r: '"video-carousel-' in r, "a module of people": lambda c, r: '"who-to-follow-' in r, "a survey": lambda c, r: '"relevanceprompt-feed-survey-prompt"' in r,
        "a negative post ID": lambda c, r: re.search(r"Tweet\(Tweet \{ id: -\d", r), "a timeline without entries": lambda c, r: r.count("TimelineEntry {") == 2,
        "feedback actions": lambda c, r: "feedback_actions: Some(" in r, "an entry ID twice": lambda c, r: len(ids := re.findall(r'TimelineEntry \{ entry_id: ("[^"]*")', r)) > len(set(ids)),
        "instructions before the entries": lambda c, r: "ClearCache(" in r and "Navigation(" in r, "an alert": lambda c, r: "ShowAlert(" in r, "a boost": lambda c, r: "boost_cta: Some(" in r, "a preroll": lambda c, r: "AMPLIFY" in r,
    }
    missing = [name for name, f in sees.items() if not any(f(c, r) for c, r in zip(timelines, answers))]
    need(not missing, f"never reached: {missing}")
    return len(sees)


def main():
    need(len(sys.argv) == 2, __doc__)
    up = Path(sys.argv[1]).resolve()
    have = embedded()
    files = Entry.read_sources(up)
    for file in {f for f, _ in have.values()} | set(AROUND):
        files.setdefault(file, (up / file).read_bytes().decode())
    bad = problems(files, have)
    need(not bad, "\n".join(bad))
    print(f"ok    the {len(have)} texts equal upstream, and the lines around them are as the theorems take them. {altered(files, have)} altered copies are noticed")

    edits = {name: (item, swap(have[item][1], old, new)) for name, (item, old, new) in EDITS.items()}
    with tempfile.TemporaryDirectory(prefix="timeline-output-") as folder, ThreadPoolExecutor(3) as pool:
        tmp = Path(folder).resolve()
        lib = tmp / "lean"
        lib.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib), "LEAN_NUM_THREADS": "2"}
        print(f"ok    compiled Rust gives the {patterns(tmp, env)} answers of `patterns_read`, and takes the first arm for {len(UNREAD_PATTERNS)} patterns where Lean is stuck")
        labels = rust_sources(tmp, files, edits, env)
        builds = [pool.submit(build, tmp, name, checks, env) for name, checks in (("checked", True), ("wrapping", False))]
        for b in builds:
            b.result()
        compile_lean(pool, lib, env, ["OutputProof.Items", "OutputProof.Posts", "OutputProof.Linked"])
        (lib / "Driver.lean").write_text(driver(labels))
        posts, timelines = cases(labels)
        plain = posts + timelines
        # Every third case again under each edit of its function.
        posty = [n for n, (item, _) in edits.items() if item == "candidatesToScoredPosts"]
        more = [(n, c) for n in edits for c in (posts[::5] if n in posty else timelines[:120:2] + timelines[120:360:4])]
        lines = {"checked": [f"- {c}" for c in plain] + [f"{n} {c}" for n, c in more], "wrapping": [f"- {c}" for c in timelines]}
        table = lambda rows: "".join(f"{n} {item} {text.encode().hex()}\n" for n, item, text in rows)
        (lib / "edits").write_text(table((n, *e) for n, e in edits.items()))
        rust = {name: Entry.run([tmp / name], tmp, env, "\n".join(ls) + "\n").splitlines() for name, ls in lines.items()}

        # Three parts, at the same time.
        jobs, parts = [], [("checked", 0), ("checked", 1), ("wrapping", 0)]
        for name, k in parts:
            (lib / f"cases-{name}-{k}").write_text("\n".join(lines[name][k::2 if name == "checked" else 1]) + "\n")
            jobs.append(pool.submit(run, ["lean", "--run", "Driver.lean", str(int(name == "checked")), "edits", f"cases-{name}-{k}"], lib, env))
        lean = {"checked": [None] * len(lines["checked"]), "wrapping": None}
        for (name, k), job in zip(parts, jobs):
            out = job.result().stdout.splitlines()
            if name == "checked":
                lean[name][k::2] = out
            else:
                lean[name] = out
        free = 0
        for name in lines:
            need(len(rust[name]) == len(lean[name]) == len(lines[name]), f"{len(rust[name])} and {len(lean[name])} answers to {len(lines[name])} cases")
            for c, r, x in zip(lines[name], rust[name], lean[name]):
                x = parse(x)
                d = differs(parse(r), x)
                need(not d, f"{name} {c}\n  {d}\n  rust {r[:1500]}")
                free += opened(x)
        base = dict(zip(plain, rust["checked"]))
        seen = reached(timelines, rust["checked"][len(posts):])
        wrapped = [(a, b) for a, b in zip(rust["checked"][len(posts):], rust["wrapping"]) if a != b and parse(a) != parse(b)]
        need(wrapped and all(a == "panic" for a, _ in wrapped), "the two builds differ elsewhere than where a sum leaves i64")
        print(f"ok    {len(posts)} lists of candidates and {len(timelines)} timelines give the same posts and timelines in compiled Rust and in Lean, field by field. "
              f"{seen} situations are there. {sum(r == 'panic' for r in rust['checked'][:len(plain)])} timelines panic, and {len(wrapped)} of them give a timeline without overflow checks. Lean leaves {free} values open")

        changed = {n: 0 for n in edits}
        for (n, c), r in zip(more, rust["checked"][len(plain):]):
            changed[n] += r != base[c] and parse(r) != parse(base[c])  # A `HashMap` prints in any order.
        need(all(changed.values()), f"no case shows {[n for n in changed if not changed[n]]}")
        print(f"ok    {len(edits)} edited texts change {', '.join(f'{n} {k}' for n, k in changed.items())} answers of compiled Rust, and Lean follows all {len(more)}")

        whole_path(pool, tmp, up, files, have, lib, env)

        (lib / "none").write_text("")
        for i, (item, old, new) in enumerate(REFUSED):
            (lib / f"refused{i}").write_text(table([("x", item, swap(have[item][1], old, new))]))
        refused = list(pool.map(lambda i: run(["lean", "--run", "Driver.lean", "1", f"refused{i}", "none"], lib, env, ok=False), range(len(REFUSED))))
        for i, r in enumerate(refused):
            need(r.returncode and "x: refused" in r.stderr, f"not refused: {REFUSED[i]}\n{r.stderr[-500:]}")
        replay_forged(lib, have, env)
        print(f"ok    the parser refuses {len(REFUSED)} other edits. The kernel accepts the claim about the published text and rejects it about an edited one")
    print("PASS")


if __name__ == "__main__":
    main()
