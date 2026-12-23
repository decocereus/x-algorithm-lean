import SlotProof.Load

/-!
The published text behind the ad load of a request. Verbatim from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0):
`home-mixer/ads/user_load.rs`, `home-mixer/models/query.rs` and `home-mixer/params/param.rs`. The kernel runs the parser on each item.
`checks/AdLoadPath.py` compares each with the release.
-/
namespace LoadProof.Src
open BlenderProof
set_option maxRecDepth 100000

blender_item forRequest r##"pub(crate) fn for_request(query: &ScoredPostsQuery) -> Self {
        let page = PageScoreTiers::from_query(query);
        let first_slot = top_first_slot(query);
        let later_keep_pct = later_keep_pct(query);
        if !is_enabled(query) && page.is_none() && first_slot == 0 && later_keep_pct >= 100 {
            return Self::default();
        }
        if matches!(
            query.subscription_level,
            Some(SubscriptionLevel::Premium | SubscriptionLevel::PremiumPlus)
        ) {
            record_request("premium", "skipped");
            return Self::default();
        }
        if first_slot > 0 {
            record_request("top_page", "delayed");
        }
        let base = Self {
            seed: query.request_id,
            even_spread: query.params.get(AdsUserLoadEvenSpread),
            first_slot,
            page,
            ..Self::default()
        };
        let base = if later_keep_pct < 100 {
            record_request("later_thin", "active");
            Self {
                keep_rate: later_keep_pct.max(MIN_KEEP_PCT) as f64 / 100.0,
                protect_first: !query.is_bottom_request,
                state: Some("later_thin"),
                ..base
            }
        } else {
            base
        };
        if !is_enabled(query) {
            return base;
        }
        let Some(user_state) = query.user_demographics.as_ref().map(|d| d.user_state) else {
            record_request("missing", "skipped");
            return base;
        };
        let index = usize::try_from(user_state).unwrap_or(usize::MAX);
        let keep_pct = query
            .params
            .get(AdsUserStateKeepPct)
            .get(index)
            .copied()
            .unwrap_or(100)
            .clamp(MIN_KEEP_PCT, 100);
        let spacing = query
            .params
            .get(AdsUserStateSpacing)
            .get(index)
            .copied()
            .filter(|&s| s > 0)
            .map(|s| (s as usize).max(MIN_REQUESTED_GAP));
        let first_slot = query
            .params
            .get(AdsUserStateFirstAdAfterPosts)
            .get(index)
            .map(|&posts| top_page_slot(query, posts))
            .filter(|&slot| slot > 0)
            .unwrap_or(base.first_slot);
        if base.first_slot == 0 && first_slot > 0 {
            record_request("top_page", "delayed");
        }
        let state = state_name(user_state);
        record_request(state, "active");
        Self {
            keep_rate: keep_pct as f64 / 100.0,
            spacing,
            first_slot,
            state: Some(state),
            ..base
        }
    }"##

blender_item defaultLoad r##"fn default() -> Self {
        Self {
            keep_rate: 1.0,
            spacing: None,
            even_spread: false,
            first_slot: 0,
            protect_first: false,
            seed: 0,
            state: None,
            page: None,
        }
    }"##

blender_item fromQuery r##"fn from_query(query: &ScoredPostsQuery) -> Option<Self> {
        if query.request_type != RequestType::ForYou {
            return None;
        }
        let keep_pct = query.params.get(AdsPageScoreKeepPct);
        let spacing = query.params.get(AdsPageScoreSpacing);
        if keep_pct.is_empty() && spacing.is_empty() {
            return None;
        }
        if query.params.get(ValueModelMode) != PROD_VALUE_MODEL {
            record_request("page_vm_mode", "skipped");
            return None;
        }
        let pick = |values: &[u64], tier: usize, default: u64| {
            values.get(tier).copied().unwrap_or(default)
        };
        Some(Self {
            low: query.params.get(AdsPageScoreLowThreshold),
            high: query.params.get(AdsPageScoreHighThreshold),
            keep_pct: std::array::from_fn(|tier| pick(&keep_pct, tier, 100)),
            spacing: std::array::from_fn(|tier| pick(&spacing, tier, 0)),
            top_k: query.params.get(AdsPageScoreTopK).max(1) as usize,
        })
    }"##

blender_item isEnabled r##"pub(crate) fn is_enabled(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && (!query.params.get(AdsUserStateKeepPct).is_empty()
            || !query.params.get(AdsUserStateSpacing).is_empty()
            || !query.params.get(AdsUserStateFirstAdAfterPosts).is_empty())
}"##

blender_item laterKeepPct r##"fn later_keep_pct(query: &ScoredPostsQuery) -> u64 {
    if query.request_type != RequestType::ForYou {
        return 100;
    }
    query.params.get(AdsLaterKeepPct).min(100)
}"##

blender_item topFirstSlot r##"fn top_first_slot(query: &ScoredPostsQuery) -> usize {
    top_page_slot(query, u64::from(query.params.get(AdsTopFirstAdAfterPosts)))
}"##

blender_item topPageSlot r##"fn top_page_slot(query: &ScoredPostsQuery, posts_before_first_ad: u64) -> usize {
    if query.request_type != RequestType::ForYou || query.is_bottom_request {
        return 0;
    }
    (posts_before_first_ad as usize).saturating_sub(1)
}"##

blender_item stateName r##"fn state_name(user_state: i32) -> &'static str {
    match user_state {
        0 => "new",
        1 => "near_zero",
        2 => "very_light",
        3 => "light",
        4 => "medium_tweeter",
        5 => "medium_non_tweeter",
        6 => "heavy_non_tweeter",
        7 => "heavy_tweeter",
        _ => "unknown",
    }
}"##

blender_item isAdsOnly r##"pub fn is_ads_only_timeline(&self) -> bool {
        self.params.get(EnableAdsOnlyTimeline)
            && self
                .params
                .get(AdsOnlyTimelineViewerIds)
                .contains(&self.user_id)
    }"##

blender_item prodValueModel r##"const PROD_VALUE_MODEL: &str = "weighted";"##

-- The declarations of the switches that these texts read, and of those that `BlenderSelector::select` and the third filter read.
rust_items AdsBlenderType r##"param!(
    AdsBlenderType,
    String,
    "rust_home_mixer_ads_blender",
    "slot_spread"
);"##
rust_items ValueModelMode r##"param!(
    ValueModelMode,
    String,
    "rust_home_mixer_value_model_mode",
    "weighted"
);"##
rust_items AdsUserStateKeepPct r##"param!(
    AdsUserStateKeepPct,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_keep_pct",
    vec![]
);"##
rust_items AdsUserStateSpacing r##"param!(
    AdsUserStateSpacing,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_spacing",
    vec![]
);"##
rust_items AdsUserStateFirstAdAfterPosts r##"param!(
    AdsUserStateFirstAdAfterPosts,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_first_ad_after_posts",
    vec![]
);"##
rust_items AdsPageScoreKeepPct r##"param!(
    AdsPageScoreKeepPct,
    Vec<u64>,
    "rust_home_mixer_ads_page_score_keep_pct",
    vec![]
);"##
rust_items AdsPageScoreSpacing r##"param!(
    AdsPageScoreSpacing,
    Vec<u64>,
    "rust_home_mixer_ads_page_score_spacing",
    vec![]
);"##
rust_items AdsPageScoreLowThreshold r##"param!(
    AdsPageScoreLowThreshold,
    f64,
    "rust_home_mixer_ads_page_score_low_threshold",
    0.0
);"##
rust_items AdsPageScoreHighThreshold r##"param!(
    AdsPageScoreHighThreshold,
    f64,
    "rust_home_mixer_ads_page_score_high_threshold",
    0.0
);"##
rust_items AdsPageScoreTopK r##"param!(
    AdsPageScoreTopK,
    u32,
    "rust_home_mixer_ads_page_score_top_k",
    20
);"##
rust_items AdsUserLoadEvenSpread r##"param!(
    AdsUserLoadEvenSpread,
    bool,
    "rust_home_mixer_ads_user_load_even_spread",
    false
);"##
rust_items AdsTopFirstAdAfterPosts r##"param!(
    AdsTopFirstAdAfterPosts,
    u32,
    "rust_home_mixer_ads_top_first_ad_after_posts",
    0
);"##
rust_items AdsLaterKeepPct r##"param!(
    AdsLaterKeepPct,
    u64,
    "rust_home_mixer_ads_later_keep_pct",
    100
);"##
rust_items EnableAdsOnlyTimeline r##"param!(
    EnableAdsOnlyTimeline,
    bool,
    "rust_home_mixer_enable_ads_only_timeline",
    false
);"##
rust_items AdsOnlyTimelineViewerIds r##"param!(
    AdsOnlyTimelineViewerIds,
    Vec<u64>,
    "rust_home_mixer_ads_only_timeline_viewer_ids",
    vec![]
);"##
rust_items EnableAdAdjacentServedFilter r##"param!(
    EnableAdAdjacentServedFilter,
    bool,
    "rust_home_mixer_enable_ad_adjacent_served_filter",
    false
);"##
rust_items AdsTimeGapMinOrganicGap r##"param!(
    AdsTimeGapMinOrganicGap,
    u32,
    "rust_home_mixer_ads_time_gap_min_organic_gap",
    3
);"##
rust_items VideoCarouselPosition r##"param!(
    VideoCarouselPosition,
    u32,
    "rust_home_mixer_video_carousel_position",
    6
);"##

/-- The items of several texts in one list. Each text above has one item. -/
def together (texts : List Bridge.Rs) : Bridge.Rs :=
  texts.foldr (fun t rest => match t with | .cons a .nil => .cons a rest | _ => rest) .nil
/-- The 18 declarations. Between them `param.rs` has others, so each is a text of its own. `LoadProof.names_are` says that none is missing. -/
def declarations : Bridge.Rs :=
  together [AdsBlenderType, ValueModelMode, AdsUserStateKeepPct, AdsUserStateSpacing, AdsUserStateFirstAdAfterPosts, AdsPageScoreKeepPct, AdsPageScoreSpacing, AdsPageScoreLowThreshold, AdsPageScoreHighThreshold, AdsPageScoreTopK, AdsUserLoadEvenSpread, AdsTopFirstAdAfterPosts, AdsLaterKeepPct, EnableAdsOnlyTimeline, AdsOnlyTimelineViewerIds, EnableAdAdjacentServedFilter, AdsTimeGapMinOrganicGap, VideoCarouselPosition]

/-! ## Not from the release

Four names of the standard library that `BlenderProof.Library` does not have, as short functions of our own. `try_from` gives an `Option`, since only
`unwrap_or` is asked of it. The check compares each with rustc. -/

blender_item arrayFromFn r##"fn from_fn(f: F) -> [u64; 3] { [f(0), f(1), f(2)] }"##
blender_item usizeTryFrom r##"fn try_from(n: i32) -> Option<usize> { if n < 0 { None } else { Some(n as usize) } }"##
blender_item u64From r##"fn from(n: u32) -> u64 { n as u64 }"##
blender_item usizeMax r##"const MAX: usize = 18446744073709551615;"##

end LoadProof.Src
