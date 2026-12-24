import LoadProof.Source

/-!
**The three ad-load declarations that changed between two releases of xai-org/x-algorithm.**

Verbatim from `home-mixer/params/param.rs` at 7e15606a396122627075f34345461fa9090c8ac2 (2026-12-23, Apache-2.0). `LoadProof.Src` holds the same three declarations at
706805eb64838b32149655d53aad106794f71122 (2026-12-18), where each default is `vec![]`. The other 15 declarations, and the texts of `for_request` and of what it calls, are the same in both releases.
`check.py` in this folder compares all of them with both releases.
-/
namespace ReleaseComparison.Ads.Src
set_option maxRecDepth 100000

rust_items AdsUserStateKeepPct r##"param!(
    AdsUserStateKeepPct,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_keep_pct",
    vec![100, 100, 100, 100, 100, 100, 86, 86]
);"##
rust_items AdsUserStateSpacing r##"param!(
    AdsUserStateSpacing,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_spacing",
    vec![0, 0, 0, 0, 0, 0, 3, 3]
);"##
rust_items AdsUserStateFirstAdAfterPosts r##"param!(
    AdsUserStateFirstAdAfterPosts,
    Vec<u64>,
    "rust_home_mixer_ads_user_state_first_ad_after_posts",
    vec![0, 5, 5, 5, 5, 5, 0, 0]
);"##

/-- The 18 declarations of `LoadProof.Src.declarations`, in the same order, with the three above in their places. -/
def declarations : Bridge.Rs :=
  LoadProof.Src.together [LoadProof.Src.AdsBlenderType, LoadProof.Src.ValueModelMode, AdsUserStateKeepPct, AdsUserStateSpacing, AdsUserStateFirstAdAfterPosts,
    LoadProof.Src.AdsPageScoreKeepPct, LoadProof.Src.AdsPageScoreSpacing, LoadProof.Src.AdsPageScoreLowThreshold, LoadProof.Src.AdsPageScoreHighThreshold, LoadProof.Src.AdsPageScoreTopK,
    LoadProof.Src.AdsUserLoadEvenSpread, LoadProof.Src.AdsTopFirstAdAfterPosts, LoadProof.Src.AdsLaterKeepPct, LoadProof.Src.EnableAdsOnlyTimeline, LoadProof.Src.AdsOnlyTimelineViewerIds,
    LoadProof.Src.EnableAdAdjacentServedFilter, LoadProof.Src.AdsTimeGapMinOrganicGap, LoadProof.Src.VideoCarouselPosition]

end ReleaseComparison.Ads.Src
