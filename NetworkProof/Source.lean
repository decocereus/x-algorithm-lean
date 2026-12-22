import NetworkProof.Syntax

/-!
The `update` of every query hydrator, exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122,
Apache-2.0. `checks/NetworkFlag.py` compares it with upstream byte for byte, and confirms that these are all
`impl QueryHydrator` of the release. `flag_item` has the kernel parse each one.
-/
namespace NetworkProof.Src
open Bridge (Rs)

-- home-mixer/query_hydrators/ads_user_state_query_hydrator.rs
flag_item adsUserStateQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        self.inner.update(query, hydrated);
    }"##

-- home-mixer/query_hydrators/blocked_user_ids_query_hydrator.rs
flag_item blockedUserIdsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.blocked_user_ids = hydrated.user_features.blocked_user_ids;
    }"##

-- home-mixer/query_hydrators/cached_posts_query_hydrator.rs
flag_item cachedPostsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.cached_posts = hydrated.cached_posts;
        query.has_cached_posts = hydrated.has_cached_posts;
        query.rescore_cached_posts = hydrated.rescore_cached_posts;
        query.cached_critic_blob = hydrated.cached_critic_blob;
    }"##

-- home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs
flag_item crossAccountSeenQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.cross_account_bloom_filter_entries = hydrated.cross_account_bloom_filter_entries;
        query.device_account_seen_ms = hydrated.device_account_seen_ms;
        query.device_accounts_read = hydrated.device_accounts_read;
    }"##

-- home-mixer/query_hydrators/explicit_engagement_signals_query_hydrator.rs
flag_item explicitEngagementSignalsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.explicit_engagement_signals = hydrated.explicit_engagement_signals;
    }"##

-- home-mixer/query_hydrators/followed_grok_topics_query_hydrator.rs
flag_item followedGrokTopicsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.followed_grok_topics = hydrated.followed_grok_topics;
    }"##

-- home-mixer/query_hydrators/followed_starter_packs_query_hydrator.rs
flag_item followedStarterPacksQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.followed_starter_packs = hydrated.followed_starter_packs;
    }"##

-- home-mixer/query_hydrators/followed_user_ids_query_hydrator.rs
flag_item followedUserIdsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.followed_user_ids = hydrated.user_features.followed_user_ids;
        query.followed_user_ids_hydrated = hydrated.followed_user_ids_hydrated;
    }"##

-- home-mixer/query_hydrators/frame_dismissal_query_hydrator.rs
flag_item frameDismissalQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.frame_dismissals = hydrated.frame_dismissals;
    }"##

-- home-mixer/query_hydrators/immersive_scoring_sequence_query_hydrator.rs
flag_item immersiveScoringSequenceQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.immersive_columnar_scoring_sequence = hydrated.immersive_columnar_scoring_sequence;
    }"##

-- home-mixer/query_hydrators/implicit_engagement_signals_query_hydrator.rs
flag_item implicitEngagementSignalsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.implicit_engagement_signals = hydrated.implicit_engagement_signals;
    }"##

-- home-mixer/query_hydrators/impressed_posts_query_hydrator.rs
flag_item impressedPostsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.impressed_post_ids = hydrated.impressed_post_ids;
    }"##

-- home-mixer/query_hydrators/impression_bloom_filter_query_hydrator.rs
flag_item impressionBloomFilterQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.bloom_filter_entries = hydrated.bloom_filter_entries;
    }"##

-- home-mixer/query_hydrators/ip_query_hydrator.rs
flag_item ipQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.ip_location = hydrated.ip_location;
    }"##

-- home-mixer/query_hydrators/muted_user_ids_query_hydrator.rs
flag_item mutedUserIdsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.muted_user_ids = hydrated.user_features.muted_user_ids;
    }"##

-- home-mixer/query_hydrators/mutual_follow_query_hydrator.rs
flag_item mutualFollowQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.viewer_minhash = hydrated.viewer_minhash;
    }"##

-- home-mixer/query_hydrators/past_request_timestamps_query_hydrator.rs
flag_item pastRequestTimestampsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.non_polling_timestamps = hydrated.non_polling_timestamps;
    }"##

-- home-mixer/query_hydrators/recent_search_queries_query_hydrator.rs
flag_item recentSearchQueriesQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.recent_search_queries = hydrated.recent_search_queries;
    }"##

-- home-mixer/query_hydrators/recent_views_query_hydrator.rs
flag_item recentViewsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.recent_views = hydrated.recent_views;
        query.recent_view_topics = hydrated.recent_view_topics;
    }"##

-- home-mixer/query_hydrators/retrieval_sequence_query_hydrator.rs
flag_item retrievalSequenceQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.retrieval_sequence = hydrated.retrieval_sequence;
        query.columnar_retrieval_sequence = hydrated.columnar_retrieval_sequence;
    }"##

-- home-mixer/query_hydrators/scoring_sequence_query_hydrator.rs
flag_item scoringSequenceQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.scoring_sequence = hydrated.scoring_sequence;
        query.columnar_scoring_sequence = hydrated.columnar_scoring_sequence;
        query.history_topics = hydrated.history_topics;
        query.stats_history_topics = hydrated.stats_history_topics;
    }"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
flag_item servedHistoryQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.served_history = hydrated.served_history;
        query.served_ids = hydrated.served_ids;
        query.who_to_follow_eligible = hydrated.who_to_follow_eligible;
        query.feed_survey_eligible = hydrated.feed_survey_eligible;
        query.video_carousel_eligible = hydrated.video_carousel_eligible;
    }"##

-- home-mixer/query_hydrators/subscribed_user_ids_query_hydrator.rs
flag_item subscribedUserIdsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.subscribed_user_ids = hydrated.user_features.subscribed_user_ids;
    }"##

-- home-mixer/query_hydrators/under_the_hood_setting_query_hydrator.rs
flag_item underTheHoodSettingQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.under_the_hood_setting_enabled = hydrated.under_the_hood_setting_enabled;
        query.under_the_hood_trace_limited = hydrated.under_the_hood_trace_limited;
    }"##

-- home-mixer/query_hydrators/understood_languages_query_hydrator.rs
flag_item understoodLanguagesQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.understood_languages = hydrated.understood_languages;
    }"##

-- home-mixer/query_hydrators/user_demographics_query_hydrator.rs
flag_item userDemographicsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_demographics = hydrated.user_demographics;
    }"##

-- home-mixer/query_hydrators/user_inferred_gender_query_hydrator.rs
flag_item userInferredGenderQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_inferred_gender = hydrated.user_inferred_gender;
        query.user_inferred_gender_score = hydrated.user_inferred_gender_score;
    }"##

-- home-mixer/query_hydrators/user_installed_apps_query_hydrator.rs
flag_item userInstalledAppsQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_installed_apps = hydrated.user_installed_apps;
    }"##

-- home-mixer/query_hydrators/user_nsfw_consumption_query_hydrator.rs
flag_item userNsfwConsumptionQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.viewer_nsfw_consumption = hydrated.viewer_nsfw_consumption;
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_query_hydrator.rs
flag_item videoCarouselBackoffQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.video_carousel_hidden |= hydrated.video_carousel_hidden;
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_schedule_query_hydrator.rs
flag_item videoCarouselBackoffScheduleQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.video_carousel_hidden |= hydrated.video_carousel_hidden;
    }"##

-- home-mixer/query_hydrators/video_carousel_ctr_model_query_hydrator.rs
flag_item videoCarouselCtrModelQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        if let Some(model) = hydrated.video_carousel_ctr_model.get() {
            let _ = query.video_carousel_ctr_model.set(Arc::clone(model));
        }
    }"##

-- home-mixer/query_hydrators/video_carousel_see_less_often_query_hydrator.rs
flag_item videoCarouselSeeLessOftenQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.video_carousel_hidden |= hydrated.video_carousel_hidden;
    }"##

-- home-mixer/query_hydrators/video_carousel_seen_query_hydrator.rs
flag_item videoCarouselSeenQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.seen_carousel_video_ids = hydrated.seen_carousel_video_ids;
    }"##

-- home-mixer/query_hydrators/video_carousel_tapper_query_hydrator.rs
flag_item videoCarouselTapperQueryHydrator r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.video_carousel_eligible |= hydrated.video_carousel_eligible;
    }"##

/-- The type of a component and its `update`. -/
def updates : List (String × Rs) := [
  ("AdsUserStateQueryHydrator", adsUserStateQueryHydrator),
  ("BlockedUserIdsQueryHydrator", blockedUserIdsQueryHydrator),
  ("CachedPostsQueryHydrator", cachedPostsQueryHydrator),
  ("CrossAccountSeenQueryHydrator", crossAccountSeenQueryHydrator),
  ("ExplicitEngagementSignalsQueryHydrator", explicitEngagementSignalsQueryHydrator),
  ("FollowedGrokTopicsQueryHydrator", followedGrokTopicsQueryHydrator),
  ("FollowedStarterPacksQueryHydrator", followedStarterPacksQueryHydrator),
  ("FollowedUserIdsQueryHydrator", followedUserIdsQueryHydrator),
  ("FrameDismissalQueryHydrator", frameDismissalQueryHydrator),
  ("ImmersiveScoringSequenceQueryHydrator", immersiveScoringSequenceQueryHydrator),
  ("ImplicitEngagementSignalsQueryHydrator", implicitEngagementSignalsQueryHydrator),
  ("ImpressedPostsQueryHydrator", impressedPostsQueryHydrator),
  ("ImpressionBloomFilterQueryHydrator", impressionBloomFilterQueryHydrator),
  ("IpQueryHydrator", ipQueryHydrator),
  ("MutedUserIdsQueryHydrator", mutedUserIdsQueryHydrator),
  ("MutualFollowQueryHydrator", mutualFollowQueryHydrator),
  ("PastRequestTimestampsQueryHydrator", pastRequestTimestampsQueryHydrator),
  ("RecentSearchQueriesQueryHydrator", recentSearchQueriesQueryHydrator),
  ("RecentViewsQueryHydrator", recentViewsQueryHydrator),
  ("RetrievalSequenceQueryHydrator", retrievalSequenceQueryHydrator),
  ("ScoringSequenceQueryHydrator", scoringSequenceQueryHydrator),
  ("ServedHistoryQueryHydrator", servedHistoryQueryHydrator),
  ("SubscribedUserIdsQueryHydrator", subscribedUserIdsQueryHydrator),
  ("UnderTheHoodSettingQueryHydrator", underTheHoodSettingQueryHydrator),
  ("UnderstoodLanguagesQueryHydrator", understoodLanguagesQueryHydrator),
  ("UserDemographicsQueryHydrator", userDemographicsQueryHydrator),
  ("UserInferredGenderQueryHydrator", userInferredGenderQueryHydrator),
  ("UserInstalledAppsQueryHydrator", userInstalledAppsQueryHydrator),
  ("UserNsfwConsumptionQueryHydrator", userNsfwConsumptionQueryHydrator),
  ("VideoCarouselBackoffQueryHydrator", videoCarouselBackoffQueryHydrator),
  ("VideoCarouselBackoffScheduleQueryHydrator", videoCarouselBackoffScheduleQueryHydrator),
  ("VideoCarouselCtrModelQueryHydrator", videoCarouselCtrModelQueryHydrator),
  ("VideoCarouselSeeLessOftenQueryHydrator", videoCarouselSeeLessOftenQueryHydrator),
  ("VideoCarouselSeenQueryHydrator", videoCarouselSeenQueryHydrator),
  ("VideoCarouselTapperQueryHydrator", videoCarouselTapperQueryHydrator)]

/-- `home-mixer/query_hydrators/cached_posts_query_hydrator.rs`, the key under which `CachedPostsQueryHydrator` reads. -/
def readKey : String := r##"redis_client::cached_posts_key(
            query.user_id,
            &query.topic_ids,
            query.in_network_only,
            query.exclude_videos,
        )"##

/-- `home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs`, the key under which `RedisPostCandidateCacheSideEffect` writes. -/
def writeKey : String := r##"redis_client::cached_posts_key(
            user_id,
            &input.query.topic_ids,
            input.query.in_network_only,
            input.query.exclude_videos,
        )"##

/-- The same file, the value of its variable `user_id`. -/
def writeUser : String := r##"input.query.user_id"##

end NetworkProof.Src
