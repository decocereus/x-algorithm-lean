import FieldProof.Syntax

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0): the helpers of the served history, the functions that
write one post to it and eight declarations of `param.rs`. `checks/ServedHistory.py` compares every text with upstream. Each command keeps the text,
parses it in Lean, and proves that the parser maps that text to the tree that the theorems use.
-/
namespace HistoryProof.Src
set_option maxRecDepth 100000

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item recentlyServedIds r##"fn recently_served_ids<'a>(
    history: impl IntoIterator<Item = &'a ServedHistory>,
    now_ms: i64,
    duration_minutes: u32,
    max_items: usize,
) -> Vec<u64> {
    let min_time_ms = now_ms - (duration_minutes as i64 * 60_000);
    let mut recent: Vec<&ServedHistory> = history
        .into_iter()
        .filter(|sh| sh.served_time_ms.is_some_and(|t| t >= min_time_ms))
        .collect();
    recent.sort_by_key(|sh| Reverse(sh.served_time_ms));

    recent
        .into_iter()
        .flat_map(|sh| {
            sh.entries
                .iter()
                .filter(|entry| entry.entity_type != EntityIdType::VIDEO_CAROUSEL_MODULE)
                .flat_map(|entry| {
                    entry.item_ids.iter().flatten().flat_map(|ids| {
                        [ids.tweet_id, ids.source_tweet_id]
                            .into_iter()
                            .flatten()
                            .map(|id| id as u64)
                    })
                })
        })
        .take(max_items)
        .collect()
}"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item isModuleEligible r##"pub(crate) fn is_module_eligible(
    history: &[ServedHistory],
    entity_type: EntityIdType,
    fatigue_interval_ms: i64,
    now_ms: i64,
) -> bool {
    let last_served_ms = history
        .iter()
        .filter(|sh| sh.entries.iter().any(|e| e.entity_type == entity_type))
        .filter_map(|sh| sh.served_time_ms)
        .max();

    match last_served_ms {
        Some(ts) => (now_ms - ts) >= fatigue_interval_ms,
        None => true,
    }
}"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
field_item otherPlatformRecent r##"    async fn other_platform_recent(
        &self,
        query: &ScoredPostsQuery,
        timeline_type: TimelineType,
        platform: i32,
        duration_minutes: u32,
    ) -> Vec<ServedHistory> {
        if !query.params.get(EnableCrossPlatformServedIds) {
            return Vec::new();
        }
        let since_ms = query.request_time_ms - duration_minutes as i64 * 60_000;
        let results = join_all(
            CROSS_PLATFORM_APP_IDS
                .into_iter()
                .map(app_id_to_served_history_id)
                .filter(|&other| other != platform)
                .map(|other| {
                    self.client
                        .get_since(query.user_id, timeline_type, other, since_ms)
                }),
        )
        .await;

        let failures = results.iter().filter(|r| r.is_err()).count();
        if failures > 0
            && let Some(receiver) = global_stats_receiver()
        {
            receiver.incr(CROSS_PLATFORM_SCAN_FAILURES_METRIC, &[], failures as u64);
        }

        results
            .into_iter()
            .filter_map(Result::ok)
            .flatten()
            .collect()
    }"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item androidAppId r##"const ANDROID_APP_ID: i32 = 258901;"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item iphoneAppId r##"const IPHONE_APP_ID: i32 = 129032;"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item rwebAppId r##"const RWEB_APP_ID: i32 = 3033300;"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item crossPlatformAppIds r##"const CROSS_PLATFORM_APP_IDS: [i32; 3] = [ANDROID_APP_ID, IPHONE_APP_ID, RWEB_APP_ID];"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
rust_item scanFailuresMetric r##"const CROSS_PLATFORM_SCAN_FAILURES_METRIC: &str = "ServedHistory.cross_platform_scan_failures";"##

-- home-mixer/clients/served_history_client.rs
rust_item forRequest r##"    pub fn for_request(request_type: RequestType) -> Self {
        match request_type {
            RequestType::RankedFollowing => TimelineType::RankedFollowing,
            RequestType::Following => TimelineType::HomeLatest,
            _ => TimelineType::Home,
        }
    }"##

-- home-mixer/side_effects/update_served_history_side_effect.rs
rust_item buildPostEntries r##"fn build_post_entries(post: &ScoredPost, position: i64) -> Vec<EntryWithItemIds> {
    if post.ancestors.is_empty() {
        vec![build_tweet_entry(post, post.tweet_id, position)]
    } else {
        let mut tweet_ids: Vec<u64> = post.ancestors.clone();
        tweet_ids.push(post.tweet_id);
        tweet_ids.sort_unstable();
        tweet_ids
            .into_iter()
            .map(|tweet_id| build_tweet_entry(post, tweet_id, position))
            .collect()
    }
}"##

-- home-mixer/side_effects/update_served_history_side_effect.rs
rust_item nonzero r##"fn nonzero(v: u64) -> Option<i64> {
    if v != 0 {
        Some(v as i64)
    } else {
        None
    }
}"##

-- home-mixer/side_effects/update_served_history_side_effect.rs
rust_item buildTweetEntry r##"fn build_tweet_entry(post: &ScoredPost, tweet_id: u64, position: i64) -> EntryWithItemIds {
    let source_tweet_id = nonzero(post.retweeted_tweet_id);
    let source_author_id = Some(nonzero(post.retweeted_user_id).unwrap_or(post.author_id as i64));
    let in_reply_to_tweet_id = nonzero(post.in_reply_to_tweet_id);
    let prediction_request_id = nonzero(post.prediction_request_id);

    let served_type_name = upper_snake_to_pascal(
        ServedType::try_from(post.served_type)
            .unwrap_or(ServedType::Undefined)
            .as_str_name(),
    );

    let tweet_score = TweetScore::TweetScoreV1(TweetScoreV1 {
        score: OrderedFloat::from(post.score as f64),
        served_type: Some(served_type_name),
        debug_info: None,
        prediction_request_id,
        topics: None,
        tags: None,
        predicted_scores: None,
    });

    EntryWithItemIds {
        entity_type: EntityIdType::TWEET,
        sort_index: Some(position),
        size: None,
        item_ids: Some(vec![ItemIds {
            tweet_id: Some(tweet_id as i64),
            source_tweet_id,
            quote_tweet_id: None,
            source_author_id,
            quote_author_id: None,
            in_reply_to_tweet_id,
            in_reply_to_author_id: None,
            article_id: None,
            tweet_score: Some(tweet_score),
            entry_id_to_replace: None,
            user_id: None,
            impression_id: None,
        }]),
    }
}"##

-- home-mixer/params/param.rs
rust_items declarations r##"param!(
    ExcludeServedTweetIdsDuration,
    u32,
    "rust_home_mixer_exclude_served_tweet_ids_duration_minutes",
    10
);
param!(
    ExcludeServedTweetIdsNumber,
    usize,
    "rust_home_mixer_exclude_served_tweet_ids_number",
    100
);
param!(
    EnableCrossPlatformServedIds,
    bool,
    "rust_home_mixer_enable_cross_platform_served_ids",
    false
);
param!(
    EnableUrtMigrationComponents,
    bool,
    "rust_home_mixer_enable_urt_migration_components",
    true
);
param!(
    EnableServedFilterAllRequests,
    bool,
    "rust_home_mixer_enable_served_filter_all_requests",
    true
);
param!(
    WhoToFollowFatigueHours,
    u32,
    "rust_home_mixer_who_to_follow_fatigue_hours",
    30
);
param!(
    FeedSurveyFatigueMinutes,
    u32,
    "rust_home_mixer_feed_survey_fatigue_minutes",
    1440
);
param!(
    VideoCarouselFatigueMinutes,
    u32,
    "rust_home_mixer_video_carousel_fatigue_minutes",
    60
);"##

end HistoryProof.Src
