import ServerProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/FollowingPath.py`
compares it with upstream byte for byte.
-/
namespace FollowingProof.Src

-- home-mixer/sources/reverse_chron_posts_source.rs
server_item enable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.followed_user_ids.is_empty() && !query.is_ads_only_timeline()
    }"##

server_item source r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() >= FOLLOWING_POST_FETCH_SIZE;
        let bottom_tweet_id = result
            .selected_candidates
            .iter()
            .map(|c| c.tweet_id)
            .filter(|&id| id > 0)
            .min();

        let _ = query
            .following_pagination_meta
            .set(FollowingPaginationMeta {
                response_truncated,
                bottom_tweet_id,
            });

        Ok(result
            .selected_candidates
            .into_iter()
            .map(|c| FeedItem {
                position: 0,
                item: Some(feed_item::Item::Post(post_candidate_to_scored_post(&c))),
            })
            .collect())
    }"##

server_item toScoredPost r##"fn post_candidate_to_scored_post(candidate: &PostCandidate) -> ScoredPost {
    ScoredPost {
        tweet_id: candidate.tweet_id,
        author_id: candidate.author_id,
        retweeted_tweet_id: candidate.retweeted_tweet_id.unwrap_or(0),
        retweeted_user_id: candidate.retweeted_user_id.unwrap_or(0),
        in_reply_to_tweet_id: candidate.in_reply_to_tweet_id.unwrap_or(0),
        score: candidate.score.unwrap_or(0.0) as f32,
        in_network: candidate.in_network.unwrap_or(false),
        served_type: candidate.served_type.map(|t| t as i32).unwrap_or_default(),
        last_scored_timestamp_ms: candidate.last_scored_at_ms.unwrap_or(0),
        prediction_request_id: candidate.prediction_request_id.unwrap_or(0),
        ancestors: candidate.ancestors.clone(),
        tombstone_ancestor_ids: candidate.tombstone_ancestor_ids.clone(),
        ancestor_users: candidate.ancestor_users.clone(),
        quoted_user_id: candidate.quoted_user_id.unwrap_or(0),
        screen_names: candidate.get_screen_names(),
        visibility_reason: candidate.visibility_reason.clone().map(|r| r.into()),
        tweet_type_metrics: Bytes::from(candidate.tweet_type_metrics.clone().unwrap_or_default()),
        following_replied_user_ids: candidate.following_replied_user_ids.clone(),
        brand_safety_verdict: candidate
            .brand_safety_verdict
            .unwrap_or(BrandSafetyVerdict::MediumRisk) as i32,
        sfa_score: candidate.sfa_score,
        safety_label_types: candidate
            .safety_labels
            .iter()
            .filter_map(|l| safety_label_to_proto(l.label_type))
            .collect(),
        tweet_text: candidate.tweet_text.clone(),
        ..Default::default()
    }
}"##

-- home-mixer/models/query.rs
server_item isAdsOnly r##"    pub fn is_ads_only_timeline(&self) -> bool {
        self.params.get(EnableAdsOnlyTimeline)
            && self
                .params
                .get(AdsOnlyTimelineViewerIds)
                .contains(&self.user_id)
    }"##

-- home-mixer/models/candidate.rs
server_item screenNames r##"    fn get_screen_names(&self) -> HashMap<u64, String> {
        let mut screen_names = HashMap::<u64, String>::new();
        if let Some(author_screen_name) = self.author_screen_name.clone() {
            screen_names.insert(self.author_id, author_screen_name);
        }
        if let (Some(retweeted_screen_name), Some(retweeted_user_id)) =
            (self.retweeted_screen_name.clone(), self.retweeted_user_id)
        {
            screen_names.insert(retweeted_user_id, retweeted_screen_name);
        }
        screen_names
    }"##

-- home-mixer/sources/following_night_owl_source.rs
server_item nightOwlEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.followed_user_ids.is_empty()
    }"##

-- home-mixer/params/config.rs
server_item maxResultSize r##"pub const FOLLOWING_MAX_RESULT_SIZE: usize = 110;"##

server_item adsTopK r##"pub const FOLLOWING_ADS_TOP_K: usize = 9;"##

server_item postFetchSize r##"pub const FOLLOWING_POST_FETCH_SIZE: usize = FOLLOWING_MAX_RESULT_SIZE - FOLLOWING_ADS_TOP_K;"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
server_item historyEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUrtMigrationComponents)
    }"##

server_item historyUpdate r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.served_history = hydrated.served_history;
        query.served_ids = hydrated.served_ids;
        query.who_to_follow_eligible = hydrated.who_to_follow_eligible;
        query.feed_survey_eligible = hydrated.feed_survey_eligible;
        query.video_carousel_eligible = hydrated.video_carousel_eligible;
    }"##

-- home-mixer/query_hydrators/past_request_timestamps_query_hydrator.rs
server_item timestampsEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableUrtMigrationComponents)
    }"##

server_item timestampsUpdate r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.non_polling_timestamps = hydrated.non_polling_timestamps;
    }"##

-- home-mixer/query_hydrators/followed_user_ids_query_hydrator.rs
server_item followedEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.user_features.followed_user_ids.is_empty()
    }"##

server_item followedUpdate r##"    fn update(&self, query: &mut ScoredPostsQuery, hydrated: ScoredPostsQuery) {
        query.user_features.followed_user_ids = hydrated.user_features.followed_user_ids;
        query.followed_user_ids_hydrated = hydrated.followed_user_ids_hydrated;
    }"##

end FollowingProof.Src
