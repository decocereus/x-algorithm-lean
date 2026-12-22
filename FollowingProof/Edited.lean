import FollowingProof.Source

/-!
Texts that upstream does not have, each with one change. `FollowingProof.Changed` shows that each change is noticed. `checks/FollowingPath.py` makes them again
from the upstream text.
-/
namespace FollowingProof.Edited

-- A page is truncated only above the limit.
server_item strictly r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() > FOLLOWING_POST_FETCH_SIZE;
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

-- ID 0 counts.
server_item withZero r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() >= FOLLOWING_POST_FETCH_SIZE;
        let bottom_tweet_id = result
            .selected_candidates
            .iter()
            .map(|c| c.tweet_id)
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

-- The highest ID instead of the lowest.
server_item topId r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() >= FOLLOWING_POST_FETCH_SIZE;
        let bottom_tweet_id = result
            .selected_candidates
            .iter()
            .map(|c| c.tweet_id)
            .filter(|&id| id > 0)
            .max();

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

-- The ID comes from all fetched posts, not from those that the filters kept.
server_item fetchedIds r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() >= FOLLOWING_POST_FETCH_SIZE;
        let bottom_tweet_id = result
            .retrieved_candidates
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

-- No write to the cell.
server_item noPage r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let result = self.pipeline.execute(query.clone()).await;
        let response_truncated = result.retrieved_candidates.len() >= FOLLOWING_POST_FETCH_SIZE;
        let bottom_tweet_id = result
            .selected_candidates
            .iter()
            .map(|c| c.tweet_id)
            .filter(|&id| id > 0)
            .min();

        Ok(result
            .selected_candidates
            .into_iter()
            .map(|c| FeedItem {
                position: 0,
                item: Some(feed_item::Item::Post(post_candidate_to_scored_post(&c))),
            })
            .collect())
    }"##

-- The items come from all fetched posts.
server_item allPosts r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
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
            .retrieved_candidates
            .into_iter()
            .map(|c| FeedItem {
                position: 0,
                item: Some(feed_item::Item::Post(post_candidate_to_scored_post(&c))),
            })
            .collect())
    }"##

-- On for an ads-only timeline too.
server_item noGuard r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        !query.user_features.followed_user_ids.is_empty()
    }"##

-- The score is that of another field.
server_item otherScore r##"fn post_candidate_to_scored_post(candidate: &PostCandidate) -> ScoredPost {
    ScoredPost {
        tweet_id: candidate.tweet_id,
        author_id: candidate.author_id,
        retweeted_tweet_id: candidate.retweeted_tweet_id.unwrap_or(0),
        retweeted_user_id: candidate.retweeted_user_id.unwrap_or(0),
        in_reply_to_tweet_id: candidate.in_reply_to_tweet_id.unwrap_or(0),
        score: candidate.sfa_score.unwrap_or(0.0) as f32,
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

end FollowingProof.Edited
