import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/scored_posts_server.rs
output_item candidatesToScoredPosts r##"fn candidates_to_scored_posts(
    query: &ScoredPostsQuery,
    candidates: &[PostCandidate],
) -> Vec<ScoredPost> {
    candidates
        .iter()
        .map(|candidate| {
            let screen_names = candidate.get_screen_names();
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
                screen_names,
                visibility_reason: candidate.visibility_reason.clone().map(|r| r.into()),
                tweet_type_metrics: Bytes::from(
                    candidate.tweet_type_metrics.clone().unwrap_or_default(),
                ),
                following_replied_user_ids: candidate.following_replied_user_ids.clone(),
                brand_safety_verdict: candidate
                    .brand_safety_verdict
                    .unwrap_or(BrandSafetyVerdict::MediumRisk)
                    as i32,
                sfa_score: candidate.sfa_score,
                safety_label_types: candidate
                    .safety_labels
                    .iter()
                    .filter_map(|l| safety_label_to_proto(l.label_type))
                    .collect(),
                tweet_text: candidate.tweet_text.clone(),
                predicted_dwell_sec: candidate
                    .phoenix_scores
                    .dwell_time
                    .filter(|d| d.is_finite() && *d > 0.0)
                    .map(|d| d as f32),
                topic_feedback_topic: candidate.topic_feedback_topic.clone(),
                topic_feedback_topic_id: candidate.topic_feedback_topic_id.clone(),
                ai_trend_name: candidate.ai_trend_name.clone(),
                ai_trend_id: candidate.ai_trend_id.clone(),
                under_the_hood: under_the_hood::includes_top_heads(query)
                    .then(|| under_the_hood::post_scores(query, candidate)),
                nsfw_author_ads: candidate.nsfw_author_ads.unwrap_or(false),
                supplementary_frame: None,
            }
        })
        .collect()
}"##

-- home-mixer/models/candidate.rs
output_item getScreenNames r##"    fn get_screen_names(&self) -> HashMap<u64, String> {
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

end OutputProof.Src
