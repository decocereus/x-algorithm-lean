import HydrationProof.Syntax
import HydrationProof.Fields

/-!
The exact text of every `apply`, `update` and `merge` of the published candidate hydrators, at
xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. `checks/Hydration.py` compares each with upstream and
looks for hydrators that are missing here.

`rust_item` uses the audited `Bridge.parseItem`. Two functions need `HydrationProof.readItem`: one has a type
`f32`, the other binds a closure.
-/
namespace HydrationProof.Published
open Bridge HydrationProof

-- `update` in home-mixer/candidate_hydrators/ads_brand_safety_vf_hydrator.rs
rust_item adsBrandSafetyVfUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.brand_safety_verdict = hydrated.brand_safety_verdict;
        candidate.sfa_score = hydrated.sfa_score;
        candidate.safety_labels = hydrated.safety_labels;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/ai_trend_feedback_context_hydrator.rs
rust_item aiTrendFeedbackContextApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        mut trends: HashMap<usize, (String, String)>,
    ) {
        for (i, candidate) in candidates.iter_mut().enumerate() {
            let (name, trend_id) = trends
                .remove(&i)
                .map_or((None, None), |(name, id)| (Some(name), Some(id)));
            candidate.ai_trend_name = name;
            candidate.ai_trend_id = trend_id;
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/ai_trend_feedback_context_hydrator.rs
rust_item aiTrendFeedbackContextMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.ai_trend_name = hydrated.ai_trend_name;
        candidate.ai_trend_id = hydrated.ai_trend_id;
    }
"##

-- `update` in home-mixer/candidate_hydrators/ancestor_video_hydrator.rs
rust_item ancestorVideoUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.ancestor_has_video = hydrated.ancestor_has_video;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/author_engagement_counts_hydrator.rs
rust_item authorEngagementCountsApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        fetched: Self::Fetched,
    ) {
        for (candidate, counts) in candidates.iter_mut().zip(fetched) {
            if counts.is_some() {
                candidate.author_engagement_counts = counts;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/author_engagement_counts_hydrator.rs
rust_item authorEngagementCountsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.author_engagement_counts = hydrated.author_engagement_counts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/bidirectional_follow_hydrator.rs
rust_item bidirectionalFollowApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        flags: Vec<FollowFlags>,
    ) {
        for (candidate, flags) in candidates.iter_mut().zip(flags) {
            candidate.is_mutual_follow_author = Some(flags.is_mutual_follow_author);
            candidate.author_follows_viewer = flags.author_follows_viewer;
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/bidirectional_follow_hydrator.rs
rust_item bidirectionalFollowMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.is_mutual_follow_author = hydrated.is_mutual_follow_author;
        candidate.author_follows_viewer = hydrated.author_follows_viewer;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/blocked_by_hydrator.rs
rust_item blockedByApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        author_blocks_viewer: Vec<bool>,
    ) {
        for (candidate, blocks) in candidates.iter_mut().zip(author_blocks_viewer) {
            candidate.author_blocks_viewer = Some(blocks);
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/blocked_by_hydrator.rs
rust_item blockedByMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.author_blocks_viewer = hydrated.author_blocks_viewer;
    }
"##

-- `update` in home-mixer/candidate_hydrators/broadcast_liveness_hydrator.rs
rust_item broadcastLivenessUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.broadcast_is_live = hydrated.broadcast_is_live;
    }
"##

-- `update` in home-mixer/candidate_hydrators/conversation_gap_ancestor_hydrator.rs
rust_item conversationGapAncestorUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.ancestors = hydrated.ancestors;
        candidate.tombstone_ancestor_ids = hydrated.tombstone_ancestor_ids;
        candidate.ancestor_texts = hydrated.ancestor_texts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs
rust_item coreDataApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<CoreDataCacheValue>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            let Some(value) = value else {
                continue;
            };
            if candidate.author_id == 0 && value.author_id != 0 {
                candidate.author_id = value.author_id;
            }
            candidate.retweeted_user_id = value.retweeted_user_id;
            candidate.retweeted_tweet_id = value.retweeted_tweet_id;
            candidate.in_reply_to_tweet_id = value.in_reply_to_tweet_id;
            candidate.ancestor_users = value.ancestor_users;
            candidate.tweet_text = value.tweet_text;
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs
rust_item coreDataMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        if candidate.author_id == 0 && hydrated.author_id != 0 {
            candidate.author_id = hydrated.author_id;
        }
        candidate.retweeted_user_id = hydrated.retweeted_user_id;
        candidate.retweeted_tweet_id = hydrated.retweeted_tweet_id;
        candidate.in_reply_to_tweet_id = hydrated.in_reply_to_tweet_id;
        candidate.ancestor_users = hydrated.ancestor_users;
        candidate.tweet_text = hydrated.tweet_text;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/engagement_counts_hydrator.rs
rust_item engagementCountsApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<CachedCounts>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.fav_count = value.fav_count;
                candidate.reply_count = value.reply_count;
                candidate.repost_count = value.repost_count;
                candidate.quote_count = value.quote_count;
                candidate.view_count = value.view_count;
                candidate.view_count_on_home = value.view_count_on_home;
                candidate.bookmark_count = value.bookmark_count;
                candidate.post_engagement_counts = value.extended;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/engagement_counts_hydrator.rs
rust_item engagementCountsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.fav_count = hydrated.fav_count;
        candidate.reply_count = hydrated.reply_count;
        candidate.repost_count = hydrated.repost_count;
        candidate.quote_count = hydrated.quote_count;
        candidate.view_count = hydrated.view_count;
        candidate.view_count_on_home = hydrated.view_count_on_home;
        candidate.bookmark_count = hydrated.bookmark_count;
        candidate.post_engagement_counts = hydrated.post_engagement_counts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/filtered_topics_hydrator.rs
read_item filteredTopicsApply r##"    fn apply(
        &self,
        query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Topics>>,
    ) {
        let experiment = experiment(query);
        let need_unfiltered = experiment != TopicFilteringExperiment::Unfiltered;
        for (candidate, topics) in candidates.iter_mut().zip(values) {
            let Some(topics) = topics else {
                continue;
            };
            let topic_ids = |experiment| {
                topics
                    .as_ref()
                    .and_then(|topics| topics.topic_ids_for_experiment(experiment).cloned())
            };
            candidate.filtered_topic_ids = topic_ids(experiment);
            candidate.unfiltered_topic_ids = if need_unfiltered {
                topic_ids(TopicFilteringExperiment::Unfiltered)
            } else {
                None
            };
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/filtered_topics_hydrator.rs
rust_item filteredTopicsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.filtered_topic_ids = hydrated.filtered_topic_ids;
        candidate.unfiltered_topic_ids = hydrated.unfiltered_topic_ids;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/following_blocked_by_hydrator.rs
rust_item followingBlockedByApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        blocks_viewer: Vec<BlocksViewer>,
    ) {
        for (candidate, blocks) in candidates.iter_mut().zip(blocks_viewer) {
            candidate.author_blocks_viewer = Some(blocks.author);
            if blocks.quoted_author.is_some() {
                candidate.quoted_author_blocks_viewer = blocks.quoted_author;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/following_blocked_by_hydrator.rs
rust_item followingBlockedByMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.author_blocks_viewer = hydrated.author_blocks_viewer;
        if hydrated.quoted_author_blocks_viewer.is_some() {
            candidate.quoted_author_blocks_viewer = hydrated.quoted_author_blocks_viewer;
        }
    }
"##

-- `update` in home-mixer/candidate_hydrators/following_replied_users_hydrator.rs
rust_item followingRepliedUsersUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.following_replied_user_ids = hydrated.following_replied_user_ids;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/gizmoduck_hydrator.rs
rust_item gizmoduckApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<GizmoduckCacheValue>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.author_followers_count = value.author_followers_count;
                candidate.author_screen_name = value.author_screen_name;
                candidate.retweeted_screen_name = value.retweeted_screen_name;
                candidate.nsfw_author = value.nsfw_author;
                candidate.nsfw_author_ads = value.nsfw_author_ads;
                candidate.nsfw_author_phoenix = value.nsfw_author_phoenix;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/gizmoduck_hydrator.rs
rust_item gizmoduckMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.author_followers_count = hydrated.author_followers_count;
        candidate.author_screen_name = hydrated.author_screen_name;
        candidate.retweeted_screen_name = hydrated.retweeted_screen_name;
        candidate.nsfw_author = hydrated.nsfw_author;
        candidate.nsfw_author_ads = hydrated.nsfw_author_ads;
        candidate.nsfw_author_phoenix = hydrated.nsfw_author_phoenix;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/immersive_author_engagement_counts_hydrator.rs
rust_item immersiveAuthorEngagementCountsApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        fetched: Self::Fetched,
    ) {
        for (candidate, counts) in candidates.iter_mut().zip(fetched) {
            if let Some(counts) = counts {
                candidate.immersive_author_engagement_counts = counts;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/immersive_author_engagement_counts_hydrator.rs
rust_item immersiveAuthorEngagementCountsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.immersive_author_engagement_counts = hydrated.immersive_author_engagement_counts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/immersive_post_engagement_counts_hydrator.rs
rust_item immersivePostEngagementCountsApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        fetched: Self::Fetched,
    ) {
        for (candidate, counts) in candidates.iter_mut().zip(fetched) {
            if let Some(counts) = counts {
                candidate.immersive_post_counts = counts;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/immersive_post_engagement_counts_hydrator.rs
rust_item immersivePostEngagementCountsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.immersive_post_counts = hydrated.immersive_post_counts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs
rust_item inNetworkApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        in_network: Vec<bool>,
    ) {
        for (candidate, in_network) in candidates.iter_mut().zip(in_network) {
            candidate.in_network = Some(in_network);
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs
rust_item inNetworkMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.in_network = hydrated.in_network;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/language_code_hydrator.rs
rust_item languageCodeApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Option<String>>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.language_code = value;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/language_code_hydrator.rs
rust_item languageCodeMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.language_code = hydrated.language_code;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/media_info_hydrator.rs
rust_item mediaInfoApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<MediaInfoCacheValue>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.has_media = value.has_media;
                candidate.has_photo = value.has_photo;
                candidate.has_video = value.has_video;
                candidate.media_count = value.media_count;
                candidate.min_video_duration_ms = value.min_video_duration_ms;
                candidate.max_video_duration_ms = value.max_video_duration_ms;
                candidate.content_media = value.content_media;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/media_info_hydrator.rs
rust_item mediaInfoMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.has_media = hydrated.has_media;
        candidate.has_photo = hydrated.has_photo;
        candidate.has_video = hydrated.has_video;
        candidate.media_count = hydrated.media_count;
        candidate.min_video_duration_ms = hydrated.min_video_duration_ms;
        candidate.max_video_duration_ms = hydrated.max_video_duration_ms;
        candidate.content_media = hydrated.content_media;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/mutual_follow_jaccard_hydrator.rs
rust_item mutualFollowJaccardApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        jaccards: Vec<Option<Option<f64>>>,
    ) {
        for (candidate, jaccard) in candidates.iter_mut().zip(jaccards) {
            if let Some(jaccard) = jaccard {
                candidate.mutual_follow_jaccard = jaccard;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/mutual_follow_jaccard_hydrator.rs
rust_item mutualFollowJaccardMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.mutual_follow_jaccard = hydrated.mutual_follow_jaccard;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs
rust_item phoenixReplyAncestorsApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        reply_ancestors: Vec<Option<ReplyAncestors>>,
    ) {
        for (candidate, reply_ancestors) in candidates.iter_mut().zip(reply_ancestors) {
            if let Some(reply_ancestors) = reply_ancestors {
                candidate.ancestors = reply_ancestors.ancestors;
                candidate.ancestor_users = reply_ancestors.ancestor_users;
                candidate.conversation_id = reply_ancestors.conversation_id;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs
rust_item phoenixReplyAncestorsMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        if !hydrated.ancestors.is_empty() {
            candidate.ancestors = hydrated.ancestors;
            candidate.ancestor_users = hydrated.ancestor_users;
            candidate.conversation_id = hydrated.conversation_id;
        }
    }
"##

-- `apply` in home-mixer/candidate_hydrators/post_engagers_hydrator.rs
rust_item postEngagersApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Option<Arc<PostEngagers>>>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.post_engagers = value;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/post_engagers_hydrator.rs
rust_item postEngagersMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.post_engagers = hydrated.post_engagers;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/quote_hydrator.rs
rust_item quoteApply r##"    fn apply(&self, query: &ScoredPostsQuery, candidates: &mut [PostCandidate], fetched: Quotes) {
        let check_quoted_duration = query.params.get(EnableQuotedVqvDurationCheck);
        for (candidate, quote) in candidates.iter_mut().zip(fetched.quotes) {
            let content = quote.tweet_id.and_then(|id| fetched.content.get(&id));
            let media = content.and_then(|content| content.media.as_ref());
            candidate.quoted_tweet_id = quote.tweet_id;
            candidate.quoted_user_id = quote.user_id;
            candidate.quoted_author_blocks_viewer = Some(quote.author_blocks_viewer);
            candidate.quoted_video_duration_ms = media
                .filter(|_| check_quoted_duration)
                .and_then(|media| media.min_video_duration_ms);
            candidate.quoted_tweet_text = content.and_then(|content| content.text.clone());
            candidate.quoted_has_media = media.map(|media| media.has_media);
            candidate.quoted_has_photo = media.map(|media| media.has_photo);
            candidate.quoted_has_video = media.map(|media| media.has_video);
            candidate.quoted_media_count = media.map(|media| media.media_count);
            candidate.quoted_max_video_duration_ms =
                media.and_then(|media| media.max_video_duration_ms);
            candidate.quoted_content_media = media.and_then(|media| media.content_media.clone());
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/quote_hydrator.rs
rust_item quoteMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.quoted_tweet_id = hydrated.quoted_tweet_id;
        candidate.quoted_user_id = hydrated.quoted_user_id;
        candidate.quoted_author_blocks_viewer = hydrated.quoted_author_blocks_viewer;
        candidate.quoted_video_duration_ms = hydrated.quoted_video_duration_ms;
        candidate.quoted_tweet_text = hydrated.quoted_tweet_text;
        candidate.quoted_has_media = hydrated.quoted_has_media;
        candidate.quoted_has_photo = hydrated.quoted_has_photo;
        candidate.quoted_has_video = hydrated.quoted_has_video;
        candidate.quoted_media_count = hydrated.quoted_media_count;
        candidate.quoted_max_video_duration_ms = hydrated.quoted_max_video_duration_ms;
        candidate.quoted_content_media = hydrated.quoted_content_media;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/quoted_post_text_hydrator.rs
rust_item quotedPostTextApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        quoted_texts: Vec<Option<String>>,
    ) {
        for (candidate, quoted_text) in candidates.iter_mut().zip(quoted_texts) {
            candidate.quoted_tweet_text = quoted_text;
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/quoted_post_text_hydrator.rs
rust_item quotedPostTextMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.quoted_tweet_text = hydrated.quoted_tweet_text;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/semantic_id_hydrator.rs
rust_item semanticIdApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Vec<i32>>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.semantic_ids = Some(value);
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/semantic_id_hydrator.rs
rust_item semanticIdMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.semantic_ids = hydrated.semantic_ids;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/soft_nsfw_label_hydrator.rs
rust_item softNsfwLabelApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        soft_nsfw: Vec<Option<bool>>,
    ) {
        for (candidate, soft_nsfw) in candidates.iter_mut().zip(soft_nsfw) {
            if soft_nsfw.is_some() {
                candidate.soft_nsfw = soft_nsfw;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/soft_nsfw_label_hydrator.rs
rust_item softNsfwLabelMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.soft_nsfw = hydrated.soft_nsfw;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/subscription_hydrator.rs
rust_item subscriptionApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<Option<u64>>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.subscription_author_id = value;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/subscription_hydrator.rs
rust_item subscriptionMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.subscription_author_id = hydrated.subscription_author_id;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/topic_feedback_context_hydrator.rs
rust_item topicFeedbackContextApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        mut context: TopicFeedbackContext,
    ) {
        for (i, candidate) in candidates.iter_mut().enumerate() {
            let (topic, topic_id) = context
                .feedback_topics
                .remove(&i)
                .map_or((None, None), |(topic, id)| (Some(topic), Some(id)));
            candidate.topic_feedback_topic = topic;
            candidate.topic_feedback_topic_id = topic_id;
            candidate.grok_topics = context.grok_topics.remove(&i);
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/topic_feedback_context_hydrator.rs
rust_item topicFeedbackContextMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.topic_feedback_topic = hydrated.topic_feedback_topic;
        candidate.topic_feedback_topic_id = hydrated.topic_feedback_topic_id;
        candidate.grok_topics = hydrated.grok_topics;
    }
"##

-- `update` in home-mixer/candidate_hydrators/tweet_type_metrics_hydrator.rs
rust_item tweetTypeMetricsUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.tweet_type_metrics = hydrated.tweet_type_metrics;
    }
"##

-- `update` in home-mixer/candidate_hydrators/vf_candidate_hydrator.rs
rust_item vfUpdate r##"    fn update(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.visibility_action = hydrated.visibility_action;
        candidate.visibility_reason = hydrated.visibility_reason;
        candidate.drop_ancillary_posts = hydrated.drop_ancillary_posts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs
rust_item vfFollowingApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        visibility: Vec<Option<Visibility>>,
    ) {
        for (candidate, visibility) in candidates.iter_mut().zip(visibility) {
            if let Some(visibility) = visibility {
                candidate.visibility_action = visibility.action;
                candidate.visibility_reason = visibility.reason;
                candidate.drop_ancillary_posts = Some(visibility.drop_ancillary_posts);
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/vf_following_candidate_hydrator.rs
rust_item vfFollowingMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.visibility_action = hydrated.visibility_action;
        candidate.visibility_reason = hydrated.visibility_reason;
        candidate.drop_ancillary_posts = hydrated.drop_ancillary_posts;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/video_embedding_hydrator.rs
read_item videoEmbeddingApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        embeddings: Vec<Option<Vec<f32>>>,
    ) {
        for (candidate, embedding) in candidates.iter_mut().zip(embeddings) {
            candidate.video_embedding = embedding;
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/video_embedding_hydrator.rs
rust_item videoEmbeddingMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.video_embedding = hydrated.video_embedding;
    }
"##

-- `apply` in home-mixer/candidate_hydrators/video_media_hydrator.rs
rust_item videoMediaApply r##"    fn apply(
        &self,
        _query: &ScoredPostsQuery,
        candidates: &mut [PostCandidate],
        values: Vec<Option<VideoMedia>>,
    ) {
        for (candidate, value) in candidates.iter_mut().zip(values) {
            if let Some(value) = value {
                candidate.video_aspect_ratio = value.aspect_ratio;
                candidate.video_media_id = value.media_id;
                candidate.video_md5_hashes = value.md5_hashes;
            }
        }
    }
"##

-- `merge` in home-mixer/candidate_hydrators/video_media_hydrator.rs
rust_item videoMediaMerge r##"    fn merge(&self, candidate: &mut PostCandidate, hydrated: PostCandidate) {
        candidate.video_aspect_ratio = hydrated.video_aspect_ratio;
        candidate.video_media_id = hydrated.video_media_id;
        candidate.video_md5_hashes = hydrated.video_md5_hashes;
    }
"##

/-- The `apply` functions that `Bridge.parseItem` reads. -/
def applies : List Rs := [
  aiTrendFeedbackContextApply, authorEngagementCountsApply, bidirectionalFollowApply, blockedByApply,
  coreDataApply, engagementCountsApply, followingBlockedByApply, gizmoduckApply,
  immersiveAuthorEngagementCountsApply, immersivePostEngagementCountsApply, inNetworkApply, languageCodeApply,
  mediaInfoApply, mutualFollowJaccardApply, phoenixReplyAncestorsApply, postEngagersApply, quoteApply,
  quotedPostTextApply, semanticIdApply, softNsfwLabelApply, subscriptionApply, topicFeedbackContextApply,
  vfFollowingApply, videoMediaApply]

/-- The other two. -/
def otherApplies : List Rs := [
  filteredTopicsApply, videoEmbeddingApply]

/-- The `update` functions of the plain hydrators. -/
def updates : List Rs := [
  adsBrandSafetyVfUpdate, ancestorVideoUpdate, broadcastLivenessUpdate, conversationGapAncestorUpdate,
  followingRepliedUsersUpdate, tweetTypeMetricsUpdate, vfUpdate]

/-- The `merge` functions of the two-phase hydrators. -/
def merges : List Rs := [
  aiTrendFeedbackContextMerge, authorEngagementCountsMerge, bidirectionalFollowMerge, blockedByMerge,
  coreDataMerge, engagementCountsMerge, filteredTopicsMerge, followingBlockedByMerge, gizmoduckMerge,
  immersiveAuthorEngagementCountsMerge, immersivePostEngagementCountsMerge, inNetworkMerge, languageCodeMerge,
  mediaInfoMerge, mutualFollowJaccardMerge, phoenixReplyAncestorsMerge, postEngagersMerge, quoteMerge,
  quotedPostTextMerge, semanticIdMerge, softNsfwLabelMerge, subscriptionMerge, topicFeedbackContextMerge,
  vfFollowingMerge, videoEmbeddingMerge, videoMediaMerge]

end HydrationProof.Published
