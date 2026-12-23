import Bridge.Syntax
import ScoringInputProof.Reader

/-!
The Rust of the home mixer's own value scorer, and of the request that it sends to the ranker.

Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses
it in Lean, and proves that the parser gives that syntax tree. `checks/LocalValue.py` compares the text with upstream.
`read_item` has the grammar of `rust_item` without its checks. `requestCandidate` alone needs it, for one name:
see `only_a_name` in `LocalValueProof/Request.lean`. `Bridge.eval` runs all of them.
-/
namespace LocalValueProof.Src
set_option maxRecDepth 100000

-- home-mixer/scorers/value_model.rs
rust_item weightsFor r##"pub(crate) fn weights_for(query: &ScoredPostsQuery) -> ValueModelWeights {
    let params = &query.params;
    let mut weights = ValueModelWeights {
        favorite: params.get(FavoriteWeight),
        reply: params.get(ReplyWeight),
        retweet: params.get(RetweetWeight),
        photo_expand: params.get(PhotoExpandWeight),
        video_open: params.get(VideoOpenWeight),
        click: params.get(ClickWeight),
        open_link: params.get(OpenLinkWeight),
        profile_click: params.get(ProfileClickWeight),
        vqv: params.get(VqvWeight),
        share: params.get(ShareWeight),
        share_via_dm: params.get(ShareViaDmWeight),
        share_via_copy_link: params.get(ShareViaCopyLinkWeight),
        dwell: params.get(DwellWeight),
        quote: params.get(QuoteWeight),
        quoted_click: params.get(QuotedClickWeight),
        quoted_vqv: params.get(QuotedVqvWeight),
        follow_author: params.get(FollowAuthorWeight),
        post_unexplored: params.get(PostUnexploredWeight),
        post_unexplored_include_out_of_network: false,
        post_video: params.get(PostVideoWeight),
        grok_analyze: params.get(GrokAnalyzeWeight),
        completion: params.get(CompletionWeight),
        completion_min_video_duration_ms: params.get(CompletionMinVideoDurationMs),
        not_interested: params.get(NotInterestedWeight),
        block_author: params.get(BlockAuthorWeight),
        mute_author: params.get(MuteAuthorWeight),
        report: params.get(ReportWeight),
        not_dwelled: params.get(NotDwelledWeight),
        cont_dwell_time: params.get(ContDwellTimeWeight),
        cont_click_dwell_time: params.get(ContClickDwellTimeWeight),
        video_continuation: 0.0,
        user_video_continuation: 0.0,
        profile_visit_secs: 0.0,
        future_time_5m: 0.0,
        min_video_duration_ms: params.get(MinVideoDurationMs),
        enable_quoted_vqv_duration_check: params.get(EnableQuotedVqvDurationCheck),
        bidirectional_follow_reply_weight_boost: params.get(BidirectionalFollowReplyWeightBoost),
        bidirectional_follow_dwell_weight_boost: params.get(BidirectionalFollowDwellWeightBoost),
        enable_author_diversity: false,
        author_diversity_decay: 1.0,
        author_diversity_floor: 1.0,
        oon_rescore_in_network_replies_retweets: false,
        multiplier_pre_offset: false,
        ..Default::default()
    };
    weights.set_multiplicative(
        &params.get(ValueModelMode),
        params.get(NotDwelledPowerExponent),
        params.get(NotDwelledPowerOffset),
        params.get(MultiplicativeVmEngageBias),
    );
    weights
}"##

-- home-mixer/scorers/value_model.rs
rust_item scoringInputs r##"pub(crate) fn scoring_inputs(
    query: &ScoredPostsQuery,
    weights: &ValueModelWeights,
    candidate: &PostCandidate,
) -> CandidateScoringInputs {
    CandidateScoringInputs {
        phoenix_scores: shared_phoenix_scores(&candidate.phoenix_scores),
        author_id: candidate.author_id,
        in_network: candidate.in_network,
        is_reply: candidate.in_reply_to_tweet_id.is_some(),
        is_retweet: candidate.retweeted_tweet_id.is_some(),
        is_mutual_follow_author: candidate.is_mutual_follow_author == Some(true),
        vqv_eligible: vqv_eligible(query, candidate, weights.min_video_duration_ms),
        quoted_vqv_eligible: quoted_vqv_eligible(
            candidate,
            weights.min_video_duration_ms,
            weights.enable_quoted_vqv_duration_check,
        ),
        min_video_duration_ms: candidate.min_video_duration_ms,
        cold_start_lift_to_rank: candidate.cold_start_lift_to_rank,
        weighted_score: None,
        author_exploration_bonus: 0.0,
        user_video_continuation_secs: None,
        future_time_5m_centered_secs: None,
    }
}"##

-- home-mixer/scorers/value_model.rs
rust_item weightedScore r##"pub(crate) fn weighted_score(
    query: &ScoredPostsQuery,
    weights: &ValueModelWeights,
    candidate: &PostCandidate,
) -> f64 {
    fuse_heads(weights, &scoring_inputs(query, weights, candidate))
}"##

-- home-mixer/scorers/value_model.rs
rust_item sharedScores r##"fn shared_phoenix_scores(s: &PhoenixScores) -> xai_value_model::PhoenixScores {
    xai_value_model::PhoenixScores {
        favorite_score: s.favorite_score,
        reply_score: s.reply_score,
        retweet_score: s.retweet_score,
        photo_expand_score: s.photo_expand_score,
        video_open_score: s.video_open_score,
        click_score: s.click_score,
        open_link_score: s.open_link_score,
        profile_click_score: s.profile_click_score,
        vqv_score: s.vqv_score,
        share_score: s.share_score,
        share_via_dm_score: s.share_via_dm_score,
        share_via_copy_link_score: s.share_via_copy_link_score,
        dwell_score: s.dwell_score,
        quote_score: s.quote_score,
        quoted_click_score: s.quoted_click_score,
        quoted_vqv_score: s.quoted_vqv_score,
        follow_author_score: s.follow_author_score,
        not_interested_score: s.not_interested_score,
        block_author_score: s.block_author_score,
        mute_author_score: s.mute_author_score,
        report_score: s.report_score,
        not_dwelled_score: s.not_dwelled_score,
        post_unexplored_score: s.post_unexplored_score,
        post_video_score: s.post_video_score,
        grok_analyze_score: s.grok_analyze_score,
        completion_score: s.completion_score,
        dwell_time: s.dwell_time,
        click_dwell_time: s.click_dwell_time,
        home_video_continuation_secs: s.home_video_continuation_secs,
        home_profile_visit_secs: s.home_profile_visit_secs,
        home_future_time_5m_secs: s.home_future_time_5m_secs,
    }
}"##

-- home-mixer/util/candidates_util.rs
rust_item maxFollowers r##"const MAX_FOLLOWERS_THRESHOLD: i64 = 10_000;"##

-- home-mixer/util/candidates_util.rs
rust_item vqvEligible r##"pub fn vqv_eligible(
    query: &ScoredPostsQuery,
    candidate: &PostCandidate,
    min_video_duration_ms: i32,
) -> bool {
    let exceeds_followers = query
        .user_features
        .follower_count
        .map(|count| count >= MAX_FOLLOWERS_THRESHOLD)
        .unwrap_or(false);

    !exceeds_followers
        && candidate
            .min_video_duration_ms
            .is_some_and(|ms| ms > min_video_duration_ms)
}"##

-- home-mixer/util/candidates_util.rs
rust_item quotedVqvEligible r##"pub fn quoted_vqv_eligible(
    candidate: &PostCandidate,
    min_video_duration_ms: i32,
    enable_duration_check: bool,
) -> bool {
    !enable_duration_check
        || candidate
            .quoted_video_duration_ms
            .is_some_and(|ms| ms > min_video_duration_ms)
}"##

-- home-mixer/scorers/vm_ranker_request.rs
read_item requestCandidate r##"    fn candidate(
        &self,
        c: &PostCandidate,
        local: &PostCandidate,
        topics: Option<&PostTopics>,
        labels: PostLabels,
    ) -> pb::RankCandidate {
        let mut out = pb::RankCandidate {
            tweet_id: c.tweet_id,
            author_id: c.author_id,
            retweeted_tweet_id: c.retweeted_tweet_id.unwrap_or(0),
            score: local.score,
            in_network: c.in_network.unwrap_or(false),
            is_retweet: c.retweeted_tweet_id.is_some(),
            is_reply: c.in_reply_to_tweet_id.is_some(),
            is_mutual_follow_author: c.is_mutual_follow_author == Some(true),
            cold_start_lift_to_rank: local.cold_start_lift_to_rank,
            min_video_duration_ms: c.min_video_duration_ms,
            phoenix_scores: Some(phoenix_scores_proto(&c.phoenix_scores)),
            weighted_score: if self.omit_cached_weighted_score {
                None
            } else {
                c.weighted_score
            },
            semantic_ids: c.semantic_ids.clone().unwrap_or_default(),
            ..Default::default()
        };
        if self.engagement_counts {
            out.fav_count = c.fav_count;
            out.repost_count = c.repost_count;
        }
        let content_dedup =
            self.content_dedup_inputs && (c.quoted_tweet_id.is_some() || c.content_media.is_some());
        if self.debias || self.pacing || topics.is_some() || labels.any() || content_dedup {
            out.experiment_payload = candidate_payload(
                c,
                self.debias,
                self.pacing,
                self.content_dedup_inputs,
                topics,
                labels,
            )
            .into();
        }
        out
    }"##

-- home-mixer/scorers/vm_ranker_request.rs
rust_item requestScores r##"fn phoenix_scores_proto(s: &PhoenixScores) -> pb::PhoenixScores {
    pb::PhoenixScores {
        favorite_score: s.favorite_score,
        reply_score: s.reply_score,
        retweet_score: s.retweet_score,
        photo_expand_score: s.photo_expand_score,
        click_score: s.click_score,
        profile_click_score: s.profile_click_score,
        vqv_score: s.vqv_score,
        share_score: s.share_score,
        share_via_dm_score: s.share_via_dm_score,
        share_via_copy_link_score: s.share_via_copy_link_score,
        dwell_score: s.dwell_score,
        quote_score: s.quote_score,
        quoted_click_score: s.quoted_click_score,
        follow_author_score: s.follow_author_score,
        not_interested_score: s.not_interested_score,
        block_author_score: s.block_author_score,
        mute_author_score: s.mute_author_score,
        report_score: s.report_score,
        dwell_time: s.dwell_time,
        click_dwell_time: s.click_dwell_time,
        not_dwelled_score: s.not_dwelled_score,
        video_open_score: s.video_open_score,
        open_link_score: s.open_link_score,
        quoted_vqv_score: s.quoted_vqv_score,
        post_unexplored_score: s.post_unexplored_score,
        post_video_score: s.post_video_score,
        grok_analyze_score: s.grok_analyze_score,
        completion_score: s.completion_score,
        home_video_continuation_secs: s.home_video_continuation_secs,
        home_profile_visit_secs: s.home_profile_visit_secs,
        continuous_values: s.continuous_values.clone(),
        home_future_time_5m_secs: s.home_future_time_5m_secs,
    }
}"##

end LocalValueProof.Src
