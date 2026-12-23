import Bridge.Syntax
import ScoringInputProof.Reader

/-!
The Rust of the request that the home mixer sends to the ranker.

Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses
it in Lean, and proves that the parser gives that syntax tree. `checks/RankRequestPath.py` compares the text with upstream.
`RequestShape::candidate` and `phoenix_scores_proto` are in `LocalValueProof/Source.lean`.
`read_item` has the grammar of `rust_item` without its checks. Two texts here need it: see `Refused` in `RequestPathProof/Small.lean`.
-/
namespace RequestPathProof.Src
set_option maxRecDepth 100000

-- home-mixer/scorers/vm_ranker_request.rs
rust_item modelId r##"const DPP_VALUE_MODEL_ID: &str = "dpp";"##

-- home-mixer/scorers/vm_ranker_request.rs
rust_item fromQuery r##"    pub(crate) fn from_query(query: &ScoredPostsQuery) -> Self {
        let omit_cached_weighted_score = query.params.get(ValueModelMode) == "multiplicative";
        let ranker_reads_heads = !query.reuses_cached_scores()
            || under_the_hood::includes_top_heads(query)
            || omit_cached_weighted_score;
        Self {
            debias: ranker_reads_heads && query.params.get(VMRankerSendDebiasInputs),
            pacing: query.params.get(VMRankerSendPacingInputs),
            history_topics: query.params.get(VMRankerSendHistoryTopics)
                && query.history_topics.is_some(),
            post_topics: query.params.get(VMRankerSendPostTopics) && !query.recent_views.is_empty(),
            dpp_history: query.request_type == RequestType::ForYou
                && query.params.get(VMRankerSendDppHistory),
            omit_cached_weighted_score,
            engagement_ineligible: ranker_reads_heads
                && query.params.get(VMRankerSendEngagementIneligible),
            engagement_counts: query.params.get(VMRankerNegativityDemotionEnabled),
            content_dedup_inputs: query.params.get(VMRankerSendContentDedupInputs),
        }
    }"##

-- home-mixer/scorers/vm_ranker_request.rs
read_item build r##"    pub(crate) fn build(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
        local: &[PostCandidate],
        topics: &[Option<PostTopics>],
        labels: &[PostLabels],
    ) -> pb::RankRequest {
        let proto_candidates = candidates
            .iter()
            .zip(local)
            .enumerate()
            .map(|(i, (c, local))| {
                let labels = PostLabels {
                    negative_sentiment: local.negative_sentiment,
                    video_quality: local.video_quality,
                    ..labels.get(i).copied().unwrap_or_default()
                };
                self.candidate(c, local, topics.get(i).and_then(Option::as_ref), labels)
            })
            .collect();
        let mut request = pb::RankRequest {
            viewer_id: query.user_id,
            request_timestamp_ms: u64::try_from(query.request_time_ms).unwrap_or(0),
            candidates: proto_candidates,
            value_model_id: DPP_VALUE_MODEL_ID.to_string(),
            compute_value_model: true,
            viewer: query.fs_recipient_inputs.as_ref().map(viewer_context_proto),
            topic_request: query.is_topic_request(),
            include_top_heads: under_the_hood::includes_top_heads(query),
            include_all_heads: heads_card::shows_exact(query),
            dpp_history: if self.dpp_history {
                dpp_history(query)
            } else {
                Vec::new()
            },
            request_type: proto_request_type(served_request_type(query)),
            ..Default::default()
        };
        if self.debias || self.history_topics || self.post_topics {
            request.experiment_payload = request_payload(
                query,
                candidates,
                self.debias,
                self.history_topics,
                self.post_topics,
            )
            .into();
        }
        request
    }"##

-- home-mixer/scorers/vm_ranker_request.rs
rust_item viewerContext r##"fn viewer_context_proto(inputs: &FsRecipientInputs) -> pb::ViewerContext {
    pb::ViewerContext {
        user_id: inputs.user_id,
        country_code: inputs.country_code.clone(),
        language_code: inputs.language_code.clone(),
        client_app_id: inputs.client_app_id,
        client_version: inputs.client_version.clone(),
        user_roles: inputs.user_roles.clone(),
        datacenter: inputs.datacenter.clone(),
        has_phone_number: inputs.has_phone_number,
        resurrection_time_ms: inputs.resurrection_time_ms,
        product: inputs.product.clone(),
        now_ms: inputs.now_ms,
        fs_overrides: inputs.fs_overrides.clone(),
    }
}"##

-- home-mixer/scorers/vm_ranker_debias_payload.rs
rust_item candidatePayload r##"pub(crate) fn candidate_payload(
    candidate: &PostCandidate,
    debias: bool,
    pacing: bool,
    content_dedup_inputs: bool,
    topics: Option<&PostTopics>,
    labels: PostLabels,
) -> Vec<u8> {
    let mut payload = CandidatePayload::default();
    if debias {
        payload.content_features =
            Some(content_features_proto(&content_features::build(candidate)));
        payload.quoted_content_features =
            content_features::build_quoted(candidate).map(|f| content_features_proto(&f));
        payload.has_media = Some(candidate.has_media.unwrap_or(false));
    }
    if debias || content_dedup_inputs {
        payload.quoted_tweet_id = candidate.quoted_tweet_id.unwrap_or(0);
    }
    if debias || pacing {
        payload.view_count = candidate.view_count;
        payload.author_followers_count = candidate
            .author_followers_count
            .and_then(|n| u64::try_from(n).ok());
    }
    payload.topics = topics.cloned();
    payload.reply_ineligible = labels.ineligible.reply;
    payload.share_ineligible = labels.ineligible.share;
    payload.click_ineligible = labels.ineligible.click;
    payload.negative_sentiment = labels.negative_sentiment;
    payload.video_third_party_watermark = labels.video_quality.third_party_watermark;
    payload.video_static_or_near_static = labels.video_quality.static_or_near_static;
    payload.video_not_high_res = labels.video_quality.not_high_res;
    if content_dedup_inputs {
        for media in [&candidate.content_media, &candidate.quoted_content_media]
            .into_iter()
            .flatten()
        {
            payload.content_media_ids.extend(&media.media_ids);
            payload
                .content_media_md5s
                .extend(media.md5_hashes.iter().cloned());
            payload
                .content_media_source_post_ids
                .extend(&media.source_post_ids);
        }
    }
    payload.encode_to_vec()
}"##

-- home-mixer/scorers/vm_ranker_engagement_labels.rs
rust_item ineligibleAny r##"    pub(crate) fn any(self) -> bool {
        self.reply || self.share || self.click
    }"##

-- home-mixer/scorers/vm_ranker_engagement_labels.rs
read_item labelsAny r##"    pub(crate) fn any(self) -> bool {
        self.ineligible.any() || self.negative_sentiment || !self.video_quality.is_empty()
    }"##

-- home-mixer/models/candidate.rs
rust_item qualityEmpty r##"    pub fn is_empty(&self) -> bool {
        !(self.third_party_watermark || self.static_or_near_static || self.not_high_res)
    }"##

-- home-mixer/models/candidate.rs
rust_item qualityUnion r##"    pub fn union(self, other: Self) -> Self {
        Self {
            third_party_watermark: self.third_party_watermark || other.third_party_watermark,
            static_or_near_static: self.static_or_near_static || other.static_or_near_static,
            not_high_res: self.not_high_res || other.not_high_res,
        }
    }"##

-- home-mixer/models/query.rs
rust_item reuses r##"    pub fn reuses_cached_scores(&self) -> bool {
        self.has_cached_posts && !self.rescore_cached_posts
    }"##

-- home-mixer/models/query.rs
rust_item isTopic r##"    pub fn is_topic_request(&self) -> bool {
        !self.topic_ids.is_empty()
    }"##

-- home-mixer/util/under_the_hood.rs
rust_item topHeads r##"pub fn includes_top_heads(query: &ScoredPostsQuery) -> bool {
    query.is_under_the_hood_request || heads_card::shows(query)
}"##

-- home-mixer/util/heads_card.rs
rust_item eligible r##"pub fn eligible(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && !query.is_under_the_hood_request
        && query.user_id != 0
        && query.params.get(EnableUnderTheHood)
        && query.params.get(EnableUnderTheHoodFrame)
        && query.params.get(EnablePostHeadsCard)
        && query.params.get(EnableRanking)
}"##

-- home-mixer/util/heads_card.rs
rust_item shows r##"pub fn shows(query: &ScoredPostsQuery) -> bool {
    eligible(query)
        && (!query.params.get(EnableUnderTheHoodSetting) || query.under_the_hood_setting_enabled)
}"##

-- home-mixer/util/heads_card.rs
rust_item showsExact r##"pub fn shows_exact(query: &ScoredPostsQuery) -> bool {
    shows(query) && query.params.get(EnableExactPostHeads)
}"##

end RequestPathProof.Src
