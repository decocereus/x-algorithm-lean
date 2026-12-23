import OutcomeProof.Syntax

/-!
The texts that the theorems run. `checks/RankerOutcome.py` compares each with the pinned release byte for byte.
-/
namespace OutcomeProof.Src

-- home-mixer/scorers/vm_ranker.rs

outcome_item score r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let shape = RequestShape::from_query(query);
        let local = self.local_scores(query, candidates);
        let slate_contexts = slate_contexts(query, candidates);

        let mut scored: Vec<PostCandidate> = (0..candidates.len())
            .map(|i| PostCandidate {
                weighted_score: Some(local.weighted[i]),
                score: Some(local.cold_start.scores[i]),
                cold_start_lift_to_rank: local.cold_start.lift_to_rank(i),
                negative_sentiment: candidates[i].negative_sentiment,
                video_quality: candidates[i].video_quality,
                slate_context: slate_contexts
                    .as_ref()
                    .map(|contexts| Box::new(contexts[i])),
                ..Default::default()
            })
            .collect();

        let response = match candidates.first().and_then(|c| c.ranker_vm_rank.clone()) {
            Some(ranked) => {
                record_ranker_vm_rank("used");
                ranked.response.clone()
            }
            None => {
                let topics = async {
                    if shape.sends_post_topics() {
                        self.candidate_topics(query, candidates, &local.weighted)
                            .await
                    } else {
                        Vec::new()
                    }
                };
                let labels = async {
                    if shape.sends_engagement_ineligible() {
                        self.post_labels(query, candidates, &local.weighted).await
                    } else {
                        Vec::new()
                    }
                };
                let (topics, labels) = tokio::join!(topics, labels);
                for (out, labels) in scored.iter_mut().zip(&labels) {
                    out.negative_sentiment |= labels.negative_sentiment;
                    out.video_quality = out.video_quality.union(labels.video_quality);
                }
                let cluster = VMRankerCluster::parse(&query.params.get(VMRankerClusterId));
                let request = shape.build(query, candidates, &scored, &topics, &labels);
                record_request(&cluster);
                if shape.sends_dpp_history()
                    && query.has_cached_posts
                    && !has_recent_served_response(query)
                {
                    record_dpp_history_stale_cached();
                }
                let want_cached_critic = query.reuses_cached_scores()
                    && query.params.get(EnableRankerVmRank)
                    && query.params.get(EnableCachedCritic)
                    && query.params.get(PageDecodeEta) > 0.0;
                let cached_resp = if want_cached_critic {
                    match (
                        &self.phoenix_dispatch,
                        query.cached_critic_blob.as_ref().filter(|b| !b.is_empty()),
                    ) {
                        (Some(dispatch), Some(blob)) => {
                            self.rank_with_cached_critic(dispatch, query, cluster, &request, blob)
                                .await
                        }
                        _ => {
                            record_ranker_vm_rank("cached_blob_miss");
                            None
                        }
                    }
                } else {
                    None
                };
                match cached_resp {
                    Some(resp) => resp,
                    None => match self.rank(query, cluster, request).await {
                        Ok(resp) => resp,
                        Err(msg) => {
                            tracing::warn!(error = %msg, "VMRanker rank failed; serving local weighted scores");
                            record_fallback("rpc_error", candidates.len());
                            return scored.into_iter().map(Ok).collect();
                        }
                    },
                }
            }
        };

        let mut returned: FxHashMap<u64, RankedCandidate> = response
            .candidates
            .into_iter()
            .map(|sc| (sc.tweet_id, sc))
            .collect();

        let mut missing = 0;
        for (c, out) in candidates.iter().zip(scored.iter_mut()) {
            match returned.remove(&c.tweet_id) {
                Some(sc) => {
                    out.score = Some(sc.score);
                    out.weighted_score = sc.weighted_score.or(out.weighted_score);
                    out.top_heads = sc
                        .top_heads
                        .into_iter()
                        .map(|h| (h.head, h.contribution, h.share))
                        .collect();
                }
                None => missing += 1,
            }
        }
        if missing > 0 {
            record_fallback("missing_candidate", missing);
        }
        scored.into_iter().map(Ok).collect()
    }"##

outcome_item update r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.weighted_score = scored.weighted_score;
        candidate.score = scored.score;
        candidate.cold_start_lift_to_rank = scored.cold_start_lift_to_rank;
        candidate.negative_sentiment = scored.negative_sentiment;
        candidate.video_quality = scored.video_quality;
        candidate.slate_context = scored.slate_context;
        candidate.top_heads = scored.top_heads;
    }"##

outcome_item enable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnableRanking)
    }"##

outcome_item rank r##"    async fn rank(
        &self,
        query: &ScoredPostsQuery,
        cluster: VMRankerCluster,
        request: RankRequest,
    ) -> Result<RankResponse, String> {
        let use_xds = self.xds_client.is_some()
            && crate::util::xds::use_xds_for_vm_ranker_cluster(query, &cluster.gate_name());

        if use_xds {
            let xds = self.xds_client.as_ref().expect("checked is_some above");
            match xds.rank(cluster, request.clone()).await {
                Ok(resp) => return Ok(resp),
                Err(e) => {
                    if !query.params.get(VMRankerEnableFallback) {
                        return Err(format!(
                            "VMRanker xDS gRPC call failed (fallback disabled): {e}"
                        ));
                    }
                    tracing::warn!(cluster = ?cluster, error = %e, "VMRanker xDS rank failed; falling back to DNS");
                }
            }
        }

        self.client
            .rank(cluster, request)
            .await
            .map_err(|e| format!("VMRanker gRPC call failed: {e}"))
    }"##

outcome_item critic r##"    async fn rank_with_cached_critic(
        &self,
        dispatch: &PredictionDispatch,
        query: &ScoredPostsQuery,
        cluster: VMRankerCluster,
        request: &RankRequest,
        blob: &Bytes,
    ) -> Option<RankResponse> {
        let overrides = parse_experiment_overrides(&query.params.get(PhoenixExperimentOverrides));
        let columnar_sequences = if overrides.contains_key("critic.debias") {
            query.columnar_scoring_sequence.iter().cloned().collect()
        } else {
            Vec::new()
        };
        let pred_req = PredictNextActionsRequest {
            metadata: query.request_id.to_string(),
            columnar_sequences,
            client_context: Some(ClientContext {
                app_id: query.client_app_id as i64,
                ..Default::default()
            }),
            page_decode: Some(page_decode_params(query)),
            vm_rank: Some(VmRankSpec {
                vm_ranker_host: cluster.host().to_string(),
                eta: query.params.get(PageDecodeEta) as f32,
                prior_tau: query.params.get(PageDecodePriorTau) as f32,
                cached_critic_blob: blob.clone(),
                cached_rank_request: request.encode_to_vec().into(),
                ..Default::default()
            }),
            experiment_overrides: overrides,
            ..Default::default()
        };
        record_ranker_vm_rank("cached_sent");
        let phoenix_cluster = PhoenixScorer::resolve_cluster(query);
        let predictions = match dispatch.predict(query, phoenix_cluster, pred_req).await {
            Ok(p) => p,
            Err(err) => {
                tracing::warn!(error = %err, "VMRanker cached critic RPC failed; falling back to vm-ranker");
                record_ranker_vm_rank("cached_rpc_error");
                return None;
            }
        };
        let Some(result) = predictions.vm_rank_result() else {
            record_ranker_vm_rank("cached_missing");
            return None;
        };
        if !result.error.is_empty() || result.rank_response.is_empty() {
            tracing::warn!(error = %result.error, "VMRanker cached critic error; falling back to vm-ranker");
            record_ranker_vm_rank("cached_error");
            return None;
        }
        match RankResponse::decode(result.rank_response.as_ref()) {
            Ok(response) => {
                record_ranker_vm_rank("cached_used");
                Some(response)
            }
            Err(_) => {
                record_ranker_vm_rank("cached_decode_error");
                None
            }
        }
    }"##

outcome_item localScores r##"    fn local_scores(&self, query: &ScoredPostsQuery, candidates: &[PostCandidate]) -> LocalScores {
        let weights = value_model::weights_for(query);
        let weighted: Vec<f64> = candidates
            .iter()
            .map(|c| match c.weighted_score {
                Some(cached) if !weights.multiplicative => cached,
                _ => value_model::weighted_score(query, &weights, c),
            })
            .collect();
        let cold_start = self
            .author_cold_start
            .apply_with_decisions(query, candidates, &weighted);
        LocalScores {
            weighted,
            cold_start,
        }
    }"##

outcome_item slates r##"fn slate_contexts(
    query: &ScoredPostsQuery,
    candidates: &[PostCandidate],
) -> Option<Vec<SlateContext>> {
    let served: Option<Vec<SlateContext>> = candidates
        .iter()
        .map(|c| c.served_slate_context.as_deref().copied())
        .collect();
    served.or_else(|| {
        query
            .reuses_cached_scores()
            .then(|| {
                candidates
                    .iter()
                    .map(|c| c.slate_context.as_deref().copied())
                    .collect()
            })
            .flatten()
    })
}"##

-- home-mixer/models/query.rs

outcome_item reuses r##"    pub fn reuses_cached_scores(&self) -> bool {
        self.has_cached_posts && !self.rescore_cached_posts
    }"##

-- home-mixer/scorers/vm_ranker_request.rs

outcome_item sendsTopics r##"    pub(crate) fn sends_post_topics(&self) -> bool {
        self.post_topics
    }"##

outcome_item sendsHistory r##"    pub(crate) fn sends_dpp_history(&self) -> bool {
        self.dpp_history
    }"##

outcome_item sendsLabels r##"    pub(crate) fn sends_engagement_ineligible(&self) -> bool {
        self.engagement_ineligible
    }"##

-- candidate-pipeline/scorer.rs

outcome_item scorerRun r##"    async fn run(
        &self,
        query: &Q,
        candidates: &[C],
        stage: PipelineStage,
    ) -> Vec<Result<C, String>> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let scored = self.score(query, candidates).await;
        let expected_len = candidates.len();
        let results = if scored.len() == expected_len {
            scored
        } else {
            let message = format!(
                "Scorer length_mismatch expected={} got={}",
                expected_len,
                scored.len()
            );
            warn!(
                "Skipped: length_mismatch expected={} got={}",
                expected_len,
                scored.len()
            );
            vec![Err(message); expected_len]
        };
        stats.finish_with_results(&results);
        results
    }"##

outcome_item updateAll r##"    fn update_all(&self, candidates: &mut [C], scored: Vec<Result<C, String>>) {
        for (candidate, scored) in candidates.iter_mut().zip(scored) {
            if let Ok(scored) = scored {
                self.update(candidate, scored);
            }
        }
    }"##

-- home-mixer/scorers/phoenix_scorer.rs

outcome_item phoenixUpdate r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.phoenix_scores = scored.phoenix_scores;
        candidate.backbone_scores = scored.backbone_scores;
        candidate.served_slate_context = scored.served_slate_context;
        candidate.prediction_request_id = scored.prediction_request_id;
        candidate.last_scored_at_ms = scored.last_scored_at_ms;
        candidate.reranker_head_tag = scored.reranker_head_tag;
        candidate.page_decode_slot = scored.page_decode_slot;
        candidate.page_decode_prob = scored.page_decode_prob;
        candidate.ranker_vm_rank = scored.ranker_vm_rank;
    }"##

-- home-mixer/scorers/immersive_video_scorer.rs

outcome_item immersiveUpdate r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.immersive_scores = scored.immersive_scores;
    }"##

-- home-mixer/scorers/page_decode_rerank_scorer.rs

outcome_item decodeUpdate r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.score = scored.score;
    }"##

-- home-mixer/scorers/page_rl_exploration_scorer.rs

outcome_item exploreUpdate r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.score = scored.score;
        candidate.page_rl_exploration_prob = scored.page_rl_exploration_prob;
    }"##

-- home-mixer/params/param.rs

outcome_item enableRanking r##"param!(EnableRanking, bool, "rust_home_mixer_enable_ranking", true);"##

outcome_item enableRankerVmRank r##"param!(
    EnableRankerVmRank,
    bool,
    "rust_home_mixer_enable_ranker_vm_rank",
    false
);"##

outcome_item enableCachedCritic r##"param!(
    EnableCachedCritic,
    bool,
    "rust_home_mixer_enable_cached_critic",
    false
);"##

outcome_item pageDecodeEta r##"param!(PageDecodeEta, f64, "rust_home_mixer_page_decode_eta", 0.0);"##

outcome_item pageDecodePriorTau r##"param!(
    PageDecodePriorTau,
    f64,
    "rust_home_mixer_page_decode_prior_tau",
    0.2
);"##

outcome_item vmRankerEnableFallback r##"param!(
    VMRankerEnableFallback,
    bool,
    "rust_home_mixer_vm_ranker_enable_fallback",
    false
);"##

outcome_item vmRankerClusterId r##"param!(
    VMRankerClusterId,
    String,
    "rust_home_mixer_vm_ranker_cluster_id",
    "Experiment1"
);"##

outcome_item phoenixExperimentOverrides r##"param!(
    PhoenixExperimentOverrides,
    String,
    "rust_home_mixer_phoenix_experiment_overrides",
    ""
);"##

outcome_item enablePageDecodeRerank r##"param!(
    EnablePageDecodeRerank,
    bool,
    "rust_home_mixer_enable_page_decode_rerank",
    false
);"##

outcome_item enablePageRlExploration r##"param!(
    EnablePageRlExploration,
    bool,
    "rust_home_mixer_enable_page_rl_exploration",
    false
);"##

end OutcomeProof.Src
