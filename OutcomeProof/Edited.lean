import OutcomeProof.Syntax

/-!
Texts that upstream does not have: one change in each. `OutcomeProof.Changed` shows that they do something else. They are made of the texts of
`OutcomeProof/Source.lean`, so the same notice applies.
-/
namespace OutcomeProof.Edited

-- A failed call returns an empty list.
outcome_item emptyOnError r##"    async fn score(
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
                            return Vec::new();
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

-- A post without a row loses its score.
outcome_item markMissing r##"    async fn score(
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
                None => {
                    out.score = None;
                    missing += 1
                }
            }
        }
        if missing > 0 {
            record_fallback("missing_candidate", missing);
        }
        scored.into_iter().map(Ok).collect()
    }"##

-- The row's weighted score counts only if there is no local one.
outcome_item ownWeighted r##"    async fn score(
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
                    out.weighted_score = out.weighted_score.or(sc.weighted_score);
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

-- The id is written too, and `score` leaves it at the default.
outcome_item wrongId r##"    fn update(&self, candidate: &mut PostCandidate, scored: PostCandidate) {
        candidate.weighted_score = scored.weighted_score;
        candidate.score = scored.score;
        candidate.tweet_id = scored.tweet_id;
        candidate.cold_start_lift_to_rank = scored.cold_start_lift_to_rank;
        candidate.negative_sentiment = scored.negative_sentiment;
        candidate.video_quality = scored.video_quality;
        candidate.slate_context = scored.slate_context;
        candidate.top_heads = scored.top_heads;
    }"##

-- An answer of the critic with an error counts.
outcome_item trustErrors r##"    async fn rank_with_cached_critic(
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
        if !result.error.is_empty() && result.rank_response.is_empty() {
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

-- DNS is tried after xDS exactly if the switch is off.
outcome_item silentRetry r##"    async fn rank(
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
                    if query.params.get(VMRankerEnableFallback) {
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

-- A cached score counts exactly in multiplicative mode.
outcome_item staleCache r##"    fn local_scores(&self, query: &ScoredPostsQuery, candidates: &[PostCandidate]) -> LocalScores {
        let weights = value_model::weights_for(query);
        let weighted: Vec<f64> = candidates
            .iter()
            .map(|c| match c.weighted_score {
                Some(cached) if weights.multiplicative => cached,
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

end OutcomeProof.Edited
