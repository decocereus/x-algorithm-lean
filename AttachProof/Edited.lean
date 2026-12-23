import AttachProof.Source

/-!
Texts that upstream does not have: one change in each. `AttachProof/Changed.lean` shows that they do something else. They are made of the
texts of `AttachProof/Source.lean`, and one of `OutcomeProof/Source.lean`, so the same notice applies.
-/
namespace AttachProof.Edited

-- A failed call returns defaults, as if there were no sequence.
outcome_item resetOnError r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let last_scored_at_ms = current_timestamp_millis();
        let product_surface = if query.in_network_only {
            ProductSurface::HomeTimelineRankedFollowing
        } else {
            ProductSurface::HomeTimelineRanking
        };

        if query.scoring_sequence.is_none() {
            return vec![Ok(PostCandidate::default()); candidates.len()];
        };

        let cluster = Self::resolve_cluster(query);
        let serve_time_ms = last_scored_at_ms.map_or(query.request_time_ms, |ms| ms as i64);
        let mut request = build_prediction_request(
            query,
            candidates,
            product_surface,
            serve_time_ms,
            author_counts_for(query, cluster),
        );
        record_sent_post_engagers(candidates, &request.candidate_sets[0].candidates);
        if query.params.get(PhoenixRankerFollowedUsersSize) > 0 {
            let followed_users = request
                .user_context
                .as_ref()
                .and_then(|context| context.followed_users.as_ref());
            record_ranker_followed_users(match followed_users {
                Some(followed_users) if followed_users.user_ids.is_empty() => "empty",
                Some(_) => "sent",
                None => "unknown",
            });
        }
        if query.params.get(EnablePageDecodeRerank) {
            request.page_decode = Some(page_decode_params(query));
            record_decode_request_sent();
        }
        if query.params.get(EnableRankerVmRank) {
            request.vm_rank = Some(ranker_vm_rank_spec(query));
            record_ranker_vm_rank("sent");
        }

        let predictions = self
            .dispatch
            .predict(query, cluster, request)
            .await
            .map_err(|e| format!("Phoenix prediction failed: {}", e));

        let predictions = match predictions {
            Ok(predictions) => predictions,
            Err(err) => return vec![Ok(PostCandidate::default()); candidates.len()],
        };

        let page_decode_picks = predictions.page_decode_picks();
        if query.params.get(EnablePageDecodeRerank) {
            record_decode_picks_returned(page_decode_picks.len());
        }
        let decode_slots: HashMap<u64, (u32, f64)> = page_decode_picks
            .iter()
            .enumerate()
            .map(|(slot, pick)| (pick.tweet_id, (slot as u32, pick.prob)))
            .collect();

        let ranker_vm_rank = query
            .params
            .get(EnableRankerVmRank)
            .then(|| ranked_by_ranker(&predictions))
            .flatten();

        let home_excursion_scores = query.params.get(EnableHomeExcursionScores);
        let continuous_indices = query.params.get(VMRankerContinuousIndices);
        candidates
            .iter()
            .map(|c| {
                let decode_slot = decode_slots.get(&c.get_original_tweet_id());
                let scores = if home_excursion_scores {
                    with_home_excursion_heads(&predictions, c.get_original_tweet_id())
                } else {
                    predictions.candidate_scores(&c.get_original_tweet_id())
                };
                PostCandidate {
                    phoenix_scores: PhoenixScores {
                        completion_score: predictions.candidate_action_prob(
                            &c.get_original_tweet_id(),
                            VIDEO_COMPLETED_COLUMN,
                        ),
                        continuous_values: continuous_values(
                            &predictions,
                            c.get_original_tweet_id(),
                            &continuous_indices,
                        ),
                        home_future_time_5m_secs: home_future_time_5m_secs(
                            &predictions,
                            c.get_original_tweet_id(),
                        ),
                        ..scores
                    },
                    backbone_scores: predictions
                        .candidate_backbone_scores(&c.get_original_tweet_id())
                        .map(Box::new),
                    served_slate_context: predictions
                        .candidate_slate_context(&c.get_original_tweet_id())
                        .map(|context| Box::new(context.into())),
                    prediction_request_id: Some(query.prediction_id),
                    last_scored_at_ms,
                    reranker_head_tag: Some(query.params.get(RerankerHeadTag) as u32),
                    page_decode_slot: decode_slot.map(|&(slot, _)| slot),
                    page_decode_prob: decode_slot.map(|&(_, prob)| prob),
                    ranker_vm_rank: ranker_vm_rank.clone(),
                    ..Default::default()
                }
            })
            .map(Ok)
            .collect()
    }"##

-- Without a sequence there is an error.
outcome_item keepWithoutSequence r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let last_scored_at_ms = current_timestamp_millis();
        let product_surface = if query.in_network_only {
            ProductSurface::HomeTimelineRankedFollowing
        } else {
            ProductSurface::HomeTimelineRanking
        };

        if query.scoring_sequence.is_none() {
            return vec![Err(format!("no sequence")); candidates.len()];
        };

        let cluster = Self::resolve_cluster(query);
        let serve_time_ms = last_scored_at_ms.map_or(query.request_time_ms, |ms| ms as i64);
        let mut request = build_prediction_request(
            query,
            candidates,
            product_surface,
            serve_time_ms,
            author_counts_for(query, cluster),
        );
        record_sent_post_engagers(candidates, &request.candidate_sets[0].candidates);
        if query.params.get(PhoenixRankerFollowedUsersSize) > 0 {
            let followed_users = request
                .user_context
                .as_ref()
                .and_then(|context| context.followed_users.as_ref());
            record_ranker_followed_users(match followed_users {
                Some(followed_users) if followed_users.user_ids.is_empty() => "empty",
                Some(_) => "sent",
                None => "unknown",
            });
        }
        if query.params.get(EnablePageDecodeRerank) {
            request.page_decode = Some(page_decode_params(query));
            record_decode_request_sent();
        }
        if query.params.get(EnableRankerVmRank) {
            request.vm_rank = Some(ranker_vm_rank_spec(query));
            record_ranker_vm_rank("sent");
        }

        let predictions = self
            .dispatch
            .predict(query, cluster, request)
            .await
            .map_err(|e| format!("Phoenix prediction failed: {}", e));

        let predictions = match predictions {
            Ok(predictions) => predictions,
            Err(err) => return vec![Err(err); candidates.len()],
        };

        let page_decode_picks = predictions.page_decode_picks();
        if query.params.get(EnablePageDecodeRerank) {
            record_decode_picks_returned(page_decode_picks.len());
        }
        let decode_slots: HashMap<u64, (u32, f64)> = page_decode_picks
            .iter()
            .enumerate()
            .map(|(slot, pick)| (pick.tweet_id, (slot as u32, pick.prob)))
            .collect();

        let ranker_vm_rank = query
            .params
            .get(EnableRankerVmRank)
            .then(|| ranked_by_ranker(&predictions))
            .flatten();

        let home_excursion_scores = query.params.get(EnableHomeExcursionScores);
        let continuous_indices = query.params.get(VMRankerContinuousIndices);
        candidates
            .iter()
            .map(|c| {
                let decode_slot = decode_slots.get(&c.get_original_tweet_id());
                let scores = if home_excursion_scores {
                    with_home_excursion_heads(&predictions, c.get_original_tweet_id())
                } else {
                    predictions.candidate_scores(&c.get_original_tweet_id())
                };
                PostCandidate {
                    phoenix_scores: PhoenixScores {
                        completion_score: predictions.candidate_action_prob(
                            &c.get_original_tweet_id(),
                            VIDEO_COMPLETED_COLUMN,
                        ),
                        continuous_values: continuous_values(
                            &predictions,
                            c.get_original_tweet_id(),
                            &continuous_indices,
                        ),
                        home_future_time_5m_secs: home_future_time_5m_secs(
                            &predictions,
                            c.get_original_tweet_id(),
                        ),
                        ..scores
                    },
                    backbone_scores: predictions
                        .candidate_backbone_scores(&c.get_original_tweet_id())
                        .map(Box::new),
                    served_slate_context: predictions
                        .candidate_slate_context(&c.get_original_tweet_id())
                        .map(|context| Box::new(context.into())),
                    prediction_request_id: Some(query.prediction_id),
                    last_scored_at_ms,
                    reranker_head_tag: Some(query.params.get(RerankerHeadTag) as u32),
                    page_decode_slot: decode_slot.map(|&(slot, _)| slot),
                    page_decode_prob: decode_slot.map(|&(_, prob)| prob),
                    ranker_vm_rank: ranker_vm_rank.clone(),
                    ..Default::default()
                }
            })
            .map(Ok)
            .collect()
    }"##

-- A repost looks for its slot under its own id.
outcome_item ownId r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let last_scored_at_ms = current_timestamp_millis();
        let product_surface = if query.in_network_only {
            ProductSurface::HomeTimelineRankedFollowing
        } else {
            ProductSurface::HomeTimelineRanking
        };

        if query.scoring_sequence.is_none() {
            return vec![Ok(PostCandidate::default()); candidates.len()];
        };

        let cluster = Self::resolve_cluster(query);
        let serve_time_ms = last_scored_at_ms.map_or(query.request_time_ms, |ms| ms as i64);
        let mut request = build_prediction_request(
            query,
            candidates,
            product_surface,
            serve_time_ms,
            author_counts_for(query, cluster),
        );
        record_sent_post_engagers(candidates, &request.candidate_sets[0].candidates);
        if query.params.get(PhoenixRankerFollowedUsersSize) > 0 {
            let followed_users = request
                .user_context
                .as_ref()
                .and_then(|context| context.followed_users.as_ref());
            record_ranker_followed_users(match followed_users {
                Some(followed_users) if followed_users.user_ids.is_empty() => "empty",
                Some(_) => "sent",
                None => "unknown",
            });
        }
        if query.params.get(EnablePageDecodeRerank) {
            request.page_decode = Some(page_decode_params(query));
            record_decode_request_sent();
        }
        if query.params.get(EnableRankerVmRank) {
            request.vm_rank = Some(ranker_vm_rank_spec(query));
            record_ranker_vm_rank("sent");
        }

        let predictions = self
            .dispatch
            .predict(query, cluster, request)
            .await
            .map_err(|e| format!("Phoenix prediction failed: {}", e));

        let predictions = match predictions {
            Ok(predictions) => predictions,
            Err(err) => return vec![Err(err); candidates.len()],
        };

        let page_decode_picks = predictions.page_decode_picks();
        if query.params.get(EnablePageDecodeRerank) {
            record_decode_picks_returned(page_decode_picks.len());
        }
        let decode_slots: HashMap<u64, (u32, f64)> = page_decode_picks
            .iter()
            .enumerate()
            .map(|(slot, pick)| (pick.tweet_id, (slot as u32, pick.prob)))
            .collect();

        let ranker_vm_rank = query
            .params
            .get(EnableRankerVmRank)
            .then(|| ranked_by_ranker(&predictions))
            .flatten();

        let home_excursion_scores = query.params.get(EnableHomeExcursionScores);
        let continuous_indices = query.params.get(VMRankerContinuousIndices);
        candidates
            .iter()
            .map(|c| {
                let decode_slot = decode_slots.get(&c.tweet_id);
                let scores = if home_excursion_scores {
                    with_home_excursion_heads(&predictions, c.get_original_tweet_id())
                } else {
                    predictions.candidate_scores(&c.get_original_tweet_id())
                };
                PostCandidate {
                    phoenix_scores: PhoenixScores {
                        completion_score: predictions.candidate_action_prob(
                            &c.get_original_tweet_id(),
                            VIDEO_COMPLETED_COLUMN,
                        ),
                        continuous_values: continuous_values(
                            &predictions,
                            c.get_original_tweet_id(),
                            &continuous_indices,
                        ),
                        home_future_time_5m_secs: home_future_time_5m_secs(
                            &predictions,
                            c.get_original_tweet_id(),
                        ),
                        ..scores
                    },
                    backbone_scores: predictions
                        .candidate_backbone_scores(&c.get_original_tweet_id())
                        .map(Box::new),
                    served_slate_context: predictions
                        .candidate_slate_context(&c.get_original_tweet_id())
                        .map(|context| Box::new(context.into())),
                    prediction_request_id: Some(query.prediction_id),
                    last_scored_at_ms,
                    reranker_head_tag: Some(query.params.get(RerankerHeadTag) as u32),
                    page_decode_slot: decode_slot.map(|&(slot, _)| slot),
                    page_decode_prob: decode_slot.map(|&(_, prob)| prob),
                    ranker_vm_rank: ranker_vm_rank.clone(),
                    ..Default::default()
                }
            })
            .map(Ok)
            .collect()
    }"##

-- An immersive score that is there is asked for again.
outcome_item overwrite r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let needs_scores = |candidate: &PostCandidate| {
            video_carousel::is_carousel_video(candidate)
        };
        let keep_existing = |candidate: &PostCandidate| PostCandidate {
            immersive_scores: candidate.immersive_scores.clone(),
            ..Default::default()
        };
        let videos: Vec<&PostCandidate> = candidates
            .iter()
            .filter(|candidate| needs_scores(candidate))
            .collect();
        if videos.is_empty() {
            return candidates.iter().map(|c| Ok(keep_existing(c))).collect();
        }

        let cluster = PhoenixCluster::parse(&query.params.get(VideoCarouselImmersiveClusterId));
        let request = build_immersive_prediction_request(query, &videos);
        let predictions = match self.dispatch.predict(query, cluster, request).await {
            Ok(predictions) => predictions,
            Err(err) => {
                return vec![Err(format!("Immersive prediction failed: {err}")); candidates.len()];
            }
        };

        candidates
            .iter()
            .map(|candidate| {
                if !needs_scores(candidate) {
                    return Ok(keep_existing(candidate));
                }
                Ok(PostCandidate {
                    immersive_scores: Some(
                        predictions.candidate_scores(&candidate.get_original_tweet_id()),
                    ),
                    ..Default::default()
                })
            })
            .collect()
    }"##

-- A post that is not asked about loses its immersive score.
outcome_item dropExisting r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let needs_scores = |candidate: &PostCandidate| {
            video_carousel::is_carousel_video(candidate) && candidate.immersive_scores.is_none()
        };
        let keep_existing = |candidate: &PostCandidate| PostCandidate {
            immersive_scores: None,
            ..Default::default()
        };
        let videos: Vec<&PostCandidate> = candidates
            .iter()
            .filter(|candidate| needs_scores(candidate))
            .collect();
        if videos.is_empty() {
            return candidates.iter().map(|c| Ok(keep_existing(c))).collect();
        }

        let cluster = PhoenixCluster::parse(&query.params.get(VideoCarouselImmersiveClusterId));
        let request = build_immersive_prediction_request(query, &videos);
        let predictions = match self.dispatch.predict(query, cluster, request).await {
            Ok(predictions) => predictions,
            Err(err) => {
                return vec![Err(format!("Immersive prediction failed: {err}")); candidates.len()];
            }
        };

        candidates
            .iter()
            .map(|candidate| {
                if !needs_scores(candidate) {
                    return Ok(keep_existing(candidate));
                }
                Ok(PostCandidate {
                    immersive_scores: Some(
                        predictions.candidate_scores(&candidate.get_original_tweet_id()),
                    ),
                    ..Default::default()
                })
            })
            .collect()
    }"##

-- A ranking with an error is attached.
outcome_item trustErrors r##"fn ranked_by_ranker(predictions: &PredictNextActions) -> Option<Arc<RankerVmRank>> {
    let Some(result) = predictions.vm_rank_result() else {
        record_ranker_vm_rank("missing");
        return None;
    };
    if result.rank_response.is_empty() {
        record_ranker_vm_rank("error");
        return None;
    }
    match RankResponse::decode(result.rank_response.as_ref()) {
        Ok(response) => {
            record_ranker_vm_rank("received");
            Some(Arc::new(RankerVmRank {
                response,
                critic_cache_blob: result.critic_cache_blob.clone(),
            }))
        }
        Err(_) => {
            record_ranker_vm_rank("decode_error");
            None
        }
    }
}"##

-- No result is written back.
outcome_item neverWritten r##"    async fn score(&self, query: &Q, mut candidates: Vec<C>) -> Vec<C> {
        let stats = StageStats::begin(PipelineStage::Scorer);
        let all = self.scorers();
        let scorers: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();
        stats.record_components(all.len(), scorers.len());
        for scorer in scorers {
            let scored = scorer.run(query, &candidates, PipelineStage::Scorer).await;
        }
        stats.finish_with_size(candidates.len());
        candidates
    }"##

-- home-mixer/scorers/vm_ranker.rs, `score` with rows looked up under the original id

outcome_item rowOfOriginal r##"    async fn score(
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
            match returned.remove(&c.retweeted_tweet_id.unwrap_or(c.tweet_id)) {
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

end AttachProof.Edited
