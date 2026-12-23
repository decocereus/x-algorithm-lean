import OutcomeProof.Source

/-!
The texts of the first two scorers, and of the helpers that they call. `checks/PredictionAttach.py` compares each with upstream byte for byte.

They are excerpts of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), under the
Apache License 2.0. The texts are unchanged. `update` of both scorers, `Scorer::run`, `update_all` and `reuses_cached_scores` are in
`OutcomeProof/Source.lean`.

`outcome_item` is the parser of `OutcomeProof`. It has no constants, so those are read by `server_item` of `ServerProof`.
-/
namespace AttachProof.Src

-- home-mixer/scorers/phoenix_scorer.rs

outcome_item phoenixEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        if query.reuses_cached_scores() {
            return false;
        }
        let killed = query
            .decider
            .as_ref()
            .is_some_and(|d| d.enabled(PHOENIX_RANKER_KILL_SWITCH_DECIDER));
        !killed
    }"##

outcome_item phoenixScore r##"    async fn score(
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

outcome_item rankedByRanker r##"fn ranked_by_ranker(predictions: &PredictNextActions) -> Option<Arc<RankerVmRank>> {
    let Some(result) = predictions.vm_rank_result() else {
        record_ranker_vm_rank("missing");
        return None;
    };
    if !result.error.is_empty() || result.rank_response.is_empty() {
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

outcome_item homeExcursion r##"fn with_home_excursion_heads(predictions: &PredictNextActions, tweet_id: u64) -> PhoenixScores {
    PhoenixScores {
        home_video_continuation_secs: predictions.candidate_continuous_value(
            &tweet_id,
            ContinuousActionName::HomeVideoContinuationSecs as usize,
        ),
        home_profile_visit_secs: predictions.candidate_continuous_value(
            &tweet_id,
            ContinuousActionName::HomeProfileVisitSecs as usize,
        ),
        ..predictions.candidate_scores(&tweet_id)
    }
}"##

outcome_item continuousValues r##"fn continuous_values(
    predictions: &PredictNextActions,
    tweet_id: u64,
    indices: &[u64],
) -> BTreeMap<i32, f32> {
    indices
        .iter()
        .filter_map(|&index| {
            let key = i32::try_from(index).ok()?;
            let value = predictions.candidate_continuous_value(&tweet_id, key as usize)?;
            Some((key, value as f32))
        })
        .collect()
}"##

outcome_item homeFuture r##"fn home_future_time_5m_secs(predictions: &PredictNextActions, tweet_id: u64) -> Option<f64> {
    predictions
        .candidate_continuous_value(&tweet_id, HOME_FUTURE_TIME_5M_INDEX)
        .map(|value| value * HOME_FUTURE_TIME_5M_SCALE_SECS)
}"##

server_item killSwitch r##"pub const PHOENIX_RANKER_KILL_SWITCH_DECIDER: &str = "disable_home_mixer_phoenix_ranker";"##

server_item completedColumn r##"const VIDEO_COMPLETED_COLUMN: usize = 58;"##

server_item futureIndex r##"const HOME_FUTURE_TIME_5M_INDEX: usize = 4;"##

server_item futureScale r##"const HOME_FUTURE_TIME_5M_SCALE_SECS: f64 = 300.0;"##

-- home-mixer/scorers/immersive_video_scorer.rs

outcome_item immersiveEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
            && video_carousel::ranks_by_immersive_scores(query)
            && query.immersive_columnar_scoring_sequence.is_some()
    }"##

outcome_item immersiveScore r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let needs_scores = |candidate: &PostCandidate| {
            video_carousel::is_carousel_video(candidate) && candidate.immersive_scores.is_none()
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

-- home-mixer/util/video_carousel.rs

outcome_item carouselEnabled r##"pub(crate) fn is_enabled(query: &ScoredPostsQuery) -> bool {
    is_wanted(query) && query.video_carousel_eligible
}"##

outcome_item carouselWanted r##"pub(crate) fn is_wanted(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && query.params.get(EnableVideoCarousel)
        && !query.video_carousel_hidden
        && !query.is_bottom_request
}"##

outcome_item ranksByImmersive r##"pub(crate) fn ranks_by_immersive_scores(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && query.params.get(EnableVideoCarousel)
        && CarouselScoring::from_query(query).needs_immersive_scores()
        && !query.is_bottom_request
}"##

outcome_item needsImmersive r##"    pub(crate) fn needs_immersive_scores(&self) -> bool {
        self.immersive_vqv_weight != 0.0 || self.open_times_immersive_dwell_weight != 0.0
    }"##

outcome_item carouselVideo r##"pub(crate) fn is_carousel_video(candidate: &PostCandidate) -> bool {
    candidate.has_video == Some(true)
        && candidate.media_count.is_none_or(|count| count <= 1)
        && candidate.in_reply_to_tweet_id.is_none()
        && candidate.phoenix_scores.video_open_score.is_some()
}"##

-- home-mixer/models/candidate.rs

outcome_item originalId r##"    fn get_original_tweet_id(&self) -> u64 {
        self.retweeted_tweet_id.unwrap_or(self.tweet_id)
    }"##

-- candidate-pipeline/candidate_pipeline.rs

outcome_item pipelineScore r##"    async fn score(&self, query: &Q, mut candidates: Vec<C>) -> Vec<C> {
        let stats = StageStats::begin(PipelineStage::Scorer);
        let all = self.scorers();
        let scorers: Vec<_> = all.iter().filter(|s| s.enable(query)).collect();
        stats.record_components(all.len(), scorers.len());
        for scorer in scorers {
            let scored = scorer.run(query, &candidates, PipelineStage::Scorer).await;
            scorer.update_all(&mut candidates, scored);
        }
        stats.finish_with_size(candidates.len());
        candidates
    }"##

end AttachProof.Src
