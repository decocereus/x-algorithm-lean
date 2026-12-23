import ReplyPathProof.Syntax

/-!
The exact Rust texts behind a reply of the ranker, from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122)
at `706805eb64838b32149655d53aad106794f71122` (Apache-2.0, see `licenses/`). `checks/RankReplyPath.py` compares each with the file above it.
`served_pre_dpp_scores` and `compute` are in `ScoringInputProof/Source.lean`.
-/
namespace ReplyPathProof.Src

-- vm-ranker/scoring/mod.rs
reply_item rank r##"pub async fn rank(req: RankRequest, ctx: RankContext) -> Result<Vec<RankedCandidate>, String> {
    let params = resolve_params(&req, ctx.config.as_deref());
    let compute_value_model =
        req.compute_value_model || params.as_ref().is_some_and(|p| p.get(ComputeValueModel));
    let dpp_enabled = dpp_enabled(&req, params.as_ref());

    if let (Some(dpp), true) = (ctx.dpp.clone(), dpp_enabled) {
        if req.value_model_id != "dpp" {
            error!(
                "DPP context provided but value_model_id='{}' is not 'dpp'",
                req.value_model_id
            );
        }
        let mut dpp = dpp;

        match (&params, &req.dpp_params) {
            (Some(p), _) => {
                dpp.config.theta = p.get(DppTheta);
                dpp.config.max_selected_rank = p.get(DppMaxSelectedRank) as usize;
                dpp.config.greedy_order = p.get(DppGreedyOrder);
                dpp.config.window = match p.get(DppWindow) {
                    0 => None,
                    size => Some(SlidingWindow {
                        size: size as usize,
                        half_distance: p.get(DppWindowHalfDistance),
                        sid_lambda: p.get(DppWindowSidLambda).clamp(0.0, 1.0),
                    }),
                };
            }
            (None, Some(overrides)) => apply_dpp_overrides(&mut dpp.config, overrides),
            (None, None) => {}
        }

        let history_l1 = match (&dpp.sid, dpp.config.window) {
            (Some(sid), Some(window)) if window.sid_lambda > 0.0 => {
                let ids: Vec<u64> = dpp_model::window_history(&req, window.size)
                    .map(|item| item.tweet_id)
                    .collect();
                sid.l1_codes(&ids).await
            }
            _ => HashMap::new(),
        };

        let config = ctx.config.clone();
        return tokio::task::spawn_blocking(move || {
            let value_model = value_model::compute(
                &req,
                params.as_ref(),
                config.as_deref().map(RankingConfig::author_rules),
                compute_value_model,
                &ctx.debias,
            );
            let mut served_pre_dpp = served_pre_dpp_scores(&req, value_model.as_ref());
            negativity_demotion::apply(&req, params.as_ref(), &mut served_pre_dpp);
            content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
            critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
            let mut memo = EmbeddingMemo::default();
            let served =
                dpp_model::rank_with_memo(&req, &served_pre_dpp, &dpp, &history_l1, &mut memo);
            ranked_candidates(&req, served, value_model.as_ref())
        })
        .await
        .map_err(|e| format!("DPP spawn_blocking failed: {e}"));
    }

    let value_model = value_model::compute(
        &req,
        params.as_ref(),
        ctx.config.as_deref().map(RankingConfig::author_rules),
        compute_value_model,
        &ctx.debias,
    );
    let mut served_pre_dpp = served_pre_dpp_scores(&req, value_model.as_ref());
    negativity_demotion::apply(&req, params.as_ref(), &mut served_pre_dpp);
    content_dedup::apply(&req, params.as_ref(), &mut served_pre_dpp);
    critic::apply(&req, params.as_ref(), &mut served_pre_dpp);
    let served = served_pre_dpp.iter().map(|s| s.unwrap_or(0.0)).collect();
    Ok(ranked_candidates(&req, served, value_model.as_ref()))
}"##

-- vm-ranker/scoring/mod.rs
reply_item dppEnabled r##"fn dpp_enabled(req: &RankRequest, params: Option<&Params>) -> bool {
    params.is_none_or(|p| p.get(DppEnabled) && (!req.topic_request || p.get(TopicDppEnabled)))
}"##

-- vm-ranker/scoring/mod.rs
reply_item dppOverrides r##"fn apply_dpp_overrides(config: &mut DppConfig, overrides: &DppParams) {
    if overrides.theta != 0.0 {
        config.theta = overrides.theta;
    }
    if overrides.max_selected_rank != 0 {
        config.max_selected_rank = overrides.max_selected_rank as usize;
    }
    if overrides.top_k != 0 {
        config.top_k = overrides.top_k as usize;
    }
}"##

-- vm-ranker/scoring/mod.rs
reply_item resolveParams r##"fn resolve_params(req: &RankRequest, config: Option<&RankingConfig>) -> Option<Params> {
    let outcome = match (req.viewer.as_ref(), config) {
        (Some(_), Some(_)) => "resolved",
        (None, _) => "no_viewer_context",
        (_, None) => "no_config",
    };
    PARAMS_RESOLVED.with_label_values(&[outcome]).inc();
    let config = config?;
    Some(match req.viewer.as_ref() {
        Some(viewer) => config.resolve(viewer),
        None => config.resolve_anonymous(),
    })
}"##

-- vm-ranker/scoring/mod.rs
reply_item rankedCandidates r##"fn ranked_candidates(
    req: &RankRequest,
    final_scores: Vec<f64>,
    value_model: Option<&ValueModelOutput>,
) -> Vec<RankedCandidate> {
    let weighted = value_model;
    req.candidates
        .iter()
        .zip(final_scores)
        .enumerate()
        .map(|(i, (c, score))| RankedCandidate {
            tweet_id: c.tweet_id,
            score,
            weighted_score: weighted.map(|vm| vm.weighted[i]),
            top_heads: weighted
                .and_then(|vm| vm.top_heads.as_ref())
                .map(|heads| heads[i].clone())
                .unwrap_or_default(),
        })
        .collect()
}"##

-- vm-ranker/scoring/negativity_demotion.rs
reply_item demotionParams r##"fn from_params(params: &Params) -> Option<Self> {
        params.get(NegativityDemotionEnabled).then(|| Self {
            multiplier: params.get(NegativityDemotionMultiplier),
            repost_like_ratio: params.get(NegativityDemotionRepostLikeRatio),
            min_likes: i64::from(params.get(NegativityDemotionMinLikes)),
            open_link_ratio: params.get(NegativityDemotionOpenLinkRatio),
            reference_size: params.get(NegativityDemotionReferenceSize) as usize,
            require_both: params.get(NegativityDemotionRequireBoth),
        })
    }"##

-- vm-ranker/scoring/negativity_demotion.rs
reply_item demotionApply r##"pub(crate) fn apply(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) {
    if let Some(config) = params.and_then(Config::from_params) {
        demote(req, &config, scores);
    }
}"##

-- vm-ranker/scoring/content_dedup.rs
reply_item dedupApply r##"pub(crate) fn apply(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) {
    let Some(params) = params else {
        return;
    };
    if !params.get(ContentDedupEnabled) {
        return;
    }
    let use_md5 = params.get(ContentDedupUseMd5);

    let mut order: Vec<(usize, f64)> = scores
        .iter()
        .enumerate()
        .filter_map(|(i, score)| score.filter(|s| s.is_finite()).map(|s| (i, s)))
        .collect();
    order.sort_unstable_by(|(ia, sa), (ib, sb)| sb.total_cmp(sa).then_with(|| ia.cmp(ib)));

    let mut seen_posts: HashSet<u64> = HashSet::with_capacity(order.len());
    let mut seen_media: HashSet<u64> = HashSet::with_capacity(order.len());
    let mut seen_md5s: HashSet<String> = HashSet::new();

    let mut dropped_post = 0u64;
    let mut dropped_media = 0u64;
    let mut dropped_md5 = 0u64;
    let mut dropped_top_50 = 0usize;
    let mut dropped_top_150 = 0usize;
    let mut candidates_with_media = 0u64;

    for (rank, (idx, _)) in order.into_iter().enumerate() {
        let candidate = &req.candidates[idx];
        let orig_post_id = if candidate.retweeted_tweet_id != 0 {
            candidate.retweeted_tweet_id
        } else {
            candidate.tweet_id
        };
        let payload = if candidate.experiment_payload.is_empty() {
            None
        } else {
            CandidatePayload::decode(candidate.experiment_payload.as_ref()).ok()
        };
        let quoted_post_id = payload.as_ref().map_or(0, |p| p.quoted_tweet_id);
        let source_post_ids = payload
            .as_ref()
            .map_or(&[][..], |p| p.content_media_source_post_ids.as_slice());
        let media_ids = payload
            .as_ref()
            .map_or(&[][..], |p| p.content_media_ids.as_slice());
        let md5s = payload
            .as_ref()
            .map_or(&[][..], |p| p.content_media_md5s.as_slice());

        if !media_ids.is_empty() {
            candidates_with_media += 1;
        }

        let post_hit = (orig_post_id != 0 && seen_posts.contains(&orig_post_id))
            || (quoted_post_id != 0 && seen_posts.contains(&quoted_post_id))
            || source_post_ids
                .iter()
                .any(|&id| id != 0 && seen_posts.contains(&id));
        let media_hit = !post_hit
            && media_ids
                .iter()
                .any(|&id| id != 0 && seen_media.contains(&id));
        let md5_hit = !post_hit
            && !media_hit
            && use_md5
            && md5s
                .iter()
                .any(|hash| !hash.is_empty() && seen_md5s.contains(hash));

        if post_hit || media_hit || md5_hit {
            scores[idx] = None;
            if post_hit {
                dropped_post += 1;
            } else if media_hit {
                dropped_media += 1;
            } else {
                dropped_md5 += 1;
            }
            if rank < 50 {
                dropped_top_50 += 1;
            }
            if rank < 150 {
                dropped_top_150 += 1;
            }
            continue;
        }

        if orig_post_id != 0 {
            seen_posts.insert(orig_post_id);
        }
        if quoted_post_id != 0 {
            seen_posts.insert(quoted_post_id);
        }
        for &id in source_post_ids {
            if id != 0 {
                seen_posts.insert(id);
            }
        }
        for &id in media_ids {
            if id != 0 {
                seen_media.insert(id);
            }
        }
        if use_md5 {
            for hash in md5s {
                if !hash.is_empty() {
                    seen_md5s.insert(hash.clone());
                }
            }
        }
    }

    if candidates_with_media > 0 {
        CONTENT_DEDUP_CANDIDATES_WITH_MEDIA.inc_by(candidates_with_media);
    }
    let total_dropped = dropped_post + dropped_media + dropped_md5;
    if dropped_post > 0 {
        CONTENT_DEDUP_DROPPED
            .with_label_values(&["post"])
            .inc_by(dropped_post);
    }
    if dropped_media > 0 {
        CONTENT_DEDUP_DROPPED
            .with_label_values(&["media"])
            .inc_by(dropped_media);
    }
    if dropped_md5 > 0 {
        CONTENT_DEDUP_DROPPED
            .with_label_values(&["md5"])
            .inc_by(dropped_md5);
    }
    CONTENT_DEDUP_DROPPED_IN_TOP_K
        .with_label_values(&["50"])
        .observe(dropped_top_50 as f64);
    CONTENT_DEDUP_DROPPED_IN_TOP_K
        .with_label_values(&["150"])
        .observe(dropped_top_150 as f64);
    let outcome = if total_dropped > 0 {
        "applied"
    } else {
        "no_drops"
    };
    CONTENT_DEDUP_REQUESTS.with_label_values(&[outcome]).inc();
}"##

-- vm-ranker/scoring/critic.rs
reply_item criticApply r##"pub(crate) fn apply(req: &RankRequest, params: Option<&Params>, scores: &mut [Option<f64>]) {
    let Some(params) = params else {
        return;
    };
    let weight = params.get(CriticWeight);
    let pool_top_k = params.get(CriticPoolTopK) as usize;
    if !weight.is_finite() || weight == 0.0 || pool_top_k == 0 || scores.is_empty() {
        return;
    }

    let mut eligible: Vec<(usize, f64)> = scores
        .iter()
        .enumerate()
        .filter_map(|(i, s)| (*s).filter(|&v| v.is_finite() && v > 0.0).map(|v| (i, v)))
        .collect();
    eligible.sort_unstable_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
    eligible.truncate(pool_top_k);
    if eligible.len() < 2 {
        return;
    }

    let score_sd = std_dev(eligible.iter().map(|&(_, s)| s));
    if score_sd == 0.0 {
        return;
    }

    let mut scored: Vec<(usize, f64, f64)> = Vec::with_capacity(eligible.len());
    for &(i, s) in &eligible {
        let Some(cand) = req.candidates.get(i) else {
            continue;
        };
        if cand.experiment_payload.is_empty() {
            continue;
        }
        let Some(v) = CandidatePayload::decode(cand.experiment_payload.as_ref())
            .ok()
            .and_then(|p| p.critic_value)
            .map(f64::from)
            .filter(|v| v.is_finite())
        else {
            continue;
        };
        scored.push((i, s, v));
    }
    if scored.len() < 2 {
        return;
    }

    let mean = scored.iter().map(|&(_, _, v)| v).sum::<f64>() / scored.len() as f64;
    let crit_sd = std_dev(scored.iter().map(|&(_, _, v)| v));
    if crit_sd == 0.0 {
        return;
    }

    for (i, s, v) in scored {
        let adjusted = s + weight * score_sd * (v - mean) / crit_sd;
        scores[i] = Some(adjusted.max(MIN_ADJUSTED_SCORE));
    }
}"##

-- vm-ranker/ranking_config.rs
reply_item authorRules r##"pub fn author_rules(&self) -> &AuthorRulesEvaluator {
        &self.author_rules
    }"##

-- vm-ranker/ranker_service.rs
reply_item handler r##"async fn rank(&self, request: Request<RankRequest>) -> Result<Response<RankResponse>, Status> {
        let req = request.into_inner();
        let value_model_id = req.value_model_id.clone();
        let model_id = if value_model_id.is_empty() {
            "unknown"
        } else {
            &value_model_id
        };

        SCORE_REQUESTS.with_label_values(&[model_id]).inc();

        let viewer_id = req.viewer_id;

        let _permit = match self.request_semaphore.try_acquire() {
            Ok(permit) => {
                IN_FLIGHT_REQUESTS.inc();
                permit
            }
            Err(_) => {
                REJECTED_REQUESTS.with_label_values(&[model_id]).inc();
                return Err(Status::resource_exhausted(
                    "Server at capacity, please retry",
                ));
            }
        };

        struct InFlightGuard;
        impl Drop for InFlightGuard {
            fn drop(&mut self) {
                IN_FLIGHT_REQUESTS.dec();
            }
        }
        let _guard = InFlightGuard;
        let _timer = Timer::new(SCORE_DURATION.with_label_values(&[model_id]).clone());

        let num_candidates = req.candidates.len();
        SCORE_CANDIDATES_IN
            .with_label_values(&[model_id])
            .observe(num_candidates as f64);
        let ctx = RankContext {
            dpp: self.dpp.clone(),
            debias: DebiasModels {
                user: self.user_debias.as_ref().and_then(|store| store.model()),
                user_alt: self
                    .user_debias_alt
                    .as_ref()
                    .and_then(|store| store.model()),
                user_changed_at_ms: self
                    .user_debias
                    .as_ref()
                    .map_or(0, |store| store.changed_at_ms()),
            },
            config: self.config.clone(),
        };
        let result = crate::scoring::rank(req, ctx).await.map_err(|e| {
            warn!(
                "rank failed: viewer={} value_model_id='{}': {}",
                viewer_id, model_id, e
            );
            SCORE_ERRORS.with_label_values(&[model_id]).inc();
            Status::internal(e)
        })?;

        if rand::rng().random_ratio(1, 1000) {
            info!(
                "rank: viewer={} model={} candidates={}",
                viewer_id, model_id, num_candidates
            );
        }

        let mut top: Vec<&RankedCandidate> = result.iter().collect();
        top.sort_by(|a, b| {
            b.score
                .partial_cmp(&a.score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        for s in top.iter().take(50) {
            debug!("  tweet={} score={:.6}", s.tweet_id, s.score);
        }

        Ok(Response::new(RankResponse { candidates: result }))
    }"##

end ReplyPathProof.Src
