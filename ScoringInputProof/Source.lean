import ScoringInputProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122
(Apache-2.0). checks/ScoringInputs.py compares every item with upstream.

`rust_item` stores the text, parses it with `Bridge.parseItem` in the kernel and
keeps the tree. `read_item` does the same with `ScoringInputs.readItem`, for the
items that `Bridge.accepts` refuses or whose `>>` its grammar lacks. `accepts` protects
`Bridge.eval`, which does not run these items.
-/
namespace ScoringInputs.Src
open Bridge
set_option maxRecDepth 100000

-- vm-ranker/ranking_config.rs
rust_item firstSnowflake r##"const FIRST_SNOWFLAKE_ID: u64 = 362_387_865_600_000;"##

-- vm-ranker/ranking_config.rs
rust_item snowflakeShift r##"const SNOWFLAKE_TIMESTAMP_SHIFT: u32 = 22;"##

-- vm-ranker/ranking_config.rs
rust_item twepoch r##"const TWEPOCH_MS: i64 = 1_288_834_974_657;"##

-- vm-ranker/ranking_config.rs
read_item snowflakeCreationMs r##"pub fn snowflake_creation_ms(id: u64) -> Option<i64> {
    (id >= FIRST_SNOWFLAKE_ID).then(|| (id >> SNOWFLAKE_TIMESTAMP_SHIFT) as i64 + TWEPOCH_MS)
}"##

-- vm-ranker/scoring/value_model.rs
rust_item minFollowing r##"const NEW_USER_MIN_FOLLOWING: u32 = 5;"##

-- vm-ranker/scoring/value_model.rs
rust_item sampleRate r##"const SCORE_METRICS_SAMPLE_RATE: f64 = 0.01;"##

-- xai-value-model/inputs.rs
read_item factorsNew r##"pub fn new(engagement: f64, dwell_time: f64) -> Option<Self> {
        let valid = |f: f64| f.is_finite() && f >= 0.0;
        (valid(engagement) && valid(dwell_time)).then_some(Self {
            engagement,
            dwell_time,
        })
    }"##

-- xai-value-model/inputs.rs
rust_item contextDefault r##"fn default() -> Self {
        Self {
            effective_oon_weight: 1.0,
            oon_factors: None,
            in_network_factors: None,
        }
    }"##

-- vm-ranker/scoring/value_model.rs
read_item classFactors r##"fn class_factors(engagement: f64, dwell_time: f64, single: f64) -> Option<ClassFactors> {
    let configured = |factor: f64| factor.is_finite() && factor >= 0.0;
    if !configured(engagement) && !configured(dwell_time) {
        return None;
    }
    let or_single = |factor: f64| if configured(factor) { factor } else { single };
    ClassFactors::new(or_single(engagement), or_single(dwell_time))
}"##

-- vm-ranker/scoring/value_model.rs
read_item scoringContext r##"pub fn scoring_context(req: &RankRequest, params: &Params) -> QueryScoringContext {
    if req.topic_request {
        return QueryScoringContext {
            effective_oon_weight: params.get(TopicOonWeightFactor),
            ..Default::default()
        };
    }
    let now_ms = req
        .viewer
        .as_ref()
        .map_or_else(|| now_ms() as i64, |v| v.now_ms);
    let account_age_secs = snowflake_creation_ms(req.viewer_id)
        .map(|created| now_ms - created)
        .filter(|&age| age >= 0)
        .map(|age| (age / 1000) as u64);
    let is_eligible_new_user = account_age_secs
        .is_some_and(|age| age < params.get(NewUserAgeThresholdSecs))
        && req.viewer_following_count >= NEW_USER_MIN_FOLLOWING;
    if is_eligible_new_user {
        return QueryScoringContext {
            effective_oon_weight: params.get(NewUserOonWeightFactor),
            ..Default::default()
        };
    }
    let oon_weight = params.get(OonWeightFactor);
    QueryScoringContext {
        effective_oon_weight: oon_weight,
        oon_factors: class_factors(
            params.get(OonEngagementWeightFactor),
            params.get(OonDwellTimeWeightFactor),
            oon_weight,
        ),
        in_network_factors: class_factors(
            params.get(InNetworkEngagementWeightFactor),
            params.get(InNetworkDwellTimeWeightFactor),
            1.0,
        ),
    }
}"##

-- xai-value-model/proto.rs
rust_item phoenixFrom r##"fn from(s: &pb::PhoenixScores) -> Self {
        Self {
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

-- xai-value-model/proto.rs
rust_item fromRankCandidate r##"pub fn from_rank_candidate(c: &pb::RankCandidate, min_video_duration_ms: i32) -> Self {
        Self {
            phoenix_scores: c
                .phoenix_scores
                .as_ref()
                .map(PhoenixScores::from)
                .unwrap_or_default(),
            author_id: c.author_id,
            in_network: Some(c.in_network),
            is_reply: c.is_reply,
            is_retweet: c.is_retweet,
            is_mutual_follow_author: c.is_mutual_follow_author,
            vqv_eligible: c
                .min_video_duration_ms
                .is_some_and(|ms| ms > min_video_duration_ms),
            quoted_vqv_eligible: true,
            min_video_duration_ms: c.min_video_duration_ms,
            cold_start_lift_to_rank: c.cold_start_lift_to_rank,
            weighted_score: c.weighted_score,
            author_exploration_bonus: 0.0,
            user_video_continuation_secs: None,
            future_time_5m_centered_secs: None,
        }
    }"##

-- vm-ranker/scoring/value_model.rs
rust_item excludeHeads r##"fn exclude_ineligible_heads(candidate: &RankCandidate, scores: &mut PhoenixScores) -> [bool; 3] {
    if candidate.experiment_payload.is_empty() {
        return [false; 3];
    }
    let Ok(payload) = CandidatePayload::decode(candidate.experiment_payload.as_ref()) else {
        return [false; 3];
    };
    if payload.reply_ineligible {
        scores.reply_score = None;
    }
    if payload.share_ineligible {
        scores.share_score = None;
        scores.share_via_dm_score = None;
        scores.share_via_copy_link_score = None;
    }
    if payload.click_ineligible {
        scores.click_score = None;
        scores.click_dwell_time = None;
    }
    [
        payload.reply_ineligible,
        payload.share_ineligible,
        payload.click_ineligible,
    ]
}"##

-- vm-ranker/scoring/value_model.rs
read_item candidateInputs r##"pub fn candidate_inputs(
    req: &RankRequest,
    params: &Params,
    weights: &ValueModelWeights,
) -> Vec<CandidateScoringInputs> {
    let exclude_ineligible = params.get(ExcludeIneligibleEngagementHeads);
    let mut excluded = [0u64; 3];
    let inputs = req
        .candidates
        .iter()
        .map(|c| {
            let mut inputs =
                CandidateScoringInputs::from_rank_candidate(c, weights.min_video_duration_ms);
            if exclude_ineligible {
                let flagged = exclude_ineligible_heads(c, &mut inputs.phoenix_scores);
                for (count, flagged) in excluded.iter_mut().zip(flagged) {
                    *count += u64::from(flagged);
                }
            }
            inputs
        })
        .collect();
    for (head, count) in ["reply", "share", "click"].into_iter().zip(excluded) {
        if count > 0 {
            INELIGIBLE_HEAD_CANDIDATES
                .with_label_values(&[head])
                .inc_by(count);
        }
    }
    inputs
}"##

-- xai-value-model/scoring.rs
read_item setFuture r##"pub fn set_future_time_5m_centered_secs(candidates: &mut [CandidateScoringInputs]) {
    let (sum, count) = candidates
        .iter()
        .filter_map(|c| c.phoenix_scores.home_future_time_5m_secs)
        .filter(|secs| secs.is_finite())
        .fold((0.0, 0u32), |(sum, count), secs| (sum + secs, count + 1));
    let mean = (count > 0).then(|| sum / f64::from(count));
    for c in candidates {
        let secs = c
            .phoenix_scores
            .home_future_time_5m_secs
            .filter(|secs| secs.is_finite());
        c.future_time_5m_centered_secs = secs.zip(mean).map(|(secs, mean)| secs - mean);
    }
}"##

-- xai-value-model/scoring.rs
read_item setUserVideo r##"pub fn set_user_video_continuation(candidates: &mut [CandidateScoringInputs]) {
    let (open_weighted_secs, opens) = candidates
        .iter()
        .filter_map(|c| {
            let scores = &c.phoenix_scores;
            Some((
                scores.video_open_score?,
                scores.home_video_continuation_secs?,
            ))
        })
        .fold((0.0, 0.0), |(secs, opens), (open, continuation)| {
            (secs + open * continuation, opens + open)
        });
    let user_secs = (opens > 0.0).then(|| open_weighted_secs / opens);
    for c in candidates {
        c.user_video_continuation_secs = user_secs;
    }
}"##

-- vm-ranker/scoring/value_model.rs
read_item setBonuses r##"fn set_author_exploration_bonuses(
    author_rules: &AuthorRulesEvaluator,
    inputs: &mut [CandidateScoringInputs],
) {
    let mut by_author = HashMap::new();
    let mut with_bonus = 0;
    for c in inputs.iter_mut() {
        let bonus = *by_author
            .entry(c.author_id)
            .or_insert_with(|| author_rules.get(c.author_id, AuthorExplorationBonus));
        c.author_exploration_bonus = if bonus.is_finite() { bonus } else { 0.0 };
        with_bonus += u64::from(c.author_exploration_bonus != 0.0);
    }
    AUTHOR_EXPLORATION_CANDIDATES
        .with_label_values(&["non_zero"])
        .inc_by(with_bonus);
    AUTHOR_EXPLORATION_CANDIDATES
        .with_label_values(&["zero"])
        .inc_by(inputs.len() as u64 - with_bonus);
}"##

-- vm-ranker/scoring/value_model.rs
read_item computeOrFallback r##"fn compute_or_fallback(
    req: &RankRequest,
    params: Option<&Params>,
    author_rules: Option<&AuthorRulesEvaluator>,
    debias: &DebiasModels,
) -> Result<ValueModelOutput, Fallback> {
    let params = params.ok_or_else(|| Fallback::new("no_config", ""))?;
    let weights = weights_from_params(params, req.viewer_id);
    let ctx = scoring_context(req, params);
    if !weights.multiplicative && !weights.multiplier_pre_offset {
        for (class, factors) in [
            ("oon", ctx.oon_factors),
            ("in_network", ctx.in_network_factors),
        ] {
            if factors.is_some() {
                VALUE_MODEL_CLASS_FACTORS.with_label_values(&[class]).inc();
            }
        }
    }
    let mut inputs = candidate_inputs(req, params, &weights);
    if weights.future_time_5m != 0.0 {
        set_future_time_5m_centered_secs(&mut inputs);
    }
    if weights.user_video_continuation != 0.0 {
        set_user_video_continuation(&mut inputs);
    }
    if let Some(author_rules) = author_rules {
        set_author_exploration_bonuses(author_rules, &mut inputs);
    }

    let raw = compute_value_scores(&weights, &ctx, &inputs);
    if rand::random_bool(SCORE_METRICS_SAMPLE_RATE) {
        record_score_metrics(&inputs, &raw);
    }
    let cached_weighted = !weights.multiplicative
        && !inputs.is_empty()
        && inputs.iter().all(|c| c.weighted_score.is_some());
    let stage = if cached_weighted {
        "cached_weighted"
    } else {
        "heads"
    };
    VALUE_MODEL_STAGE.with_label_values(&[stage]).inc();
    if cached_weighted && !req.include_top_heads {
        return Ok(ValueModelOutput {
            weighted: raw.weighted,
            scores: raw.scores,
            debiased: false,
            top_heads: None,
        });
    }

    let recentered = debias::recenter(req, params, debias, &inputs);
    let scored_inputs = recentered.as_deref().unwrap_or(&inputs);
    let top_heads = req.include_top_heads.then(|| {
        scored_inputs
            .iter()
            .map(|c| top_heads(&weights, c, req.include_all_heads))
            .collect()
    });
    if cached_weighted || recentered.is_none() {
        return Ok(ValueModelOutput {
            weighted: raw.weighted,
            scores: raw.scores,
            debiased: false,
            top_heads,
        });
    }
    let debiased = compute_value_scores(&weights, &ctx, scored_inputs);
    Ok(ValueModelOutput {
        weighted: debiased.weighted,
        scores: debiased.scores,
        debiased: true,
        top_heads,
    })
}"##

-- vm-ranker/scoring/value_model.rs
rust_item fallbackNew r##"fn new(reason: &'static str, detail: impl Into<String>) -> Self {
        Self {
            reason,
            detail: detail.into(),
        }
    }"##

-- vm-ranker/scoring/value_model.rs
rust_item compute r##"pub fn compute(
    req: &RankRequest,
    params: Option<&Params>,
    author_rules: Option<&AuthorRulesEvaluator>,
    compute_value_model: bool,
    debias: &DebiasModels,
) -> Option<ValueModelOutput> {
    if !compute_value_model {
        record_request("passthrough", false);
        return None;
    }
    match compute_or_fallback(req, params, author_rules, debias) {
        Ok(output) => {
            record_request("value_model", output.debiased);
            Some(output)
        }
        Err(fallback) => {
            record_request("fallback", false);
            record_fallback(&fallback, req.viewer_id);
            None
        }
    }
}"##

-- vm-ranker/scoring/mod.rs
rust_item servedPreDpp r##"fn served_pre_dpp_scores(
    req: &RankRequest,
    value_model: Option<&ValueModelOutput>,
) -> Vec<Option<f64>> {
    match value_model {
        Some(vm) => vm.scores.iter().copied().map(Some).collect(),
        None => req.candidates.iter().map(|c| c.score).collect(),
    }
}"##

end ScoringInputs.Src
