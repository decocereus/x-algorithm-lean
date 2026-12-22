import ColdProof.Semantics

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
`checks/ColdStartSelection.py` writes this file and compares every byte with upstream.
-/
namespace ColdProof.Src
open ScoringInputs
set_option maxRecDepth 100000

open Lean in
/-- `read_item`, and its theorem `X.reads` once more as `X.parses`, where `Inventory/Audit.lean` looks for it. -/
macro "cold_item " n:ident s:str : command => do
  let of (x : Name) := mkIdentFrom n (n.getId ++ x)
  `(read_item $n $s
    theorem $(of `parses) : readItem $(of `src) = some $n := $(of `reads))

-- home-mixer/scorers/author_cold_start.rs
cold_item read r##"    fn read(query: &ScoredPostsQuery) -> Self {
        Self {
            enabled: query.params.get(EnableViewerColdStart),
            tracked_ids: query.params.get(ColdStartTrackedIds),
            arm: viewer_arm(query),
            follower_cap: query.params.get(ColdStartFollowerCap),
            impression_threshold: query.params.get(ColdStartImpressionThreshold) as u64,
            max_post_age: Duration::from_secs(query.params.get(ColdStartMaxPostAgeSecs)),
            max_position_ratio: query.params.get(LowImpressionsMaxPositionRatio),
            slot_min: query.params.get(ColdStartSlotMin) as usize,
            slot_max: query.params.get(ColdStartSlotMax) as usize,
            use_thompson_sampling: query.params.get(EnableColdStartThompsonSampling),
            beta_alpha0: query.params.get(ColdStartBetaAlpha0),
            beta_beta0: query.params.get(ColdStartBetaBeta0),
            impression_scale: query.params.get(ColdStartImpressionScale),
            ts_top_k: query.params.get(ColdStartTsTopK) as usize,
            viewer_languages: viewer_languages(query),
        }
    }"##
cold_item textless r##"const TEXTLESS_LANGUAGES: [&str; 9] = [
    "art",
    "art-x-emoji",
    "qam",
    "qct",
    "qht",
    "qme",
    "qst",
    "und",
    "zxx",
];"##
cold_item viewerLanguages r##"fn viewer_languages(query: &ScoredPostsQuery) -> Option<HashSet<String>> {
    let languages = query.understood_languages.as_ref()?;
    languages
        .iter()
        .any(|language| !TEXTLESS_LANGUAGES.contains(&language.as_str()))
        .then(|| languages.iter().cloned().collect())
}"##
cold_item aliases r##"const TWEET_LANGUAGE_ALIASES: [(&str, &str); 16] = [
    ("ar-x-fm", "ar"),
    ("en-gb", "en"),
    ("en-ss", "en"),
    ("en-xx", "en"),
    ("eo", "en"),
    ("fil", "tl"),
    ("ga", "en"),
    ("gl", "sp"),
    ("he", "iw"),
    ("hr", "en"),
    ("id", "in"),
    ("msa", "ms"),
    ("sq", "en"),
    ("xx-lc", "en"),
    ("zh-cn", "zh"),
    ("zh-tw", "zh"),
];"##
cold_item readable r##"fn readable_by_viewer(viewer_languages: &HashSet<String>, candidate: &PostCandidate) -> bool {
    candidate.language_code.as_ref().is_none_or(|language| {
        let lowercase = language.to_ascii_lowercase();
        let normalized = TWEET_LANGUAGE_ALIASES
            .iter()
            .find(|(alias, _)| *alias == lowercase)
            .map_or(language.as_str(), |(_, tweet_language)| tweet_language);
        viewer_languages.contains(normalized)
    })
}"##
cold_item viewerArm r##"fn viewer_arm(query: &ScoredPostsQuery) -> ViewerArm {
    let is_treatment = query.params.get(PhoenixMoeCodivertViewerIsTreatment);
    let is_control = query.params.get(PhoenixMoeCodivertViewerIsControl);
    match (is_treatment, is_control) {
        (true, _) => ViewerArm::Treatment,
        (false, true) => ViewerArm::Control,
        (false, false) => ViewerArm::Holdout,
    }
}"##
cold_item positions r##"fn positions_among_nonzero(scores: &[f64]) -> (Vec<usize>, usize) {
    let mut order: Vec<usize> = scores
        .iter()
        .enumerate()
        .filter(|(_, s)| **s != 0.0)
        .map(|(i, _)| i)
        .collect();
    order.sort_by(|&a, &b| scores[b].total_cmp(&scores[a]).then(a.cmp(&b)));
    let nonzero = order.len();
    let mut positions = vec![usize::MAX; scores.len()];
    for (position, &i) in order.iter().enumerate() {
        positions[i] = position;
    }
    (positions, nonzero)
}"##
cold_item baseEligible r##"fn cold_start_base_eligible(c: &PostCandidate, follower_cap: i64) -> bool {
    c.in_reply_to_tweet_id.is_none()
        && c.retweeted_tweet_id.is_none()
        && c.author_followers_count
            .is_some_and(|followers| (followers as i64) <= follower_cap)
}"##
cold_item authorCorpus r##"fn author_corpus(
    author_rules: &AuthorRulesEvaluator,
    candidates: &[PostCandidate],
) -> Vec<AuthorCorpus> {
    let mut by_author = HashMap::<u64, AuthorCorpus>::new();
    candidates
        .iter()
        .map(|c| {
            *by_author.entry(c.author_id).or_insert_with(|| {
                let is_treatment = author_rules.get(c.author_id, AuthorIsTreatment);
                let is_control = author_rules.get(c.author_id, AuthorIsControl);
                match (is_treatment, is_control) {
                    (true, _) => AuthorCorpus::Treatment,
                    (false, true) => AuthorCorpus::Control,
                    (false, false) => AuthorCorpus::NotBucketed,
                }
            })
        })
        .collect()
}"##
cold_item target r##"fn cold_start_target(params: &ColdStartParams, scores: &[f64]) -> Option<(usize, f64)> {
    let mut ranked = scores.to_vec();
    ranked.sort_by(|a, b| b.total_cmp(a));
    let hi = params.slot_max.min(ranked.len());
    let lo = params.slot_min.min(hi);
    if lo >= hi {
        return None;
    }
    let rank = rand::rng().random_range(lo..hi);
    Some((rank, ranked[rank]))
}"##
cold_item corpusEligible r##"fn cold_start_corpus_eligible(arm: ViewerArm, corpus: AuthorCorpus) -> bool {
    match arm {
        ViewerArm::Holdout => true,
        ViewerArm::Control => corpus == AuthorCorpus::Control,
        ViewerArm::Treatment => corpus == AuthorCorpus::Treatment,
    }
}"##
cold_item pickByScore r##"fn pick_by_score(eligible: &[usize], scores: &[f64]) -> Option<usize> {
    eligible
        .iter()
        .copied()
        .max_by(|&i, &j| scores[i].total_cmp(&scores[j]).then(i.cmp(&j)))
}"##
cold_item sampleReward r##"fn sample_reward<R: Rng + ?Sized>(
    candidate: &PostCandidate,
    alpha0: f64,
    beta0: f64,
    scale: f64,
    rng: &mut R,
) -> f64 {
    let n = scale * candidate.view_count_on_home.unwrap_or(0) as f64;
    let x = (candidate.fav_count.unwrap_or(0).max(0) as f64).min(n);
    let alpha = alpha0 + x;
    let beta = beta0 + (n - x).max(0.0);
    Beta::new(alpha, beta).map(|d| d.sample(rng)).unwrap_or(0.5)
}"##
cold_item pickThompson r##"fn pick_thompson<R: Rng + ?Sized>(
    eligible: &[usize],
    candidates: &[PostCandidate],
    scores: &[f64],
    alpha0: f64,
    beta0: f64,
    scale: f64,
    top_k: usize,
    rng: &mut R,
) -> Option<usize> {
    if eligible.is_empty() {
        return None;
    }
    if top_k == 0 || alpha0 <= 0.0 || beta0 <= 0.0 {
        return pick_by_score(eligible, scores);
    }
    let mut sampled: Vec<(usize, f64)> = eligible
        .iter()
        .map(|&i| (i, sample_reward(&candidates[i], alpha0, beta0, scale, rng)))
        .collect();
    sampled.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
    let k = top_k.min(sampled.len());
    sampled[..k]
        .iter()
        .map(|(i, _)| *i)
        .max_by(|&i, &j| scores[i].total_cmp(&scores[j]).then(i.cmp(&j)))
}"##
cold_item applyColdStart r##"fn apply_cold_start(
    params: &ColdStartParams,
    candidates: &[PostCandidate],
    scores: &[f64],
    corpus: &[AuthorCorpus],
    target: f64,
) -> (Vec<f64>, Option<usize>) {
    let arm = params.arm;
    let (positions, nonzero) = positions_among_nonzero(scores);
    let max_cold_start_slot = (params.max_position_ratio * nonzero as f64) as usize;

    let eligible: Vec<usize> = candidates
        .iter()
        .enumerate()
        .filter(|(i, c)| {
            cold_start_base_eligible(c, params.follower_cap)
                && cold_start_corpus_eligible(arm, corpus[*i])
                && duration_since_creation_opt(c.tweet_id)
                    .is_some_and(|age| age <= params.max_post_age)
                && positions[*i] < max_cold_start_slot
                && c.view_count_on_home
                    .is_some_and(|imp| imp < params.impression_threshold)
                && params
                    .viewer_languages
                    .as_ref()
                    .is_none_or(|viewer| readable_by_viewer(viewer, c))
        })
        .map(|(i, _)| i)
        .collect();

    let best_idx = if params.use_thompson_sampling {
        pick_thompson(
            &eligible,
            candidates,
            scores,
            params.beta_alpha0,
            params.beta_beta0,
            params.impression_scale,
            params.ts_top_k,
            &mut rand::rng(),
        )
    } else {
        pick_by_score(&eligible, scores)
    };

    let Some(best_idx) = best_idx else {
        return (scores.to_vec(), None);
    };

    let mut effective = scores.to_vec();
    effective[best_idx] = effective[best_idx].max(target);
    record_cold_started_posts(arm.as_str(), 1);
    (effective, Some(best_idx))
}"##
cold_item unchanged r##"    fn unchanged(scores: &[f64]) -> Self {
        Self {
            scores: scores.to_vec(),
            lift: None,
        }
    }"##
cold_item liftToRank r##"    pub fn lift_to_rank(&self, index: usize) -> Option<u32> {
        self.lift
            .as_ref()
            .filter(|lift| lift.index == index)
            .map(|lift| lift.rank as u32)
    }"##
cold_item applyWithDecisions r##"    pub(crate) fn apply_with_decisions(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
        scores: &[f64],
    ) -> ColdStartOutcome {
        if query.is_topic_request() {
            return ColdStartOutcome::unchanged(scores);
        }
        let outcome = self.decide(query, candidates, scores);
        record_cold_start_slot(query, outcome.lift.is_some());
        outcome
    }"##
cold_item decide r##"    fn decide(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
        scores: &[f64],
    ) -> ColdStartOutcome {
        let params = ColdStartParams::read(query);
        record_tracked_ids(candidates, &params.tracked_ids);
        let corpus = match params.arm {
            ViewerArm::Holdout => vec![AuthorCorpus::NotBucketed; candidates.len()],
            ViewerArm::Control | ViewerArm::Treatment => {
                author_corpus(&self.author_rules, candidates)
            }
        };

        if !params.enabled {
            return ColdStartOutcome::unchanged(scores);
        }

        match cold_start_target(&params, scores) {
            Some((rank, target)) => {
                let (lifted, index) =
                    apply_cold_start(&params, candidates, scores, &corpus, target);
                ColdStartOutcome {
                    scores: lifted,
                    lift: index.map(|index| ColdStartLift { index, rank }),
                }
            }
            None => ColdStartOutcome::unchanged(scores),
        }
    }"##

-- home-mixer/models/query.rs
cold_item isTopicRequest r##"    pub fn is_topic_request(&self) -> bool {
        !self.topic_ids.is_empty()
    }"##

-- home-mixer/params/param.rs
cold_item pEnableViewerColdStart r##"param!(
    EnableViewerColdStart,
    bool,
    "rust_home_mixer_enable_viewer_cold_start_boost",
    true
);"##
cold_item pColdStartTrackedIds r##"param!(
    ColdStartTrackedIds,
    String,
    "rust_home_mixer_cold_start_tracked_ids",
    ""
);"##
cold_item pColdStartFollowerCap r##"param!(
    ColdStartFollowerCap,
    i64,
    "rust_home_mixer_cold_start_follower_cap",
    50000
);"##
cold_item pColdStartImpressionThreshold r##"param!(
    ColdStartImpressionThreshold,
    u32,
    "rust_home_mixer_cold_start_impression_threshold",
    200
);"##
cold_item pColdStartMaxPostAgeSecs r##"param!(
    ColdStartMaxPostAgeSecs,
    u64,
    "rust_home_mixer_cold_start_max_post_age_secs",
    7200
);"##
cold_item pLowImpressionsMaxPositionRatio r##"param!(
    LowImpressionsMaxPositionRatio,
    f64,
    "rust_home_mixer_low_impressions_max_boost_position_ratio",
    0.97
);"##
cold_item pColdStartSlotMin r##"param!(
    ColdStartSlotMin,
    u32,
    "rust_home_mixer_cold_start_slot_min",
    15
);"##
cold_item pColdStartSlotMax r##"param!(
    ColdStartSlotMax,
    u32,
    "rust_home_mixer_cold_start_slot_max",
    16
);"##
cold_item pEnableColdStartThompsonSampling r##"param!(
    EnableColdStartThompsonSampling,
    bool,
    "rust_home_mixer_enable_cold_start_thompson_sampling",
    true
);"##
cold_item pColdStartBetaAlpha0 r##"param!(
    ColdStartBetaAlpha0,
    f64,
    "rust_home_mixer_cold_start_beta_alpha0",
    0.75
);"##
cold_item pColdStartBetaBeta0 r##"param!(
    ColdStartBetaBeta0,
    f64,
    "rust_home_mixer_cold_start_beta_beta0",
    49.25
);"##
cold_item pColdStartImpressionScale r##"param!(
    ColdStartImpressionScale,
    f64,
    "rust_home_mixer_cold_start_impression_scale",
    1.0
);"##
cold_item pColdStartTsTopK r##"param!(
    ColdStartTsTopK,
    u32,
    "rust_home_mixer_cold_start_ts_top_k",
    2
);"##
cold_item pPhoenixMoeCodivertViewerIsTreatment r##"param!(
    PhoenixMoeCodivertViewerIsTreatment,
    bool,
    "rust_home_mixer_phoenix_moe_codivert_viewer_is_treatment",
    false
);"##
cold_item pPhoenixMoeCodivertViewerIsControl r##"param!(
    PhoenixMoeCodivertViewerIsControl,
    bool,
    "rust_home_mixer_phoenix_moe_codivert_viewer_is_control",
    false
);"##

end ColdProof.Src
