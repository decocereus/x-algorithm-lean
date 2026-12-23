import PageProof.Syntax

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
`checks/PageRerank.py` compares every byte with upstream. `page_item` is `PageProof.parseItem` and `rust_item` is `Bridge.parseItem`.
The two `update` texts are in `OutcomeProof/Source.lean`.
-/
namespace PageProof.Src
set_option maxRecDepth 100000

-- home-mixer/scorers/page_decode_rerank_scorer.rs

page_item byScoreDesc r##"fn by_score_desc(a: Option<f64>, b: Option<f64>) -> Ordering {
    let a = a.unwrap_or(f64::NEG_INFINITY);
    let b = b.unwrap_or(f64::NEG_INFINITY);
    b.partial_cmp(&a).unwrap_or(Ordering::Equal)
}"##

page_item decodedOnTop r##"pub(crate) fn decoded_on_top(
    scores: &[Option<f64>],
    slots: &[Option<u32>],
) -> Option<Vec<Option<f64>>> {
    let mut picks: Vec<(u32, usize)> = slots
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| slot.map(|slot| (slot, index)))
        .collect();
    if picks.is_empty() {
        return None;
    }
    picks.sort_unstable();

    let mut by_score: Vec<usize> = (0..scores.len()).collect();
    by_score.sort_unstable_by(|&a, &b| by_score_desc(scores[a], scores[b]).then(a.cmp(&b)));

    let mut is_picked = vec![false; scores.len()];
    for &(_, index) in &picks {
        is_picked[index] = true;
    }
    let order = picks
        .iter()
        .map(|&(_, index)| index)
        .chain(by_score.iter().copied().filter(|&index| !is_picked[index]));
    let mut reranked = vec![None; scores.len()];
    for (rank, index) in order.enumerate() {
        reranked[index] = scores[by_score[rank]];
    }
    Some(reranked)
}"##

page_item recordRerank r##"fn record_rerank(metric: &str, query: &ScoredPostsQuery, value: u64) {
    if let Some(receiver) = global_stats_receiver() {
        let request = if query.has_cached_posts {
            "cached"
        } else {
            "fresh"
        };
        receiver.incr(metric, &[("request", request)], value);
    }
}"##

rust_item picksApplied r##"const PICKS_APPLIED_METRIC: &str = "PageDecodeRerank.picks_applied";"##

rust_item failOpen r##"const FAIL_OPEN_METRIC: &str = "PageDecodeRerank.fail_open";"##

rust_item decodeEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePageDecodeRerank)
    }"##

page_item decodeScore r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let scores: Vec<Option<f64>> = candidates.iter().map(|c| c.score).collect();
        let slots: Vec<Option<u32>> = candidates.iter().map(|c| c.page_decode_slot).collect();
        let reranked = match decoded_on_top(&scores, &slots) {
            Some(reranked) => {
                record_rerank(
                    PICKS_APPLIED_METRIC,
                    query,
                    slots.iter().flatten().count() as u64,
                );
                reranked
            }
            None => {
                record_rerank(FAIL_OPEN_METRIC, query, 1);
                scores
            }
        };
        reranked
            .into_iter()
            .map(|score| {
                Ok(PostCandidate {
                    score,
                    ..Default::default()
                })
            })
            .collect()
    }"##

-- home-mixer/scorers/page_rl_exploration_scorer.rs

rust_item minTemperature r##"const MIN_TEMPERATURE: f64 = 1e-6;"##

rust_item requestsMetric r##"const REQUESTS_METRIC: &str = "PageRlExploration.requests";"##

page_item samplePlackettLuce r##"fn sample_plackett_luce<R: Rng>(logits: &[f64], rng: &mut R) -> Vec<SlotPick> {
    let mut remaining: Vec<usize> = (0..logits.len()).collect();
    let mut picks = Vec::with_capacity(logits.len());

    while !remaining.is_empty() {
        let max_logit = remaining
            .iter()
            .map(|&i| logits[i])
            .fold(f64::NEG_INFINITY, f64::max);
        let weights: Vec<f64> = remaining
            .iter()
            .map(|&i| (logits[i] - max_logit).exp())
            .collect();
        let total: f64 = weights.iter().sum();

        let mut draw = rng.random::<f64>() * total;
        let mut chosen = remaining.len() - 1;
        for (j, w) in weights.iter().enumerate() {
            draw -= w;
            if draw <= 0.0 {
                chosen = j;
                break;
            }
        }

        picks.push(SlotPick {
            pool_index: remaining[chosen],
            prob: weights[chosen] / total,
        });
        remaining.remove(chosen);
    }

    picks
}"##

page_item topKByScore r##"fn top_k_by_score(scores: &[Option<f64>], k: usize) -> Vec<usize> {
    let cmp = |a: &usize, b: &usize| {
        let sa = scores[*a].unwrap_or(f64::NEG_INFINITY);
        let sb = scores[*b].unwrap_or(f64::NEG_INFINITY);
        sb.partial_cmp(&sa)
            .unwrap_or(Ordering::Equal)
            .then(a.cmp(b))
    };
    let mut indices: Vec<usize> = (0..scores.len()).collect();
    if indices.len() > k {
        indices.select_nth_unstable_by(k, cmp);
        indices.truncate(k);
    }
    indices.sort_unstable_by(cmp);
    indices
}"##

page_item exploreTopK r##"pub(crate) fn explore_top_k<R: Rng>(
    scores: &[Option<f64>],
    top_k: usize,
    temperature: f64,
    rng: &mut R,
) -> Option<ExploredPage> {
    let pool = top_k_by_score(scores, top_k);
    if pool.len() < 2 {
        return None;
    }

    let tau = temperature.max(MIN_TEMPERATURE);
    let logits: Vec<f64> = pool
        .iter()
        .map(|&i| scores[i].unwrap_or(0.0) / tau)
        .collect();
    let picks = sample_plackett_luce(&logits, rng);

    let mut explored = ExploredPage {
        scores: scores.to_vec(),
        slot_probs: vec![None; scores.len()],
    };
    for (slot, pick) in picks.iter().enumerate() {
        let candidate_index = pool[pick.pool_index];
        explored.scores[candidate_index] = scores[pool[slot]];
        explored.slot_probs[candidate_index] = Some(pick.prob);
    }
    Some(explored)
}"##

page_item recordRequest r##"fn record_request(outcome: &str) {
    if let Some(receiver) = global_stats_receiver() {
        receiver.incr(REQUESTS_METRIC, &[("outcome", outcome)], 1);
    }
}"##

rust_item exploreEnable r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.params.get(EnablePageRlExploration)
    }"##

page_item exploreScore r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let scores: Vec<Option<f64>> = candidates.iter().map(|c| c.score).collect();
        let decoded = query.params.get(EnablePageDecodeRerank)
            && candidates.iter().any(|c| c.page_decode_slot.is_some());
        if decoded {
            record_request("decoded");
            return scores
                .into_iter()
                .map(|score| {
                    Ok(PostCandidate {
                        score,
                        ..Default::default()
                    })
                })
                .collect();
        }
        let explored = explore_top_k(
            &scores,
            query.params.get(PageRlExplorationTopK),
            query.params.get(PageRlExplorationTemperature),
            &mut rand::rng(),
        );
        let explored = match explored {
            Some(explored) => {
                record_request("sampled");
                explored
            }
            None => {
                record_request("pool_too_small");
                ExploredPage {
                    slot_probs: vec![None; scores.len()],
                    scores,
                }
            }
        };
        explored
            .scores
            .into_iter()
            .zip(explored.slot_probs)
            .map(|(score, page_rl_exploration_prob)| {
                Ok(PostCandidate {
                    score,
                    page_rl_exploration_prob,
                    ..Default::default()
                })
            })
            .collect()
    }"##

-- home-mixer/params/param.rs

rust_item enablePageDecodeRerank r##"param!(
    EnablePageDecodeRerank,
    bool,
    "rust_home_mixer_enable_page_decode_rerank",
    false
);"##

rust_item enablePageRlExploration r##"param!(
    EnablePageRlExploration,
    bool,
    "rust_home_mixer_enable_page_rl_exploration",
    false
);"##

rust_item pageRlExplorationTemperature r##"param!(
    PageRlExplorationTemperature,
    f64,
    "rust_home_mixer_page_rl_exploration_temperature",
    0.2
);"##

rust_item pageRlExplorationTopK r##"param!(
    PageRlExplorationTopK,
    usize,
    "rust_home_mixer_page_rl_exploration_top_k",
    64
);"##

end PageProof.Src
