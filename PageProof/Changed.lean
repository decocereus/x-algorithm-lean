import PageProof.Examples

/-!
Texts that upstream does not have: one change in each. They are made of the texts of `PageProof/Source.lean`, so the same notice applies. On
the posts of `PageProof/Examples.lean` they give other results, so the theorems are false for them.
-/
namespace PageProof.Edited
set_option maxRecDepth 100000

-- The picks stay in the order of the candidates.
page_item ignoreSlots r##"pub(crate) fn decoded_on_top(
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

-- Every post keeps its own score.
page_item keepScores r##"pub(crate) fn decoded_on_top(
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
        reranked[index] = scores[index];
    }
    Some(reranked)
}"##

-- The picks are in the order twice.
page_item repeatPicks r##"pub(crate) fn decoded_on_top(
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
        .chain(by_score.iter().copied().filter(|&index| is_picked[index] || !is_picked[index]));
    let mut reranked = vec![None; scores.len()];
    for (rank, index) in order.enumerate() {
        reranked[index] = scores[by_score[rank]];
    }
    Some(reranked)
}"##

-- The exploration runs over a decoded page.
page_item noGuard r##"    async fn score(
        &self,
        query: &ScoredPostsQuery,
        candidates: &[PostCandidate],
    ) -> Vec<Result<PostCandidate, String>> {
        let scores: Vec<Option<f64>> = candidates.iter().map(|c| c.score).collect();
        let decoded = !query.params.get(EnablePageDecodeRerank)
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

-- The post at the slot gets the score of the one that was drawn.
page_item wrongPlace r##"pub(crate) fn explore_top_k<R: Rng>(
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
        explored.scores[pool[slot]] = scores[candidate_index];
        explored.slot_probs[candidate_index] = Some(pick.prob);
    }
    Some(explored)
}"##

-- A draw of zero does not take a post without weight.
page_item strictDraw r##"fn sample_plackett_luce<R: Rng>(logits: &[f64], rng: &mut R) -> Vec<SlotPick> {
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
            if draw < 0.0 {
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

end PageProof.Edited

namespace PageProof.Changed
open Bridge SelectorProof Examples
set_option maxRecDepth 100000

/-- `Case.run` with other texts for the two `score`s, `decoded_on_top` and `explore_top_k`. -/
def runWith (c : Case) (first := Src.decodeScore) (top := Src.decodedOnTop) (second := Src.exploreScore) : Shown :=
  c.pass (c.gate Src.decodeEnable decoder (c.world.decodeScoreWith first top) OutcomeProof.Src.decodeUpdate)
    (c.gate Src.exploreEnable explorer (c.world.exploreScoreWith second) OutcomeProof.Src.exploreUpdate)

theorem unchanged (c : Case) : runWith c = c.run := by
  unfold runWith Case.run World.decodeScore World.exploreScore; exact Eq.refl _

def page : Case := decode [post 1 (some 3), post 2 (some 2) (some 1), post 3 (some 1) (some 0)]

/-- Slot 1 is selected above slot 0. -/
theorem ignore_slots : runWith page (top := Edited.ignoreSlots) = .posts [seen 1 (some 1), seen 2 (some 3), seen 3 (some 2)] [2, 3, 1] := by decide +kernel
/-- The scores do not move. -/
theorem keep_scores : runWith page (top := Edited.keepScores) = .posts [seen 1 (some 3), seen 2 (some 2), seen 3 (some 1)] [1, 2, 3] := by decide +kernel
/-- There are more places than scores. -/
theorem repeat_picks : runWith page (top := Edited.repeatPicks) = .panicked := by decide +kernel
/-- The decoded order 3, 1, 2 is explored and lost. -/
theorem no_guard : runWith { explore [post 1 (some 3), post 2 (some 3), post 3 (some 1) (some 0)] 0.75 with decode := true, topK := 2 } (second := Edited.noGuard) ≠
    ({ explore [post 1 (some 3), post 2 (some 3), post 3 (some 1) (some 0)] 0.75 with decode := true, topK := 2 } : Case).run := by decide +kernel

/-- What `explore_top_k` returns, as bits. -/
def explored (c : Case) (text : Rs) : List (Option UInt64) := match c.world.exploreWith text
    [.val (scoresV (scores c.posts)), .val (usz c.topK), .val (.flt c.temperature), .val (.ref 0 [])] [("rng", rngV 0)] with
  | .ok (.some v) _ => match OutcomeProof.fieldOf "scores" v with
    | some (.list vs) => vs.map (float ∘ some)
    | _ => []
  | _ => []
/-- Post 3 has no score and is drawn as 0. So it comes first, then 1, then 2. -/
def three : Case := explore [post 1 (some (-1)), post 2 (some (-2)), post 3 none]
/-- With the change each slot gives its score away instead of getting one. That is another permutation. -/
theorem wrong_place : explored three Src.exploreTopK = [some (Float.toBits (-2)), none, some (Float.toBits (-1))] ∧
    explored three Edited.wrongPlace = [none, some (Float.toBits (-1)), some (Float.toBits (-2))] := by constructor <;> decide +kernel

/-- The places that `sample_plackett_luce` draws. -/
def places (c : Case) (text : Rs) (logits : List Float) : List Nat := match c.world.sampleWith text [.val (.list (logits.map .flt)), .val (.ref 0 [])] [("rng", rngV 0)] with
  | .ok (.list vs) _ => vs.map fun v => match OutcomeProof.fieldOf "pool_index" v with
    | some (.int _ n) => n.toNat
    | _ => 99
  | _ => []
/-- A draw of zero takes a post of weight zero in the published text. -/
theorem strict_draw : places (explore [] 0) Src.samplePlackettLuce [-1, 0] = [0, 1] ∧ places (explore [] 0) Edited.strictDraw [-1, 0] = [1, 0] := by
  constructor <;> decide +kernel
end PageProof.Changed
