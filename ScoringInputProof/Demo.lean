import ScoringInputProof.Numbers

/-! One request that meets every condition of the numeric theorems. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
open Bridge.Machine (floatLibm ratLibm f64 ctxS basesS HalfPow Plain)
open ForYou.ScoreBounds
open ForYou (Scoring.defaults)

/-- Five posts: a repeated author, a cold-start lift, four session times to centre, and one share head
that the payload marks as ineligible. -/
def demoPosts : List (RankCand Float) := [
  { tweet_id := 1, author_id := 1, in_network := true, phoenix_scores := some
      { favorite_score := some 0.1, share_score := some 0.9, not_dwelled_score := some 0.6, home_future_time_5m_secs := some 300.5 },
    payload := some { share_ineligible := true } },
  { tweet_id := 2, author_id := 1, in_network := true, phoenix_scores := some
      { favorite_score := some 0.3, not_dwelled_score := some 0.4, home_future_time_5m_secs := some 100.1 } },
  { tweet_id := 3, author_id := 2, phoenix_scores := some
      { reply_score := some 0.07, not_dwelled_score := some 0.5, dwell_time := some 12.7 } },
  { tweet_id := 4, author_id := 3, cold_start_lift_to_rank := some 1, phoenix_scores := some
      { click_score := some 0.2, not_dwelled_score := some 0.9, home_future_time_5m_secs := some 7.3 } },
  { tweet_id := 5, author_id := 4, in_network := true, phoenix_scores := some
      { report_score := some 0.01, block_author_score := some 0.2, home_future_time_5m_secs := some 45.0 } }]

def demoRequest : Req Float where
  viewer_id := 1700000000000000000
  viewer := some 1790000000000
  following := 120
  topic := false
  include_top_heads := false
  include_all_heads := false
  candidates := demoPosts.map fun c => (true, c)

local macro "evaluate" : tactic => `(tactic|
  (simp only [requestCheck, poolCheck, settled, early, ordering, ranking, ForYou.Scoring.valueScores, ForYou.Scoring.valueScoresWith,
      ForYou.Scoring.multipliers, ForYou.Scoring.authorPoolCounts, ForYou.Scoring.coldStart, ForYou.Scoring.sortDesc,
      ForYou.Scoring.descOrder, sort_fuel]
   decide +kernel))

theorem demo_range (K : Caps) (h : K.input = inputLimits) : RequestOk K demoPosts := by
  refine ⟨by decide, ?_⟩
  have : ∀ c ∈ demoPosts, (∀ s ∈ c.phoenix_scores,
      (∀ i ∈ List.range 32, i ≠ 30 → ∀ y ∈ scoreAt s i, y.isFinite = true ∧ ForYou.Numerics.ab (ForYou.Numerics.val y) ≤ (inputLimits i).mag) ∧
        ∀ y ∈ s.home_future_time_5m_secs, y.isFinite = true → ForYou.Numerics.ab (ForYou.Numerics.val y) ≤ 3600) ∧
      ∀ s ∈ c.weighted_score, s.isFinite = true := by decide +kernel
  intro c hc
  have t := this c hc
  refine ⟨fun s hs => ⟨fun i hi y hy => ?_, (t.1 s hs).2⟩, t.2⟩
  rw [h]
  by_cases c : i < 32
  · exact (t.1 s hs).1 i (List.mem_range.2 c) hi y hy
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 32 := ⟨i - 32, by omega⟩
    cases hy

theorem demo_sound : Sound publishedCert modelF.pow none demoRequest where
  plain := Bridge.Machine.plain_published
  accurate := Bridge.Machine.half_model 4096 (by omega)
  range := demo_range _ rfl
  pool := pool_checked (by
    show poolCheck publishedCert ratLibm ForYou.Scoring.defaults (ctxS (exactOon false)) (exactInputs ForYou.Scoring.defaults true none demoPosts) = true
    evaluate)
  lift := by
    intro c hc k hk
    have : ∀ c ∈ demoRequest.candidates, ∀ k ∈ c.2.cold_start_lift_to_rank, k < 2 ^ 32 := by decide +kernel
    exact this c hc k hk
  authors := by
    intro a
    have : (demoRequest.candidates.map (·.2.author_id)).length < 128 := by decide
    exact Nat.lt_of_le_of_lt List.count_le_length this

theorem demo_apart : Apart (2 * publishedCert.out.err) (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon false))
    (exactInputs ForYou.Scoring.defaults true none demoPosts)).scores := apart_checked (by evaluate)

theorem demo_formal : (formalPosts demoRequest).map (ForYou.value (formalPosts demoRequest)) =
    (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon false))
      (exactInputs ForYou.Scoring.defaults true none demoPosts)).scores :=
  (exact_value none demoRequest rfl (by intro f hf; cases hf) (by decide) (by decide)).symm

theorem demo_apart_formal : Apart (ForYou.Numerics.two (-35)) ((formalPosts demoRequest).map (ForYou.value (formalPosts demoRequest))) := by
  rw [demo_formal]; exact apart_checked (by evaluate)

theorem demo_ranking : ranking ((formalPosts demoRequest).map (ForYou.value (formalPosts demoRequest))) = [2, 1, 3, 0, 4] := by
  rw [demo_formal]; evaluate

end ScoringInputs
