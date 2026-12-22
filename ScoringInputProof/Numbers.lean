import ScoringInputProof.Published

/-!
From the parsed `compute` on `f64` to exact scores and to `ForYou.value`.

The error bound is `ScoreBounds.pool_near`, the exact identity is
`ScoreComposition.stage_is_value`.
-/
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
open ForYou (ScoreBounds.Cert)
open ForYou.ScoreBounds (RequestOk PoolOk MachineOk Pairs Scored exactInputs exactCand exactRule Apart settled ranking)
open ForYou.Numerics (val Approx ab)

/-- The network weight that the published parameters give, exactly. -/
def exactOon (topic : Bool) : Rat := if topic then 1 / 2 else 3 / 4

theorem rat_pow : ForYou.Scoring.IntPow ratLibm := by
  intro y k
  show Bridge.rat.powf y ((k : Int) : Rat) = y ^ k
  have h : (0 : Rat) ≤ ((k : Int) : Rat) := Rat.intCast_nonneg.mpr (Int.natCast_nonneg k)
  simp only [Bridge.rat, Rat.num_intCast, Int.toNat_natCast]
  simp

theorem oon_near {C : ForYou.ScoreBounds.Cert} (h : Plain C) (topic : Bool) :
    ForYou.ScoreBounds.CtxNear C (ctxS (publishedOon topic)) (ctxS (exactOon topic)) := by
  refine ⟨?_, trivial, trivial⟩
  rw [h.oon]; cases topic <;> (unfold Approx; decide +kernel)

/-- What the request must satisfy. Everything is about the numbers that were sent and about exact
scores. `C` is `publishedCert` without author bonuses, or `bonusCert` for bonuses up to 1. -/
structure Sound (C : ForYou.ScoreBounds.Cert) (pow : Float → Float → Float) (rules : Option (Nat → Float)) (r : Req Float) : Prop where
  plain : Plain C
  /-- `powf(0.5, k)` is right to one unit in the last place, for the counts of one request. -/
  accurate : HalfPow pow 4096
  range : RequestOk C.head.caps (r.candidates.map (·.2))
  pool : PoolOk C ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
    (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)))
  lift : ∀ c ∈ r.candidates, ∀ k, c.2.cold_start_lift_to_rank = some k → k < 2 ^ 32
  authors : ∀ a, (r.candidates.map (·.2.author_id)).count a < 128

variable {C : ForYou.ScoreBounds.Cert} {pow : Float → Float → Float} {rules : Option (Nat → Float)} {r : Req Float}

theorem prepared_eq (pow : Float → Float → Float) (rules : Option (Nat → Float)) (r : Req Float) :
    prepared (Bridge.defaults (f64 pow)) true rules r =
      ForYou.Scoring.vmInputs ForYou.ScoreBounds.published true rules (r.candidates.map (·.2)) := by
  rw [prepared, Bridge.Machine.weights_float]

theorem sound_machine (h : Sound C pow rules r) : MachineOk C (floatLibm pow) ratLibm ForYou.ScoreBounds.published ForYou.Scoring.defaults
    (ctxS (publishedOon r.topic)) (ctxS (exactOon r.topic)) (prepared (Bridge.defaults (f64 pow)) true rules r)
    (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2))) := by
  rw [prepared_eq]
  exact ForYou.ScoreBounds.request_machine h.plain.setting (oon_near h.plain r.topic) (ForYou.ScoreBounds.no_skip rfl)
    (fun n _ hn => Bridge.Machine.half_decay (fun k hk => h.accurate k (by omega)) h.plain.pow) h.range

/-- Preparation keeps the author and the lift rank of every post. -/
theorem prepared_keeps {β : Type} (g : Cand α → β) (h1 : ∀ c v, g { c with future_time_5m_centered_secs := v } = g c)
    (h2 : ∀ c v, g { c with user_video_continuation_secs := v } = g c) (h3 : ∀ c v, g { c with author_exploration_bonus := v } = g c)
    (W : Bridge.Weights α) (x : Bool) (rs : Option (Nat → α)) (r : Req α) :
    (prepared W x rs r).map g = r.candidates.map fun c => g (ForYou.Scoring.candInput (toW W) x c.2) := by
  have k1 : ∀ l : List (Cand α), (ForYou.Scoring.setFutureCentered l).map g = l.map g := fun l => by
    rw [ForYou.Scoring.setFutureCentered, List.map_map]; exact List.map_congr_left fun c _ => h1 c _
  have k2 : ∀ l : List (Cand α), (ForYou.Scoring.setUserVideoContinuation l).map g = l.map g := fun l => by
    rw [ForYou.Scoring.setUserVideoContinuation, List.map_map]; exact List.map_congr_left fun c _ => h2 c _
  have k3 : ∀ (f : Nat → α) (l : List (Cand α)), (l.map (ForYou.Scoring.setBonus f)).map g = l.map g := fun f l => by
    rw [List.map_map]; exact List.map_congr_left fun c _ => h3 c _
  unfold prepared ForYou.Scoring.vmInputs
  dsimp only
  cases rs <;> (repeat' split) <;> (try simp only [k1, k2, k3]) <;> rw [List.map_map, List.map_map] <;> rfl

/-- The scores are finite before cold start, so the parsed sort sees no NaN. -/
theorem sound_scorable (h : Sound C pow rules r) : Scorable pow (prepared (Bridge.defaults (f64 pow)) true rules r) := by
  have M := sound_machine h
  constructor
  · intro y hy
    refine Bridge.Machine.finite_not_nan (Bridge.Machine.finite_lift ?_ y hy)
    have P : Pairs (Scored C.band)
        ((prepared (Bridge.defaults (f64 pow)) true rules r).map fun c => ForYou.Scoring.addBonus
          (ForYou.Scoring.baseWeighted (floatLibm pow) ForYou.ScoreBounds.published c) c.author_exploration_bonus ForYou.ScoreBounds.published)
        ((exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2))).map fun c => ForYou.Scoring.addBonus
          (ForYou.Scoring.baseWeighted ratLibm ForYou.Scoring.defaults c) c.author_exploration_bonus ForYou.Scoring.defaults) := by
      have B := ForYou.ScoreBounds.base_pool M h.pool
      refine ForYou.ScoreBounds.pairs_map M.cands fun i a b ha hb near => ?_
      have mem := List.mem_of_getElem? hb
      refine ForYou.ScoreBounds.bonus_near M.cert M.weights M.normal near (h.pool.bonus b mem) h.plain.pre
        (B.2 i _ _ (by rw [List.getElem?_map, ha]; rfl) (by rw [List.getElem?_map, hb]; rfl)) fun z => h.pool.net rfl b mem z
    intro z hz
    unfold basesS at hz
    rw [Bridge.Machine.weights_float, List.map_map] at hz
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
    have hj : i < ((exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2))).map fun c => ForYou.Scoring.addBonus
          (ForYou.Scoring.baseWeighted ratLibm ForYou.Scoring.defaults c) c.author_exploration_bonus ForYou.Scoring.defaults).length := by
      rw [← P.1]; have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
    exact (P.2 i z _ hi (List.getElem?_eq_getElem hj)).1.1
  · intro c hc k hk
    have e := prepared_keeps (·.cold_start_lift_to_rank) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (Bridge.defaults (f64 pow)) true rules r
    have m : c.cold_start_lift_to_rank ∈ (prepared (Bridge.defaults (f64 pow)) true rules r).map (·.cold_start_lift_to_rank) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [e] at m
    obtain ⟨d, hd, q⟩ := List.mem_map.mp m
    exact h.lift d hd k (q.trans hk)
  · intro a
    rw [prepared_keeps (·.author_id) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
    exact h.authors a

/-- When every post has a cached score, or debias returns nothing, the raw scores are served. -/
theorem finish_raw (W : Bridge.Weights α) (r : Req α) (score : List (Cand α) → ForYou.Scoring.Out α)
    (head : Cand α → List (String × α × α)) (cs : List (Cand α)) (re : Option (List (Cand α)))
    (h : cached W cs = true ∨ re = none) :
    (finish W r score head cs re).toOut = score cs ∧ (finish W r score head cs re).debiased = false := by
  unfold finish
  rcases h with h | rfl
  · rw [h]; cases r.include_top_heads <;> exact ⟨rfl, rfl⟩
  · cases cached W cs <;> cases r.include_top_heads <;> exact ⟨rfl, rfl⟩

theorem near_exact (h : Sound C pow rules r) : Pairs (fun a b => Approx a b C.out)
    (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published (ctxS (publishedOon r.topic))
      (prepared (Bridge.defaults (f64 pow)) true rules r)).scores
    (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
      (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)))).scores :=
  (ForYou.ScoreBounds.pool_near (sound_machine h) h.pool).2

theorem near_order (h : Sound C pow rules r) (a : Apart (2 * C.out.err) (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults
      (ctxS (exactOon r.topic)) (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)))).scores) :
    ranking (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published (ctxS (publishedOon r.topic))
      (prepared (Bridge.defaults (f64 pow)) true rules r)).scores =
    ranking (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
      (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)))).scores :=
  ForYou.ScoreBounds.pool_ranking (sound_machine h) h.pool a

/-- The formal posts that the request stands for. -/
def formalPosts (r : Req Float) : List ForYou.Post :=
  ForYou.ScoreComposition.posts ratLibm [] ((r.candidates.map (·.2)).map exactCand)

/-- Without author bonuses, the exact scores are `ForYou.value`. -/
theorem exact_value (rules : Option (Nat → Float)) (r : Req Float) (ht : r.topic = false)
    (hz : ∀ f ∈ rules, ∀ a, exactRule f a = 0) (hn : (r.candidates.map (·.2.tweet_id)).Nodup)
    (hm : ∀ c ∈ r.candidates, c.2.is_mutual_follow_author = true → c.2.in_network = true) :
    (ForYou.Scoring.valueScores ratLibm ForYou.Scoring.defaults (ctxS (exactOon r.topic))
      (exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)))).scores =
      (formalPosts r).map (ForYou.value (formalPosts r)) := by
  have e : exactInputs ForYou.Scoring.defaults true rules (r.candidates.map (·.2)) =
      ForYou.ScoreComposition.centeredInputs ((r.candidates.map (·.2)).map exactCand) := by
    refine ForYou.ScoreComposition.vm_inputs _ ?_ _
    intro f hf a
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact hz g hg a
  have i : ∀ l : List (Cand Rat), l.map (ForYou.Scoring.recenter ratLibm []) = l := fun l => List.map_id l
  have o : ctxS (exactOon r.topic) = { effective_oon_weight := (0.75 : Rat) } := by
    rw [ht]; unfold ctxS exactOon; congr 1; decide +kernel
  have v := ForYou.ScoreComposition.stage_is_value ratLibm rat_pow [] [] ((r.candidates.map (·.2)).map exactCand) (.inl rfl)
    (by simpa [List.map_map, Function.comp_def, exactCand] using hn)
    (by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      exact hm b hb)
  rw [i] at v
  rw [e, o]; exact v

end ScoringInputs
