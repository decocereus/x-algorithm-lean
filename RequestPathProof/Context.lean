import RequestPathProof.Ranker

/-! `scoring_context` of the ranker on the message. The home mixer does not set `viewer_following_count`, so the new-user branch is out of reach. -/
namespace RequestPathProof
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open Bridge.Machine (Reads toW)
open ForYou.Scoring (Arith Libm CtxParams)
open ScoringInputs
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- The context of a request that is not about a topic. -/
def plainContext (p : CtxParams α) : ForYou.Scoring.Ctx α where
  effective_oon_weight := p.oon
  oon_factors := ForYou.Scoring.classFactors p.oon_engagement p.oon_dwell p.oon
  in_network_factors := ForYou.Scoring.classFactors p.in_engagement p.in_dwell ForYou.Scoring.one

/-- **The parsed `scoring_context`** on the message. For a topic it is the topic weight. For every other request it is the ordinary weight: no
account is new enough for the new-user weight, because the message says that the viewer follows nobody. -/
theorem context_read (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x) (r : Request α) (clock : Nat)
    (hv : r.viewerId < 2 ^ 64) (hn : 0 ≤ r.req.now clock ∧ r.req.now clock < 2 ^ 63) :
    contextFn fm clock [r.seen, paramsV t] = .ok (ctxV (if r.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p), [none, none]) := by
  obtain ⟨id, time, rows, w, topic, a1, a2, hist, ty, pay⟩ := r
  have e := snow_eq fm id hv
  simp only [Req.now, Request.req] at *
  unfold contextFn contextWith
  cases topic
  · cases hs : ForYou.Scoring.snowflakeMs id with
    | none =>
      rw [hs] at e; simp only [u64, optV] at e
      cases w <;> simp at hn
      · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h, w]
      · simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, Viewer.sent, Viewer.fields, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h]
    | some c =>
      have hc : 0 ≤ c ∧ c < 2 ^ 63 := by
        unfold ForYou.Scoring.snowflakeMs at hs
        have b : id >>> 22 < 2 ^ 42 := by rw [Nat.shiftRight_eq_div_pow]; omega
        split at hs <;> simp [-Int.natCast_shiftRight] at hs; omega
      rw [hs] at e; simp only [u64, optV, i64V] at e
      generalize hnow : (w.map (·.now)).getD (clock : Int) = now at hn
      have k := fits (α := α) .i64 (now - c) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
      by_cases ho : 0 ≤ now - c
      · obtain ⟨n, hn'⟩ : ∃ n : Nat, (now - c).tdiv 1000 = n :=
          ⟨_, (Int.toNat_of_nonneg (Int.tdiv_nonneg ho (by decide))).symm⟩
        have b : n < 2 ^ 63 := by have := Int.tdiv_eq_ediv_of_nonneg ho (b := 1000); omega
        have q := fits (α := α) .i64 n (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        have u := wrap_fits .u64 (n : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        have ho : c ≤ now := by omega
        cases w <;> simp at hnow <;> subst hnow
        · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
          by_cases ha : n < p.new_user_age_secs <;>
          simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          w, k, ho, hn', q, u, ha]
        · by_cases ha : n < p.new_user_age_secs <;>
          simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, Viewer.sent, Viewer.fields, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          k, ho, hn', q, u, ha]
      · have ho : ¬ c ≤ now := by omega
        cases w <;> simp at hnow <;> subst hnow
        · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
          simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          w, k, ho]
        · simp [sir, enclose, Src.scoringContext, Src.minFollowing, Request.seen, Request.enc, Viewer.sent, Viewer.fields, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V, plainContext,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          k, ho]
  · simp [sir, enclose, Src.scoringContext, Request.seen, Request.enc, paramsV, boolV, ht.topic, ctxV, ctxDefault_eq h, h.lit, h.one, optV]

end RequestPathProof
