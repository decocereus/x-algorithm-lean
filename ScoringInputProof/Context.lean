import ScoringInputProof.Leaves

/-! `scoring_context`, run from source. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- `QueryScoringContext::default`. -/
def ctxDefaultFn (fm : FloatModel α) : Fn α := callFn { fm } "QueryScoringContext" contextDefault

theorem ctxDefault_eq (h : Reads fm m) : ctxDefaultFn fm [] = .ok (ctxV {}, []) := by
  simp [ctxDefaultFn, sir, enclose, contextDefault, h.lit, h.one, ctxV, optV]

/-- `clock` is what `now_ms()` returns. It is read when the request has no viewer. `snow` is
`snowflake_creation_ms`. -/
def contextWith (fm : FloatModel α) (clock : Nat) (snow : Fn α) : Fn α := callFn {
    fm := fm
    consts := ("NEW_USER_MIN_FOLLOWING", constV fm minFollowing) :: features
    fns := [("now_ms", fun _ => .ok (u64 clock, [])), ("snowflake_creation_ms", snow),
      ("class_factors", classFn fm), ("QueryScoringContext::default", ctxDefaultFn fm)] }
  "QueryScoringContext" scoringContext

/-- The time that `scoring_context` uses. -/
def Req.now (r : Req α) (clock : Nat) : Int := r.viewer.getD clock

theorem context_with (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (clock : Nat) (hv : r.viewer_id < 2 ^ 64) (hn : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63) (snow : Fn α)
    (hs : snow [u64 r.viewer_id] = .ok (optV i64V (ForYou.Scoring.snowflakeMs r.viewer_id), [none])) :
    contextWith fm clock snow [reqV r, paramsV t] = .ok (ctxV (ForYou.Scoring.scoringContext p r.topic r.viewer_id
      (r.now clock) r.following), [none, none]) := by
  obtain ⟨id, w, f, topic, a1, a2, cs⟩ := r
  simp only [Req.now] at *
  cases topic
  · unfold ForYou.Scoring.scoringContext ForYou.Scoring.newUser
    have e := hs
    clear hs
    cases hs : ForYou.Scoring.snowflakeMs id with
    | none =>
      rw [hs] at e; simp only [u64, optV] at e
      cases w <;> simp at hn
      · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          w]
      · simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          hs]
    | some c =>
      have hc : 0 ≤ c ∧ c < 2 ^ 63 := by
        unfold ForYou.Scoring.snowflakeMs at hs
        have b : id >>> 22 < 2 ^ 42 := by rw [Nat.shiftRight_eq_div_pow]; omega
        split at hs <;> simp [-Int.natCast_shiftRight] at hs; omega
      rw [hs] at e; simp only [u64, optV, i64V] at e
      have k := fits (α := α) .i64 (w.getD clock - c) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
      by_cases ho : 0 ≤ w.getD clock - c
      · obtain ⟨n, hn'⟩ : ∃ n : Nat, (w.getD clock - c).tdiv 1000 = n :=
          ⟨_, (Int.toNat_of_nonneg (Int.tdiv_nonneg ho (by decide))).symm⟩
        have b : n < 2 ^ 63 := by have := Int.tdiv_eq_ediv_of_nonneg ho (b := 1000); omega
        have q := fits (α := α) .i64 n (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        have u := wrap_fits .u64 (n : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
        have five : (5 : Int) ≤ f ↔ 5 ≤ f := by omega
        cases w <;> simp at hn k ho hn'
        · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
          by_cases ha : n < p.new_user_age_secs <;> by_cases hf : 5 ≤ f <;>
          simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          w, k, ho, hn', q, u, ha, hf, five]
        · by_cases ha : n < p.new_user_age_secs <;> by_cases hf : 5 ≤ f <;>
          simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          k, ho, hn', q, u, ha, hf, five]
      · have ho := ho
        cases w <;> simp at hn k ho <;> have ho := Int.not_le.mpr ho
        · have w := wrap_fits .i64 (clock : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
          simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          w, k, ho]
        · simp [contextWith, sir, enclose, scoringContext, minFollowing, reqV, paramsV, boolV, ctxV, e, h.lit, h.one, u64, u32V, i64V,
          class_eq h, optV, ht.oon, ht.oonEngagement, ht.oonDwell, ht.inEngagement, ht.inDwell, ht.age, ht.newUser, ctxDefault_eq h,
          k, ho]
  · simp [contextWith, sir, enclose, scoringContext, reqV, paramsV, boolV, ht.topic, ctxV, ctxDefault_eq h, h.lit, h.one,
      ForYou.Scoring.scoringContext, optV]

/-- `scoring_context` with the parsed `snowflake_creation_ms`. -/
def contextFn (fm : FloatModel α) (clock : Nat) : Fn α := contextWith fm clock (snowFn fm)

theorem context_eq (h : Reads fm m) {t : List (String × Val α)} {p : CtxParams α} {x : Bool} (ht : Table t p x)
    (r : Req α) (clock : Nat) (hv : r.viewer_id < 2 ^ 64) (hn : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63) :
    contextFn fm clock [reqV r, paramsV t] = .ok (ctxV (ForYou.Scoring.scoringContext p r.topic r.viewer_id
      (r.now clock) r.following), [none, none]) :=
  context_with h ht r clock hv hn _ (snow_eq fm _ hv)

end ScoringInputs
