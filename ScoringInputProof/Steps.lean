import ScoringInputProof.Entry

/-! The statements of `compute_or_fallback`, one at a time. -/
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
local notation "body" => computeOrFallback

/-- The request fields that the function reads itself. -/
structure ReqHas (rf : List (String × Val α)) (r : Req α) : Prop where
  viewer : Bridge.assoc "viewer_id" rf = some (u64 r.viewer_id)
  heads : Bridge.assoc "include_top_heads" rf = some (.bool r.include_top_heads)
  all : Bridge.assoc "include_all_heads" rf = some (.bool r.include_all_heads)

/-- The weights that the function reads itself. -/
structure WeightsHas (wf : List (String × Val α)) (W : Bridge.Weights α) : Prop where
  mult : Bridge.assoc "multiplicative" wf = some (.bool W.multiplicative)
  pre : Bridge.assoc "multiplier_pre_offset" wf = some (.bool W.multiplier_pre_offset)
  future : Bridge.assoc "future_time_5m" wf = some (.flt W.future_time_5m)
  video : Bridge.assoc "user_video_continuation" wf = some (.flt W.user_video_continuation)

/-- `Option<&AuthorRulesEvaluator>`. -/
def rulesV (on : Bool) : Val α := if on then .some (.ctor "AuthorRules" []) else .none

section
variable (H : Host α) (rf wf : List (String × Val α)) (P D : Val α) (on : Bool) (x : ForYou.Scoring.Ctx α)

abbrev E0 : Env α := [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val P), ("req", .val (.struct "RankRequest" rf))]
abbrev E1 (t : List (String × Val α)) : Env α := ("params", .val (paramsV t)) :: E0 rf (.some (paramsV t)) D on
abbrev E2 (t : List (String × Val α)) : Env α := ("weights", .val (.struct "ValueModelWeights" wf)) :: E1 rf D on t
abbrev E3 (t : List (String × Val α)) : Env α := ("ctx", .val (ctxV x)) :: E2 rf wf D on t

theorem s0_missing (fm : FloatModel α) : eval (entryCtx fm H) (rhs (stmt 0 body)) (E0 rf .none D on) =
    .ret (.ctor "Err" [.struct "Fallback" [("reason", .str "no_config"), ("detail", .str "")]]) (E0 rf .none D on) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, enclose, fallbackFn, fallbackNew]

theorem s0 (fm : FloatModel α) (t : List (String × Val α)) : eval (entryCtx fm H) (rhs (stmt 0 body)) (E0 rf (.some (paramsV t)) D on) =
    .ok (paramsV t) (E0 rf (.some (paramsV t)) D on) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback]

variable {rf wf} {t : List (String × Val α)} {W : Bridge.Weights α} {r : Req α}

theorem s1 (hr : ReqHas rf r) (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (.struct "ValueModelWeights" wf, [none, none])) :
    eval (entryCtx fm H) (rhs (stmt 1 body)) (E1 rf D on t) = .ok (.struct "ValueModelWeights" wf) (E1 rf D on t) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, hr.viewer, hw]

theorem s2 (hc : contextFn fm H.clock [.struct "RankRequest" rf, paramsV t] = .ok (ctxV x, [none, none])) :
    eval (entryCtx fm H) (rhs (stmt 2 body)) (E2 rf wf D on t) = .ok (ctxV x) (E2 rf wf D on t) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, hc]

theorem s3 (hw : WeightsHas wf W) :
    eval (entryCtx fm H) (stmt 3 body) (E3 rf wf D on x t) = .ok unit (E3 rf wf D on x t) := by
  obtain ⟨o, a, b⟩ := x
  cases h1 : W.multiplicative <;> cases h2 : W.multiplier_pre_offset <;> cases a <;> cases b <;>
    simp [sir, stmt, stmt.go, computeOrFallback, entryCtx, round, ctxV, optV, hw.mult, hw.pre, h1, h2]

abbrev E4 (t : List (String × Val α)) (cs : List (Cand α)) : Env α := ("inputs", .val (candsV cs)) :: E3 rf wf D on x t

theorem s4 (cs : List (Cand α)) (hc : candidateFn fm [.struct "RankRequest" rf, paramsV t, .struct "ValueModelWeights" wf] =
    .ok (candsV cs, [none, none, none])) :
    eval (entryCtx fm H) (rhs (stmt 4 body)) (E3 rf wf D on x t) = .ok (candsV cs) (E3 rf wf D on x t) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, hc]

theorem s5 (h : Reads fm m) (hw : WeightsHas wf W) (cs : List (Cand α)) (hl : cs.length < 2 ^ 32) :
    ∃ v, eval (entryCtx fm H) (stmt 5 body) (E4 D on x t cs (rf := rf) (wf := wf)) = .ok v (E4 (rf := rf) (wf := wf) D on x t
      (if Arith.beq W.future_time_5m ForYou.Scoring.zero then cs else ForYou.Scoring.setFutureCentered cs)) := by
  have e := future_eq h cs hl
  cases z : Arith.beq W.future_time_5m ForYou.Scoring.zero <;>
    simp [sir, stmt, stmt.go, computeOrFallback, entryCtx, hw.future, h.eq, h.lit, h.zero, z, candsV, e]

theorem s6 (h : Reads fm m) (hw : WeightsHas wf W) (cs : List (Cand α)) :
    ∃ v, eval (entryCtx fm H) (stmt 6 body) (E4 D on x t cs (rf := rf) (wf := wf)) = .ok v (E4 (rf := rf) (wf := wf) D on x t
      (if Arith.beq W.user_video_continuation ForYou.Scoring.zero then cs else ForYou.Scoring.setUserVideoContinuation cs)) := by
  have e := video_eq h cs
  cases z : Arith.beq W.user_video_continuation ForYou.Scoring.zero <;>
    simp [sir, stmt, stmt.go, computeOrFallback, entryCtx, hw.video, h.eq, h.lit, h.zero, z, candsV, e]

theorem s7 (h : Reads fm m) (cs : List (Cand α)) (hl : cs.length < 2 ^ 64) :
    ∃ v, eval (entryCtx fm H) (stmt 7 body) (E4 D on x t cs (rf := rf) (wf := wf)) = .ok v (E4 (rf := rf) (wf := wf) D on x t
      (if on then cs.map (ForYou.Scoring.setBonus H.rules) else cs)) := by
  have e := bonus_eq h H.rules cs hl
  cases on <;> simp only [candsV, rulesV, sir, stmt, stmt.go, computeOrFallback, entryCtx, ite_true, ite_false, Bool.false_eq_true] <;>
    simp [sir, candsV, e]

theorem s8 (cs : List (Cand α)) (o : Val α) (hs : H.scores [.struct "ValueModelWeights" wf, ctxV x, candsV cs] = .ok (o, [none, none, none])) :
    eval (entryCtx fm H) (rhs (stmt 8 body)) (E4 D on x t cs (rf := rf) (wf := wf)) = .ok o (E4 D on x t cs (rf := rf) (wf := wf)) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, hs]

abbrev E9 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) : Env α := ("raw", .val o) :: E4 (rf := rf) (wf := wf) D on x t cs

theorem s9 (cs : List (Cand α)) (o : Val α) :
    ∃ v, eval (entryCtx fm H) (stmt 9 body) (E9 (rf := rf) (wf := wf) D on x t cs o) = .ok v (E9 (rf := rf) (wf := wf) D on x t cs o) := by
  cases hc : H.coin <;> simp [sir, stmt, stmt.go, computeOrFallback, entryCtx, constV, sampleRate, hc, silent, List.replicate]

/-- Every post has a cached score and the weights are additive. -/
def cached (W : Bridge.Weights α) (cs : List (Cand α)) : Bool :=
  !W.multiplicative && !cs.isEmpty && cs.all (·.weighted_score.isSome)

theorem s10 (hw : WeightsHas wf W) (cs : List (Cand α)) (o : Val α) :
    eval (entryCtx fm H) (rhs (stmt 10 body)) (E9 (rf := rf) (wf := wf) D on x t cs o) =
      .ok (.bool (cached W cs)) (E9 (rf := rf) (wf := wf) D on x t cs o) := by
  unfold cached
  have a := allF_pure (f := enclose (.cons (.var "c") .nil) (eval (entryCtx fm H) (.mcall (.field (.var "c") "weighted_score") "is_some" .nil .nil)))
    (e := candV) (p := fun c : Cand α => c.weighted_score.isSome) (s := E9 (rf := rf) (wf := wf) D on x t cs o)
    (by intro c; cases k : c.weighted_score <;> simp [enclose, sir, candV, ofC, Bridge.Inputs.enc, Bridge.Inputs.fields, k, optV]) cs
  cases h1 : W.multiplicative
  · cases cs with
    | nil => simp [sir, stmt, stmt.go, rhs, computeOrFallback, hw.mult, h1, candsV]
    | cons c cs =>
      simp only [List.map_cons] at a
      simp [sir, stmt, stmt.go, rhs, computeOrFallback, hw.mult, h1, candsV]
      simpa [allF] using a
  · simp [sir, stmt, stmt.go, rhs, computeOrFallback, hw.mult, h1]

abbrev E11 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) (k : Bool) : Env α :=
  ("cached_weighted", .val (.bool k)) :: E9 (rf := rf) (wf := wf) D on x t cs o

/-- The label of the stage metric. -/
def stageName (k : Bool) : String := if k then "cached_weighted" else "heads"

theorem s11 (cs : List (Cand α)) (o : Val α) (k : Bool) :
    eval (entryCtx fm H) (rhs (stmt 11 body)) (E11 (rf := rf) (wf := wf) D on x t cs o k) =
      .ok (.str (stageName k)) (E11 (rf := rf) (wf := wf) D on x t cs o k) := by
  cases k <;> simp [sir, stmt, stmt.go, rhs, computeOrFallback, stageName]

abbrev E12 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) (k : Bool) : Env α :=
  ("stage", .val (.str (stageName k))) :: E11 (rf := rf) (wf := wf) D on x t cs o k

theorem s12 (cs : List (Cand α)) (o : Val α) (k : Bool) :
    eval (entryCtx fm H) (stmt 12 body) (E12 (rf := rf) (wf := wf) D on x t cs o k) =
      .ok unit (E12 (rf := rf) (wf := wf) D on x t cs o k) := by
  simp [sir, stmt, stmt.go, computeOrFallback, entryCtx]
end
end ScoringInputs
