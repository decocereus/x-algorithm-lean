import ScoringInputProof.Steps

/-! The end of `compute_or_fallback`, from the first possible return. -/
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

/-- What `compute_value_scores` returns, as in `MachineBridge.outV`. -/
abbrev scoreV (o : ForYou.Scoring.Out α) : Val α := Bridge.Machine.outV o

/-- `ValueModelOutput`. `hv` encodes the reported heads of one post. -/
def outputV (hv : List (String × α × α) → Val α) (o : ForYou.Scoring.VmOut α) : Val α := .struct "ValueModelOutput"
  [("weighted", .list (o.weighted.map .flt)), ("scores", .list (o.scores.map .flt)), ("debiased", .bool o.debiased),
   ("top_heads", optV (fun l => .list (l.map hv)) o.top_heads)]

theorem enclose_nil (run : Env α → Res α (Val α)) (s : Env α) : enclose .nil run [] s = (run s).unret.pop s.length := by
  simp [enclose, bindPats]

section
variable (H : Host α) {rf wf : List (String × Val α)} (D : Val α) (on : Bool) (x : ForYou.Scoring.Ctx α)
  {t : List (String × Val α)} {W : Bridge.Weights α} {r : Req α} (hv : List (String × α × α) → Val α)

theorem s13_go (hr : ReqHas rf r) (cs : List (Cand α)) (o : Val α) (k : Bool) (h : (k && !r.include_top_heads) = false) :
    eval (entryCtx fm H) (stmt 13 body) (E12 (rf := rf) (wf := wf) D on x t cs o k) =
      .ok unit (E12 (rf := rf) (wf := wf) D on x t cs o k) := by
  cases k <;> cases i : r.include_top_heads <;> simp [i] at h <;>
    simp [sir, stmt, stmt.go, computeOrFallback, hr.heads, i]

theorem s13_ret (hr : ReqHas rf r) (cs : List (Cand α)) (o : ForYou.Scoring.Out α) (h : r.include_top_heads = false) :
    eval (entryCtx fm H) (stmt 13 body) (E12 (rf := rf) (wf := wf) D on x t cs (scoreV o) true) =
      .ret (.ctor "Ok" [outputV hv ⟨o, false, none⟩]) (E12 (rf := rf) (wf := wf) D on x t cs (scoreV o) true) := by
  simp [sir, stmt, stmt.go, computeOrFallback, hr.heads, h, Bridge.Machine.outV, outputV, optV]

theorem s14 (cs : List (Cand α)) (o : Val α) (k : Bool) :
    eval (entryCtx fm H) (rhs (stmt 14 body)) (E12 (rf := rf) (wf := wf) D on x t cs o k) =
      .ok (optV candsV H.debias) (E12 (rf := rf) (wf := wf) D on x t cs o k) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, List.replicate]

abbrev E15 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) (k : Bool) : Env α :=
  ("recentered", .val (optV candsV H.debias)) :: E12 (rf := rf) (wf := wf) D on x t cs o k

theorem s15 (cs : List (Cand α)) (o : Val α) (k : Bool) :
    eval (entryCtx fm H) (rhs (stmt 15 body)) (E15 H (rf := rf) (wf := wf) D on x t cs o k) =
      .ok (candsV (H.debias.getD cs)) (E15 H (rf := rf) (wf := wf) D on x t cs o k) := by
  cases hd : H.debias <;> simp [sir, stmt, stmt.go, rhs, computeOrFallback, hd, optV]

abbrev E16 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) (k : Bool) : Env α :=
  ("scored_inputs", .val (candsV (H.debias.getD cs))) :: E15 H (rf := rf) (wf := wf) D on x t cs o k

theorem s16 (hr : ReqHas rf r) (cs : List (Cand α)) (o : Val α) (k : Bool) (head : Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [.struct "ValueModelWeights" wf, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    eval (entryCtx fm H) (rhs (stmt 16 body)) (E16 H (rf := rf) (wf := wf) D on x t cs o k) =
      .ok (optV (fun l => .list (l.map hv)) (if r.include_top_heads then some ((H.debias.getD cs).map head) else none))
        (E16 H (rf := rf) (wf := wf) D on x t cs o k) := by
  cases i : r.include_top_heads
  · simp [sir, stmt, stmt.go, rhs, computeOrFallback, hr.heads, i, optV]
  · simp [sir, stmt, stmt.go, rhs, computeOrFallback, hr.heads, i, optV, enclose_nil, candsV]
    generalize hf : enclose _ _ = f
    rw [mapF_pure (f := f) (g := fun c => hv (head c))]
    · simp [sir]
    · intro c; subst hf; simp [enclose, sir, entryCtx, hh, hr.all]

abbrev E17 (t : List (String × Val α)) (cs : List (Cand α)) (o : Val α) (k : Bool) (T : Val α) : Env α :=
  ("top_heads", .val T) :: E16 H (rf := rf) (wf := wf) D on x t cs o k

theorem s17_go (cs : List (Cand α)) (o T : Val α) (h : H.debias.isSome) :
    eval (entryCtx fm H) (stmt 17 body) (E17 H (rf := rf) (wf := wf) D on x t cs o false T) =
      .ok unit (E17 H (rf := rf) (wf := wf) D on x t cs o false T) := by
  cases hd : H.debias <;> simp [hd] at h
  simp [sir, stmt, stmt.go, computeOrFallback, hd, optV]

theorem s17_ret (cs : List (Cand α)) (o : ForYou.Scoring.Out α) (k : Bool) (T : Option (List (List (String × α × α))))
    (h : k = true ∨ H.debias = none) :
    eval (entryCtx fm H) (stmt 17 body) (E17 H (rf := rf) (wf := wf) D on x t cs (scoreV o) k
      (optV (fun l => .list (l.map hv)) T)) = .ret (.ctor "Ok" [outputV hv ⟨o, false, T⟩]) (E17 H (rf := rf) (wf := wf) D on x t cs (scoreV o) k
      (optV (fun l => .list (l.map hv)) T)) := by
  rcases h with rfl | hd
  · simp [sir, stmt, stmt.go, computeOrFallback, Bridge.Machine.outV, outputV]
  · cases k <;> simp [sir, stmt, stmt.go, computeOrFallback, hd, Bridge.Machine.outV, outputV, optV]

theorem s18 (cs : List (Cand α)) (o o' T : Val α) (k : Bool)
    (hs : H.scores [.struct "ValueModelWeights" wf, ctxV x, candsV (H.debias.getD cs)] = .ok (o', [none, none, none])) :
    eval (entryCtx fm H) (rhs (stmt 18 body)) (E17 H (rf := rf) (wf := wf) D on x t cs o k T) =
      .ok o' (E17 H (rf := rf) (wf := wf) D on x t cs o k T) := by
  simp [sir, stmt, stmt.go, rhs, computeOrFallback, entryCtx, hs]

theorem s19 (cs : List (Cand α)) (o : Val α) (o' : ForYou.Scoring.Out α) (k : Bool) (T : Option (List (List (String × α × α)))) :
    eval (entryCtx fm H) (stmt 19 body) (("debiased", .val (scoreV o')) :: E17 H (rf := rf) (wf := wf) D on x t cs o k
      (optV (fun l => .list (l.map hv)) T)) = .ok (.ctor "Ok" [outputV hv ⟨o', true, T⟩]) (("debiased", .val (scoreV o')) :: E17 H (rf := rf) (wf := wf) D on x t cs o k
      (optV (fun l => .list (l.map hv)) T)) := by
  simp [sir, stmt, stmt.go, computeOrFallback, Bridge.Machine.outV, outputV]
end
end ScoringInputs
