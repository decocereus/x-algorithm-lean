import DecisionProof.Fold

/-! # The truth value of a round -/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env)
open Visibility (Hydrators Truth)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable (W : World) (n : Nat) (q : Req) (b : Bool)

/-- The third part of the body is what is left after `let truth`. -/
theorem tail_split : after 6 foldBody = graft 1 (after 6 foldBody) (after 7 foldBody) := rfl

set_option maxHeartbeats 4000000 in
/-- An exact guard answers for the rule. Otherwise the rule is evaluated. -/
theorem truth_phase {f : Hydrators} {facts : BitVec 64} {pol fv : Val} {i : Nat} {nm : String} {rule : Val}
    {k : Compiled} {t : Truth} (hr : asRef rule = none)
    (E : call W (n+3) "observed::evaluate_rule" [rule, q.ctx b f] = .ok (truthVal t) [])
    (X : k.exact = true → (f = 0 ∨ f &&& k.requirements = 0) → t = .yes) {T : Rs} :
    Res.pop 9 (stmts (ctxOf (program W (n+3)) "") (graft 1 (after 6 foldBody) T)
        (roundEnv i k nm rule f ++ foldEnv q b f pol facts fv)) =
      Res.pop 9 (stmts (ctxOf (program W (n+3)) "") T
        (("truth", truthVal t) :: (roundEnv i k nm rule f ++ foldEnv q b f pol facts fv))) := by
  simp only [roundEnv, foldEnv, Compiled.guard]
  generalize io : (decide (f = 0) || decide (f &&& k.requirements = 0)) = I
  cases x : k.exact
  · simp only [de, runs, graft, after, foldBody, Src.foldFrom, E, hr]
  · cases I
    · simp only [de, runs, graft, after, foldBody, Src.foldFrom, E, hr]
    · have := X x (by simpa using io)
      subst this
      simp only [de, runs, graft, after, foldBody, Src.foldFrom, val_yes]
end DecisionProof
