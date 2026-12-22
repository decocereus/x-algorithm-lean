import DecisionProof.Conditions

/-! # One round of `group` that leaves -/
namespace DecisionProof
open TimelineProof (Val decodeCond unit)
open Visibility (Hydrators Truth Leaf Cond)
set_option autoImplicit false
variable {W : World} {q : Req} {b : Bool} {c : Visibility.Ctx} (R : Reads W) (S : Sees W (q.ctx b c.failed) c)

set_option maxHeartbeats 4000000 in
include R S in
/-- The child has the absorbing value. -/
theorem round_leave {n : Nat} (vs : List Val) (all : Bool) (acc : Truth) {v : Val} {d : Cond}
    (h : decodeCond v = some d) (E : Evals W (n+4) (q.ctx b c.failed) c.truth v d)
    (e : d.eval c.truth = unitOf !all) :
    round (ctxOf (program W (n+4)) "") (.var "child") (eval (ctxOf (program W (n+4)) "") groupBody) v
        (groupEnv q b c.failed vs all acc) = .ret (truthVal (unitOf !all)) (groupEnv q b c.failed vs all acc) := by
  unfold Evals at E
  have T := fun v l (h : LeafV v l) => run_truthOf (n+1) R S h
  cases condV h with
  | leaf l =>
    rw [Cond.eval] at e
    cases all <;> simp only [Bool.not_true, Bool.not_false, unitOf, ite_true, ite_false, Bool.false_eq_true] at e <;>
      simp only [de, runs, groupBody, Src.group, groupEnv, T _ _ l, asRef_leaf l, fnVal, comb, unitOf, e, decide_true]
  | @no x y h' =>
    cases condV h' with
    | leaf l =>
      rw [Cond.eval, Cond.eval] at e
      cases all <;> simp only [Bool.not_true, Bool.not_false, unitOf, ite_true, ite_false, Bool.false_eq_true] at e <;>
        simp only [de, runs, groupBody, Src.group, groupEnv, T _ _ l, asRef_leaf l, fnVal, comb, unitOf, e, decide_true]
    | _ =>
      rw [e] at E
      cases all <;> simp only [de, runs, groupBody, Src.group, groupEnv, E, fnVal, comb, unitOf, decide_true]
  | _ =>
    rw [e] at E
    cases all <;> simp only [de, runs, groupBody, Src.group, groupEnv, E, fnVal, comb, unitOf, decide_true]
end DecisionProof
