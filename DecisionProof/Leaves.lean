import DecisionProof.Values

/-! # `truth_of` -/
namespace DecisionProof
open TimelineProof (Val decodeUser decodePost)
open Visibility (Hydrators Truth Leaf)
set_option autoImplicit false
variable {W : World} (n : Nat)

set_option maxHeartbeats 1000000 in
/-- `truth_of` gives a leaf the value of `Visibility.Ctx.truth`. -/
theorem run_truthOf (R : Reads W) {q : Req} {b : Bool} {c : Visibility.Ctx} (S : Sees W (q.ctx b c.failed) c)
    {v : Val} {l : Leaf} (h : LeafV v l) :
    call W (n+3) "truth_of" [v, q.ctx b c.failed] = .ok (truthVal (c.truth l)) [] := by
  have r := run_requirements n R h
  rw [call_eq _ rfl]
  cases h with
  | @user _ l h =>
    by_cases e : c.failed &&& (Leaf.user l).requirements = 0 <;> cases d : l.holds c <;>
      simp only [de, runs, Src.truthOf, r, (user_val h).1, (user_val h).2, S.user h, Visibility.Ctx.truth,
        Truth.of, Leaf.holds, d, e, truthVal, decide_true, decide_false]
  | @post _ l h =>
    by_cases e : c.failed &&& (Leaf.post l).requirements = 0 <;> cases d : l.holds c <;>
      simp only [de, runs, Src.truthOf, r, (post_val h).1, (post_val h).2, S.post h, Visibility.Ctx.truth,
        Truth.of, Leaf.holds, d, e, truthVal, decide_true, decide_false]
end DecisionProof
