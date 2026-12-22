import DecisionProof.Step

/-! # `Decision::step` on a drop -/
namespace DecisionProof
open TimelineProof (Val)
open Visibility (Hydrators Truth)
set_option autoImplicit false
variable (W : World) (n : Nat)

set_option maxHeartbeats 4000000 in
/-- The first drop that resolves to true ends the evaluation. -/
theorem step_drop (o : Option Val) (w m e : Hydrators) (i nm : String) (t : Truth) {v : Val} (hv : asRef v = none) :
    call W (n+3) "Decision::step" [decisionVal o w m e, .ctor i [], .str nm, .ctor "ActionKind::Drop" [], truthVal t,
        if t.resolves then .ctor "Some" [withholdingVal v] else .ctor "None" []] =
      .ok (outcomeVal (if t.resolves then some (.ctor "Verdict::Withheld" [decidedVal v i nm]) else none) (changedBy t))
        [decisionVal o (dropped t w) m e] := by
  rw [call_eq _ rfl]
  rcases t with _ | _ | ⟨_ | _, f⟩ <;> cases o <;>
    simp only [de, runs, Src.decisionStep, truthVal, Truth.resolves, dropped, changedBy, hv] <;> rfl
end DecisionProof
