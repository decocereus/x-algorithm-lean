import DecisionProof.Step

/-! # `Decision::step` on a blur -/
namespace DecisionProof
open TimelineProof (Val)
open Visibility (Hydrators Truth)
set_option autoImplicit false
variable (W : World) (n : Nat)

set_option maxHeartbeats 4000000 in
/-- The first blur that resolves to true is kept. A later one changes nothing. -/
theorem step_blur (o : Option Val) (w m e : Hydrators) (i nm : String) (t : Truth) {v : Val} (hv : asRef v = none) :
    ∃ ch, call W (n+3) "Decision::step" [decisionVal o w m e, .ctor i [], .str nm, .ctor "ActionKind::MediaRestriction" [],
        truthVal t, if t.resolves && o.isNone then .ctor "Some" [blurVal v] else .ctor "None" []] =
      .ok (outcomeVal none ch)
        [decisionVal (if t.resolves && o.isNone then some (decidedVal v i nm) else o) w (blurred t o m) e] := by
  rw [call_eq _ rfl]
  refine ⟨o.isNone && changedBy t, ?_⟩
  rcases t with _ | _ | ⟨_ | _, f⟩ <;> cases o <;>
    simp only [de, runs, Src.decisionStep, truthVal, Truth.resolves, blurred, changedBy, hv] <;> rfl
end DecisionProof
