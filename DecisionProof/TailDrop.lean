import DecisionProof.StepDrop
import DecisionProof.Truth
import DecisionProof.Actions
import DecisionProof.Evaluate

/-! # The step of a round: a drop -/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators Truth)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable (W : World) (n : Nat) (q : Req) (b : Bool)

set_option maxHeartbeats 8000000 in
theorem tail_drop {f w m e : Hydrators} {facts : BitVec 64} {pol : Val} {j : Nat} {i a nm : String} {c : Val}
    {k : Compiled} {t : Truth} (media : Option Val) (hk : k.kind = .ctor "ActionKind::Drop" [])
    {d : String} {r : Visibility.DropAs} (hd : assoc d TimelineProof.dropReasons = some r) :
    let run := Res.pop 9 (stmts (ctxOf (program W (n+3)) "") (after 7 foldBody)
        (("truth", truthVal t) :: (roundEnv j k nm (ruleVal i a c (.ctor "ActionSpec::Drop" [.ctor d []])) f ++
          foldEnv q b f pol facts (foldedVal media none w m e))))
    let s := foldEnv q b f pol facts (foldedVal media (if t.resolves then
      some (.ctor "Verdict::Withheld" [decidedVal (.ctor "Withholding::Drop" [reasonVal r]) i nm]) else none)
      (dropped t w) m e)
    run = .ok unit s ∨ run = .next s := by
  have g : k.guard = .struct "RuleGuard" [("requirements", hyd k.requirements), ("required_tweet_label", k.tweet),
      ("required_author_label", k.author), ("kind", .ctor "ActionKind::Drop" []), ("exact", .bool k.exact)] := by
    rw [Compiled.guard, hk]
  have C := run_complete_drop W n q b f hd
  have D := step_drop W n media w m e i nm t (v := .ctor "Withholding::Drop" [reasonVal r]) rfl
  simp only [roundEnv, foldEnv, g, ruleVal]
  generalize (decide (f = 0) || decide (f &&& k.requirements = 0)) = I
  rcases t with _ | _ | ⟨_ | _, u⟩ <;> simp only [truthVal, Truth.resolves, ite_true, ite_false, Bool.false_eq_true] at D
  · refine .inl ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, C, D, truthVal, Truth.resolves, dropped]; rfl
  · refine .inr ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, truthVal, Truth.resolves, dropped]
  · refine .inl ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, C, D, truthVal, Truth.resolves, dropped]; rfl
  · refine .inl ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, C, D, truthVal, Truth.resolves, dropped]; rfl
end DecisionProof
