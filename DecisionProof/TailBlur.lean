import DecisionProof.StepBlur
import DecisionProof.Truth
import DecisionProof.Actions
import DecisionProof.Evaluate

/-! # The step of a round: a blur -/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc unit)
open Visibility (Hydrators Truth)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
variable (W : World) (n : Nat) (q : Req) (b : Bool)

set_option maxHeartbeats 8000000 in
theorem tail_blur {f w m e : Hydrators} {facts : BitVec 64} {pol : Val} {j : Nat} {i a nm : String} {c : Val}
    {k : Compiled} {t : Truth} (media : Option Val) (hk : k.kind = .ctor "ActionKind::MediaRestriction" [])
    {d : String} :
    let run := Res.pop 9 (stmts (ctxOf (program W (n+3)) "") (after 7 foldBody)
        (("truth", truthVal t) :: (roundEnv j k nm (ruleVal i a c (.ctor "ActionSpec::MediaRestriction" [restrictionVal d])) f ++
          foldEnv q b f pol facts (foldedVal media none w m e))))
    let s := foldEnv q b f pol facts (foldedVal (if t.resolves && media.isNone then some (decidedVal (restrictionVal d) i nm)
      else media) none w (blurred t media m) e)
    run = .ok unit s ∨ run = .next s := by
  have g : k.guard = .struct "RuleGuard" [("requirements", hyd k.requirements), ("required_tweet_label", k.tweet),
      ("required_author_label", k.author), ("kind", .ctor "ActionKind::MediaRestriction" []), ("exact", .bool k.exact)] := by
    rw [Compiled.guard, hk]
  have C := run_complete_blur W n q b f d
  obtain ⟨ch, D⟩ := step_blur W n media w m e i nm t (v := restrictionVal d) rfl
  simp only [roundEnv, foldEnv, g, ruleVal]
  generalize (decide (f = 0) || decide (f &&& k.requirements = 0)) = I
  rcases t with _ | _ | ⟨_ | _, u⟩ <;> cases media <;>
    simp only [truthVal, Truth.resolves, ite_true, ite_false, Bool.false_eq_true, Option.isNone_none, Option.isNone_some,
      Bool.and_true, Bool.and_false, Bool.false_and, blurred] at D
  case no.none | no.some =>
    refine .inr ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, truthVal, Truth.resolves, blurred]
  all_goals
    refine .inl ?_
    simp only [de, runs, after, foldBody, Src.foldFrom, C, D, truthVal, Truth.resolves, blurred]; rfl
end DecisionProof
