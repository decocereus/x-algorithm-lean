import ServerProof.Build

/-! `evaluate_feature_switches`, run from its text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}
namespace Services
variable (S : Services X K)

/-- The switch values with the overrides applied, in the order in which the map gives them. -/
def overridden (x : X) (os : List (String × String)) : X := os.foldl (fun x o => S.override x o.1 o.2) x

abbrev matchCall (i : Entry.SwitchInputs) : Call X :=
  ⟨.obj "FeatureSwitches", "match_recipient", [.con "recipient" (enc i)]⟩

/-- `evaluate_feature_switches`. -/
def evaluate (i : Entry.SwitchInputs) : M (Event X K) Empty X :=
  observed (matchCall i) _root_.id (S.matched i) >>= fun x => pure (S.toParams (S.overridden x i.overrides))

/-- **`evaluate_feature_switches`**: the matched switches with every override of the request, last. -/
theorem evaluate_source (n : Nat) (i : Entry.SwitchInputs) :
    run (S.world (n + 1)) Src.evaluateFeatureSwitches [S.builder, enc i] = gives .ext (S.evaluate i) := by
  obtain ⟨fs, h, o, d⟩ : ∃ fs, (enc i : V X) = .struct "FsRecipientInputs" fs ∧ lookup "fs_overrides" fs = .some (enc i.overrides) ∧
      dec (.struct "FsRecipientInputs" fs) = .some i := ⟨_, rfl, rfl, dec_enc i⟩
  have l : (enc i.overrides : V X) = .list (i.overrides.map enc) := rfl
  runs [Src.evaluateFeatureSwitches, builder, h, o, l, S.reach_outside, program, outside, d, evaluate, gives, pureCall, _root_.id]
  refine step_congr (by rw [← h]) fun x => ?_
  by_cases e : i.overrides = []
  · runs [e, List.map_nil, List.isEmpty_nil, overridden, List.foldl_nil, pureCall]
  · have e' : (i.overrides.map (enc (X := X))).isEmpty = false := by simp [e]
    runs [e']
    rw [loop_head _ _ V.ext enc (fun x o => S.override x o.1 o.2)]
    · runs [overridden, pureCall]
    · intro a b
      have : (enc b : V X) = .tup [.str b.1, .str b.2] := rfl
      runs [this, mutating, pureCall]

end Services
end ServerProof
