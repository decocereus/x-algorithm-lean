import PushProof.AdsOnly
import BlenderProof.Example

/-!
The small outside world of the examples is honest. So the theorems hold for each run there.
-/
namespace PushProof
open BlenderProof
open Small

variable {X : Type} {W : World X}

theorem fines_strs (l : List String) : Fines W (l.map .str) := fines_map fun _ _ => by simp

/-- A tag that starts with a `B` is not the name of the function. -/
theorem brand_ne (a : String) (h : a.toList.head? = some 'B') (b : String) : a ++ b ≠ pin := by
  intro e
  have e := congrArg (·.toList.head?) e
  simp only [String.toList_append] at e
  cases l : a.toList with
  | nil => rw [l] at h; cases h
  | cons c r => rw [l] at h e; cases h; exact absurd e (by simp)

theorem small_field (W : World Thing) (v : V) (f : String) (_ : Fine W v) : Fine W (Small.field v f) := by
  unfold Small.field
  split
  · split <;> try simp
    · exact fines_map fun _ _ => by simp
    · exact ⟨fines_map fun _ _ => by simp, brand_ne "BrandSafetyRiskLevel::" rfl _, fines_strs _⟩
  · split <;> simp
  · simp

theorem small_method (s : Setting) (W : World Thing) (m : String) (v : V) (as : List V) (hv : Fine W v) (_ : Fines W as) : Fine W (Small.method s m v as) := by
  unfold Small.method
  split
  · exact brand_ne "BrandSafetyVerdict::" rfl _
  · rename_i fs _
    cases e : fieldOf "risk" fs with
    | none => simp
    | some r => exact fieldOf_fine e (show _ ∧ _ from hv).2
  · split <;> simp
  · simp
  · split
    · split
      · simp
      · simp only [Fine, fields_cons, fields_nil, and_true]; exact ⟨by simp, fines_strs _⟩
    · simp
  · split
    · rename_i ks e
      refine fine_opt fun k hk => ?_
      exact fines_iff.1 (show Fines W ks from fieldOf_fine e (show _ ∧ _ from hv).2) k (List.mem_of_find?_eq_some hk)
    · simp
  · simp
  · simp

theorem small_function (s : Setting) (plan : List V → Nat → V) (hp : ∀ (W : World Thing) fs n, Fines W fs → Fine W (plan fs n)) (W : World Thing) (f : String) (as : List V) (ha : Fines W as) :
    Fine W (Small.function (loadOf 0 s.keep s) plan f as) := by
  unfold Small.function
  split
  · unfold words; simp only [Fine, fields_cons, fields_nil, and_true]; exact ⟨by simp, fines_strs _⟩
  · unfold tokens; split
    · simp
    · exact fines_map fun _ _ => by simp
  · split
    · simp
    · exact fines_strs _
  · simp
  · unfold loadOf
    simp only [Fine, fields_cons, fields_nil, and_true]
    have : Fine W (opt (s.spacing.map nat)) := fine_opt fun v hv => by simp only [Option.map_eq_some_iff] at hv; obtain ⟨_, _, rfl⟩ := hv; simp
    simp [this]
  · exact hp W _ _ (by simpa using ha)
  all_goals simp

/-- **The world of the examples is honest**, for each setting. -/
theorem small_honest (s : Setting) : Honest (reads s) where
  field := small_field
  method := small_method s
  function W f as ha := by
    unfold reads; dsimp only
    refine small_function s _ ?_ W f as ha
    intro W fs _ h
    exact fines_map (W := W) fun v m => by simpa using fines_iff.1 h v m
end PushProof
