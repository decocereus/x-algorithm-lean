import FieldProof.Failure

/-!
An `Ok` with nothing in it is not an `Err`.

An `Err` leaves the fields alone. An `Ok(ScoredPostsQuery::default())` makes `update` run, which copies the defaults over them.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
variable {X C : Type}

set_option synthInstance.maxSize 1000 in
/-- **When the two are the same**: exactly if every field that `update` copies already holds its default. Fields written by `|=` or through the cell
make no difference. -/
theorem ok_default {type : String} (known : type ∈ Src.hydrates.map (·.1)) {q d : Query X} (empty : ∀ p ∈ fields type, get p d = dflt p)
    (typed : ∀ p ∈ fields type, how type p = some .or → ∃ b, get p q = .bool b) :
    effect type q d = q ↔ ∀ p ∈ fields type, how type p = some .copy → get p q = dflt p := by
  have known' : type ∈ NetworkProof.Src.updates.map (·.1) := by rw [← same_types]; exact known
  have shape : ∀ t ∈ Src.hydrates.map (·.1), ∀ p ∈ fields t, p ∈ leaves ∧
      (how t p = some .copy ∨ (how t p = some .or ∧ p ∈ flags) ∨ (how t p = some .once ∧ p ∉ flags ∧ p ∈ collections)) := by decide +kernel
  constructor
  · intro same p hp copy
    have := get_effect type known' q d (shape type known p hp).1
    rw [same, copy, empty p hp] at this
    exact this
  · intro all
    refine leaves_complete fun p hp => ?_
    rw [get_effect type known' q d hp]
    by_cases mine : p ∈ fields type
    · rw [empty p mine]
      rcases (shape type known p mine).2 with h | ⟨h, bool⟩ | ⟨h, a, b⟩
      · rw [h, all p mine h]; rfl
      · obtain ⟨b, e⟩ := typed p mine h
        rw [h, e, dflt, ite_eq_left bool]
        simp [merged, V.or]
      · rw [h, dflt, ite_eq_right a, ite_eq_left b]; rfl
    · rw [how_none mine]; rfl

set_option synthInstance.maxSize 1000 in
/-- **The case where they differ in a fresh query.** Only for one hydrator. -/
theorem ok_default_fresh {type : String} (known : type ∈ Src.hydrates.map (·.1)) {q d : Query X} {ids : List Nat} (fresh : Fresh q ids)
    (empty : ∀ p ∈ fields type, get p d = dflt p) : effect type q d = q ↔ type ≠ "ServedHistoryQueryHydrator" ∨ ids = [] := by
  have shape : ∀ t ∈ Src.hydrates.map (·.1), ∀ p ∈ fields t, p ∈ written ∧ (how t p = some .or → p ∈ flags) ∧
      (p = ["served_ids"] → t = "ServedHistoryQueryHydrator") := by decide +kernel
  have wipes : ["served_ids"] ∈ fields "ServedHistoryQueryHydrator" ∧ how "ServedHistoryQueryHydrator" ["served_ids"] = some .copy := by decide +kernel
  have list : (enc ids : V X) = dflt ["served_ids"] ↔ ids = [] := by
    show V.list _ = V.list [] ↔ _
    rw [V.list.injEq, List.map_eq_nil_iff]
  rw [ok_default known empty fun p hp o => ⟨false, by
    obtain ⟨w, b, -⟩ := shape type known p hp
    rw [fresh.rest p w (by rintro rfl; exact absurd (b o) (by decide)), dflt, ite_eq_left (b o)]⟩]
  constructor
  · intro all
    by_cases t : type = "ServedHistoryQueryHydrator"
    · subst t; exact .inr (list.mp (fresh.served ▸ all _ wipes.1 wipes.2))
    · exact .inl t
  · intro h p hp _
    obtain ⟨w, -, only⟩ := shape type known p hp
    by_cases e : p = ["served_ids"]
    · subst e; rw [fresh.served]; exact list.mpr (h.resolve_left fun n => n (only rfl))
    · exact fresh.rest p w e

end FieldProof
