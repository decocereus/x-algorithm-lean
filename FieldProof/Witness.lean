import FieldProof.Example
import FieldProof.Served

/-!
The assumptions of `served_decides` can hold together. The components are those of `FieldProof.Example`, at the published switches, with the answer
of the parsed lookup in place of the made-up one.
-/
namespace FieldProof
open ServerProof NetworkProof WiringProof
open ForYou

namespace Example
open NetworkProof.Example (blank)

/-- An error of the lookup, or this history. All helpers are the models. -/
def reply : Option (List Batch) → Remote (V X)
  | none => .returns 1 false (.err (.str "down"))
  | some h => .returns 1 false (.ok (.list (h.map fun b => .ext (b.time.getD 0).toNat)))

/-- A response with the time `n` stands for one that showed the post `n`. -/
def helpers : Helpers X where
  platform := .int
  timeline v := v
  recent es now minutes max := recentIds (es.map fun | .ext n => ⟨some (n : Nat), [("EntityIdType::TWEET", [(some (n : Nat), none)])]⟩ | _ => ⟨none, []⟩) now minutes max
  eligible _ _ _ _ := true
  duration := 10
  number := 100
  followHours := 1
  surveyMinutes := 1
  carouselMinutes := 1

/-- For You, with the lookup that the text gives. -/
def looking (h : Option (List Batch)) : Works (Query X) (FeedItem X) := { outer none with
  query := fun k => { hydrate := fun q => some (if k.type = "ServedHistoryQueryHydrator" then match h with
                        | none => .error "down"
                        | some h => .ok (servedAnswer blank helpers (h.map fun b => .ext (b.time.getD 0).toNat) [] q) else .ok blank)
                      update := effect k.type } }

/-- **All assumptions of `served_decides` hold together**, for an error and for any history. -/
theorem decides_applies (h : Option (List Batch)) : Follows (looking h) forYou ∧ Follows (inner none) phoenix ∧
    ((looking h).AtDefaults ∧ (inner none).AtDefaults) ∧ (∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" ∧
      ∀ q, Says (lookedUp blank helpers (reply h) (.returns 1 false (.list [])) q) (((looking h).query k).hydrate q)) ∧
    ∃ g ∈ phoenix.filters, g.type = "PreviouslyServedPostsFilter" := by
  refine ⟨fun k hk q h => update_text k.type (wired_have_text.1 forYou (by decide +kernel) k hk) q h,
    fun k hk q h => update_text k.type (wired_have_text.1 phoenix (by decide +kernel) k hk) q h,
    ⟨fun _ p v e => by show (Activation.published p).getD _ = v; rw [e]; rfl, fun _ p v e => by show (Activation.published p).getD _ = v; rw [e]; rfl⟩, ?_, ?_⟩
  · obtain ⟨k, hk, type⟩ : ∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" := by decide +kernel
    refine ⟨k, hk, type, fun q => ?_⟩
    have at_type : ((looking h).query k).hydrate q = some (match h with
        | none => .error "down"
        | some h => .ok (servedAnswer blank helpers (h.map fun b => .ext (b.time.getD 0).toNat) [] q)) := congrArg some (ite_eq_left type)
    rw [at_type]
    cases h with
    | none => exact (served_runs blank q helpers 1 1 false false [] [] "down").2.1
    | some h => exact (served_runs blank q helpers 1 1 false false _ [] "").1
  · decide +kernel

end Example

end FieldProof
