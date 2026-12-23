import HistoryProof.Decide
import FieldProof.Witness

/-! The assumptions of `history_decides` can hold together. The components are those of `FieldProof.Example`, with the answer that the parsed lookup gives for this history. -/
namespace HistoryProof
open FieldProof ServerProof NetworkProof WiringProof
open ForYou
open NetworkProof.Example (blank)
open FieldProof.Example (X inner outer)
variable {F : Type}

/-- An error of the lookup, or this history. -/
def answer : Option (List Response) → Remote (V X)
  | none => .returns 1 false (.err (.str "down"))
  | some h => .returns 1 false (.ok (.list (h.map Response.v)))

/-- For You, with the lookup that the text gives. `os` is what the other platforms add. -/
def looking (H : Helpers X) (h : Option (List Response)) (os : List Response) : Works (Query X) (FeedItem X) := { outer none with
  query := fun k => { hydrate := fun q => some (if k.type = "ServedHistoryQueryHydrator" then match h with
                        | none => .error "down"
                        | some h => .ok (servedAnswer blank H (h.map Response.v) (os.map Response.v) q) else .ok blank)
                      update := effect k.type } }

/-- **All assumptions of `history_decides` hold together**, for every setting, for an error and for every history of each platform. -/
theorem history_applies (fm : Bridge.FloatModel F) (S : Settings) (h : Option (List Response)) (platform : Int → Int) (scan : Int → Scan) (here : Int) :
    let H : Helpers X := textHelpers fm .int id S
    let os := elsewhere S.cross platform scan here
    Follows (looking H h os) forYou ∧ Follows (inner none) phoenix ∧ ((looking H h os).AtDefaults ∧ (inner none).AtDefaults) ∧
    (∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" ∧
      ∀ q, Says (lookedUp blank H (answer h) (.returns 1 false (.list (os.map Response.v))) q) (((looking H h os).query k).hydrate q)) ∧
    ∃ g ∈ phoenix.filters, g.type = "PreviouslyServedPostsFilter" := by
  intro H os
  refine ⟨fun k hk q h => update_text k.type (wired_have_text.1 forYou (by decide +kernel) k hk) q h,
    fun k hk q h => update_text k.type (wired_have_text.1 phoenix (by decide +kernel) k hk) q h,
    ⟨fun _ p v e => by show (Activation.published p).getD _ = v; rw [e]; rfl, fun _ p v e => by show (Activation.published p).getD _ = v; rw [e]; rfl⟩, ?_, ?_⟩
  · obtain ⟨k, hk, type⟩ : ∃ k ∈ forYou.query, k.type = "ServedHistoryQueryHydrator" := by decide +kernel
    refine ⟨k, hk, type, fun q => ?_⟩
    have at_type : ((looking H h os).query k).hydrate q = some (match h with
        | none => .error "down"
        | some h => .ok (servedAnswer blank H (h.map Response.v) (os.map Response.v) q)) := congrArg some (ite_eq_left type)
    rw [at_type]
    cases h with
    | none => exact (served_runs blank q H 1 1 false false [] _ "down").2.1
    | some h => exact (served_runs blank q H 1 1 false false _ _ "").1
  · decide +kernel

end HistoryProof
