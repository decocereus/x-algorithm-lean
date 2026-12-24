import ActivePhoenixProof.Met
import PhoenixToFeedProof.Feed

/-!
Why the components of `ActivePhoenix` cannot stand behind a live Phoenix as they are.

Upstream, `enable` of `VideoFilter` and of `AncestorVideoFilter` is one text, `query.exclude_videos`. On the live side both ask one field of one query, so they are on together or off together. In
`ActivePhoenixProof.Examples` the first is on, because a list says so, and the second is off, because its parsed text says so. `Matches` asks each component of the full side to agree with the live one, so no
relation fits.
-/
namespace PhoenixWitnessProof
open Activation (Abs)
open RouteProof (Ask decided decided_sound)
open WiringProof (Built Works phoenix)
open StageProof (Fetches)
open RunnerProof (Crew)
open LateSelectionProof.Examples (V)
open PhoenixToFeedProof

/-- All that is known of a query is `exclude_videos`. -/
def videosOnly (b : Bool) : Ask → Abs
  | .field f => if f = "exclude_videos" then .one (.ofBool b) else .top
  | _ => .top

/-- **Both conditions are that field**, whatever else the texts could read. -/
theorem decide_videos : ∀ b : Bool, decided (videosOnly b) Activation.Component.VideoFilter = some b ∧ decided (videosOnly b) Activation.Component.AncestorVideoFilter = some b := by decide +kernel

theorem videos_on {Q C : Type} (W : Works Q C) {q : Q} {b : Bool} (field : (W.store q).field "exclude_videos" = .ofBool b) {k : Built} (e : k.type = "VideoFilter" ∨ k.type = "AncestorVideoFilter") :
    W.on k q = b := by
  have has : (W.store q).Has (W.other k q) (videosOnly b) := by
    refine ⟨fun f => ?_, fun _ => trivial, fun _ => trivial⟩
    unfold videosOnly
    dsimp only
    split
    · next h => subst h; exact field
    · trivial
  rcases e with e | e
  · exact W.on_text k _ q _ (OuterComposition.component_of e (by decide +kernel)) (decided_sound (decide_videos b).1 has)
  · exact W.on_text k _ q _ (OuterComposition.component_of e (by decide +kernel)) (decided_sound (decide_videos b).2 has)

open ActivePhoenixProof.Examples (active)

theorem video_there : ∃ k ∈ phoenix.filters, k.type = "VideoFilter" := by decide +kernel
theorem ancestor_there : ∃ k ∈ phoenix.postFilters, k.type = "AncestorVideoFilter" := by decide +kernel
theorem video_yes : (phoenix.filters.all fun k => decide (k.type = "VideoFilter" → ActivePhoenixProof.Examples.on active k active.query = true)) = true := by decide +kernel
theorem ancestor_no : (phoenix.postFilters.all fun k => decide (k.type = "AncestorVideoFilter" → ActivePhoenixProof.Examples.on active k active.query = false)) = true := by decide +kernel

/-- **No relation puts the components of `ActivePhoenix` behind a live Phoenix**, if it relates their query to a live query whose store has a Boolean `exclude_videos`. `m` is the field `parts` of `Behind`. The live components are
those of `W`, under the conditions in their texts. -/
theorem active_has_no_match {Q C : Type} {S : Stands (AttachProof.Query Float) V Q C} {W : Works Q C} {F' : Fetches (AttachProof.Query Float) V Built} {F : Fetches Q C Built}
    {H' : Crew (AttachProof.Query Float) V Built} {H : Crew Q C Built} (m : Matches S phoenix W.on (ActivePhoenixProof.Examples.live active) W.leaves F' F H' H) {q : Q} (r : S.query active.query q)
    {h' : StageProof.Trace (AttachProof.Query Float) V Built} {h : StageProof.Trace Q C Built} (now : S.moments.same h' h) {b : Bool} (field : (W.store q).field "exclude_videos" = .ofBool b) : False := by
  have agree : ∀ k ∈ phoenix.filters ++ phoenix.postFilters, W.on k q = ActivePhoenixProof.Examples.on active k active.query := by
    intro k mk
    obtain ⟨a, t, came, same, -⟩ := m.filterOn k mk _ _ r h' h now (W.on k q) [] rfl
    have known : a = ActivePhoenixProof.Examples.on active k active.query := (ActivePhoenixProof.Examples.conditioned active).filterOn k active.query h' a t came
    exact same.symm.trans known
  obtain ⟨v, mv, tv⟩ := video_there
  obtain ⟨w, mw, tw⟩ := ancestor_there
  have yes : b = true := ((videos_on W field (.inl tv)).symm.trans (agree v (List.mem_append_left _ mv))).trans (of_decide_eq_true (List.all_eq_true.mp video_yes v mv) tv)
  have no : b = false := ((videos_on W field (.inr tw)).symm.trans (agree w (List.mem_append_right _ mw))).trans (of_decide_eq_true (List.all_eq_true.mp ancestor_no w mw) tw)
  exact Bool.noConfusion (yes.symm.trans no)

end PhoenixWitnessProof
