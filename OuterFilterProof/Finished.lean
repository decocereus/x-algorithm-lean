import OuterFilterProof.Requests

/-!
A finished run of For You, so that `for_you_filters` speaks of something. Its premise is that a run finished, and here is one: the server of `Example.lean`, with the third switch on.
-/
namespace OuterFilter.Example
open ServerProof (Query FeedItem)
open PathProof ForYou
open SharedTimeline.Example (Z)

/-- The selected items when the runner's text runs `ForYouCandidatePipeline` for this query. -/
def selected (adj : Bool) (q : Query Z) : Option (List (Int × String × Int)) := match (server adj).server.stages q [] with | .ok a _ => some (a.selected.map shown) | _ => none

theorem selected_switched : selected true (asked [1]) = some (stages true (asked [1])).1 := by decide +kernel

/-- **This run finished**, by the text of the runner, and selected the feed of `switched_on`. The server meets every assumption (`met`). -/
theorem finished : ∃ t r, (server true).ForYouDid [] (asked [1]) t r ∧ r.selected.map shown = (stages true (asked [1])).1 := by
  have e := selected_switched
  unfold selected at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did (met true).1 done
    exact ⟨u, r, did, Option.some.inj e⟩
  · cases e

end OuterFilter.Example
