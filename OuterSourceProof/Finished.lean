import OuterSourceProof.Requests

/-!
A finished run of For You with a pushed post that is gone, so that `pushed_request` speaks of something. Its premise is that a run finished, and here is one.
-/
namespace OuterSource.Example
open ServerProof (Query FeedItem)
open PathProof ForYou
open SharedTimeline.Example (Z)

/-- The selected and the removed items when the runner's text runs `ForYouCandidatePipeline` for this query, and the pushed ID after the query was hydrated. -/
def outcome (look : Look) (pushed : Option Nat) : Option (List (Int × String × Int) × List (Int × String × Int) × Option Nat) := match (server look).server.stages (asked pushed) [] with
  | .ok a _ => some (a.selected.map shown, a.filtered.map shown, a.query.pushToHomePostId)
  | _ => none

-- This takes the kernel some gigabytes.
theorem outcome_missing : outcome .missing (some 6) = some (without6, [(0, "post", 6)], some 6) := by decide +kernel

/-- **This run finished**, by the text of the runner. Post 6 was removed, and the feed does not have it. The server meets every assumption (`met`), and the hydrated query still names post 6. -/
theorem finished : ∃ t r, (server .missing).ForYouDid [] (asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ r.selected.map shown = without6 ∧ r.filtered.map shown = [(0, "post", 6)] := by
  have e := outcome_missing
  unfold outcome at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did (met .missing).1 done
    have e := Option.some.inj e
    exact ⟨u, r, did, congrArg (·.2.2) e, congrArg (·.1) e, congrArg (·.2.1) e⟩
  · cases e

end OuterSource.Example
