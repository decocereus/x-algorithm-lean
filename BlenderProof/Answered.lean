import BlenderProof.Runner
import SharedTimelineProof.Met
import SharedTimelineProof.Users

/-!
`SharedTimeline.Passes` for the server of the shared timeline, with the text of `BlenderSelector` as its selector.
-/
namespace BlenderProof
open ServerProof (Query FeedItem History)
open WiringProof PathProof SharedTimeline
open OutputProof.Linked (Held Rest)
open ForYou

variable {A : Type} {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Site (Held A)}
  {R : History (Held A) Built → StageProof.Trace (Query (Held A)) (FeedItem (Held A)) Built → Reads (Held A)} {n : Nat}

/-- `Passes` for the shared server with the text in it. Nothing is asked of a selector. -/
theorem server_blends (others : ∀ h k q items, k ≠ scoredPosts → (s.outer h).source k q = some items → ∀ x ∈ items, ∀ p, x.item ≠ .post p)
    (filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs,
      ∀ x ∈ ((s.outer h).filter k q cs).1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p) :
    Passes (withBlender R n (serverOf U K s)) := by
  -- The two laws that are left do not look at the selector, so they hold for the server in which it gives nothing.
  let none_ : Site (Held A) := { s with outer := fun h => { s.outer h with select := fun _ _ cs => ([], cs) } }
  have P : Passes (serverOf U K none_) := server_passes others filters (by intro _ _ _ x m; cases m)
  exact blender_passes P.others P.answers P.filters

end BlenderProof
