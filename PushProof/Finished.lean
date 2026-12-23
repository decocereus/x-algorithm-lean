import PushProof.ServerExample

/-!
A finished request whose pushed post is gone, with X's text of the selector.
-/
namespace PushProof.Example
open BlenderProof (published)
open ServerProof (Query FeedItem)
open WiringProof PathProof ForYou
open SharedTimeline.Example (Z)
open OuterSource.Example (Look forms)

-- This takes the kernel some gigabytes, as in the files after it.
/-- **The lookup finds nothing, and the feed has post 6 neither as a post nor as a push item.** Phoenix gave it as a post. -/
theorem missing : outcome published .missing (some 6) = some (without6, some 6) := by decide +kernel

/-- **`push_from_source` for each finished request to this server.** -/
theorem from_source_here {look : Look} {h : ServerProof.History Z Built} {q : Query Z} {t : StageProof.Trace (Query Z) (FeedItem Z) Built} {r : Delivery.Result (Query Z) (FeedItem Z)}
    (did : (server published look).ForYouDid h q t r) : ∀ x ∈ r.selected, ∀ z, x.item = .other z → kind z = "Item::PushToHome" →
      ∃ p : OuterSource.Pushed, r.query.pushToHomePostId = some p.post ∧ x.item = forms.inner (.push p) := by
  obtain ⟨d, T, F, S⟩ := met published look
  obtain ⟨rs, -, all_⟩ := push_from_source d (T h) F S named carousel did
  intro x mx z hx hk
  obtain ⟨_, _, p, _, _, _, on, e⟩ := all_ x mx z hx hk
  exact ⟨p, on, e⟩

end PushProof.Example
