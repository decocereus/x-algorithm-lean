import OuterSourceProof.Path
import OuterSourceProof.Into
import BlenderProof.Runner

/-!
The seven sources, the filters and `BlenderSelector` from their texts, in one server.

`After` asks something of the filters and of the selector. `BlenderProof` has the text of the selector, and here it gives that part. Nothing in `BlenderProof` is changed.
-/
namespace OuterSource
open ServerProof (Query FeedItem History)
open WiringProof PathProof
open ForYou

variable {X : Type}

/-- **`After` from the texts of the three filters and of the selector.** With it, `from_request` asks nothing of a source, a filter or the selector of For You but its text. -/
theorem after_texts {s : Live X} {R : History X Built → OuterFilter.Reads X} (T : ∀ h, OuterFilter.FromText (R h) (s.outer h).on (s.outerRun h).leaves) (S : BlenderProof.FromText s) : After s :=
  after T fun _ _ _ _ _ _ ran => BlenderProof.selected_posts S ran

/-- **Every sound server whose filters are the texts can have the other eight texts too.** So the premises of `after_texts` and of `from_request` on them hold together. -/
theorem every_text {s : Live X} (d : s.Sound) {R : History X Built → OuterFilter.Reads X} (T : ∀ h, OuterFilter.FromText (R h) (s.outer h).on (s.outerRun h).leaves) (D : Reads X)
    (C : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → Clients) (b : Bool) (B : History X Built → StageProof.Trace (Query X) (FeedItem X) Built → BlenderProof.Reads X) (n : Nat) :
    let s' := withTexts Kind.text D C b (BlenderProof.withBlender B n s)
    s'.Sound ∧ FromText Kind.text D s' ∧ (∀ h, OuterFilter.FromText (R h) (s'.outer h).on (s'.outerRun h).leaves) ∧ BlenderProof.FromText s' ∧ After s' := by
  have T' : ∀ h, OuterFilter.FromText (R h) (s.outer h).on ((withTexts Kind.text D C b (BlenderProof.withBlender B n s)).outerRun h).leaves := fun h => ⟨(T h).body, (T h).on⟩
  have S : BlenderProof.FromText (withTexts Kind.text D C b (BlenderProof.withBlender B n s)) := fun h q cs h' r t ran => BlenderProof.blender_in (R := B) (n := n) (s := s) h q cs h' r t ran
  exact ⟨texts_sound (BlenderProof.blender_sound d), texts_in, T', S, after_texts T' S⟩

end OuterSource
