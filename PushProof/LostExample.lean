import PushProof.ServerExample

/-!
`lost` for a server, and one of its requests that finished.
-/
namespace PushProof.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof ForYou
open SharedTimeline.Example (Z)
open OuterSource (Kind Copy withTexts lookup)
open OuterSource.Example (Look clients forms base asked shown base_sound push_enable runs)

/-! ## With `BlenderProof.withBlender` -/

def texts (look : Look) : Live Z := withTexts Kind.text forms (fun _ _ => clients look) false (BlenderProof.withBlender (fun _ _ => outside) 1000 base)

/-- **`lost` for each finished request to this server**, when the lookup does not find the post. -/
theorem lost_here {look : Look} (no : look ≠ .found) {h : ServerProof.History Z Built} {q : Query Z} {t : StageProof.Trace (Query Z) (FeedItem Z) Built} {r : Delivery.Result (Query Z) (FeedItem Z)}
    (did : (texts look).ForYouDid h q t r) {id : Nat} (pushed : r.query.pushToHomePostId = some id) :
    ∀ x ∈ r.selected, ¬ Copy id x ∧ ∀ z, x.item = .other z → kind z ≠ "Item::PushToHome" := by
  refine PushProof.lost (kind := kind) (BlenderProof.blender_sound base_sound) (R := OuterFilter.Example.reads false) ⟨runs.body, runs.on⟩ push_enable (blender_text (fun _ _ => honest) fun _ _ => rfl) named carousel did pushed
    fun _ m c e there => ?_
  cases look with
  | found => exact no rfl
  | missing => injection e with e; subst e; simp [lookup] at there
  | absent => injection e with e; subst e; cases there
  | failed => injection e with e; subst e; simp [lookup] at there
  | panics => cases e
  | never => cases e

def end_ (look : Look) (pushed : Option Nat) : Option (List (Int × String × Int) × Option Nat) := match (texts look).server.stages (asked pushed) [] with
  | .ok a _ => some (a.selected.map shown, a.query.pushToHomePostId)
  | _ => none
/-- One such request finished. -/
theorem failed : end_ .failed (some 6) = some (without6, some 6) := by decide +kernel
theorem lost_finished : ∃ t r, (texts .failed).ForYouDid [] (asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ r.selected.map shown = without6 := by
  have e := failed
  unfold end_ at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did (OuterSource.texts_sound (BlenderProof.blender_sound base_sound)) done
    have e := Option.some.inj e
    exact ⟨u, r, did, congrArg (·.2) e, congrArg (·.1) e⟩
  · cases e

end PushProof.Example
