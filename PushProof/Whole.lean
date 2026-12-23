import PushProof.Joined
import PushProof.World
import OuterCompositionProof.Stages

/-!
The two theorems of `Joined` on the server of `OuterCompositionProof.Example`, in which each item is one thing for the sources, the filters and the selector.
-/
namespace PushProof.Whole
open BlenderProof (nat fieldOf)
open ServerProof (Query FeedItem History)
open WiringProof PathProof ForYou
open OuterSource (Copy lookup)
open OuterComposition OuterComposition.Example

/-- **The outside of that server is honest.** -/
theorem honest (c : Case) : Honest (world c).blender where
  field W v f _ := by
    show Fine W (OuterComposition.Example.field v f)
    unfold OuterComposition.Example.field; split
    · split <;> simp
    · split <;> simp
    · simp
  method W m v as hv _ := by
    show Fine W (OuterComposition.Example.method c m v as)
    unfold OuterComposition.Example.method; split
    · exact brand_ne "BrandSafetyVerdict::" rfl _
    · rename_i fs _
      cases e : fieldOf "risk" fs with
      | none => simp
      | some r => exact fieldOf_fine e (show _ ∧ _ from hv).2
    · split <;> simp
    all_goals simp
  function W f as ha := by
    show Fine W (OuterComposition.Example.function f as)
    unfold OuterComposition.Example.function; split <;> try simp
    exact fines_map fun v m => by simpa using fines_iff.1 (show Fines W _ ∧ _ by simpa using ha).1 v m

/-- With the conversions of the timeline in it, as in `met`. -/
def whole (c : Case) : Live Z := SharedTimeline.liveLinked U (server c)

theorem carousel (c : Case) (v) : (world c).blender.kind ((whole c).carousel v) ≠ "Item::PushToHome" := fun e =>
  absurd (show "Item::VideoCarousel" = "Item::PushToHome" from e) (by decide)

/-- **`composed_lookup` and `composed_lost` for each finished request to this server**, for each `Case`. -/
theorem here (c : Case) {h : History Z Built} {q : Query Z} {t : StageProof.Trace (Query Z) (FeedItem Z) Built} {r : Delivery.Result (Query Z) (FeedItem Z)} (did : (whole c).ForYouDid h q t r) :
    (∀ x ∈ r.selected, ∀ z, x.item = .other z → (thing z).kind = "Item::PushToHome" → ∃ id m a fs, r.query.pushToHomePostId = some id ∧ (clients c).core [id] = .gave m ∧
      lookup id m = some (.ok (some a)) ∧ x.item = forms.inner (.push ⟨id, a.author, a.replyTo.getD 0, a.conversation.getD 0, fs⟩)) ∧
    (c.look ≠ .found → ∀ id, r.query.pushToHomePostId = some id → ∀ x ∈ r.selected, ¬ Copy id x ∧ ∀ z, x.item = .other z → (thing z).kind ≠ "Item::PushToHome") := by
  have b := (base_sound c).1
  refine ⟨fun x mx z hx hk => ?_, fun no id on x mx => ?_⟩
  · obtain ⟨_, id, m, a, fs, on, asked, there, -, e⟩ := composed_lookup (W := fun _ => world c) (C := fun _ _ => clients c) b (fun _ => agrees c) (honest c) (carousel c) did x mx z hx hk
    exact ⟨id, m, a, fs, on, asked, there, e⟩
  · have l := composed_lost (W := fun _ => world c) (C := fun _ _ => clients c) b (fun _ => agrees c) (honest c) (carousel c) did on (fun _ m a e there => ?_) x mx
    · exact ⟨l.1, l.2.2⟩
    dsimp only [clients] at e
    revert e no
    cases c.look with
    | found => intro no; exact absurd rfl no
    | missing => intro _ e; injection e with e; subst e; simp [lookup] at there
    | absent => intro _ e; injection e with e; subst e; cases there
    | failed => intro _ e; injection e with e; subst e; simp [lookup] at there
    | panics => intro _ e; cases e
    | never => intro _ e; cases e

/-- Kind and ID of each item of the answer, and the pushed ID after the query was hydrated. -/
def outcome (c : Case) (pushed : Option Nat) : Option (List (String × Int) × Option Nat) := match (whole c).server.stages (asked pushed) [] with
  | .ok a _ => some (a.selected.map shown, a.query.pushToHomePostId)
  | _ => none

theorem finished {c : Case} {pushed : Option Nat} {l p} (e : outcome c pushed = some (l, p)) :
    ∃ t r, (whole c).ForYouDid [] (asked pushed) t r ∧ r.query.pushToHomePostId = p ∧ r.selected.map shown = l := by
  unfold outcome at e
  split at e
  · next a t done =>
    obtain ⟨u, r, did, rfl, -⟩ := Live.for_you_did (met c).1 done
    have e := Option.some.inj e
    exact ⟨u, r, did, congrArg (·.2) e, congrArg (·.1) e⟩
  · cases e

/-- **With the pushed post 6 found**, the answer has one push item for it. So `here` speaks of an item. -/
theorem found : outcome {} (some 6) = some ([("Item::PushToHome", 6), ("Item::Prompt", 0), ("Item::Post", 1), ("Item::Ad", 100), ("Item::Post", 2), ("Item::Post", 3), ("Item::Post", 4), ("Item::Post", 5),
    ("Item::Post", 7)], some 6) := by decide +kernel

end PushProof.Whole
