import OuterCompositionProof.Reads
import OuterSourceProof.Path
import OuterSourceProof.Into
import OuterSourceProof.Push
import BlenderProof.Runner
import BlenderProof.Places

/-!
What the one outside world of `Reads.lean` gives, and the servers whose components are the texts in it.
-/
namespace OuterComposition
open Bridge (Rs)
open ServerProof (FeedItem Item Query History)
open WiringProof PathProof
open StageProof (Leaves Trace sourceCall)
open BlenderProof (runText eval published functions result Left Selected runSelector)
open ForYou

variable {X : Type} {D : OuterSource.Reads X}

/-! ## The three agree -/

/-- **An item of the seven sources is an ad for the filters, and for the selector, if `AdsSource` made it.** The other six kinds are no ads. -/
theorem ads_are_ads (W : World D) (m : OuterSource.Made) :
    OuterFilter.isAd W.filters (D.feed m) = (match m.piece with | .ad _ => true | _ => false) ∧
    ∀ x, (D.feed m).item = .other x → (W.blender.kind x = "Item::Ad" ↔ ∃ v, m.piece = .ad v) := by
  obtain ⟨_, k⟩ := m
  cases k <;> simp [OuterFilter.isAd, OuterFilter.adOf, OuterSource.Reads.feed, OuterSource.Reads.inner, World.filters, W.named]

/-- A post is no ad, whatever `World` says. -/
theorem post_no_ad (W : World D) {i : FeedItem X} {p : Entry.Post} (h : i.item = .post p) : OuterFilter.isAd W.filters i = false := by
  simp [OuterFilter.isAd, OuterFilter.adOf, h]

section
open BlenderProof
theorem avoid_text (R : Reads X) (p : Entry.Post) {v : String} (h : R.method "brand_safety_verdict" (.seen p) [] = .tag v) :
    runText (eval published R 100) "" "util" Src.hasAvoid [.seen p] [] = .ok (.bool (v == "BrandSafetyVerdict::MediumRisk" || v == "BrandSafetyVerdict::HighRisk")) [] := by
  runs [Src.hasAvoid, outsideMethod]
  rw [h]
  by_cases a : v = "BrandSafetyVerdict::MediumRisk"
  · subst a; rfl
  by_cases b : v = "BrandSafetyVerdict::HighRisk"
  · subst b; rfl
  rw [show (v == "BrandSafetyVerdict::MediumRisk" || v == "BrandSafetyVerdict::HighRisk") = false by simp [a, b]]
  unfold arms
  simp only [bindPat, Val.borrow, ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm b)]
  rfl
end

/-- **`has_avoid` reads the verdict**, from its text. So the filter and the blender call the same posts risky. -/
theorem avoid_reads (W : World D) (p : Entry.Post) {v : String} (h : W.blender.method "brand_safety_verdict" (.seen p) [] = .tag v) :
    W.filters.avoid p = (v == "BrandSafetyVerdict::MediumRisk" || v == "BrandSafetyVerdict::HighRisk") := by
  show said (result (runText (eval published W.blender 100) "" "util" BlenderProof.Src.hasAvoid [.seen p])) = _
  unfold result
  rw [avoid_text W.blender p h]
  rfl

/-! ## What is assumed of a server -/

/-- **The three groups of texts are the components of `s`**, each when it comes back. `D` and `W` are one world for all of them.

* If the join got an answer from one of the seven sources, the text of that source gives it for some clients.
* If a filter came back, its text gives that. It is on if the text of its `enable` says so.
* If the selector came back, its text gives the same items, and leaves out the same.

Nothing is said about how often a component comes back. -/
structure FromTexts (D : OuterSource.Reads X) (W : History X Built → World D) (s : Live X) : Prop where
  sources : OuterSource.FromText OuterSource.Kind.text D s
  filters : ∀ h, OuterFilter.FromText (W h).filters (s.outer h).on (s.outerRun h).leaves
  selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
    ∃ n out, runSelector published (W h).blender n q cs = .ok out ∧ r = (out.items, out.left.map Left.item)

section
variable {W : History X Built → World D} {s : Live X}

/-- The assumption of `BlenderPath`. -/
theorem FromTexts.blends (T : FromTexts D W s) : BlenderProof.FromText s := fun h q cs h' r t ran =>
  let ⟨n, out, e, same⟩ := T.selector h q cs h' r t ran
  ⟨(W h).blender, n, out, e, by rw [same]⟩

/-- **The filters and the selector add no post.** This is the second half of `SharedTimeline.Passes`. -/
theorem FromTexts.after (T : FromTexts D W s) : OuterSource.After s := OuterSource.after T.filters fun _ _ _ _ _ _ ran => BlenderProof.selected_posts T.blends ran

/-- **`SharedTimeline.Passes`, with no assumption but the texts.** It is about the same server, seen with a join that refuses components that For You does not list. `Passes` for `s` itself also speaks
of those, and is false for some servers with all the texts (`OuterSources.unwired`). -/
theorem FromTexts.passes (T : FromTexts D W s) : SharedTimeline.Passes (OuterSource.onlyWired s) := OuterSource.only_passes T.sources T.after
end

/-! ## Any server, with the texts in it -/

/-- What a run of a filter is for the runner. A run that needs more rounds, or that the evaluator cannot follow, is `stuck`. -/
def ranOf (r : OuterFilter.Ran (List (FeedItem X) × List (FeedItem X))) : StageProof.M (Query X) (FeedItem X) Built (List (FeedItem X) × List (FeedItem X)) := match r with
  | .gives r => pure r
  | .panics => StageProof.panic
  | _ => StageProof.stuck

/-- **The three filters of `s` run their texts.** The text of `filter` gets as many rounds as it needs (`OuterFilter.adjacent_enough`). -/
def withFilters (W : History X Built → World D) (s : Live X) : Live X := { s with
  outerRun := fun h => { s.outerRun h with leaves := { (s.outerRun h).leaves with
    filterRun := fun k q cs st => match OuterFilter.textOf k.type with
      | some (f, _) => ranOf (OuterFilter.runFilter OuterFilter.file (W h).filters f (OuterFilter.enough cs) q cs)
      | none => (s.outerRun h).leaves.filterRun k q cs st } } }

/-- **`s` with all the texts**: seven sources, three filters and the selector. `C` are the clients, which may look at every call before theirs. `n` is fuel for the selector. -/
def assembled (W : History X Built → World D) (C : History X Built → Trace (Query X) (FeedItem X) Built → OuterSource.Clients) (n : Nat) (s : Live X) : Live X :=
  BlenderProof.withBlender (fun h _ => (W h).blender) n (OuterSource.withTexts OuterSource.Kind.text D C false (withFilters W s))

variable {W : History X Built → World D} {C : History X Built → Trace (Query X) (FeedItem X) Built → OuterSource.Clients} {n : Nat} {s : Live X}

theorem filters_sound (d : s.Sound) : (withFilters W s).Sound where
  outer h := ⟨(d.outer h).filterOn, (d.outer h).scorerOn, (d.outer h).selectorOn, (d.outer h).sourceOn, (d.outer h).queryOn, (d.outer h).partOn⟩
  inner := d.inner
  join := d.join
  enable := d.enable
  outerSorts := d.outerSorts
  innerSorts := d.innerSorts

/-- The change keeps `Live.Sound`. -/
theorem assembled_sound (d : s.Sound) : (assembled W C n s).Sound := BlenderProof.blender_sound (OuterSource.texts_sound (filters_sound d))

/-- **It has the texts, whatever `s` did in these places.** The one condition is on when the three filters are on, which `s` decides for itself. See `Agrees`. -/
theorem assembled_texts (on : ∀ h k f e, OuterFilter.textOf k.type = some (f, e) → ∀ q, OuterFilter.runEnable (W h).filters e q = .gives ((s.outer h).on k q)) : FromTexts D W (assembled W C n s) where
  sources := OuterSource.texts_in (s := withFilters W s)
  filters h := by
    refine ⟨fun k f e known q cs st h' r t ran => ⟨OuterFilter.enough cs, ?_⟩, on h⟩
    change (match OuterFilter.textOf k.type with
      | some (f, _) => ranOf (OuterFilter.runFilter OuterFilter.file (W h).filters f (OuterFilter.enough cs) q cs)
      | none => (s.outerRun h).leaves.filterRun k q cs st : StageProof.M (Query X) (FeedItem X) Built (List (FeedItem X) × List (FeedItem X))) h' = _ at ran
    rw [known] at ran
    dsimp only at ran
    cases e' : OuterFilter.runFilter OuterFilter.file (W h).filters f (OuterFilter.enough cs) q cs <;> rw [e'] at ran
    · injection ran with ran _; rw [ran]
    all_goals cases ran
  selector h q cs h' r t ran := by
    have ran : BlenderProof.selectorOf (fun _ => (W h).blender) n q cs h' = .ok r t := by
      simpa only [assembled, BlenderProof.withBlender, ite_eq_left] using ran
    unfold BlenderProof.selectorOf at ran
    split at ran
    · next out e => injection ran with ran _; exact ⟨n, out, e, ran.symm⟩
    · cases ran
    · cases ran

end OuterComposition
