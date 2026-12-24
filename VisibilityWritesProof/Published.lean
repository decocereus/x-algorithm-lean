import VisibilityStageProof.Filters
import VisibilityWritesProof.Follow

/-!
# The stage with all eleven hydrators run from their text

`VisibilityStage` assumes `Follows` for the eleven hydrators after `VFCandidateHydrator`, and proves it for four. Here it is proven for the other seven, whose `apply` is run by
`runApply`. `written` is the list of all eleven, each writing by its parsed text, and `written_wired` is the premise `Wired others` of the earlier theorems. So `stage_returns` and
`failed_lookup` below have no premise about what a hydrator writes.
-/
namespace VisibilityWrites
open TimelineProof (World Val Cand Ctx selfV queryV)
open VisibilityStage (Post view Text Follows Wired others hydrators afterStage toFilters)
open VisibilityTransfer (Shown look)
open HydrationProof.Fields (ApplyMay)
open Bridge (Rs)
set_option autoImplicit false

/-! ## The seven texts -/

theorem mutualFollowJaccard_fits : Fits HydrationProof.Published.mutualFollowJaccardApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "jaccard", some (.var "jaccards"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem topicFeedbackContext_fits : Fits HydrationProof.Published.topicFeedbackContextApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "i", none, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem aiTrendFeedbackContext_fits : Fits HydrationProof.Published.aiTrendFeedbackContextApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "i", none, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem videoMedia_fits : Fits HydrationProof.Published.videoMediaApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "value", some (.var "values"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem videoEmbedding_fits : Fits HydrationProof.Published.videoEmbeddingApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "embedding", some (.var "embeddings"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem immersiveAuthor_fits : Fits HydrationProof.Published.immersiveAuthorEngagementCountsApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "counts", some (.var "fetched"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem immersivePost_fits : Fits HydrationProof.Published.immersivePostEngagementCountsApply :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, "candidate", .var "counts", some (.var "fetched"), rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **All seven texts are of the kind that `text_may` is about.** -/
theorem seven_fit : Fits HydrationProof.Published.mutualFollowJaccardApply ∧ Fits HydrationProof.Published.topicFeedbackContextApply ∧
    Fits HydrationProof.Published.aiTrendFeedbackContextApply ∧ Fits HydrationProof.Published.videoMediaApply ∧ Fits HydrationProof.Published.videoEmbeddingApply ∧
    Fits HydrationProof.Published.immersiveAuthorEngagementCountsApply ∧ Fits HydrationProof.Published.immersivePostEngagementCountsApply :=
  ⟨mutualFollowJaccard_fits, topicFeedbackContext_fits, aiTrendFeedbackContext_fits, videoMedia_fits, videoEmbedding_fits, immersiveAuthor_fits, immersivePost_fits⟩

/-! ## A hydrator that writes by its text -/

/-- **What a hydrator may choose freely.** All of it is arbitrary: when it is on, what it gets, whether that panics, and how its values look to the evaluators. What it writes is not
here. -/
structure Free (Q : Type) where
  /-- Constants and functions for the evaluator of `update`. -/
  ctx : Ctx
  self : Val
  enable : Q → Bool
  /-- For a plain hydrator. `none` is a panic. -/
  hydrate : Q → List Val → Option (List (HydrationProof.Answer Val))
  /-- For one with two phases. `none` is a panic. -/
  fetch : Q → List Val → Option (Except String (HydrationProof.Val Q Val))
  /-- The query as a value. -/
  query : Q → Val
  /-- The fetched value as the evaluator of `apply` sees it. -/
  read : HydrationProof.Val Q Val → Val

/-- **The hydrator with the text `t`.** It writes what the evaluators compute from `t`. -/
def written1 {Q : Type} (x : Free Q) : Text → Hydration.Part Q Val
  | .one f => .one { enable := x.enable, hydrate := x.hydrate, update := VisibilityStage.runText x.ctx f x.self }
  | .two f => .two {
      enable := x.enable
      fetch := x.fetch
      apply := fun q cs v => applyText f x.self (x.query q) (x.read v) cs
      len := fun q cs v => applyText_length f x.self (x.query q) (x.read v) cs }

/-- **The premise `Follows`, proven for an `apply` that fits.** -/
theorem two_follows {Q : Type} {f : Rs} (h : Fits f) (x : Free Q) : Follows (.two f) (written1 x (.two f)) := by
  show ∀ (q : Q) (cs : List Val) (v : HydrationProof.Val Q Val), (∀ c ∈ cs, Post c) →
    (∀ c ∈ applyText f x.self (x.query q) (x.read v) cs, Post c) ∧ ApplyMay f (cs.map view) ((applyText f x.self (x.query q) (x.read v) cs).map view)
  exact fun q cs v ps => text_may h x.self (x.query q) (x.read v) ps

/-- The same for an `update` that copies fields. This is `plain_follows` of `VisibilityStage`. -/
theorem one_follows {Q : Type} {f : Rs} {ws : List String} (h : VisibilityStage.Copies f ws) (aw : ∀ g ∈ ws, g ≠ "await") (x : Free Q) :
    Follows (.one f) (written1 x (.one f)) :=
  VisibilityStage.plain_follows h aw x.ctx x.self x.enable x.hydrate

/-- **`Follows` for each of the seven**, with anything free. -/
theorem seven_follow {Q : Type} (x : Free Q) :
    Follows (.two HydrationProof.Published.mutualFollowJaccardApply) (written1 x (.two HydrationProof.Published.mutualFollowJaccardApply)) ∧
    Follows (.two HydrationProof.Published.topicFeedbackContextApply) (written1 x (.two HydrationProof.Published.topicFeedbackContextApply)) ∧
    Follows (.two HydrationProof.Published.aiTrendFeedbackContextApply) (written1 x (.two HydrationProof.Published.aiTrendFeedbackContextApply)) ∧
    Follows (.two HydrationProof.Published.videoMediaApply) (written1 x (.two HydrationProof.Published.videoMediaApply)) ∧
    Follows (.two HydrationProof.Published.videoEmbeddingApply) (written1 x (.two HydrationProof.Published.videoEmbeddingApply)) ∧
    Follows (.two HydrationProof.Published.immersiveAuthorEngagementCountsApply) (written1 x (.two HydrationProof.Published.immersiveAuthorEngagementCountsApply)) ∧
    Follows (.two HydrationProof.Published.immersivePostEngagementCountsApply) (written1 x (.two HydrationProof.Published.immersivePostEngagementCountsApply)) :=
  ⟨two_follows mutualFollowJaccard_fits x, two_follows topicFeedbackContext_fits x, two_follows aiTrendFeedbackContext_fits x, two_follows videoMedia_fits x,
    two_follows videoEmbedding_fits x, two_follows immersiveAuthor_fits x, two_follows immersivePost_fits x⟩

/-! ## The eleven -/

/-- **The eleven hydrators after `VFCandidateHydrator`, in X's order, each writing by its parsed text.** `x` gives the free part of each, by the name of its type. -/
def written {Q : Type} (x : String → Free Q) : List (Hydration.Part Q Val) := others.map fun t => written1 (x t.1) t.2

theorem each_follows {Q : Type} (x : String → Free Q) : ∀ t ∈ others, Follows t.2 (written1 (x t.1) t.2) := by
  intro t m
  simp only [others, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_follows VisibilityStage.adsBrandSafety_copies (by decide) _
  · exact one_follows VisibilityStage.tweetTypeMetrics_copies (by decide) _
  · exact one_follows VisibilityStage.followingRepliedUsers_copies (by decide) _
  · exact two_follows mutualFollowJaccard_fits _
  · exact two_follows topicFeedbackContext_fits _
  · exact two_follows aiTrendFeedbackContext_fits _
  · exact two_follows videoMedia_fits _
  · exact two_follows videoEmbedding_fits _
  · exact one_follows VisibilityStage.ancestorVideo_copies (by decide) _
  · exact two_follows immersiveAuthor_fits _
  · exact two_follows immersivePost_fits _

theorem wired_map {Q : Type} (g : String × Text → Hydration.Part Q Val) : ∀ (ts : List (String × Text)), (∀ t ∈ ts, Follows t.2 (g t)) → Wired ts (ts.map g)
  | [], _ => Wired.done
  | t :: ts, h => Wired.next (h t List.mem_cons_self) (wired_map g ts fun u m => h u (List.mem_cons_of_mem _ m))

/-- **The premise of `VisibilityStage` about all eleven, proven.** -/
theorem written_wired {Q : Type} (x : String → Free Q) : Wired others (written x) := wired_map (fun t => written1 (x t.1) t.2) others (each_follows x)

/-- None of the eleven changes the action or the flag of a post that can be read. -/
theorem written_keep {Q : Type} (x : String → Free Q) {p : Hydration.Part Q Val} (m : p ∈ written x) (q : Q) {acc : List Val} {olds : List Shown}
    (old : acc.map look = olds.map some) (o : HydrationProof.Val Q Val) : (p.comp.apply q acc o).map look = olds.map some :=
  VisibilityStage.others_keep (written_wired x) m q old o

/-! ## No panic -/

/-- It returns when it gets its data. -/
def Free.Returns {Q : Type} (x : Free Q) (t : Text) (q : Q) (cs : List Val) : Prop :=
  match t with
  | .one _ => x.hydrate q cs ≠ none
  | .two _ => x.fetch q cs ≠ none

theorem written1_enable {Q : Type} (x : Free Q) (t : Text) : (written1 x t).comp.enable = x.enable := by cases t <;> rfl

theorem written1_returns {Q : Type} {x : Free Q} {t : Text} {q : Q} {cs : List Val} (h : x.Returns t q cs) : (written1 x t).comp.fetch q cs ≠ none := by
  intro e
  cases t with
  | one f =>
    have e' : (x.hydrate q cs).map (fun rs => HydrationProof.output (Q := Q) (C := Val) (.box HydrationProof.answersTy (HydrationProof.answers (HydrationProof.checked rs cs.length)))) = none := e
    exact (show x.hydrate q cs ≠ none from h) (Option.map_eq_none_iff.mp e')
  | two f =>
    have e' : (x.fetch q cs).map (fun r => HydrationProof.output (Q := Q) (C := Val) (.box HydrationProof.Two.fetchedTy (HydrationProof.Two.encF r))) = none := e
    exact (show x.fetch q cs ≠ none from h) (Option.map_eq_none_iff.mp e')

theorem written_calm {Q : Type} {x : String → Free Q} {q : Q} {cs : List Val} (calm : ∀ t ∈ others, (x t.1).enable q = true → (x t.1).Returns t.2 q cs) :
    ∀ p ∈ written x, p.comp.enable q = true → p.comp.fetch q cs ≠ none := by
  intro p m en
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp m
  exact written1_returns (calm t ht ((congrFun (written1_enable (x t.1) t.2) q).symm.trans en))

/-! ## The stage and the two filters -/

section
variable (W : World) (msg : Val → String) (strato rust : Val) (on : Val → Bool) (u : Nat) (xai : Bool) (prm os : List (String × Val))
variable {F : Type} (base : Val → Bridge.Cand F) (fm : Bridge.FloatModel F) (fq : Bridge.Query F)

/-- **From the parsed stage to both visibility filters, with nothing assumed about what a hydrator writes.** The stage has the parsed `VFCandidateHydrator` and the eleven that write
by their texts. If none of the eleven that are on panics while it gets its data, the stage returns a list, the conversion accepts every post of it, and this is what the two filters
leave and remove. -/
theorem stage_returns (x : String → Free Val) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val) (cs : List Cand)
    (olds : List Shown) (old : (cs.map Cand.enc).map look = olds.map some)
    (calm : ∀ t ∈ others, (x t.1).enable (queryV u xai prm os) = true → (x t.1).Returns t.2 (queryV u xai prm os) (cs.map Cand.enc)) :
    ∃ out, Hydration.hydratePost S (hydrators W msg strato rust on (written x)) (queryV u xai prm os) (cs.map Cand.enc) s = .ok (.fut (HydrationProof.cands out)) s ∧
      out.map look = (afterStage W strato rust on u xai prm os cs olds).map some ∧
      toFilters base fm fq (Hydration.hydratePost S (hydrators W msg strato rust on (written x)) (queryV u xai prm os) (cs.map Cand.enc) s) =
        .filtered (VisibilityTransfer.remaining base out (afterStage W strato rust on u xai prm os cs olds))
          (VisibilityTransfer.gone base out (afterStage W strato rust on u xai prm os cs olds)) :=
  VisibilityStage.stage_returns W msg strato rust on u xai prm os base fm fq (written_wired x) S s cs olds old (written_calm calm)

/-- **A failed lookup, from the stage to the decision, with nothing assumed about what a hydrator writes.** The lookup for the post at place `i` failed, and before the stage that post
held `p`. After the stage the post at place `i` holds the action and the flag of `p`, and both parsed filters keep it if and only if `p` lets it stay. -/
theorem failed_lookup (x : String → Free Val) (S : HydrationProof.Sched Val Val) (s : HydrationProof.St Val Val) (cs : List Cand)
    (olds : List Shown) (old : (cs.map Cand.enc).map look = olds.map some)
    (calm : ∀ t ∈ others, (x t.1).enable (queryV u xai prm os) = true → (x t.1).Returns t.2 (queryV u xai prm os) (cs.map Cand.enc))
    (i : Nat) (c : Cand) (p : Shown) (hc : cs[i]? = some c) (hp : olds[i]? = some p) (e : Val)
    (failed : (FilterMissing.forYouReply W strato rust u xai prm os cs).get c.id = some (.err e)) :
    ∃ out bs v b, Hydration.hydratePost S (hydrators W msg strato rust on (written x)) (queryV u xai prm os) (cs.map Cand.enc) s = .ok (.fut (HydrationProof.cands out)) s ∧
      VisibilityTransfer.convertAll base out = some bs ∧
      VisibilityTransfer.both fm fq (bs.map Bridge.Cand.enc) =
        some (((bs.filter FilterMissing.vfKeeps).filter FilterMissing.ancillaryKeeps).map Bridge.Cand.enc,
          (bs.filter fun c => !FilterMissing.vfKeeps c).map Bridge.Cand.enc ++
            ((bs.filter FilterMissing.vfKeeps).filter fun c => !FilterMissing.ancillaryKeeps c).map Bridge.Cand.enc) ∧
      out[i]? = some v ∧ VisibilityTransfer.convert base v = some b ∧ bs[i]? = some b ∧ b.visibility_action = p.1.map FilterMissing.actV ∧ b.drop_ancillary_posts = p.2 ∧
      (b ∈ (bs.filter FilterMissing.vfKeeps).filter FilterMissing.ancillaryKeeps ↔ FilterMissing.stays p.1 p.2 = true) :=
  VisibilityStage.failed_lookup W msg strato rust on u xai prm os base fm fq (written_wired x) S s cs olds old (written_calm calm) i c p hc hp e failed
end

end VisibilityWrites
