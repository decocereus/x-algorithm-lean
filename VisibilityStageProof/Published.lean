import VisibilityStageProof.Order
import WiringProof.Published

/-!
# The twelve hydrators that For You runs after the selection

For You gets its posts from the Phoenix pipeline. The outer pipeline has no hydrators after the selection, and Phoenix has twelve. `wired_names` reads their types, in order, from
the text of Phoenix's constructor. `VFCandidateHydrator` is the first. `others` gives the text by which each of the other eleven writes, from `HydrationProof.PublishedSource`, and
`others_spare` says that no such text writes one of the three visibility fields.

That a type has the text next to it in `others` is by hand. `checks/VisibilityStage.py` compares it with X's files.
-/
namespace VisibilityStage
open TimelineProof (Val)
open VisibilityTransfer (Shown look)
set_option autoImplicit false

/-- The eleven hydrators after `VFCandidateHydrator`, each with the text by which it writes. -/
def others : List (String × Text) := [
  ("AdsBrandSafetyVfHydrator", .one HydrationProof.Published.adsBrandSafetyVfUpdate),
  ("TweetTypeMetricsHydrator", .one HydrationProof.Published.tweetTypeMetricsUpdate),
  ("FollowingRepliedUsersHydrator", .one HydrationProof.Published.followingRepliedUsersUpdate),
  ("MutualFollowJaccardHydrator", .two HydrationProof.Published.mutualFollowJaccardApply),
  ("TopicFeedbackContextHydrator", .two HydrationProof.Published.topicFeedbackContextApply),
  ("AiTrendFeedbackContextHydrator", .two HydrationProof.Published.aiTrendFeedbackContextApply),
  ("VideoMediaHydrator", .two HydrationProof.Published.videoMediaApply),
  ("VideoEmbeddingHydrator", .two HydrationProof.Published.videoEmbeddingApply),
  ("AncestorVideoHydrator", .one HydrationProof.Published.ancestorVideoUpdate),
  ("ImmersiveAuthorEngagementCountsHydrator", .two HydrationProof.Published.immersiveAuthorEngagementCountsApply),
  ("ImmersivePostEngagementCountsHydrator", .two HydrationProof.Published.immersivePostEngagementCountsApply)]

/-- **The list is X's.** The kernel reads the constructor of Phoenix. These are the types of its hydrators after the selection, in order. -/
theorem wired_names : ∃ w, WiringProof.wire WiringProof.phoenixText = some w ∧ w.post.map (fun b => b.type) = "VFCandidateHydrator" :: others.map (fun t => t.1) :=
  ⟨WiringProof.phoenix, WiringProof.phoenix.read, by decide +kernel⟩

/-- The two visibility filters are the first two after those hydrators. -/
theorem wired_filters : ∃ w, WiringProof.wire WiringProof.phoenixText = some w ∧ (w.postFilters.map (fun b => b.type)).take 2 = ["VFFilter", "AncillaryVFFilter"] :=
  ⟨WiringProof.phoenix, WiringProof.phoenix.read, by decide +kernel⟩

/-- The outer pipeline of For You has no hydrators after its selection. -/
theorem outer_has_none : ∃ w, WiringProof.wire WiringProof.forYouText = some w ∧ w.post.map (fun b => b.type) = [] :=
  ⟨WiringProof.forYou, WiringProof.forYou.read, by decide +kernel⟩

/-- **No text of the eleven writes the action, the reason or the flag**, and the check of `HydrationProof.Fields` covers all of them. -/
theorem others_spare : others.all (fun t => Hydration.spares held t.2.writes) = true := by decide +kernel

/-- The control: the text of `VFCandidateHydrator` writes exactly these three. -/
theorem visibility_writes : (Text.one HydrationProof.Published.vfUpdate).writes = some held := by decide +kernel

/-- The hydrators `ps` have the texts `ts`, one for one and in this order. -/
def Wired {Q : Type} : List (String × Text) → List (Hydration.Part Q Val) → Prop
  | [], [] => True
  | t :: ts, p :: ps => Follows t.2 p ∧ Wired ts ps
  | _, _ => False

theorem Wired.done {Q : Type} : Wired (Q := Q) [] [] := trivial

theorem Wired.next {Q : Type} {t : String × Text} {ts : List (String × Text)} {p : Hydration.Part Q Val} {ps : List (Hydration.Part Q Val)} (h : Follows t.2 p) (k : Wired ts ps) :
    Wired (t :: ts) (p :: ps) := And.intro h k

theorem Wired.each {Q : Type} {ts : List (String × Text)} : ∀ {ps : List (Hydration.Part Q Val)}, Wired ts ps → ∀ p ∈ ps, ∃ t ∈ ts, Follows t.2 p := by
  induction ts with
  | nil =>
    intro ps h p m
    cases ps with
    | nil => cases m
    | cons x ps => exact (show False from h).elim
  | cons t ts ih =>
    intro ps h p m
    cases ps with
    | nil => cases m
    | cons x ps =>
      obtain ⟨h1, h2⟩ := (show Follows t.2 x ∧ Wired ts ps from h)
      rcases List.mem_cons.mp m with e | m
      · exact ⟨t, List.mem_cons_self, by rw [e]; exact h1⟩
      · obtain ⟨y, hy, k⟩ := ih h2 p m
        exact ⟨y, List.mem_cons_of_mem _ hy, k⟩

/-- **The eleven keep every readable list readable, with the same actions and flags**, whatever they fetched. -/
theorem others_keep {Q : Type} {rest : List (Hydration.Part Q Val)} (w : Wired others rest) {p : Hydration.Part Q Val} (m : p ∈ rest) (q : Q) {acc : List Val}
    {olds : List Shown} (old : acc.map look = olds.map some) (o : HydrationProof.Val Q Val) : (p.comp.apply q acc o).map look = olds.map some := by
  obtain ⟨t, ht, f⟩ := w.each p m
  have s : Hydration.spares held t.2.writes = true := List.all_eq_true.mp others_spare t ht
  exact f.keeps s q old o

end VisibilityStage
