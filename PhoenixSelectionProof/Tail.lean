import LateSelectionProof.Response
import PhoenixSelectionProof.Stack

/-!
From the selection to the end, for given lists.

`LateSelectionProof.in_request` makes its own query and its own list after the first filters. Here both are given, so that they can be those of the early stage. The proof is the last part
of that one, with its lemmas: the late hydrators leave `keyOf` alone, and `runner_late` runs the parsed filters.
-/
namespace PhoenixSelectionProof
open Bridge (Val)
open TopKProof (Request)
open FiveProof (Whole Outer Components History queryFields whole chosen rivals copies rest)
open LateSelectionProof
open WiringProof (Built Within phoenix)
variable {F : Type}

/-- **The late half, on the posts that `select` returned.** `final` are the scored posts and `order` is their order in `select`. `post` are the selected posts after the late hydrators, and `gone` is
what the loop over the late filters left: the kept and the removed posts. -/
theorem late_half {X : Outer F} {b : OutcomeProof.Built} {past : History F → OutcomeProof.Past F} {P : Picker F} {meters : History F → Meters F} {M : Components F}
    {on : Built → AttachProof.Query F → Bool} {part : Built → Hydration.Part (AttachProof.Query F) (Val F)} {q : AttachProof.Query F} {r : Request F} {carousel : Whole F → F}
    {final order : List (Whole F)} {post : List (Val F)} {gone : List (Val F) × List (Val F)} {h t : History F}
    (asked : ∀ k q, RunnerProof.Gives ((X.live b past (lateLeaves X.fm P meters M)).filterOn k q) (on k q)) (texts : Published (on · q) part)
    (same : order.Perm (rivals whole r final)) (small : final.length < 2 ^ 64)
    (wrote : post = Delivery.runHydrators ((phoenix.post.filter (on · q)).map fun k => (part k).comp.toDelivery) q ((chosen whole r X.fm carousel order final).1.map Whole.enc))
    (loop : Within h t ((phoenix.postFilters.filter (on · q)).foldlM ((X.live b past (lateLeaves X.fm P meters M)).filterStep q lateStage) (post, [])) gone)
    {ps : List (String × Val F)} {hs : List (Late F)} {noVideos : Bool} {tune : Tuning F} {cell : Option (Val F)} {pick : List (Late F) → List (Late F) → List (Late F)}
    (read : post = hs.map Late.enc) (a : Asks (queryFields q) ps r noVideos tune cell) (p : Picks P (queryFields q) tune pick) :
    hs.map Late.brief = (chosen whole r X.fm carousel order final).1.map Whole.brief ∧ gone = both ((rules P (queryFields q) r noVideos tune pick).after X.fm hs) := by
  have keep : post.map keyOf = ((chosen whole r X.fm carousel order final).1.map Whole.enc).map keyOf := by
    rw [wrote]
    refine Delivery.runHydrators_keys keyOf _ _ _ fun d md q' cs v => ?_
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp md
    cases v with
    | none => rfl
    | some v => exact (published_keeps texts k (List.mem_filter.mp mk).1 (List.mem_filter.mp mk).2).apply q' cs v
  have len : post.length < 2 ^ 64 := by
    have n := congrArg List.length keep
    simp only [List.length_map, chosen, List.length_append, List.length_take] at n
    have c : (copies whole r X.fm carousel (rest whole r order final)).length ≤ (rest whole r order final).length := by
      unfold copies
      split
      · rw [List.length_map, List.length_take, List.length_mergeSort]
        exact Nat.le_trans (Nat.min_le_right _ _) (List.length_filter_le _ _)
      · exact Nat.zero_le _
    have restLen : (rest whole r order final).length = order.length - 50 + (final.filter fun c => TopKProof.carouselOnly r (whole.post c)).length := by simp [rest, TopKProof.limit]
    have e := same.length_eq
    have halves := (List.filter_append_perm (fun c => TopKProof.carouselOnly r (whole.post c)) final).length_eq
    simp only [rivals, List.length_append] at e halves
    generalize (copies whole r X.fm carousel (rest whole r order final)).length = extras at c n
    simp only [TopKProof.limit] at n
    omega
  rw [read] at loop len
  exact ⟨same_briefs (by rw [← read]; exact keep), runner_late asked a p hs (by simpa using len) loop⟩
end PhoenixSelectionProof
