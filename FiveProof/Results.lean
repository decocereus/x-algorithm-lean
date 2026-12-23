import FiveProof.Journey

/-! What `Passed` and `Selected` say about the posts, their shared fields, their scores and the selection. -/
namespace FiveProof
open Bridge SelectorProof
open AttachProof (Dials PhoenixLeaves ImmersiveLeaves RankLeaves)
open PageProof (Clean scores slots ranks contends Tie scoreAt)
variable {F C : Type}

/-! ## Any type of post -/

/-- If no two scores are equal, the places by score are the order along which the scores were dealt. -/
theorem ranks_exact {fm : FloatModel F} (H : FloatLaws fm) {cs cs' : List (PageProof.Cand F)} {by_ order : List Nat} (d : PageProof.Dealt fm cs cs' by_ order)
    (hc : Clean fm (scores cs)) (hd : PageProof.Distinct fm (scores cs)) (p : Nat → Bool) : (ranks fm (scores cs')).filter p = order.filter p := by
  have hc' : Clean fm (scores cs') := PageProof.clean_perm d.multiset hc
  have hd' : PageProof.Distinct fm (scores cs') := (d.multiset.symm.pairwise_iff (fun h h' => h ⟨h'.2, h'.1⟩)).mp hd
  have len : (scores cs').length = (scores cs).length := by simp [scores, d.length]
  have lt : ∀ i ∈ order, i < (scores cs').length := fun i m => len ▸ d.sorted.lt i (d.moved.mem_iff.mp m)
  have no : order.Nodup := d.moved.nodup_iff.mpr d.sorted.nodup
  have pr : order.Perm (ranks fm (scores cs')) := ((PageProof.ranks_perm _ _).trans (len ▸ (d.moved.trans d.sorted.perm).symm)).symm
  have b := PageProof.ranks_ordered H hc'
  have o : order.Pairwise fun i j => PageProof.ixLE fm (scores cs') i j = true := by
    refine ((d.descends H hc).and (List.nodup_iff_pairwise_ne.mp no)).imp_of_mem fun {i j} mi mj g => ?_
    refine (PageProof.ixLE_iff H hc' (lt i mi) (lt j mj)).mpr ⟨g.1, fun h => ?_⟩
    have li := lt i mi
    have lj := lt j mj
    have tie : Tie fm ((scores cs')[i]) ((scores cs')[j]) := by
      have : Tie fm (scoreAt (scores cs') i) (scoreAt (scores cs') j) := ⟨h, g.1⟩
      simpa [scoreAt, li, lj] using this
    rcases Nat.lt_trichotomy i j with x | x | x
    · exact absurd tie ((List.pairwise_iff_getElem.mp hd') i j li lj x)
    · exact absurd x g.2
    · exact absurd ⟨tie.2, tie.1⟩ ((List.pairwise_iff_getElem.mp hd') j i lj li x)
  exact (PageProof.ordered_unique H hc' (fun i m => lt i (List.mem_filter.mp m).1) (pr.filter p) (o.sublist List.filter_sublist)
    (b.sublist List.filter_sublist)).symm

/-! ## Whole posts -/

section
variable {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F} {s : ColdProof.Switches F} {on : Bool}
  {ws : List (Whole F)} {first second : List (AttachProof.Post F)} {third final order : List (Whole F)}

/-- The fields of a whole post without the two that the last two scorers write. -/
def Whole.bare (w : Whole F) : Whole F := w.page none none

/-- **The same posts at the same places.** The ids, the original ids and every field that no scorer writes are as they came. -/
theorem Passed.posts_stay (h : Passed X q k l s on ws first second third final) :
    final.map (·.post.post) = ws.map (·.post.post) ∧ final.map Whole.id = ws.map Whole.id ∧ final.map Whole.original = ws.map Whole.original ∧
      final.map (fun w => { w.more with prob := none }) = ws.map fun w => { w.more with prob := none } := by
  have a : final.map (·.post.post) = ws.map (·.post.post) := (h.same.map _ fun _ _ _ => rfl).trans h.posts
  refine ⟨a, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using congrArg (List.map fun p : ColdProof.Post F => p.tweet_id) a
  · have := congrArg (List.map fun p : ColdProof.Post F => p.retweeted_tweet_id.getD p.tweet_id) a
    rw [List.map_map, List.map_map] at this; exact this
  · refine (h.same.map _ fun _ _ _ => rfl).trans ?_
    simpa [Function.comp_def] using congrArg (List.map fun m : More F => { m with prob := none }) h.more

theorem ranked_keeps {A : AttachProof.Services F} {B : Type} (f : AttachProof.Post F → B) (hf : ∀ p x, f (AttachProof.Post.rank p x) = f p)
    (h : if on then RankLeaves A s q second (third.map Whole.full) else third.map Whole.full = second) : (third.map Whole.full).map f = second.map f := by
  cases on
  · have h : third.map Whole.full = second := h
    rw [h]
  · obtain ⟨_, _, _, _, -, -, len, -, each⟩ := (show RankLeaves A s q second (third.map Whole.full) from h)
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map (l := second)]
    cases e : second[i]? with
    | none => rw [List.getElem?_eq_none_iff] at e; rw [List.getElem?_eq_none (by omega)]
    | some p => obtain ⟨x, e', -⟩ := each i p e; rw [e']; exact congrArg some (hf p x)

/-- **The nine shared fields that Phoenix's scorer wrote reach the selection unchanged**: `phoenix_scores` with `video_open_score`,
`page_decode_slot`, `ranker_vm_rank` and the others. So do the immersive scores that the second scorer wrote. No later scorer touches them. -/
theorem Passed.marks_stay (h : Passed X q k l s on ws first second third final) :
    final.map (·.post.marks) = first.map (·.marks) ∧ final.map (·.post.immersive) = second.map (·.immersive) := by
  have a := ranked_keeps (A := X.A) (·.marks) (fun _ _ => rfl) h.ranker
  have b := ranked_keeps (A := X.A) (·.immersive) (fun _ _ => rfl) h.ranker
  rw [List.map_map] at a b
  exact ⟨(h.same.map _ fun _ _ _ => rfl).trans (a.trans h.immersive.marks), (h.same.map _ fun _ _ _ => rfl).trans b⟩

/-- The slots that `PageDecodeRerankScorer` reads are those that Phoenix's scorer left. -/
theorem Passed.slots_first (h : Passed X q k l s on ws first second third final) : slots (whole.views third) = first.map (·.marks.slot) := by
  have a := ranked_keeps (A := X.A) (·.marks) (fun _ _ => rfl) h.ranker
  have b := congrArg (List.map (·.slot)) (a.trans h.immersive.marks)
  simp only [List.map_map] at b
  rw [← whole.slots_eq]; exact b
/-- The `video_open_score` that `select` reads is the one that Phoenix's scorer left. -/
theorem Passed.opens_first (h : Passed X q k l s on ws first second third final) :
    final.map (fun w => (whole.post w).video_open_score) = first.map (·.marks.scores.videoOpen) := by
  have := congrArg (List.map fun m : AttachProof.Marks F => m.scores.videoOpen) h.marks_stay.1
  rw [List.map_map, List.map_map] at this; exact this

/-- **The last two scorers only deal the scores of `VMRanker` again.** Every other field of each post but the exploration probability stays, also
`weighted_score`. No score is lost and none is new, bit for bit. -/
theorem Passed.scores_dealt (h : Passed X q k l s on ws first second third final) :
    final.map Whole.bare = third.map Whole.bare ∧ (final.map (·.post.score)).Perm (third.map (·.post.score)) := by
  refine ⟨h.same.map _ fun _ _ _ => rfl, ?_⟩
  have := h.paged.multiset
  rw [← whole.scores_eq, ← whole.scores_eq] at this
  exact this

/-- **Who takes the 50 places.** `third` are the posts that `VMRanker` left, without a NaN score. `chosen` is the order of the page scorers on them,
less the posts for the carousel only, and `l` is the order by the scores that they dealt, equal ones as in memory.
1. The posts at the first 50 places of `l` are the start of `selected`.
2. If a post is among the first 50 of `chosen` and is not selected, a post with an equal score that is earlier in memory has its place.
3. If no two scores are equal, `selected` starts with the first 50 of `chosen`, in that order. -/
theorem Passed.places (h : Passed X q k l s on ws first second third final) (S : Fits X q k l ids carousel ws.length)
    (o : Selected X (wanted q k l ids) final order) (hc : Clean X.fm (third.map (·.post.score))) :
    let r := wanted q k l ids
    let chosen := (X.page.pageOrder (knobs q k l) (whole.views third)).filter (contends r (whole.views third))
    let l' := (ranks X.fm (final.map (·.post.score))).filter (contends r (whole.views third))
    order.take 50 = at_ final (l'.take 50) ∧
      (∀ i ∈ chosen.take 50, i ∉ l'.take 50 → ∃ j ∈ l'.take 50, j ∉ chosen.take 50 ∧
        Tie X.fm (scoreAt (final.map (·.post.score)) j) (scoreAt (final.map (·.post.score)) i) ∧ j < i) ∧
      (PageProof.Distinct X.fm (third.map (·.post.score)) → l' = chosen) := by
  have e3 := whole.scores_eq third
  have ef := whole.scores_eq final
  have hc3 : Clean X.fm (scores (whole.views third)) := e3 ▸ hc
  have d := h.paged.dealt hc3
  have hcf : Clean X.fm (scores (whole.views final)) := PageProof.clean_perm d.multiset hc3
  intro r chosen l'
  have el : l' = (ranks X.fm (scores (whole.views final))).filter (contends r (whole.views third)) := by
    show (ranks X.fm (final.map (·.post.score))).filter _ = _
    rw [← ef]; rfl
  have nn : ∀ w ∈ FiveProof.rivals whole r final, X.fm.nan (TopKProof.scoreOf X.fm (whole.post w)) = false := by
    intro w mw
    exact hcf _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mp mw).1))
  have eo := o.sorted nn
  rw [byScore_ranks whole S.float hcf r, d.contends] at eo
  have cut := (d.cut S.float hc3 r 50).1
  refine ⟨?_, ?_, fun hd => ?_⟩
  · rw [eo, el]
    refine at_take final _ _ fun i m => ?_
    have := (PageProof.ranks_perm X.fm (scores (whole.views final))).mem_iff.mp (List.mem_filter.mp m).1
    simpa [scores] using this
  · rw [el]
    intro i a b
    obtain ⟨j, x, y, z, w⟩ := cut i a b
    exact ⟨j, x, y, by rw [show final.map (·.post.score) = scores (whole.views final) from ef]; exact z, w⟩
  · rw [el]; exact ranks_exact S.float d hc3 (e3 ▸ hd) _

/-- **On a page of equal scores the page scorers do not matter for the 50 places.** If every two scores that `VMRanker` left are equal, as `0.0` and `-0.0`
are, the places go to the first 50 rivals in memory, whatever the slots and the draws are. `Examples.level_run` is such a page. -/
theorem Passed.level (h : Passed X q k l s on ws first second third final) (o : Selected X (wanted q k l ids) final order) (hc : Clean X.fm (third.map (·.post.score)))
    (all : ∀ x ∈ third.map (·.post.score), ∀ y ∈ third.map (·.post.score), Tie X.fm x y) : order = FiveProof.rivals whole (wanted q k l ids) final := by
  have mem : ∀ w ∈ FiveProof.rivals whole (wanted q k l ids) final, w.post.score ∈ third.map (·.post.score) := fun w m =>
    h.scores_dealt.2.mem_iff.mp (List.mem_map_of_mem (List.mem_filter.mp m).1)
  rw [o.sorted fun w m => hc _ (mem w m)]
  exact List.mergeSort_of_pairwise (List.pairwise_of_forall_mem_list fun a ma b mb => (all _ (mem b mb) _ (mem a ma)).1)

/-- The same for one score `x` that is not NaN. -/
theorem Passed.level_at (h : Passed X q k l s on ws first second third final) (H : FloatLaws X.fm) (o : Selected X (wanted q k l ids) final order) {x : F}
    (hx : X.fm.nan x = false) (all : ∀ w ∈ third, w.post.score = some x) : order = FiveProof.rivals whole (wanted q k l ids) final := by
  have same : ∀ w ∈ final, TopKProof.scoreOf X.fm (whole.post w) = x := by
    intro w m
    have := h.scores_dealt.2.mem_iff.mp (List.mem_map_of_mem m)
    obtain ⟨w', m', e⟩ := List.mem_map.mp this
    show (w.post.score).getD _ = x
    rw [show w.post.score = some x from e.symm.trans (all w' m')]; rfl
  have mem : ∀ w ∈ FiveProof.rivals whole (wanted q k l ids) final, TopKProof.scoreOf X.fm (whole.post w) = x := fun w m => same w (List.mem_filter.mp m).1
  rw [o.sorted fun w m => by rw [mem w m]; exact hx]
  refine List.mergeSort_of_pairwise (List.pairwise_of_forall_mem_list fun a ma b mb => ?_)
  show X.fm.le (TopKProof.scoreOf X.fm (whole.post b)) (TopKProof.scoreOf X.fm (whole.post a)) = true
  rw [mem a ma, mem b mb]
  exact (H.total x x hx hx).elim _root_.id _root_.id

/-- **Every post is accounted for.** The rivals in `selected`, and all of `non_selected`, are the posts that came in, each once. `select` clears the
score of those for the carousel only. The copies for the carousel come on top. -/
theorem Selected.conserves {r : TopKProof.Request F} (o : Selected X r final order) (score : Whole F → F) :
    let p := chosen whole r X.fm score order final
    (p.1.take (order.take 50).length ++ p.2).Perm (FiveProof.rivals whole r final ++ (final.filter fun w => TopKProof.carouselOnly r (whole.post w)).map whole.clear) := by
  show (List.take _ (order.take 50 ++ _) ++ (order.drop 50 ++ _)).Perm _
  rw [List.take_left', ← List.append_assoc, List.take_append_drop]
  · exact o.rivals.append_right _
  · rfl
end
end FiveProof
