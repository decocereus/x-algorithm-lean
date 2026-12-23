import FiveProof.Score

/-!
`Scorer::run`, `update_all` and `update` of the last two scorers, on any type of post, and both scorers one after the other.
-/
namespace FiveProof
open Bridge SelectorProof PageProof
open OutcomeProof (Fn Outside Past stageFn updateFn)
variable {F C : Type}
set_option linter.unusedSimpArgs false

/-! ## `update` -/

/-- What `PageDecodeRerankScorer::update` leaves. -/
def Lens.decode (V : Lens F C) (c : C) (g : Gain F) : C := V.page c g.score (V.view c).prob
/-- What `PageRlExplorationScorer::update` leaves. -/
def Lens.explore (V : Lens F C) (c : C) (g : Gain F) : C := V.page c g.score g.prob.join

theorem Lens.set_score (V : Lens F C) (c : C) (x : Option F) :
    OutcomeProof.setField "score" (oflt x) (V.enc c) = .some (V.enc (V.page c x (V.view c).prob)) := by rw [V.set, V.page_score]; rfl
theorem Lens.set_prob (V : Lens F C) (c : C) (y : Option F) :
    OutcomeProof.setField "page_rl_exploration_prob" (oflt y) (V.enc c) = .some (V.enc (V.page c (V.view c).post.score y)) := by rw [V.set, V.page_prob]; rfl

theorem decode_update (V : Lens F C) (O : Outside F) {W : World F} (b : Blank W) (self : Val F) (c : C) (g : Gain F) :
    updateFn O OutcomeProof.Src.decodeUpdate [self, V.enc c, g.enc W] = pure (V.enc (V.decode c g)) := by
  have h := gain_score b g
  generalize g.enc W = x at h
  unfold updateFn OutcomeProof.Src.decodeUpdate
  simp [outcome, h, V.set_score]
  rfl

theorem explore_update (V : Lens F C) (O : Outside F) {W : World F} (b : Blank W) (self : Val F) (c : C) (g : Gain F) :
    updateFn O OutcomeProof.Src.exploreUpdate [self, V.enc c, g.enc W] = pure (V.enc (V.explore c g)) := by
  have h := gain_score b g
  have h' := gain_prob b g
  generalize g.enc W = x at h h'
  unfold updateFn OutcomeProof.Src.exploreUpdate
  simp [outcome, h, h', V.set_score, V.set_prob, V.page_view, V.page_page]
  rfl

/-! ## One stage -/

/-- **The parsed `run`, `score`, `update_all` and `update` of `PageDecodeRerankScorer`.** `st` is the stage name, which is only logged. -/
def decodeStage (V : Lens F C) (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List C) : OutcomeProof.M F (Val F) :=
  stageFn O (asScore W.decodeScore) (updateFn O OutcomeProof.Src.decodeUpdate) decoder (queryV fs) st (cs.map V.enc)
/-- The same for `PageRlExplorationScorer`. -/
def exploreStage (V : Lens F C) (W : World F) (O : Outside F) (fs : List (String × Val F)) (st : Val F) (cs : List C) : OutcomeProof.M F (Val F) :=
  stageFn O (asScore W.exploreScore) (updateFn O OutcomeProof.Src.exploreUpdate) explorer (queryV fs) st (cs.map V.enc)

theorem stage_ok (V : Lens F C) (O : Outside F) {W : World F} (run : List (Arg F) → Env F → Res F (Val F)) (update : Fn F) (g : C → Gain F → C)
    (self q st : Val F) (own : ∀ vs, OutcomeProof.ours (self :: vs) = true) (hu : ∀ c x, update [self, V.enc c, x.enc W] = pure (V.enc (g c x)))
    (cs : List C) (gs : List (Gain F)) (hl : gs.length = cs.length) (t : Past F)
    (h : run [.val self, .val q, .val (.list (cs.map V.enc))] [] = .ok (gainsV W gs) []) :
    stageFn O (asScore run) update self q st (cs.map V.enc) t = .ok (.list ((List.zipWith g cs gs).map V.enc)) t := by
  have a := RankerOutcome.any_scorer O V.enc (fun x : Gain F => x.enc W) (asScore run) update g self q st own hu cs (gs.map .ok) t t (by
    simp only [asScore, List.map_cons, List.map_nil, h, gainsV, List.map_map]; rfl)
  rw [a, ite_eq_left (by simpa using hl), List.zipWith_map_right]
  rfl

theorem zip_same (V : Lens F C) (g : C → Gain F → C) (hg : ∀ c x, ∃ y, g c x = V.page c x.score y) (cs : List C) (gs : List (Gain F))
    (hl : gs.length = cs.length) : V.Same cs (List.zipWith g cs gs) := by
  refine ⟨by simp [hl], fun i c e => ?_⟩
  have lt := (List.getElem?_eq_some_iff.mp e).1
  obtain ⟨y, h⟩ := hg c (gs[i]'(by omega))
  exact ⟨_, y, by rw [List.getElem?_zipWith, e, List.getElem?_eq_getElem (by omega)]; exact congrArg some h⟩

theorem views_zip (V : Lens F C) (g : C → Gain F → C) (g' : PageProof.Cand F → Gain F → PageProof.Cand F) (h : ∀ c x, V.view (g c x) = g' (V.view c) x) :
    ∀ (cs : List C) (gs : List (Gain F)), V.views (List.zipWith g cs gs) = List.zipWith g' (V.views cs) gs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, x :: gs => by
    have := views_zip V g g' h cs gs
    simp only [Lens.views] at this ⊢
    simp [h, this]

theorem zip_prob (g : PageProof.Cand F → Gain F → PageProof.Cand F) (p : PageProof.Cand F → Gain F → Option F) (h : ∀ c x, (g c x).prob = p c x) :
    ∀ (cs : List (PageProof.Cand F)) (gs : List (Gain F)), (List.zipWith g cs gs).map (·.prob) = List.zipWith p cs gs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, x :: gs => by simp [h, zip_prob g p h cs gs]

/-- **`PageDecodeRerankScorer` deals the scores along the decoded order**, or it panics because of a NaN or a broken metric. -/
theorem decode_run (V : Lens F C) {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List C) (hl : cs.length < 2 ^ 64) (t : Past F) :
    (¬ (Clean W.fm (scores (V.views cs)) ∧ W.Quiet) ∧ decodeStage V W O fs st cs t = .panic t) ∨
    ∃ by_ cs', decodeStage V W O fs st cs t = .ok (.list (cs'.map V.enc)) t ∧ V.Same cs cs' ∧
      Dealt W.fm (V.views cs) (V.views cs') by_ (decodeOrder by_ (slots (V.views cs))) ∧ (V.views cs').map (·.prob) = (V.views cs).map (·.prob) := by
  rcases decode_score V hU H a cs hl [] with ⟨h, e⟩ | ⟨by_, so, e⟩
  · exact .inl ⟨h, stage_panics O _ _ _ _ _ (fun _ => rfl) _ t e⟩
  · have gl : ((decodedScores (scores (V.views cs)) by_ (slots (V.views cs))).map fun x => ({ score := x } : Gain F)).length = (V.views cs).length := by
      rw [List.length_map, decodedScores_eq, deal_length]; simp [scores]
    have gl' : _ = cs.length := gl.trans (List.length_map _)
    have vz := views_zip V V.decode PageProof.Cand.decode (fun c x => by rw [Lens.decode, V.page_view]; rfl) cs
      ((decodedScores (scores (V.views cs)) by_ (slots (V.views cs))).map fun x => { score := x })
    refine .inr ⟨by_, _, stage_ok V O _ _ V.decode _ _ _ (fun _ => rfl) (decode_update V O b _) cs _ gl' t e,
      zip_same V _ (fun c x => ⟨_, rfl⟩) cs _ gl', ⟨so, ?_, ?_, ?_⟩, ?_⟩
    · refine decodeOrder_perm so.nodup fun i => ?_
      rw [so.perm.mem_iff, List.mem_range]; simp [scores, slots]
    · rw [vz, zip_scores PageProof.Cand.decode (fun _ _ => rfl) _ _ gl, List.map_map, decodedScores_eq]
      exact List.map_id _
    · rw [vz]; exact zip_bare PageProof.Cand.decode (fun _ _ => rfl) _ _ gl
    · rw [vz, zip_prob PageProof.Cand.decode (fun c _ => c.prob) (fun _ _ => rfl)]
      refine List.ext_getElem (by simp only [List.length_zipWith, List.length_map] at gl ⊢; omega) fun i h h' => by simp

/-- **`PageRlExplorationScorer` deals the scores along the explored order**, or it panics because of a NaN or a broken metric. -/
theorem explore_run (V : Lens F C) {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) (b : Blank W) (O : Outside F)
    {fs ps : List (String × Val F)} {k : Knobs F} (a : Asks fs ps k) (st : Val F) (cs : List C) (hf : cs.length < W.fuel)
    (hl : cs.length < 2 ^ 64) (t : Past F) :
    (¬ (Clean W.fm (scores (V.views cs)) ∧ W.Quiet) ∧ exploreStage V W O fs st cs t = .panic t) ∨
    ∃ by_ cs', exploreStage V W O fs st cs t = .ok (.list (cs'.map V.enc)) t ∧ V.Same cs cs' ∧
      Dealt W.fm (V.views cs) (V.views cs') by_ (W.exploredOrder k (V.views cs) by_) ∧
      (V.views cs').map (·.prob) = W.exploredProbs k (V.views cs) by_ := by
  rcases explore_score V hU hN H a cs hf hl [] with ⟨h, e⟩ | ⟨by_, so, e⟩
  · exact .inl ⟨h, stage_panics O _ _ _ _ _ (fun _ => rfl) _ t e⟩
  · obtain ⟨l, x, y⟩ := explored_eq W k (V.views cs) by_
    have l' : _ = cs.length := l.trans (List.length_map _)
    have vz := views_zip V V.explore PageProof.Cand.explore (fun c x => by rw [Lens.explore, V.page_view]; rfl) cs (explored W k (V.views cs) by_)
    refine .inr ⟨by_, _, stage_ok V O _ _ V.explore _ _ _ (fun _ => rfl) (explore_update V O b _) cs _ l' t e,
      zip_same V _ (fun c x => ⟨_, rfl⟩) cs _ l', ⟨so, exploredOrder_perm W k _ by_, ?_, ?_⟩, ?_⟩
    · rw [vz, zip_scores PageProof.Cand.explore (fun _ _ => rfl) _ _ l, x]
    · rw [vz]; exact zip_bare PageProof.Cand.explore (fun _ _ => rfl) _ _ l
    · rw [vz, zip_prob PageProof.Cand.explore (fun _ g => g.prob.join) (fun _ _ => rfl), ← y]
      refine List.ext_getElem (by simp only [List.length_zipWith, List.length_map] at l ⊢; omega) fun i h h' => by simp

/-! ## Both stages -/

/-- **What the two scorers can leave**, for any scores, also NaN. A stage that is off leaves the list alone. One that is on deals the scores along
its order. `by_` is that stage's order by score, which is the true one if no score is NaN. -/
def Paged (V : Lens F C) (W : World F) (k : Knobs F) (cs cs' : List C) : Prop := ∃ mid,
  (if k.decode then V.Same cs mid ∧ (V.views mid).map (·.prob) = (V.views cs).map (·.prob) ∧
    ∃ by_, Dealt W.fm (V.views cs) (V.views mid) by_ (decodeOrder by_ (slots (V.views cs))) else mid = cs) ∧
  (if k.explore then V.Same mid cs' ∧
    ∃ by_, Dealt W.fm (V.views mid) (V.views cs') by_ (W.exploredOrder k (V.views mid) by_) ∧
      (V.views cs').map (·.prob) = W.exploredProbs k (V.views mid) by_ else cs' = mid)

theorem Paged.same {V : Lens F C} {W : World F} {k : Knobs F} {cs cs' : List C} (h : Paged V W k cs cs') : V.Same cs cs' := by
  obtain ⟨mid, h, g⟩ := h
  have a : V.Same cs mid := by
    cases e : k.decode <;> rw [e] at h
    · have h : mid = cs := h; rw [h]; exact .refl _
    · exact And.left h
  have b : V.Same mid cs' := by
    cases e : k.explore <;> rw [e] at g
    · have g : cs' = mid := g; rw [g]; exact .refl _
    · exact And.left g
  exact a.trans b

/-- **No score is lost and none is new**, bit for bit. -/
theorem Paged.multiset {V : Lens F C} {W : World F} {k : Knobs F} {cs cs' : List C} (h : Paged V W k cs cs') :
    (scores (V.views cs')).Perm (scores (V.views cs)) := by
  obtain ⟨mid, h, g⟩ := h
  have a : (scores (V.views mid)).Perm (scores (V.views cs)) := by
    cases e : k.decode <;> rw [e] at h
    · have h : mid = cs := h; rw [h]
    · obtain ⟨-, -, _, d⟩ := h; exact d.multiset
  have b : (scores (V.views cs')).Perm (scores (V.views mid)) := by
    cases e : k.explore <;> rw [e] at g
    · have g : cs' = mid := g; rw [g]
    · obtain ⟨-, _, d, -⟩ := g; exact d.multiset
  exact b.trans a

/-- **Without a NaN the scores are dealt along one order**, `pageOrder`: only one of the two scorers ever moves a score. -/
theorem Paged.dealt {V : Lens F C} {W : World F} {k : Knobs F} {cs cs' : List C} (h : Paged V W k cs cs') (hc : Clean W.fm (scores (V.views cs))) :
    Dealt W.fm (V.views cs) (V.views cs') (ranks W.fm (scores (V.views cs))) (W.pageOrder k (V.views cs)) := by
  obtain ⟨mid, h, g⟩ := h
  have so : Sorted W.fm (scores (V.views cs)) (ranks W.fm (scores (V.views cs))) := ⟨ranks_perm _ _, fun _ => rfl⟩
  have d1 : Dealt W.fm (V.views cs) (V.views mid) (ranks W.fm (scores (V.views cs)))
      (if alreadyDecoded k (V.views cs) then decodeOrder (ranks W.fm (scores (V.views cs))) (slots (V.views cs)) else ranks W.fm (scores (V.views cs))) := by
    cases hd : k.decode <;> rw [hd] at h
    · have h : mid = cs := h
      rw [h]; exact ⟨so, by simp [alreadyDecoded, hd], by simp [alreadyDecoded, hd, deal_same], rfl⟩
    · obtain ⟨-, -, by_, d⟩ := h
      rw [d.sorted.clean hc] at d
      cases an : (V.views cs).any fun c => c.slot.isSome with
      | true => simpa [alreadyDecoded, hd, an] using d
      | false => rw [decodeOrder_none (picked_none an)] at d; simpa [alreadyDecoded, hd, an] using d
  cases he : k.explore <;> rw [he] at g
  · have g : cs' = mid := g
    rw [g]; simpa [World.pageOrder, he] using d1
  · obtain ⟨-, by_, d2, -⟩ := g
    refine ⟨so, ?_, ?_, d2.same.trans d1.same⟩
    · unfold World.pageOrder
      cases alreadyDecoded k (V.views cs) with
      | true => exact decodeOrder_perm so.nodup fun i => by rw [so.perm.mem_iff, List.mem_range]; simp [scores, slots]
      | false => rw [he]; exact exploredOrder_perm W k _ _
    · have sl := d1.slots
      rw [d2.scores]
      unfold World.pageOrder
      cases ad : alreadyDecoded k (V.views cs) with
      | true =>
        rw [show W.exploredOrder k (V.views mid) by_ = by_ by simp [World.exploredOrder, skips, decoded_congr sl, ad], deal_same, d1.scores, ad]; rfl
      | false =>
        have s1 : scores (V.views mid) = scores (V.views cs) := by rw [d1.scores, ad]; exact deal_same _ _
        rw [explored_congr W sl s1, d2.sorted.clean (s1 ▸ hc), s1]; simp [he]
end FiveProof
