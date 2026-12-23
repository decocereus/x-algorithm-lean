import PageProof.Stage
import TopKSelection

/-! The order in which posts are selected after a reranker: the parsed `TopKScoreSelector::select` on the list that the stage returns.
"Shown" in the names here means that. It is not the feed: later stages filter the list, cut it to 35 and mix it. -/
namespace PageProof
open Bridge SelectorProof
open TopKProof (Request Post contenders ordered carouselOnly)
variable {F : Type}

/-- Post `i` competes for one of the 50 places. The others are for the video carousel only. -/
def contends (q : Request F) (cs : List (Cand F)) (i : Nat) : Bool := match cs[i]? with
  | .some c => !carouselOnly q c.full
  | .none => false

/-- The posts at these places. -/
def postsAt (cs : List (Cand F)) (l : List Nat) : List (Post F) := l.filterMap fun i => cs[i]?.map Cand.full

/-- Two scores of which neither is higher. A missing score is the same as negative infinity. -/
def Tie (fm : FloatModel F) (x y : Option F) : Prop := fm.le (key fm x) (key fm y) = true ∧ fm.le (key fm y) (key fm x) = true

theorem Dealt.contends {fm : FloatModel F} {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order) (q : Request F) :
    contends q cs' = PageProof.contends q cs := by
  have a : ∀ (cs : List (Cand F)) i, PageProof.contends q cs i = PageProof.contends q (cs.map Cand.bare) i := by
    intro cs i
    unfold PageProof.contends
    rw [List.getElem?_map]
    cases cs[i]? <;> rfl
  funext i
  rw [a cs', a cs, h.same]

/-- The scores after the stage go down along `order`. -/
theorem Dealt.descends {fm : FloatModel F} (H : FloatLaws fm) {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order)
    (hc : Clean fm (PageProof.scores cs)) : order.Pairwise fun i j => fm.le (key fm (scoreAt (PageProof.scores cs') j)) (key fm (scoreAt (PageProof.scores cs') i)) = true := by
  have hb := ranks_ordered H hc
  rw [← h.sorted.clean hc] at hb
  have l := h.moved.length_eq
  have no : order.Nodup := h.moved.nodup_iff.mpr h.sorted.nodup
  have lt : ∀ i ∈ order, i < (PageProof.scores cs).length := fun i m => h.sorted.lt i (h.moved.mem_iff.mp m)
  rw [List.pairwise_iff_getElem] at hb ⊢
  intro r r' hr hr' lr
  have p := (ixLE_iff H hc (h.sorted.lt _ (List.getElem_mem _)) (h.sorted.lt _ (List.getElem_mem _))).mp (hb r r' (by omega) (by omega) lr)
  rw [h.scores, deal_at no lt (List.getElem?_eq_getElem hr) (List.getElem?_eq_getElem (by omega)),
    deal_at no lt (List.getElem?_eq_getElem hr') (List.getElem?_eq_getElem (by omega))]
  exact p.1

theorem map_filterMap {A B C : Type} (g : B → Option C) (f : A → B) (e : A → C) : ∀ l : List A, (∀ a ∈ l, g (f a) = .some (e a)) →
    (l.map f).filterMap g = l.map e
  | [], _ => rfl
  | a :: l, h => by simp [h a (by simp), map_filterMap g f e l fun b m => h b (by simp [m])]

/-- **The selected order is the chosen one, but ties go by the place in the list.** `l` lists the contenders. If `i` is above `j` then `i` was
chosen before `j`, or the two were dealt equal scores and `i` is earlier in memory. -/
theorem shown_order {fm : FloatModel F} (H : FloatLaws fm) {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order)
    (hc : Clean fm (scores cs)) (q : Request F) : ∃ l : List Nat, ordered fm q (cs'.map Cand.full) = postsAt cs' l ∧
      l.Perm (order.filter (contends q cs)) ∧
      l.Pairwise fun i j => order.idxOf i < order.idxOf j ∨ Tie fm (scoreAt (scores cs') i) (scoreAt (scores cs') j) ∧ i < j := by
  have hc' : Clean fm (scores cs') := clean_perm h.multiset hc
  have at_ : ∀ (p : Post F) (n : Nat), (cs'.map Cand.full)[n]? = .some p → n < cs'.length ∧ TopKProof.scoreOf fm p = key fm (scoreAt (scores cs') n) ∧
      cs'[n]?.map Cand.full = .some p ∧ contends q cs' n = !carouselOnly q p := by
    intro p n e
    rw [List.getElem?_map] at e
    obtain ⟨c, e', rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨(List.getElem?_eq_some_iff.mp e').1, ?_, by rw [e']; rfl, by simp [contends, e']⟩
    simp only [scoreAt, scores, List.getElem?_map, e']; rfl
  have nn : ∀ c ∈ contenders q (cs'.map Cand.full), fm.nan (TopKProof.scoreOf fm c) = false := by
    intro p m
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp m).1
    obtain ⟨lt, s, -⟩ := at_ p n (by rw [List.getElem?_eq_getElem hn, e])
    rw [s]; exact clean_at hc' (by simpa [scores] using lt)
  obtain ⟨l0, p0, e0, o0⟩ := TopKProof.ordered_positions H nn
  have mem : ∀ a ∈ l0, (cs'.map Cand.full)[a.2]? = .some a.1 ∧ (!carouselOnly q a.1) = true := by
    intro a m
    have := List.mem_filter.mp (p0.mem_iff.mp m)
    exact ⟨List.mem_zipIdx_iff_getElem?.mp this.1, this.2⟩
  have no : order.Nodup := h.moved.nodup_iff.mpr h.sorted.nodup
  have nl : (l0.map (·.2)).Nodup := by
    refine (p0.map (·.2)).nodup_iff.mpr ?_
    have s : (((cs'.map Cand.full).zipIdx.filter (!carouselOnly q ·.1)).map (·.2)).Sublist ((cs'.map Cand.full).zipIdx.map (·.2)) := List.filter_sublist.map _
    exact s.nodup (by simp [List.nodup_range'])
  have inO : ∀ i, i ∈ order ↔ i < cs'.length := fun i => by
    rw [h.moved.mem_iff, h.sorted.perm.mem_iff, List.mem_range, h.length]; simp [scores]
  have pm : (l0.map (·.2)).Perm (order.filter (contends q cs)) := by
    rw [← h.contends q]
    refine (List.perm_ext_iff_of_nodup nl (no.filter _)).mpr fun i => ?_
    rw [List.mem_filter, inO]
    constructor
    · intro m
      obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
      obtain ⟨x, y⟩ := mem a ma
      obtain ⟨lt, -, -, c⟩ := at_ _ _ x
      exact ⟨lt, c.trans y⟩
    · rintro ⟨lt, c⟩
      have x : (cs'.map Cand.full)[i]? = .some cs'[i].full := by simp [lt]
      obtain ⟨-, -, -, c'⟩ := at_ _ _ x
      exact List.mem_map.mpr ⟨(cs'[i].full, i), p0.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr x, c'.symm.trans c⟩), rfl⟩
  refine ⟨l0.map (·.2), ?_, pm, ?_⟩
  · rw [e0]
    exact (map_filterMap (fun i => cs'[i]?.map Cand.full) (·.2) (·.1) l0 fun a m => (at_ _ _ (mem a m).1).2.2.1).symm
  · have desc := h.descends H hc
    rw [List.pairwise_map]
    have n2 := nl
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at n2
    refine (o0.and n2).imp_of_mem fun {a b} ma mb g => ?_
    obtain ⟨⟨g1, g2⟩, ne⟩ := g
    obtain ⟨la, sa, -⟩ := at_ _ _ (mem a ma).1
    obtain ⟨lb, sb, -⟩ := at_ _ _ (mem b mb).1
    rw [sa, sb] at g1 g2
    by_cases lt : order.idxOf a.2 < order.idxOf b.2
    · exact .inl lt
    · have ia := List.idxOf_lt_length_iff.mpr ((inO _).mpr la)
      have ib := List.idxOf_lt_length_iff.mpr ((inO _).mpr lb)
      have ne' : order.idxOf a.2 ≠ order.idxOf b.2 := by
        intro e
        have ea := List.getElem_idxOf ia
        have eb := List.getElem_idxOf ib
        simp only [e] at ea
        exact ne (ea.symm.trans eb)
      have := (List.pairwise_iff_getElem.mp desc) _ _ ib ia (by omega)
      rw [List.getElem_idxOf, List.getElem_idxOf] at this
      exact .inr ⟨⟨this, g1⟩, g2 this⟩

/-- No two scores are equal, and at most one is missing. -/
def Distinct (fm : FloatModel F) (xs : List (Option F)) : Prop := xs.Pairwise fun x y => ¬ Tie fm x y

/-- **Without ties the selected order is the chosen one**, less the posts that are for the carousel only. -/
theorem shown_exact {fm : FloatModel F} (H : FloatLaws fm) {cs cs' : List (Cand F)} {by_ order : List Nat} (h : Dealt fm cs cs' by_ order)
    (hc : Clean fm (scores cs)) (hd : Distinct fm (scores cs)) (q : Request F) :
    ordered fm q (cs'.map Cand.full) = postsAt cs' (order.filter (contends q cs)) := by
  obtain ⟨l, e, p, o⟩ := shown_order H h hc q
  rw [e]
  congr 1
  have hd' : Distinct fm (scores cs') := (h.multiset.symm.pairwise_iff (fun h h' => h ⟨h'.2, h'.1⟩)).mp hd
  have no : order.Nodup := h.moved.nodup_iff.mpr h.sorted.nodup
  have lt : ∀ i ∈ l, i < (scores cs').length := fun i m => by
    have := h.sorted.lt i (h.moved.mem_iff.mp (List.mem_filter.mp (p.mem_iff.mp m)).1)
    simpa [scores, h.length] using this
  have o' : l.Pairwise fun i j => order.idxOf i < order.idxOf j := o.imp_of_mem fun {i j} mi mj g => g.resolve_right fun t => by
    have := (List.pairwise_iff_getElem.mp hd') i j (lt i mi) (lt j mj) t.2
    exact this (by simpa [scoreAt, lt i mi, lt j mj] using t.1)
  have s : order.Pairwise fun i j => order.idxOf i < order.idxOf j := by
    rw [List.pairwise_iff_getElem]
    intro r r' hr hr' lr
    rw [idxOf_at no (List.getElem?_eq_getElem hr), idxOf_at no (List.getElem?_eq_getElem hr')]; exact lr
  exact p.eq_of_pairwise (fun _ _ _ _ a b => by omega) o' (s.filter _)

/-! ## `select` -/

/-- **The parsed `select` after a reranker.** `pickFrom` takes the first 50 of the list it is given, and appends copies for the video
carousel. That list is `l`: the contenders in the order of `shown_order`, and without ties exactly in the chosen order. -/
theorem select_shown {T : TopKProof.World F} {q : Request F} {score : Post F → F} (L : TopKSelection.Laws T q score) {cs cs' : List (Cand F)}
    {by_ order : List Nat} (h : Dealt T.sel.fm cs cs' by_ order) (hc : Clean T.sel.fm (scores cs)) (hf : cs.length < T.sel.fuel) (s : Env F) :
    ∃ l : List Nat,
      T.select (TopKSelection.args q (cs'.map Cand.full)) s = .ok (TopKProof.picked (TopKProof.pickFrom T.sel.fm score q (postsAt cs' l) (cs'.map Cand.full))) s ∧
      l.Perm (order.filter (contends q cs)) ∧
      (l.Pairwise fun i j => order.idxOf i < order.idxOf j ∨ Tie T.sel.fm (scoreAt (scores cs') i) (scoreAt (scores cs') j) ∧ i < j) ∧
      (Distinct T.sel.fm (scores cs) → postsAt cs' l = postsAt cs' (order.filter (contends q cs))) := by
  obtain ⟨l, e, p, o⟩ := shown_order L.float h hc q
  have hc' : Clean T.sel.fm (scores cs') := clean_perm h.multiset hc
  have run := TopKSelection.select_source L (cs'.map Cand.full) s (by
    intro p m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    exact hc' _ (List.mem_map_of_mem mc)) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simpa [h.length] using hf))
  unfold TopKProof.pick at run
  rw [e] at run
  exact ⟨l, run, p, o, fun d => e ▸ shown_exact L.float h hc d q⟩
end PageProof
