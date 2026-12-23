import PageProof.Examples

/-!
Which posts `select` keeps after a reranker, and when that differs from the chosen order.

`TopKScoreSelector` keeps 50 posts. Equal scores can therefore change more than the order: a post that was chosen among the first 50 can be
cut, and one that was not can take its place. `cut_by_ties` says that nothing else can do that. The examples at the end do it.
-/
namespace PageProof
open Bridge SelectorProof
open TopKProof (Request ordered)
variable {F : Type}

/-! ## The selected order, in closed form -/

/-- **`select` puts the contenders in the order of the scores that it is given**, equal ones as in memory. This fixes the `l` of `shown_order`. -/
theorem ordered_ranks {fm : FloatModel F} (H : FloatLaws fm) {cs : List (Cand F)} (hc : Clean fm (scores cs)) (q : Request F) :
    ordered fm q (cs.map Cand.full) = postsAt cs ((ranks fm (scores cs)).filter (contends q cs)) := by
  have so : Sorted fm (scores cs) (ranks fm (scores cs)) := ⟨ranks_perm _ _, fun _ => rfl⟩
  obtain ⟨l, e, p, o⟩ := shown_order H (cs := cs) (cs' := cs) ⟨so, .refl _, (deal_same _ _).symm, rfl⟩ hc q
  rw [e]
  have m : ∀ i ∈ l, i ∈ ranks fm (scores cs) := fun i h => (List.mem_filter.mp (p.mem_iff.mp h)).1
  have b := ranks_ordered H hc
  refine congrArg _ (ordered_unique H hc (fun i h => so.lt i (m i h)) p (o.imp_of_mem fun {i j} mi mj g => ?_) (b.sublist List.filter_sublist))
  have li := List.idxOf_lt_length_iff.mpr (m i mi)
  have lj := List.idxOf_lt_length_iff.mpr (m j mj)
  rcases g with g | ⟨t, g⟩
  · have := (List.pairwise_iff_getElem.mp b) _ _ li lj g
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this
  · exact (ixLE_iff H hc (so.lt i (m i mi)) (so.lt j (m j mj))).mpr ⟨t.2, fun _ => Nat.le_of_lt g⟩

/-! ## The cut -/

theorem exists_outside {a b : List Nat} (na : a.Nodup) (l : b.length ≤ a.length) {i : Nat} (hi : i ∈ b) (ha : i ∉ a) : ∃ j ∈ a, j ∉ b := by
  refine Classical.byContradiction fun h => ?_
  have s : ∀ j ∈ a, j ∈ b := fun j m => Classical.byContradiction fun g => h ⟨j, m, g⟩
  have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨ha, na⟩) (List.cons_subset.mpr ⟨hi, s⟩)
  simp only [List.length_cons] at this; omega

/-- **Only equal scores can change who is selected.** `o` is the chosen order and `l` the selected one, as `shown_order` relates them. If `i`
is among the first `n` that were chosen and not among the first `n` of `l`, then a post `j` that was not chosen there has its place, the two
have equal scores, and `j` is earlier in memory. -/
theorem cut_by_ties {T : Nat → Nat → Prop} {l o : List Nat} (p : l.Perm o) (no : o.Nodup)
    (h : l.Pairwise fun i j => o.idxOf i < o.idxOf j ∨ T i j ∧ i < j) {n i : Nat} (a : i ∈ o.take n) (b : i ∉ l.take n) :
    ∃ j ∈ l.take n, j ∉ o.take n ∧ T j i ∧ j < i := by
  have nl := p.nodup_iff.mpr no
  obtain ⟨j, mj, nj⟩ := exists_outside (nl.sublist (List.take_sublist n l)) (by simp [p.length_eq]) a b
  refine ⟨j, mj, nj, ?_⟩
  have di : i ∈ l.drop n := by
    have := p.mem_iff.mpr (List.mem_of_mem_take a)
    rw [← List.take_append_drop n l] at this
    exact (List.mem_append.mp this).resolve_left b
  rw [← List.take_append_drop n l, List.pairwise_append] at h
  refine (h.2.2 j mj i di).resolve_left fun g => nj ?_
  have at_ : ∀ {x}, x ∈ o → (x ∈ o.take n ↔ o.idxOf x < n) := by
    intro x m
    have lx := List.idxOf_lt_length_iff.mpr m
    constructor
    · intro t
      obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp t
      simp only [List.length_take] at hr
      rw [List.getElem_take] at e
      rw [idxOf_at no (List.getElem?_eq_some_iff.mpr ⟨by omega, e⟩)]; omega
    · intro t
      refine List.mem_iff_getElem.mpr ⟨o.idxOf x, by simp only [List.length_take]; omega, ?_⟩
      rw [List.getElem_take, List.getElem_idxOf]
  have mo := p.mem_iff.mp (List.mem_of_mem_take mj)
  exact (at_ mo).mpr (Nat.lt_trans g ((at_ (List.mem_of_mem_take a)).mp a))

/-- So without a tie across the cut the same posts are selected, though ties inside can still change their order. -/
theorem same_cut {T : Nat → Nat → Prop} {l o : List Nat} (p : l.Perm o) (no : o.Nodup)
    (h : l.Pairwise fun i j => o.idxOf i < o.idxOf j ∨ T i j ∧ i < j) (n : Nat)
    (t : ∀ i ∈ o.take n, ∀ j ∈ o.drop n, ¬ T j i) : (l.take n).Perm (o.take n) := by
  have nl := p.nodup_iff.mpr no
  have s : ∀ i ∈ o.take n, i ∈ l.take n := fun i a => Classical.byContradiction fun b => by
    obtain ⟨j, mj, nj, x, -⟩ := cut_by_ties p no h a b
    have := p.mem_iff.mp (List.mem_of_mem_take mj)
    rw [← List.take_append_drop n o] at this
    exact t i a j ((List.mem_append.mp this).resolve_left nj) x
  have no' := no.sublist (List.take_sublist n o)
  refine (List.perm_ext_iff_of_nodup (nl.sublist (List.take_sublist n l)) no').mpr fun x => ⟨fun m => Classical.byContradiction fun g => ?_, s x⟩
  obtain ⟨i, mi, g⟩ := exists_outside no' (by simp [p.length_eq]) m g
  exact g (s i mi)

theorem idxOf_filter {o : List Nat} (no : o.Nodup) (f : Nat → Bool) {i j : Nat} (hi : i ∈ o.filter f) (hj : j ∈ o.filter f)
    (h : o.idxOf i < o.idxOf j) : (o.filter f).idxOf i < (o.filter f).idxOf j := by
  have s : o.Pairwise fun i j => o.idxOf i < o.idxOf j := by
    rw [List.pairwise_iff_getElem]
    intro r r' hr hr' lr
    rw [idxOf_at no (List.getElem?_eq_getElem hr), idxOf_at no (List.getElem?_eq_getElem hr')]; exact lr
  have li := List.idxOf_lt_length_iff.mpr hi
  have lj := List.idxOf_lt_length_iff.mpr hj
  rcases Nat.lt_trichotomy ((o.filter f).idxOf i) ((o.filter f).idxOf j) with g | g | g
  · exact g
  · have ei := List.getElem_idxOf li
    have ej := List.getElem_idxOf lj
    simp only [g] at ei
    rw [ei.symm.trans ej] at h; omega
  · have := (List.pairwise_iff_getElem.mp (s.filter f)) _ _ lj li g
    rw [List.getElem_idxOf, List.getElem_idxOf] at this; omega

/-- **Who is selected, for any number of places.** `o` lists the contenders in the chosen order and `l` in the order of the scores they were
dealt, which is the order that `select` uses (`ordered_ranks`). A post that is among the first `n` of `o` and not of `l` lost its place to a
post with an equal score that is earlier in memory. If no post outside the first `n` of `o` ties with one inside, the same posts are selected. -/
theorem Dealt.cut {fm : FloatModel F} (H : FloatLaws fm) {cs cs' : List (Cand F)} {by_ order : List Nat} (d : Dealt fm cs cs' by_ order)
    (hc : Clean fm (PageProof.scores cs)) (q : Request F) (n : Nat) :
    let o := order.filter (PageProof.contends q cs)
    let l := (ranks fm (PageProof.scores cs')).filter (PageProof.contends q cs)
    let tie := fun i j => Tie fm (scoreAt (PageProof.scores cs') i) (scoreAt (PageProof.scores cs') j)
    (∀ i ∈ o.take n, i ∉ l.take n → ∃ j ∈ l.take n, j ∉ o.take n ∧ tie j i ∧ j < i) ∧
      ((∀ i ∈ o.take n, ∀ j ∈ o.drop n, ¬ tie j i) → (l.take n).Perm (o.take n)) := by
  intro o l tie
  have hc' : Clean fm (PageProof.scores cs') := clean_perm d.multiset hc
  have no : order.Nodup := d.moved.nodup_iff.mpr d.sorted.nodup
  have len : (PageProof.scores cs').length = (PageProof.scores cs).length := by simp [PageProof.scores, d.length]
  have pr : (ranks fm (PageProof.scores cs')).Perm order :=
    (ranks_perm _ _).trans (len ▸ (d.moved.trans d.sorted.perm).symm)
  have p : l.Perm o := pr.filter _
  have lt : ∀ i ∈ order, i < (PageProof.scores cs').length := fun i m => len ▸ d.sorted.lt i (d.moved.mem_iff.mp m)
  have nl := List.nodup_iff_pairwise_ne.mp (p.nodup_iff.mpr (no.filter _))
  have ds := List.pairwise_iff_getElem.mp (d.descends H hc)
  have h : l.Pairwise fun i j => o.idxOf i < o.idxOf j ∨ tie i j ∧ i < j := by
    refine (((ranks_ordered H hc').filter _).and nl).imp_of_mem fun {i j} mi mj g => ?_
    have mi := p.mem_iff.mp mi
    have mj := p.mem_iff.mp mj
    have oi := (List.mem_filter.mp mi).1
    have oj := (List.mem_filter.mp mj).1
    have g' := (ixLE_iff H hc' (lt i oi) (lt j oj)).mp g.1
    have li := List.idxOf_lt_length_iff.mpr oi
    have lj := List.idxOf_lt_length_iff.mpr oj
    rcases Nat.lt_trichotomy (order.idxOf i) (order.idxOf j) with x | x | x
    · exact .inl (idxOf_filter no _ mi mj x)
    · have ei := List.getElem_idxOf li
      have ej := List.getElem_idxOf lj
      simp only [x] at ei
      exact absurd (ei.symm.trans ej) g.2
    · have up := ds _ _ lj li x
      rw [List.getElem_idxOf, List.getElem_idxOf] at up
      have := g'.2 up
      exact .inr ⟨⟨up, g'.1⟩, by have := g.2; omega⟩
  exact ⟨fun i a b => cut_by_ties p (no.filter _) h a b, same_cut p (no.filter _) h n⟩

namespace Examples

/-! ## The kernel's request, for lists of any length

The kernel cannot run the texts on 51 posts in reasonable time: its sort checks every three elements for a consistent order. So the run is
taken from the theorems, and the kernel computes only the orders. -/

/-- The places in the chosen order, with the sort that runs in the kernel. -/
def Case.order (c : Case) : List Nat :=
  let by_ := isort (ixLE model (scores c.posts)) (List.range (scores c.posts).length)
  let picks := (isort slotLE (slotted (slots c.posts))).map (·.2)
  if alreadyDecoded c.knobs c.posts then picks ++ by_.filter fun i => !picks.contains i
    else if c.explore then c.world.exploredOrder c.knobs c.posts by_ else by_

/-- The scores after both scorers. -/
def Case.after (c : Case) : List (Option Float) :=
  deal (scores c.posts) (isort (ixLE model (scores c.posts)) (List.range (scores c.posts).length)) c.order

/-- The ids at some places. -/
def Case.ids (c : Case) (l : List Nat) : List Nat := l.filterMap fun i => c.posts[i]?.map (·.post.tweet_id)

/-- The ids of the first `n` contenders by those scores. -/
def Case.first (c : Case) (n : Nat) : List Nat :=
  c.ids (((isort (ixLE model c.after) (List.range c.after.length)).filter (contends {} c.posts)).take n)

theorem order_eq {c : Case} (h : Clean model (scores c.posts)) : c.world.pageOrder c.knobs c.posts = c.order := by
  unfold Case.order World.pageOrder decodeOrder
  rw [show c.world.fm = model from rfl, ranks_isort laws h, picked_isort]; rfl

theorem id_enc (p : TopKProof.Post Float) : idOf p.enc = p.tweet_id := by
  simp [idOf, TopKProof.Post.enc, TopKProof.Post.fields, OutcomeProof.fieldOf, assoc, u64]

theorem ids_of {cs cs' : List (Cand Float)} (h : cs'.map (·.post.tweet_id) = cs.map (·.post.tweet_id)) (l : List Nat) :
    (postsAt cs' l).map (·.tweet_id) = l.filterMap fun i => cs[i]?.map (·.post.tweet_id) := by
  unfold postsAt
  rw [List.map_filterMap]
  congr 1; funext i
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map] at this
  rw [← this]; cases cs'[i]? <;> rfl

/-- **Both parsed scorers and the parsed `select` keep these posts**, for any list without a NaN. -/
theorem run_first {c : Case} (hr : c.posts.length < c.room) (hs : c.posts.length < 2 ^ 64) (hb : c.broken = false)
    (hc : Clean model (scores c.posts)) : ∃ memory, c.run = .posts memory (c.first 50) := by
  obtain ⟨cs1, cs2, e1, e2, d⟩ := page_run (W := c.world) kernel_contracts.2.1 kernel_contracts.2.2 laws (blank c) outside (asks c)
    (.str "Scorer") (.str "Scorer") c.posts hr hs hc (quiet hb) {}
  have hc' : Clean model (scores cs2) := clean_perm d.multiset hc
  have sel := TopKSelection.select_source (selects c.room {}) (cs2.map Cand.full) [] (by
    intro p m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    exact hc' _ (List.mem_map_of_mem mx)) (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by
      rw [show (selector c.room).sel.fuel = c.room from rfl, List.length_map, d.length]; exact hr))
  have after : scores cs2 = c.after := by
    rw [d.scores, order_eq hc]; unfold Case.after; rw [show c.world.fm = model from rfl, ranks_isort laws hc]
  have o : ordered model {} (cs2.map Cand.full) = postsAt cs2 ((isort (ixLE model c.after) (List.range c.after.length)).filter (contends {} c.posts)) := by
    rw [ordered_ranks laws hc', d.contends, after, ranks_isort laws (after ▸ hc')]
  unfold Case.run Case.pass
  rw [(gates c c.posts).1, e1]
  dsimp only
  rw [(gates c cs1).2, e2]
  dsimp only
  have enc : cs2.map Cand.enc = (cs2.map Cand.full).map TopKProof.Post.enc := by rw [List.map_map]; rfl
  rw [show [.val me, .val ({} : TopKProof.Request Float).enc, .val (.list (cs2.map Cand.enc))] = TopKSelection.args {} (cs2.map Cand.full) by
    unfold TopKSelection.args; rw [enc]]
  rw [sel]
  refine ⟨(cs2.map Cand.enc).map look, ?_⟩
  have none : TopKProof.extras (selector c.room).sel.fm (fun _ => 0) {} (TopKProof.leftOver {} (ordered (selector c.room).sel.fm {} (cs2.map Cand.full)) (cs2.map Cand.full)) = [] := by
    unfold TopKProof.extras; rfl
  simp only [TopKProof.picked, TopKProof.pick, TopKProof.pickFrom, none, List.append_nil, OutcomeProof.fieldOf, assoc, ite_true]
  congr 1
  rw [List.map_map, show idOf ∘ TopKProof.Post.enc = fun p : TopKProof.Post Float => p.tweet_id from funext id_enc]
  rw [show (selector c.room).sel.fm = model from rfl, o]
  unfold Case.first Case.ids TopKProof.limit
  rw [← ids_of d.ids]
  have t : ∀ (l : List Nat) (n : Nat), (∀ i ∈ l, i < cs2.length) → (postsAt cs2 l).take n = postsAt cs2 (l.take n) := by
    intro l
    induction l with
    | nil => intro n _; cases n <;> rfl
    | cons i l ih =>
      intro n h
      cases n with
      | zero => rfl
      | succ n =>
        have hi := h i (by simp)
        have := ih n fun j m => h j (by simp [m])
        unfold postsAt at this ⊢
        simp only [List.filterMap_cons, List.getElem?_eq_getElem hi, Option.map_some, List.take_succ_cons, this]
  rw [t _ _ fun i m => by
    have m := (List.mem_filter.mp m).1
    rw [← ranks_isort laws (after ▸ hc'), ← after] at m
    simpa [scores] using List.mem_range.mp ((ranks_perm _ _).mem_iff.mp m)]

/-! ## 51 posts for 50 places -/

/-- Post 51 has slot 0. Posts 49 and 51 have equal scores and post 50 has a higher one. All others are higher and different. -/
def cutDecode : Case := { decode ((List.range 48).map (fun i => post (i + 1) (some (Float.ofNat (100 - i)))) ++
    [post 49 (some 1), post 50 (some 2), post 51 (some 1) (some 0)]) with room := 52 }
/-- **One tie changes who is selected, for page decode.** Post 50 is chosen in place 50 and post 49 in place 51. Both are dealt the score 1.
Post 49 is earlier in memory, so it is selected and post 50 is not, although post 50 had the higher score. -/
theorem cut_decode : (∃ memory, cutDecode.run = .posts memory (51 :: List.range' 1 49)) ∧
    cutDecode.ids (cutDecode.order.take 50) = 51 :: (List.range' 1 48 ++ [50]) ∧ cutDecode.ids cutDecode.order = 51 :: (List.range' 1 48 ++ [50, 49]) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have := run_first (c := cutDecode) (by decide) (by decide) rfl (by decide +kernel)
  rwa [show cutDecode.first 50 = 51 :: List.range' 1 49 by decide +kernel] at this

/-- 51 posts with one score. The last has slot 0. -/
def cutPick : Case := { decode ((List.range 50).map (fun i => post (i + 1) (some 1)) ++ [post 51 (some 1) (some 0)]) with room := 52 }
/-- **The decoder's first pick can miss the selection.** Post 51 is chosen first and is not selected. -/
theorem cut_pick : (∃ memory, cutPick.run = .posts memory (List.range' 1 50)) ∧ cutPick.ids (cutPick.order.take 1) = [51] := by
  refine ⟨?_, by decide +kernel⟩
  have := run_first (c := cutPick) (by decide) (by decide) rfl (by decide +kernel)
  rwa [show cutPick.first 50 = List.range' 1 50 by decide +kernel] at this

/-- The published temperature and `topK`. Posts 50 and 51 have equal scores and all others are higher and different. The draw for place 50 is
0.75 and all others are 0.5. -/
def cutExplore : Case := { explore ((List.range 49).map (fun i => post (i + 1) (some (Float.ofNat (100 - i)))) ++ [post 50 (some 1), post 51 (some 1)]) with
  room := 52, draw := fun n => if n = 49 then 0.75 else 0.5 }
/-- **And for exploration.** Post 51 is drawn for place 50 and post 50 is left for place 51. Post 50 is selected and post 51 is not. -/
theorem cut_explore : (∃ memory, cutExplore.run = .posts memory (List.range' 1 50)) ∧
    cutExplore.ids (cutExplore.order.take 50) = List.range' 1 49 ++ [51] := by
  refine ⟨?_, by decide +kernel⟩
  have := run_first (c := cutExplore) (by decide) (by decide) rfl (by decide +kernel)
  rwa [show cutExplore.first 50 = List.range' 1 50 by decide +kernel] at this

end Examples
end PageProof
