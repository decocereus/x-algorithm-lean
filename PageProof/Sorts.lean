import PageProof.Context

/-! What the contracts of the library sorts leave open once positions break every tie: nothing, unless a score is NaN. -/
namespace PageProof
open Bridge SelectorProof
variable {F α : Type}

theorem perm_map_inv {β : Type} (e : α → β) {us : List β} : ∀ {l : List α}, us.Perm (l.map e) → ∃ l' : List α, l'.Perm l ∧ us = l'.map e := by
  induction us with
  | nil => intro l h; exact ⟨[], by have := h.length_eq; cases l <;> simp_all, rfl⟩
  | cons u us ih =>
    intro l h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
    have h2 : us.Perm ((l1 ++ l2).map e) := by
      have : ((l1 ++ a :: l2).map e).Perm (e a :: (l1 ++ l2).map e) := (List.perm_middle.map e)
      exact (h.trans this).cons_inv
    obtain ⟨l', p, rfl⟩ := ih h2
    exact ⟨a :: l', (p.cons a).trans List.perm_middle.symm, rfl⟩

theorem cmp_not_gt (o : Ordering) : (Option.some o != .some .gt) = (o != .gt) := by cases o <;> rfl

/-- Whatever the comparator does, a sort that returns only moves elements. -/
theorem unstable_keeps {U : SortFn F} (hU : UnstableSort U) (e : α → Val F) (c : Cmp F) (l : List α) :
    U c (l.map e) = .none ∨ ∃ l' : List α, l'.Perm l ∧ U c (l.map e) = .some (l'.map e) := by
  cases h : U c (l.map e) with
  | none => exact .inl rfl
  | some us =>
    obtain ⟨l', p, rfl⟩ := perm_map_inv e (hU.keeps c _ _ h)
    exact .inr ⟨l', p, rfl⟩

/-- If `le` is a total order on the elements and the comparator computes it, the result is a list in that order. -/
theorem unstable_sorts {U : SortFn F} (hU : UnstableSort U) (e : α → Val F) (c : Cmp F) (k : α → α → Ordering)
    (h : ∀ a b, c (e a) (e b) = .some (k a b)) (sw : ∀ a b, k b a = (k a b).swap) (l : List α)
    (tr : ∀ a ∈ l, ∀ b ∈ l, ∀ d ∈ l, (k a b != .gt) = true → (k b d != .gt) = true → (k a d != .gt) = true) :
    ∃ l' : List α, l'.Perm l ∧ (l'.Pairwise fun a b => (k a b != .gt) = true) ∧ U c (l.map e) = .some (l'.map e) := by
  obtain ⟨us, h1, h2⟩ := hU.sorts c (l.map e) ((totalOn_of e c k h sw l).mpr tr)
  obtain ⟨l', p, rfl⟩ := perm_map_inv e (hU.keeps c _ _ h1)
  refine ⟨l', p, ?_, h1⟩
  rw [List.pairwise_map] at h2
  exact h2.imp fun {a b} g => by rw [h, cmp_not_gt] at g; exact g

/-! ## Positions by score -/

/-- The comparator on positions as both files write it. -/
abbrev ByScore (fm : FloatModel F) (xs : List (Option F)) (c : Cmp F) : Prop :=
  ∀ a b, a < xs.length → b < xs.length → c (usz a) (usz b) = .some (ixOrd fm xs a b)

/-- A sort of positions gives `ranks`, or some order of them, or a panic. The last two need a NaN. -/
theorem sort_ix {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm) {xs : List (Option F)} {c : Cmp F}
    (h : ByScore W.fm xs c) {l : List Nat} (hb : ∀ i ∈ l, i < xs.length) :
    (¬ Clean W.fm xs ∧ W.unstable c (l.map usz) = .none) ∨
    ∃ l' : List Nat, l'.Perm l ∧ (Clean W.fm xs → l'.Pairwise fun a b => ixLE W.fm xs a b = true) ∧
      W.unstable c (l.map usz) = .some (l'.map usz) := by
  by_cases hc : Clean W.fm xs
  · right
    let e : {i // i < xs.length} → Val F := fun i => usz i.1
    let m : List {i // i < xs.length} := l.attach.map fun i => ⟨i.1, hb i.1 i.2⟩
    have hm : m.map (·.1) = l := by simp [m, List.map_map, Function.comp_def]
    have he : l.map (usz (F := F)) = m.map e := by rw [← hm, List.map_map]; rfl
    obtain ⟨l', p, o, r⟩ := unstable_sorts hU e c (fun a b => ixOrd W.fm xs a.1 b.1) (fun a b => h a.1 b.1 a.2 b.2)
      (fun a b => ixOrd_swap _ _ _ _) m (fun a _ b _ d _ h1 h2 => ixLE_trans H hc a.2 b.2 d.2 h1 h2)
    refine ⟨l'.map (·.1), hm ▸ p.map _, fun _ => ?_, ?_⟩
    · rw [List.pairwise_map]; exact o
    · rw [he, r, List.map_map]; rfl
  · rcases unstable_keeps hU usz c l with n | ⟨l', p, r⟩
    · exact .inl ⟨hc, n⟩
    · exact .inr ⟨l', p, fun g => absurd g hc, r⟩

theorem sort_all {W : World F} (hU : UnstableSort W.unstable) (H : FloatLaws W.fm) {xs : List (Option F)} {c : Cmp F}
    (h : ByScore W.fm xs c) : (¬ Clean W.fm xs ∧ W.unstable c ((List.range xs.length).map usz) = .none) ∨
    ∃ by_, Sorted W.fm xs by_ ∧ W.unstable c ((List.range xs.length).map usz) = .some (by_.map usz) := by
  rcases sort_ix hU H h (l := List.range xs.length) (fun _ h => List.mem_range.mp h) with n | ⟨l', p, o, r⟩
  · exact .inl n
  · refine .inr ⟨l', ⟨p, fun hc => ?_⟩, r⟩
    exact ordered_unique H hc (fun i m => List.mem_range.mp (p.mem_iff.mp m)) (p.trans (ranks_perm _ _).symm) (o hc)
      (ranks_ordered H hc)

/-- `select_nth_unstable_by(k)`, `truncate(k)` and a sort give the first `k` positions of the whole order. -/
theorem nth_sort {W : World F} (hU : UnstableSort W.unstable) (hN : Nth W.nth) (H : FloatLaws W.fm) {xs : List (Option F)} {c c' : Cmp F}
    (h : ByScore W.fm xs c) (h' : ByScore W.fm xs c') {k : Nat} (hk : k < xs.length) :
    (¬ Clean W.fm xs ∧ W.nth c k ((List.range xs.length).map usz) = .none) ∨
    ∃ l' : List Nat, W.nth c k ((List.range xs.length).map usz) = .some (l'.map usz) ∧ l'.Perm (List.range xs.length) ∧
      ((¬ Clean W.fm xs ∧ W.unstable c' ((l'.take k).map usz) = .none) ∨
       ∃ by_, Sorted W.fm xs by_ ∧ W.unstable c' ((l'.take k).map usz) = .some ((by_.take k).map usz)) := by
  have lt : ∀ i ∈ List.range xs.length, i < xs.length := fun _ h => List.mem_range.mp h
  have key : ∀ l' : List Nat, l'.Perm (List.range xs.length) →
      (Clean W.fm xs → ∀ a ∈ l'.take k, ∀ b ∈ l'.drop k, ixLE W.fm xs a b = true) →
      ((¬ Clean W.fm xs ∧ W.unstable c' ((l'.take k).map usz) = .none) ∨
       ∃ by_, Sorted W.fm xs by_ ∧ W.unstable c' ((l'.take k).map usz) = .some ((by_.take k).map usz)) := by
    intro l' p sp
    have lt' : ∀ i ∈ l', i < xs.length := fun i m => lt i (p.mem_iff.mp m)
    have len : l'.length = xs.length := by simpa using p.length_eq
    rcases sort_ix hU H h' (l := l'.take k) (fun i m => lt' i (List.mem_of_mem_take m)) with n | ⟨q, pq, o, r⟩
    · exact .inl n
    · have lq : q.length = k := by rw [pq.length_eq, List.length_take]; omega
      let t := (l'.drop k).mergeSort (ixLE W.fm xs)
      have pt : t.Perm (l'.drop k) := List.mergeSort_perm _ _
      have pp : (q ++ t).Perm (List.range xs.length) := (pq.append pt).trans (by rw [List.take_append_drop]; exact p)
      refine .inr ⟨q ++ t, ⟨pp, fun hc => ?_⟩, by rw [r, ← lq, List.take_left]⟩
      refine ordered_unique H hc (fun i m => lt i (pp.mem_iff.mp m)) (pp.trans (ranks_perm _ _).symm) ?_ (ranks_ordered H hc)
      rw [List.pairwise_append]
      exact ⟨o hc, mergeSort_ordered H hc (fun i m => lt' i (List.mem_of_mem_drop m)),
        fun a ha b hb => sp hc a (pq.mem_iff.mp ha) b (pt.mem_iff.mp hb)⟩
  by_cases hc : Clean W.fm xs
  · right
    let e : {i // i < xs.length} → Val F := fun i => usz i.1
    let m : List {i // i < xs.length} := (List.range xs.length).attach.map fun i => ⟨i.1, lt i.1 i.2⟩
    have hm : m.map (·.1) = List.range xs.length := by simp [m, List.map_map, Function.comp_def]
    have he : (List.range xs.length).map (usz (F := F)) = m.map e := by rw [← hm, List.map_map]; rfl
    have tot : totalOn c ((List.range xs.length).map usz) = true := by
      rw [he]
      exact (totalOn_of e c (fun a b => ixOrd W.fm xs a.1 b.1) (fun a b => h a.1 b.1 a.2 b.2) (fun a b => ixOrd_swap _ _ _ _) m).mpr
        (fun a _ b _ d _ h1 h2 => ixLE_trans H hc a.2 b.2 d.2 h1 h2)
    obtain ⟨us, r, sp⟩ := hN.splits c k _ tot (by simpa using hk)
    obtain ⟨l', p, rfl⟩ := perm_map_inv usz (hN.keeps c k _ _ r)
    have lt' : ∀ i ∈ l', i < xs.length := fun i m => lt i (p.mem_iff.mp m)
    refine ⟨l', r, p, key l' p fun _ a ha b hb => ?_⟩
    have := sp (usz a) (by rw [← List.map_take]; exact List.mem_map_of_mem ha) (usz b) (by rw [← List.map_drop]; exact List.mem_map_of_mem hb)
    rw [h a b (lt' a (List.mem_of_mem_take ha)) (lt' b (List.mem_of_mem_drop hb)), cmp_not_gt] at this
    exact this
  · cases r : W.nth c k ((List.range xs.length).map usz) with
    | none => exact .inl ⟨hc, rfl⟩
    | some us =>
      obtain ⟨l', p, rfl⟩ := perm_map_inv usz (hN.keeps c k _ _ r)
      exact .inr ⟨l', rfl, p, key l' p fun g => absurd g hc⟩

/-! ## Slots -/

/-- `(slot, position)` -/
def pickV (p : Nat × Nat) : Val F := .tup [u32 p.1, usz p.2]

def pickOrd (a b : Nat × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

theorem pickOrd_le (a b : Nat × Nat) : (pickOrd a b != .gt) = slotLE a b := by
  simp only [pickOrd, slotLE]
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]; simp [h]
  · rw [Nat.compare_eq_eq.mpr h]
    rcases Nat.lt_trichotomy a.2 b.2 with g | g | g
    · rw [Nat.compare_eq_lt.mpr g]; simp [h, Nat.le_of_lt g]
    · rw [Nat.compare_eq_eq.mpr g]; simp [h, g]
    · rw [Nat.compare_eq_gt.mpr g]; simp [h, g]
  · rw [Nat.compare_eq_gt.mpr h]; simp; omega

theorem pairCmp_pick (a b : Nat × Nat) : pairCmp (F := F) (pickV a) (pickV b) = .some (pickOrd a b) := by
  simp [pairCmp, pickV, u32, usz, pickOrd, compare_nat]

/-- Pairs of a slot and a position have one order only. -/
theorem sort_picks {U : SortFn F} (hU : UnstableSort U) (l : List (Nat × Nat)) :
    U pairCmp (l.map pickV) = .some ((l.mergeSort slotLE).map pickV) := by
  obtain ⟨l', p, o, r⟩ := unstable_sorts hU pickV pairCmp pickOrd pairCmp_pick
    (fun a b => by simp [pickOrd, Ordering.swap_then, Nat.compare_swap]) l
    (fun a _ b _ d _ => by simp only [pickOrd_le]; exact slotLE_trans a b d)
  rw [r]
  simp only [pickOrd_le] at o
  have := (p.trans (List.mergeSort_perm l slotLE).symm).eq_of_pairwise (fun a b _ _ h1 h2 => by
    simp only [slotLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)) o (List.pairwise_mergeSort slotLE_trans slotLE_total l)
  rw [this]

/-! ## Filling in the result -/

/-- Writing `score[by_[r]]` to place `order[r]` for every `r` is `deal`. -/
theorem fill_deal {xs : List (Option F)} {by_ order : List Nat} {β : Type} (e : Option F → β) (D : List β)
    (hn : order.Nodup) (hb : ∀ i ∈ order, i < xs.length) (hl : by_.length = order.length) (hD : D.length = xs.length)
    (rest : ∀ i, i < xs.length → i ∉ order → D[i]? = .some (e (scoreAt xs i))) :
    order.zipIdx.foldl (fun D p => D.set p.1 (e (scoreAt xs (by_[p.2]?.getD 0)))) D = (deal xs by_ order).map e := by
  refine List.ext_getElem? fun i => ?_
  rw [fill (fun r => e (scoreAt xs (by_[r]?.getD 0))) order hn 0 D (fun i m => by rw [hD]; exact hb i m) i]
  by_cases hi : i < xs.length
  · have hr : ((deal xs by_ order).map e)[i]? = .some (e (scoreAt (deal xs by_ order) i)) := by
      simp [scoreAt, hi]
    rw [hr]
    by_cases m : i ∈ order
    · have hlt : order.idxOf i < by_.length := by rw [hl]; exact List.idxOf_lt_length_iff.mpr m
      rw [ite_eq_left m, scoreAt_deal hi, Nat.zero_add, List.getElem?_eq_getElem hlt]; rfl
    · rw [ite_eq_right m, deal_other hl m, rest i hi m]
  · rw [ite_eq_right fun m => hi (hb i m), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

end PageProof
