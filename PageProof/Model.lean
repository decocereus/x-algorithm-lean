import SelectorProof.Eval

/-!
What the two rerankers should do, written without their texts. Posts are positions in the list of candidates.

* `ranks` lists the positions by score, highest first. A missing score counts as negative infinity and an equal score keeps the
  earlier position first.
* `deal xs by order` gives the post at place `r` of `order` the score of the post at place `r` of `by`.

So both rerankers are one operation. They choose an `order` and deal the scores out along it. They differ in the `order` only:
`decodeOrder` and `exploreOrder`.
-/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

/-! ## Order by score -/

/-- The score of post `i`. -/
def scoreAt (xs : List (Option F)) (i : Nat) : Option F := xs[i]?.join

/-- A missing score counts as negative infinity. -/
def key (fm : FloatModel F) (x : Option F) : F := x.getD fm.negInf

/-- By score, highest first, and then by position. -/
def ixOrd (fm : FloatModel F) (xs : List (Option F)) (a b : Nat) : Ordering :=
  pairOrd fm (key fm (scoreAt xs a), a) (key fm (scoreAt xs b), b)

/-- `a` may stand before `b`. -/
def ixLE (fm : FloatModel F) (xs : List (Option F)) (a b : Nat) : Bool := ixOrd fm xs a b != .gt

/-- The positions, highest score first. -/
def ranks (fm : FloatModel F) (xs : List (Option F)) : List Nat := (List.range xs.length).mergeSort (ixLE fm xs)

/-- No score is NaN. A missing score is not NaN if negative infinity is not. -/
def Clean (fm : FloatModel F) (xs : List (Option F)) : Prop := ∀ x ∈ xs, fm.nan (key fm x) = false

/-- What a library sort may make of the positions: `ranks`, or some order of them if a score is NaN. -/
structure Sorted (fm : FloatModel F) (xs : List (Option F)) (by_ : List Nat) : Prop where
  perm : by_.Perm (List.range xs.length)
  clean : Clean fm xs → by_ = ranks fm xs

/-! ## Dealing scores -/

/-- The post at place `r` of `order` gets the score of the post at place `r` of `by_`. Other posts keep theirs. -/
def deal (xs : List (Option F)) (by_ order : List Nat) : List (Option F) :=
  (List.range xs.length).map fun i => scoreAt xs (by_[order.idxOf i]?.getD i)

@[simp] theorem deal_length (xs : List (Option F)) (by_ order : List Nat) : (deal xs by_ order).length = xs.length := by
  simp [deal]

theorem scoreAt_deal {xs : List (Option F)} {by_ order : List Nat} {i : Nat} (h : i < xs.length) :
    scoreAt (deal xs by_ order) i = scoreAt xs (by_[order.idxOf i]?.getD i) := by
  simp [scoreAt, deal, h]

theorem idxOf_at {l : List Nat} (hn : l.Nodup) {r i : Nat} (h : l[r]? = .some i) : l.idxOf i = r := by
  obtain ⟨hr, e⟩ := List.getElem?_eq_some_iff.mp h
  have hi := List.idxOf_lt_length_iff.mpr (e ▸ List.getElem_mem hr)
  exact (hn.getElem_inj (hi := hi) (hj := hr)).mp (by rw [List.getElem_idxOf, e])

/-- **What `deal` gives to whom.** -/
theorem deal_at {xs : List (Option F)} {by_ order : List Nat} (hn : order.Nodup) (hb : ∀ i ∈ order, i < xs.length) {r i j : Nat}
    (h : order[r]? = .some i) (h' : by_[r]? = .some j) : scoreAt (deal xs by_ order) i = scoreAt xs j := by
  rw [scoreAt_deal (hb i (List.mem_of_getElem? h)), idxOf_at hn h, h']; rfl

theorem deal_other {xs : List (Option F)} {by_ order : List Nat} (hl : by_.length = order.length) {i : Nat} (h : i ∉ order) :
    scoreAt (deal xs by_ order) i = scoreAt xs i := by
  by_cases hi : i < xs.length
  · rw [scoreAt_deal hi, List.idxOf_eq_length h, List.getElem?_eq_none (by omega)]; rfl
  · simp [scoreAt, List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (show (deal xs by_ order).length ≤ i by simp; omega)]

/-- **`deal` only moves scores.** Bit for bit, missing scores and NaN included. -/
theorem deal_perm {xs : List (Option F)} {by_ order : List Nat} (hp : order.Perm by_) (hn : by_.Nodup) (hb : ∀ i ∈ by_, i < xs.length) :
    (deal xs by_ order).Perm xs := by
  have hl := hp.length_eq
  have hno := hp.nodup_iff.mpr hn
  let f := fun i => by_[order.idxOf i]?.getD i
  let rest := (List.range xs.length).filter fun i => !order.contains i
  have e1 : order.map f = by_ := by
    refine List.ext_getElem (by simp [hl]) fun r h1 h2 => ?_
    have h1 : r < order.length := by simpa using h1
    simp [f, idxOf_at hno (List.getElem?_eq_getElem h1), h2]
  have e2 : rest.map f = rest := by
    conv => rhs; rw [← List.map_id rest]
    refine List.map_congr_left fun i m => ?_
    have m : i ∉ order := by simpa using (List.mem_filter.mp m).2
    simp [f, List.idxOf_eq_length m, List.getElem?_eq_none (show by_.length ≤ order.length by omega)]
  have all : (order ++ rest).Perm (List.range xs.length) := by
    have a : order.Perm ((List.range xs.length).filter fun i => order.contains i) := by
      refine (List.perm_ext_iff_of_nodup hno (List.nodup_range.filter _)).mpr fun i => ?_
      simp only [List.mem_filter, List.contains_iff_mem, List.mem_range]
      exact ⟨fun m => ⟨hb i (hp.mem_iff.mp m), m⟩, fun m => m.2⟩
    exact (a.append_right _).trans (List.filter_append_perm _ _)
  have p : ((List.range xs.length).map f).Perm (List.range xs.length) := by
    refine (all.symm.map f).trans ?_
    rw [List.map_append, e1, e2]
    exact (hp.symm.append_right _).trans all
  have e : (List.range xs.length).map (scoreAt xs) = xs := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [scoreAt, h2]
  have q := p.map (scoreAt xs)
  rw [e, List.map_map] at q
  exact q

/-- Dealing along the order that is already there changes nothing. -/
theorem deal_same (xs : List (Option F)) (by_ : List Nat) : deal xs by_ by_ = xs := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h : by_[by_.idxOf i]?.getD i = i := by
    by_cases m : i ∈ by_
    · rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr m), List.getElem_idxOf]; rfl
    · simp [List.idxOf_eq_length m]
  simp [deal, h, scoreAt, h2]

/-- Two lists of positions that end in the same way: only the parts before that move. -/
theorem deal_prefix {xs : List (Option F)} {b o rest : List Nat} (hl : b.length = o.length) (hn : (o ++ rest).Nodup)
    (hb : ∀ i ∈ o ++ rest, i < xs.length) : deal xs (b ++ rest) (o ++ rest) = deal xs b o := by
  refine List.map_congr_left fun i m => ?_
  have hi := List.mem_range.mp m
  have e1 := scoreAt_deal (by_ := b ++ rest) (order := o ++ rest) hi
  have e2 := scoreAt_deal (by_ := b) (order := o) hi
  rw [← e1, ← e2]
  by_cases h1 : i ∈ o
  · obtain ⟨r, hr, e⟩ := List.getElem_of_mem h1
    have a : o[r]? = .some i := by rw [List.getElem?_eq_getElem hr, e]
    have b1 : b[r]? = .some b[r] := List.getElem?_eq_getElem (by omega)
    have hn' : o.Nodup := (List.nodup_append.mp hn).1
    rw [deal_at hn hb (r := r) (j := b[r]) (by rw [List.getElem?_append_left hr, a]) (by rw [List.getElem?_append_left (by omega), b1]),
      deal_at hn' (fun i m => hb i (List.mem_append_left _ m)) a b1]
  · rw [deal_other hl h1]
    by_cases h2 : i ∈ rest
    · obtain ⟨r, hr, e⟩ := List.getElem_of_mem h2
      have a : rest[r]? = .some i := by rw [List.getElem?_eq_getElem hr, e]
      exact deal_at hn hb (r := o.length + r) (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, a])
        (by rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, a])
    · exact deal_other (by simp [hl]) (by simp [h1, h2])

/-! ## The order by score is a strict total order -/

theorem ixOrd_swap (fm : FloatModel F) (xs : List (Option F)) (a b : Nat) : ixOrd fm xs b a = (ixOrd fm xs a b).swap :=
  pairOrd_swap fm _ _

theorem clean_at {fm : FloatModel F} {xs : List (Option F)} (hc : Clean fm xs) {i : Nat} (h : i < xs.length) :
    fm.nan (key fm (scoreAt xs i)) = false := by
  have : scoreAt xs i = xs[i] := by simp [scoreAt, h]
  rw [this]; exact hc _ (List.getElem_mem h)

theorem ixLE_eq {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {a b : Nat} (ha : a < xs.length)
    (hb : b < xs.length) : ixLE fm xs a b =
      List.zipIdxLE (desc fm fun i => key fm (scoreAt xs i)) (a, a) (b, b) :=
  pairOrd_le H (score := fun i => key fm (scoreAt xs i)) (a := (a, a)) (b := (b, b)) (clean_at hc ha) (clean_at hc hb)

/-- `a` before `b` means a higher score, or an equal one and an earlier position. -/
theorem ixLE_iff {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {a b : Nat} (ha : a < xs.length)
    (hb : b < xs.length) : ixLE fm xs a b = true ↔ fm.le (key fm (scoreAt xs b)) (key fm (scoreAt xs a)) = true ∧
      (fm.le (key fm (scoreAt xs a)) (key fm (scoreAt xs b)) = true → a ≤ b) := by
  rw [ixLE_eq H hc ha hb]
  simp only [List.zipIdxLE, desc]
  rcases Bool.eq_false_or_eq_true (fm.le (key fm (scoreAt xs b)) (key fm (scoreAt xs a))) with u | u <;>
    rcases Bool.eq_false_or_eq_true (fm.le (key fm (scoreAt xs a)) (key fm (scoreAt xs b))) with v | v <;> simp [u, v]

theorem ixLE_trans {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {a b c : Nat} (ha : a < xs.length)
    (hb : b < xs.length) (hd : c < xs.length) (h1 : ixLE fm xs a b = true) (h2 : ixLE fm xs b c = true) : ixLE fm xs a c = true := by
  rw [ixLE_iff H hc ha hb] at h1
  rw [ixLE_iff H hc hb hd] at h2
  rw [ixLE_iff H hc ha hd]
  refine ⟨H.trans _ _ _ h2.1 h1.1, fun h => ?_⟩
  exact Nat.le_trans (h1.2 (H.trans _ _ _ h h2.1)) (h2.2 (H.trans _ _ _ h1.1 h))

theorem ixLE_total (fm : FloatModel F) (xs : List (Option F)) (a b : Nat) : ixLE fm xs a b = true ∨ ixLE fm xs b a = true := by
  unfold ixLE
  rw [ixOrd_swap fm xs a b]
  cases ixOrd fm xs a b <;> simp

theorem ixLE_antisymm {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {a b : Nat} (ha : a < xs.length)
    (hb : b < xs.length) (h1 : ixLE fm xs a b = true) (h2 : ixLE fm xs b a = true) : a = b := by
  rw [ixLE_iff H hc ha hb] at h1
  rw [ixLE_iff H hc hb ha] at h2
  exact Nat.le_antisymm (h1.2 h2.1) (h2.2 h1.1)

/-- A list of positions in order is the only one with its elements. -/
theorem ordered_unique {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {l l' : List Nat}
    (hb : ∀ i ∈ l, i < xs.length) (hp : l.Perm l') (h : l.Pairwise fun a b => ixLE fm xs a b = true)
    (h' : l'.Pairwise fun a b => ixLE fm xs a b = true) : l = l' :=
  hp.eq_of_pairwise (fun _ _ ha hb' h1 h2 => ixLE_antisymm H hc (hb _ ha) (hb _ (hp.mem_iff.mpr hb')) h1 h2) h h'

theorem mergeSort_ordered {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) {l : List Nat}
    (hb : ∀ i ∈ l, i < xs.length) : (l.mergeSort (ixLE fm xs)).Pairwise fun a b => ixLE fm xs a b = true := by
  have e : l.mergeSort (ixLE fm xs) = (l.attach.mergeSort fun a b => ixLE fm xs a.1 b.1).map Subtype.val := by
    rw [List.map_mergeSort (s := ixLE fm xs) (fun _ _ _ _ => rfl), List.attach_map_subtype_val]
  rw [e, List.pairwise_map]
  exact List.pairwise_mergeSort (le := fun a b : {x // x ∈ l} => ixLE fm xs a.1 b.1)
    (fun a b c h1 h2 => ixLE_trans H hc (hb _ a.2) (hb _ b.2) (hb _ c.2) h1 h2) (fun a b => by simpa using ixLE_total fm xs a.1 b.1) _

theorem ranks_perm (fm : FloatModel F) (xs : List (Option F)) : (ranks fm xs).Perm (List.range xs.length) := List.mergeSort_perm _ _

theorem ranks_ordered {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) :
    (ranks fm xs).Pairwise fun a b => ixLE fm xs a b = true := mergeSort_ordered H hc fun _ h => List.mem_range.mp h

theorem Sorted.nodup {fm : FloatModel F} {xs : List (Option F)} {by_ : List Nat} (h : Sorted fm xs by_) : by_.Nodup :=
  h.perm.nodup_iff.mpr List.nodup_range
theorem Sorted.lt {fm : FloatModel F} {xs : List (Option F)} {by_ : List Nat} (h : Sorted fm xs by_) : ∀ i ∈ by_, i < xs.length :=
  fun _ m => List.mem_range.mp (h.perm.mem_iff.mp m)
theorem Sorted.length {fm : FloatModel F} {xs : List (Option F)} {by_ : List Nat} (h : Sorted fm xs by_) : by_.length = xs.length := by
  simpa using h.perm.length_eq

/-! ## Page decode -/

/-- By slot and then by position. -/
def slotLE (a b : Nat × Nat) : Bool := decide (a.1 < b.1) || decide (a.1 = b.1) && decide (a.2 ≤ b.2)

/-- `(slot, position)` of every post with a slot. -/
def slotted (slots : List (Option Nat)) : List (Nat × Nat) := slots.zipIdx.filterMap fun p => p.1.map (·, p.2)

/-- The posts with a slot, lowest slot first. Equal slots stay in the order of the candidates. -/
def picked (slots : List (Option Nat)) : List Nat := ((slotted slots).mergeSort slotLE).map (·.2)

/-- **The decoded order**: the posts with a slot, and then the others by score. -/
def decodeOrder (by_ : List Nat) (slots : List (Option Nat)) : List Nat :=
  picked slots ++ by_.filter fun i => !(picked slots).contains i

theorem slotted_mem {slots : List (Option Nat)} {p : Nat × Nat} : p ∈ slotted slots ↔ slots[p.2]? = .some (.some p.1) := by
  simp only [slotted, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨s, i⟩, m, n, rfl, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mp m
  · intro h
    exact ⟨(.some p.1, p.2), List.mem_zipIdx_iff_getElem?.mpr h, p.1, rfl, rfl⟩

theorem picked_mem {slots : List (Option Nat)} {i : Nat} : i ∈ picked slots ↔ ∃ s, slots[i]? = .some (.some s) := by
  simp only [picked, List.mem_map, List.mem_mergeSort, slotted_mem]
  exact ⟨fun ⟨p, h, e⟩ => ⟨p.1, e ▸ h⟩, fun ⟨s, h⟩ => ⟨(s, i), h, rfl⟩⟩

theorem slotted_nodup (slots : List (Option Nat)) : ((slotted slots).map (·.2)).Nodup := by
  have h : ((slotted slots).map (·.2)).Sublist (slots.zipIdx.map (·.2)) := by
    unfold slotted
    generalize slots.zipIdx = l
    induction l with
    | nil => exact .slnil
    | cons p l ih =>
      obtain ⟨s, i⟩ := p
      cases s with
      | none => exact ih.cons _
      | some s => exact ih.cons_cons _
  refine h.nodup ?_
  simp [List.nodup_range']

theorem picked_nodup (slots : List (Option Nat)) : (picked slots).Nodup := by
  have p : (picked slots).Perm ((slotted slots).map (·.2)) := (List.mergeSort_perm (slotted slots) slotLE).map _
  exact p.nodup_iff.mpr (slotted_nodup slots)

theorem slotLE_trans (a b c : Nat × Nat) (h1 : slotLE a b = true) (h2 : slotLE b c = true) : slotLE a c = true := by
  simp only [slotLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *; omega
theorem slotLE_total (a b : Nat × Nat) : (slotLE a b || slotLE b a) = true := by
  simp only [slotLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- Lower slots come first in the decoded order. Equal slots are in the order of the candidates. -/
theorem picked_ordered (slots : List (Option Nat)) : (picked slots).Pairwise fun i j => ∀ s t, slots[i]? = .some (.some s) →
    slots[j]? = .some (.some t) → s < t ∨ s = t ∧ i < j := by
  have h := List.pairwise_mergeSort slotLE_trans slotLE_total (slotted slots)
  have n := picked_nodup slots
  unfold picked at n ⊢
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at n
  rw [List.pairwise_map]
  refine (h.and n).imp_of_mem fun {a b} ma mb h s t hs ht => ?_
  have ea := slotted_mem.mp (List.mem_mergeSort.mp ma)
  have eb := slotted_mem.mp (List.mem_mergeSort.mp mb)
  rw [ea] at hs; rw [eb] at ht
  cases hs; cases ht
  have := h.1
  have := h.2
  simp only [slotLE, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *; omega

theorem decodeOrder_perm {by_ : List Nat} {slots : List (Option Nat)} (hn : by_.Nodup) (hb : ∀ i, i ∈ by_ ↔ i < slots.length) :
    (decodeOrder by_ slots).Perm by_ := by
  have a : (picked slots).Perm (by_.filter fun i => (picked slots).contains i) := by
    refine (List.perm_ext_iff_of_nodup (picked_nodup slots) (hn.filter _)).mpr fun i => ?_
    simp only [List.mem_filter, List.contains_iff_mem, hb]
    refine ⟨fun m => ⟨?_, m⟩, fun m => m.2⟩
    obtain ⟨s, h⟩ := picked_mem.mp m
    exact (List.getElem?_eq_some_iff.mp h).1
  exact (a.append_right _).trans (List.filter_append_perm _ _)

/-! ## Exploration -/

/-- **The explored order**: the first `k` posts in the order in which they were drawn, and then the others as they were. `drawn` holds
places among those `k`. -/
def exploreOrder (by_ : List Nat) (k : Nat) (drawn : List Nat) : List Nat := drawn.map (fun p => by_[p]?.getD 0) ++ by_.drop k

theorem exploreOrder_perm {by_ : List Nat} {k : Nat} {drawn : List Nat} (h : drawn.Perm (List.range (min k by_.length))) :
    (exploreOrder by_ k drawn).Perm by_ := by
  have e : (List.range (min k by_.length)).map (fun p => by_[p]?.getD 0) = by_.take k := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_take] at h2
    simp [List.getElem?_eq_getElem (show i < by_.length by omega)]
  have := (h.map fun p => by_[p]?.getD 0).append_right (by_.drop k)
  rw [e, List.take_append_drop] at this
  exact this

end PageProof
