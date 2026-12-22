import ColdProof.Whole

/-! What the target place says about the order of the scores, and which post is picked. -/
namespace ColdProof
open Bridge (FloatModel)
variable {F : Type} (W : World F)

/-- `<`, `total_cmp` and `max` agree on finite numbers. -/
structure Numbers (fm : FloatModel F) : Prop where
  less : ∀ a b, fm.finite a = true → fm.finite b = true → fm.lt a b = true → fm.total a b = .lt
  between : ∀ a b c, fm.finite a = true → fm.finite b = true → fm.finite c = true →
    fm.lt a c = true → fm.lt a b = true ∨ fm.lt b c = true
  max : ∀ a b, fm.finite a = true → fm.finite b = true → fm.max a b = if fm.lt a b then b else a

/-- How many scores are strictly higher than `y`. -/
def above (fm : FloatModel F) (y : F) (xs : List F) : Nat := xs.countP fun x => fm.lt y x

theorem ranked_perm (xs : List F) : (ranked W xs).Perm xs := List.mergeSort_perm _ _

theorem ranked_get {xs : List F} {r : Nat} (hr : r < xs.length) :
    ∃ h : r < (ranked W xs).length, nth W (ranked W xs) r = (ranked W xs)[r] := by
  have h : r < (ranked W xs).length := by rw [(ranked_perm W xs).length_eq]; exact hr
  exact ⟨h, by simp [nth, h]⟩

/-- `ranked` goes down in the total order. -/
theorem ranked_down (h : Total W.fm) (xs : List F) {i j : Nat} (hj : j < (ranked W xs).length) (hij : i ≤ j) :
    W.fm.total (ranked W xs)[j] ((ranked W xs)[i]'(by omega)) ≠ .gt := by
  have refl : ∀ x, W.fm.total x x ≠ .gt := fun x k => by have := h.swap x x; rw [k] at this; cases this
  rcases Nat.lt_or_eq_of_le hij with lt | rfl
  · have p : (ranked W xs).Pairwise fun a b => (W.fm.total b a != .gt) = true := by
      refine List.pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) xs
      · simp only [bne_iff_ne] at x y ⊢; exact h.trans c b a y x
      · rw [h.swap a b]; cases W.fm.total a b <;> decide
    simpa using List.pairwise_iff_getElem.mp p i j (by omega) hj lt
  · exact refl _

/-- At most `r` scores are higher than the one at place `r`. -/
theorem above_target (h : Total W.fm) (n : Numbers W.fm) {xs : List F} (fin : ∀ x ∈ xs, W.fm.finite x = true) {r : Nat}
    (hr : r < xs.length) : above W.fm (nth W (ranked W xs) r) xs ≤ r := by
  obtain ⟨hr', e⟩ := ranked_get W hr
  have fin' : ∀ x ∈ ranked W xs, W.fm.finite x = true := fun x hx => fin x ((ranked_perm W xs).mem_iff.mp hx)
  unfold above
  rw [e, ← (ranked_perm W xs).countP_eq]
  have z : ((ranked W xs).drop r).countP (fun x => W.fm.lt (ranked W xs)[r] x) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx k
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hj
    rw [List.getElem_drop] at k
    have a := n.less _ _ (fin' _ (List.getElem_mem hr')) (fin' _ (List.getElem_mem _)) k
    have b := ranked_down W h xs (i := r) (j := r + j) (by omega) (by omega)
    rw [h.swap, a] at b
    exact b rfl
  have c : ∀ q : F → Bool, (ranked W xs).countP q = ((ranked W xs).take r).countP q + ((ranked W xs).drop r).countP q :=
    fun q => by rw [← List.countP_append, List.take_append_drop]
  rw [c, z]
  exact Nat.le_trans List.countP_le_length (by rw [List.length_take]; omega)

/-- A score below the one at place `r` has more than `r` scores above it. -/
theorem above_low (h : Total W.fm) (n : Numbers W.fm) {xs : List F} (fin : ∀ x ∈ xs, W.fm.finite x = true) {r : Nat}
    (hr : r < xs.length) {y : F} (hy : W.fm.finite y = true) (lt : W.fm.lt y (nth W (ranked W xs) r) = true) :
    r < above W.fm y xs := by
  obtain ⟨hr', e⟩ := ranked_get W hr
  have fin' : ∀ x ∈ ranked W xs, W.fm.finite x = true := fun x hx => fin x ((ranked_perm W xs).mem_iff.mp hx)
  rw [e] at lt
  unfold above
  rw [← (ranked_perm W xs).countP_eq, ← List.take_append_drop (r + 1) (ranked W xs), List.countP_append]
  have a : ((ranked W xs).take (r + 1)).countP (fun x => W.fm.lt y x) = ((ranked W xs).take (r + 1)).length := by
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hj
    rw [List.getElem_take]
    rcases n.between y (ranked W xs)[j] _ hy (fin' _ (List.getElem_mem _)) (fin' _ (List.getElem_mem hr')) lt with k | k
    · exact k
    · have a := n.less _ _ (fin' _ (List.getElem_mem _)) (fin' _ (List.getElem_mem hr')) k
      have b := ranked_down W h xs (i := j) (j := r) hr' (by omega)
      rw [h.swap, a] at b
      exact absurd rfl b
  rw [a, List.length_take]
  omega

/-- **After a lift at most `rank` scores are higher.** A score that went up had more than `rank` above it. -/
theorem lift_order (h : Total W.fm) (n : Numbers W.fm) {xs : List F} (fin : ∀ x ∈ xs, W.fm.finite x = true) {i r : Nat}
    (hi : i < xs.length) (hr : r < xs.length) :
    let y := W.fm.max (nth W xs i) (nth W (ranked W xs) r)
    above W.fm y (xs.set i y) ≤ r ∧
    (y = nth W xs i ∨ y = nth W (ranked W xs) r ∧ W.fm.lt (nth W xs i) y = true ∧ r < above W.fm (nth W xs i) xs) := by
  intro y
  have fx : W.fm.finite (nth W xs i) = true := by simp only [nth, hi, List.getElem?_eq_getElem, Option.getD_some]; exact fin _ (List.getElem_mem hi)
  have ft : W.fm.finite (nth W (ranked W xs) r) = true := by
    obtain ⟨h', e⟩ := ranked_get W hr
    rw [e]; exact fin _ ((ranked_perm W xs).mem_iff.mp (List.getElem_mem h'))
  have m : y = if W.fm.lt (nth W xs i) (nth W (ranked W xs) r) then nth W (ranked W xs) r else nth W xs i := n.max _ _ fx ft
  have irr : ∀ z, W.fm.finite z = true → W.fm.lt z z = false := fun z hz => by
    cases k : W.fm.lt z z with
    | false => rfl
    | true => have a := n.less z z hz hz k; have b := h.swap z z; rw [a] at b; cases b
  have fy : W.fm.finite y = true := by rw [m]; split <;> assumption
  constructor
  · refine Nat.le_trans ?_ (above_target W h n fin hr)
    unfold above
    have s1 : (xs.set i y).countP (fun x => W.fm.lt y x) ≤ xs.countP (fun x => W.fm.lt y x) := by
      rw [List.countP_set hi]; simp [irr y fy]
    refine Nat.le_trans s1 (List.countP_mono_left fun x hx k => ?_)
    rw [m] at k
    split at k
    · exact k
    · rename_i nl
      rcases n.between _ (nth W (ranked W xs) r) _ fx ft (fin x hx) k with a | a
      · exact absurd a nl
      · exact a
  · by_cases l : W.fm.lt (nth W xs i) (nth W (ranked W xs) r) = true
    · rw [ite_eq_left l] at m
      exact .inr ⟨m, by rw [m]; exact l, above_low W h n fin hr fx l⟩
    · rw [ite_eq_right l] at m; exact .inl m

/-! ### The position gate against the target place -/

theorem order_down (h : Total W.fm) (xs : List F) {i j : Nat} (hj : j < (order W xs).length) (hij : i < j) :
    before W xs ((order W xs)[i]'(by omega)) (order W xs)[j] ≠ .gt := by
  have o := before_pre W h xs
  have p : (order W xs).Pairwise fun a b => (before W xs a b != .gt) = true := by
    refine List.pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) _
    · simp only [bne_iff_ne] at x y ⊢; exact o.trans a b c x y
    · rw [o.swap a b]; cases before W xs a b <;> decide
  simpa using List.pairwise_iff_getElem.mp p i j (by omega) hj hij

theorem place_get {xs : List F} {i k : Nat} (h : place W xs i = some k) :
    ∃ hk : k < (order W xs).length, (order W xs)[k] = i := by
  unfold place at h
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨a, b, _⟩ := h
  exact ⟨a, by simpa using b⟩

/-- Two scores that are not counted leave at most `n - 2`. -/
theorem count_two (q : F → Bool) (xs : List F) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (ne : i ≠ j)
    (qi : q (nth W xs i) = false) (qj : q (nth W xs j) = false) : xs.countP q + 2 ≤ xs.length := by
  have e : xs = (List.range xs.length).map (nth W xs) := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2; simp [nth, h1]
  have p : (List.range xs.length).Perm (i :: j :: ((List.range xs.length).erase i).erase j) :=
    (List.perm_cons_erase (List.mem_range.mpr hi)).trans (.cons i (List.perm_cons_erase
      ((List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_range.mpr hj))))
  have c : xs.countP q = (List.range xs.length).countP (q ∘ nth W xs) := by
    conv => lhs; rw [e]
    rw [List.countP_map]
  rw [c, p.countP_eq, List.countP_cons_of_neg (by simp [qi]), List.countP_cons_of_neg (by simp [qj])]
  have l := p.length_eq
  simp only [List.length_range, List.length_cons] at l
  have := List.countP_le_length (p := q ∘ nth W xs) (l := ((List.range xs.length).erase i).erase j)
  omega

/-- If the gate leaves out at least the last scored post, and at most one place lies below the target, then an
eligible post is never below the target. -/
theorem low_target_idle (h : Total W.fm) (n : Numbers W.fm) {p : Switches F} {xs : List F}
    (fin : ∀ x ∈ xs, W.fm.finite x = true) (out : cutoff W p xs ≤ (order W xs).length - 1) {i r : Nat} (hr : r < xs.length)
    (few : xs.length ≤ r + 2) (g : placed W p xs i = true) : W.fm.lt (nth W xs i) (nth W (ranked W xs) r) = false := by
  cases l : W.fm.lt (nth W xs i) (nth W (ranked W xs) r) with
  | false => rfl
  | true =>
    exfalso
    unfold placed at g
    cases k : place W xs i with
    | none => simp [k] at g
    | some k' =>
      simp only [k, Option.any_some, decide_eq_true_eq] at g
      obtain ⟨hk, e⟩ := place_get W k
      have hk1 : k' + 1 < (order W xs).length := by omega
      have b := order_down W h xs hk1 (Nat.lt_succ_self k')
      have mj := (order_mem W xs _).mp (List.getElem_mem hk1)
      have mi := (order_mem W xs i).mp (e ▸ List.getElem_mem hk)
      have ne : i ≠ (order W xs)[k' + 1] := by
        intro q
        have := (order_nodup W xs).getElem_inj.mp (e.trans q)
        omega
      rw [e] at b
      generalize (order W xs)[k' + 1] = j at b mj ne
      have fi : W.fm.finite (nth W xs i) = true := by simp only [nth, mi.1, List.getElem?_eq_getElem, Option.getD_some]; exact fin _ (List.getElem_mem _)
      have fj : W.fm.finite (nth W xs j) = true := by simp only [nth, mj.1, List.getElem?_eq_getElem, Option.getD_some]; exact fin _ (List.getElem_mem _)
      have refl : ∀ z, W.fm.total z z ≠ .lt := fun z q => by have := h.swap z z; rw [q] at this; cases this
      have qi : W.fm.lt (nth W xs i) (nth W xs i) = false := by
        cases q : W.fm.lt (nth W xs i) (nth W xs i) with
        | false => rfl
        | true => exact absurd (n.less _ _ fi fi q) (refl _)
      have qj : W.fm.lt (nth W xs i) (nth W xs j) = false := by
        cases q : W.fm.lt (nth W xs i) (nth W xs j) with
        | false => rfl
        | true =>
          have := n.less _ _ fi fj q
          unfold before at b
          rw [h.swap, this] at b
          exact absurd rfl b
      have c := count_two W (fun x => W.fm.lt (nth W xs i) x) xs mi.1 mj.1 ne qi qj
      have a := above_low W h n fin hr fi l
      unfold above at a
      omega

/-! ### Which post is picked -/

/-- No eligible post has a higher score, and no later one has the same. -/
theorem best_top (h : Total W.fm) {xs : List F} {e : List Nat} {i : Nat} (g : best W xs e = some i) :
    i ∈ e ∧ ∀ j ∈ e, byScore W xs j i ≠ .gt := by
  cases e with
  | nil => simp [best] at g
  | cons a e =>
    simp only [best, Option.some.injEq] at g
    exact g ▸ fold_max (byScore_pre W h xs) e a

theorem best_none {xs : List F} {e : List Nat} : best W xs e = none ↔ e = [] := by cases e <;> simp [best]

/-- A post is picked whenever one is eligible. -/
theorem pick_none {p : Switches F} {xs : List F} {draw} {e : List Nat} : pick W p xs draw e = none ↔ e = [] := by
  unfold pick
  split
  · rename_i g
    have k : p.topK ≠ 0 := by
      intro k; simp [k] at g
    rw [best_none, List.take_eq_nil_iff]
    simp only [k, false_or]
    constructor
    · intro x; have := List.length_mergeSort (le := fun i j => byDraw W draw i j != .gt) e
      rw [x] at this; exact List.eq_nil_of_length_eq_zero this.symm
    · rintro rfl; simp
  · exact best_none W

/-- Two posts never compare as equal. -/
theorem byScore_anti (h : Total W.fm) {xs : List F} {i j : Nat} (a : byScore W xs i j ≠ .gt) (b : byScore W xs j i ≠ .gt) :
    i = j := by
  rw [(byScore_pre W h xs).swap i j] at b
  have e : byScore W xs i j = .eq := by
    revert a b; cases byScore W xs i j <;> simp
  unfold byScore at e
  revert e
  cases W.fm.total (nth W xs i) (nth W xs j) <;> simp [Ordering.then]

/-- **With at most `top_k` eligible posts the draws do not matter.** The highest score is picked. -/
theorem draws_idle (h : Total W.fm) {p : Switches F} {xs : List F} {e : List Nat} (few : e.length ≤ p.topK) (draw : Nat → F) :
    pick W p xs draw e = best W xs e := by
  unfold pick
  split
  · rw [List.take_of_length_le (by rw [List.length_mergeSort]; exact few)]
    have pm := List.mergeSort_perm e fun i j => byDraw W draw i j != .gt
    cases a : best W xs (e.mergeSort fun i j => byDraw W draw i j != .gt) with
    | none =>
      rw [best_none] at a
      rw [a] at pm
      exact ((best_none W).mpr (List.nil_perm.mp pm)).symm
    | some i =>
      cases b : best W xs e with
      | none => rw [best_none] at b; subst b; simp [best] at a
      | some j =>
        have ⟨i1, i2⟩ := best_top W h a
        have ⟨j1, j2⟩ := best_top W h b
        rw [byScore_anti W h (j2 i (pm.mem_iff.mp i1)) (i2 j (pm.mem_iff.mpr j1))]
  · rfl
end ColdProof
