/-!
**What two swaps and two marks do to a page.** Facts about lists only.
-/
namespace SlotProof

/-- Swap the items at `i` and `j`. -/
def swapAt {α : Type} (l : List α) (i j : Nat) : List α := match l[i]?, l[j]? with | some u, some w => (l.set i w).set j u | _, _ => l

theorem swapAt_perm {α : Type} (l : List α) (i j : Nat) : (swapAt l i j).Perm l := by
  unfold swapAt; split
  · rename_i u w hu hw
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    have := (Array.swap_perm (xs := l.toArray) (i := i) (j := j) (h₁ := by simpa using hi) (h₂ := by simpa using hj)).toList
    simpa [Array.swap] using this
  · exact .refl _

theorem swapAt_length {α : Type} (l : List α) (i j : Nat) : (swapAt l i j).length = l.length := (swapAt_perm l i j).length_eq

theorem swapAt_get {α : Type} (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (k : Nat) :
    (swapAt l i j)[k]? = if k = j then l[i]? else if k = i then l[j]? else l[k]? := by
  unfold swapAt
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]; dsimp only
  rw [List.getElem?_set, List.getElem?_set]
  by_cases h1 : j = k
  · subst h1; simp [hj]
  · by_cases h2 : i = k
    · subst h2; simp [h1, hi, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem swapAt_map {α β : Type} (f : α → β) (l : List α) (i j : Nat) : (swapAt l i j).map f = swapAt (l.map f) i j := by
  unfold swapAt
  rw [List.getElem?_map, List.getElem?_map]
  cases l[i]? <;> cases l[j]? <;> simp [List.map_set]

/-- Two items that agree under `f` may swap without a trace. -/
theorem swapAt_same {α : Type} {l : List α} {i j : Nat} (h : l[i]? = l[j]?) : swapAt l i j = l := by
  by_cases hi : i < l.length
  · have hj : j < l.length := by rw [List.getElem?_eq_getElem hi] at h; exact (List.getElem?_eq_some_iff.1 h.symm).1
    apply List.ext_getElem?; intro k; rw [swapAt_get l hi hj]
    split
    · rename_i e; rw [e, h]
    · split
      · rename_i e; rw [e, h]
      · rfl
  · unfold swapAt; rw [List.getElem?_eq_none (by omega)]

/-- How many items have moved. -/
def moved (l : List Nat) : Nat := (List.range l.length).countP fun k => l[k]? != some k

theorem countP_change {l : List Nat} (hl : l.Nodup) {P Q : Nat → Bool} (i j : Nat) (h : ∀ k, k ≠ i → k ≠ j → P k = Q k) : l.countP P ≤ l.countP Q + 2 := by
  suffices l.countP P ≤ l.countP Q + (if i ∈ l then 1 else 0) + (if j ∈ l then 1 else 0) by split at this <;> split at this <;> omega
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have ih := ih hl
    rw [List.countP_cons, List.countP_cons]
    by_cases h1 : a = i
    · subst h1; by_cases h2 : a = j
      · subst h2; simp only [ha, List.mem_cons_self, ite_true, ite_false] at ih ⊢; split <;> split <;> omega
      · by_cases mj : j ∈ l <;> simp only [ha, mj, List.mem_cons, Ne.symm h2, or_true, or_false, ite_true, ite_false] at ih ⊢ <;> split <;> split <;> omega
    · by_cases h2 : a = j
      · subst h2; by_cases mi : i ∈ l <;> simp only [ha, mi, List.mem_cons, Ne.symm h1, or_true, or_false, ite_true, ite_false] at ih ⊢ <;> split <;> split <;> omega
      · simp only [List.mem_cons, Ne.symm h1, Ne.symm h2, false_or, h a h1 h2]; omega

/-- **A swap moves at most two items.** -/
theorem swapAt_moved (l : List Nat) {i j : Nat} (hi : i < l.length) (hj : j < l.length) : moved (swapAt l i j) ≤ moved l + 2 := by
  unfold moved; rw [swapAt_length]
  refine countP_change List.nodup_range i j fun k h1 h2 => ?_
  rw [swapAt_get l hi hj, ite_eq_right h2, ite_eq_right h1]

/-- Marking one item takes it out of what is counted. -/
theorem mark_count {α : Type} {l : List α} {i : Nat} {u w : α} (h : l[i]? = some u) (P : α → Bool) (hw : P w = false) : (l.set i w).countP P + (if P u then 1 else 0) = l.countP P := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih => cases i with
    | zero => simp [List.countP_cons, hw]
    | succ i => simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]; have := ih (by simpa using hi) (by simp); omega

/-- The page after an ad got the slot between `a` and `a + 1`: the posts `u` from `f` and `w` from `g` come there, and both places are marked. -/
def putAd (z : List (Nat × Bool)) (a f g u w : Nat) : List (Nat × Bool) := ((swapAt (swapAt z a f) (a+1) g).set a (u, true)).set (a+1) (w, true)

section
variable {z : List (Nat × Bool)} {a f g u w x y : Nat} (ha : z[a]? = some (x, false)) (hb : z[a+1]? = some (y, false)) (hf : z[f]? = some (u, false)) (hg : z[g]? = some (w, false)) (h1 : f ≠ a + 1) (h2 : g ≠ a) (h3 : g ≠ f)
include ha hb hf hg h1 h2 h3

theorem put_two (k : Nat) : (swapAt (swapAt z a f) (a+1) g)[k]? = if k = g then some (y, false) else if k = a + 1 then some (w, false) else if k = f then some (x, false) else if k = a then some (u, false) else z[k]? := by
  have la := (List.getElem?_eq_some_iff.1 ha).1
  have lb := (List.getElem?_eq_some_iff.1 hb).1
  have lf := (List.getElem?_eq_some_iff.1 hf).1
  have lg := (List.getElem?_eq_some_iff.1 hg).1
  rw [swapAt_get _ (by rw [swapAt_length]; exact lb) (by rw [swapAt_length]; exact lg), swapAt_get _ la lf, swapAt_get _ la lf, swapAt_get _ la lf]
  simp only [h3, h2, Ne.symm h1, Nat.succ_ne_self, ite_false, ha, hb, hf, hg]

theorem put_org : (putAd z a f g u w).map (·.1) = swapAt (swapAt (z.map (·.1)) a f) (a+1) g := by
  have t := put_two ha hb hf hg h1 h2 h3
  unfold putAd
  rw [List.map_set, List.map_set, ← swapAt_map, ← swapAt_map]
  have ea : ((swapAt (swapAt z a f) (a+1) g).map (·.1))[a]? = some u := by rw [List.getElem?_map, t]; rw [ite_eq_right (Ne.symm h2), ite_eq_right (by omega)]; by_cases e : a = f <;> simp [e]; subst e; rw [ha] at hf; simp at hf; exact hf
  have eb : ((swapAt (swapAt z a f) (a+1) g).map (·.1))[a+1]? = some w := by rw [List.getElem?_map, t]; by_cases e : a + 1 = g <;> simp [e]; subst e; rw [hb] at hg; simp at hg; exact hg
  have keep : ∀ (l : List Nat) (i v : Nat), l[i]? = some v → l.set i v = l := fun l i v h => by obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self h'
  rw [keep _ _ _ ea, keep _ _ _ eb]

omit h1 h2 h3 in
theorem put_used : (putAd z a f g u w).map (·.2) = ((z.map (·.2)).set a true).set (a+1) true := by
  unfold putAd
  rw [List.map_set, List.map_set, swapAt_map, swapAt_map]
  have e : swapAt (z.map (·.2)) a f = z.map (·.2) := swapAt_same (by rw [List.getElem?_map, List.getElem?_map, ha, hf]; rfl)
  rw [e, swapAt_same (by rw [List.getElem?_map, List.getElem?_map, hb, hg]; rfl)]

theorem put_perm : ((putAd z a f g u w).map (·.1)).Perm (z.map (·.1)) := by
  rw [put_org ha hb hf hg h1 h2 h3]; exact (swapAt_perm ..).trans (swapAt_perm ..)

omit ha hb hf hg h1 h2 h3 in
theorem put_length : (putAd z a f g u w).length = z.length := by simp [putAd, swapAt_length]

theorem put_moved : moved ((putAd z a f g u w).map (·.1)) ≤ moved (z.map (·.1)) + 4 := by
  have la := (List.getElem?_eq_some_iff.1 ha).1
  have lb := (List.getElem?_eq_some_iff.1 hb).1
  have lf := (List.getElem?_eq_some_iff.1 hf).1
  have lg := (List.getElem?_eq_some_iff.1 hg).1
  rw [put_org ha hb hf hg h1 h2 h3]
  have m1 := swapAt_moved (z.map (·.1)) (i := a) (j := f) (by simpa using la) (by simpa using lf)
  have m2 := swapAt_moved (swapAt (z.map (·.1)) a f) (i := a+1) (j := g) (by rw [swapAt_length]; simpa using lb) (by rw [swapAt_length]; simpa using lg)
  omega

theorem put_get (k : Nat) : (putAd z a f g u w)[k]? = if k = a + 1 then some (w, true) else if k = a then some (u, true) else if k = g then some (y, false) else if k = f then some (x, false) else z[k]? := by
  have la := (List.getElem?_eq_some_iff.1 ha).1
  have lb := (List.getElem?_eq_some_iff.1 hb).1
  have t := put_two ha hb hf hg h1 h2 h3 k
  unfold putAd
  rw [List.getElem?_set, List.getElem?_set, t]
  by_cases c1 : k = a + 1
  · subst c1; simp [swapAt_length, lb]
  · by_cases c2 : k = a
    · subst c2; simp [swapAt_length, la]
    · rw [ite_eq_right (Ne.symm c1), ite_eq_right (Ne.symm c2), ite_eq_right c1, ite_eq_right c2, ite_eq_right c1, ite_eq_right c2]

/-- **The two posts next to the ad are no longer free.** All others are as free as before. -/
theorem put_free (P : Nat × Bool → Bool) (hP : ∀ v, P (v, true) = false) : (putAd z a f g u w).countP P + (if P (u, false) then 1 else 0) + (if P (w, false) then 1 else 0) = z.countP P := by
  have t := put_two ha hb hf hg h1 h2 h3
  have p := ((swapAt_perm (swapAt z a f) (a+1) g).trans (swapAt_perm z a f)).countP_eq P
  have ea : (swapAt (swapAt z a f) (a+1) g)[a]? = some (u, false) := by rw [t]; rw [ite_eq_right (Ne.symm h2), ite_eq_right (by omega)]; by_cases e : a = f <;> simp [e]; subst e; rw [ha] at hf; simp at hf; exact hf
  have eb : ((swapAt (swapAt z a f) (a+1) g).set a (u, true))[a+1]? = some (w, false) := by rw [List.getElem?_set, ite_eq_right (by omega), t]; by_cases e : a + 1 = g <;> simp [e]; subst e; rw [hb] at hg; simp at hg; exact hg
  have m1 := mark_count ea P (hP u)
  have m2 := mark_count eb P (hP w)
  unfold putAd; omega
end

end SlotProof
