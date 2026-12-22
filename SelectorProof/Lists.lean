import SelectorProof.Context

/-! Facts about lists behind `SelectorProof.Eval`. Nothing here mentions Rust. -/
namespace SelectorProof
open Bridge

/-! ## Swaps along a table of destinations -/

def swapAt {α} (l : List α) (i j : Nat) : List α :=
  match l[i]?, l[j]? with
  | .some x, .some y => (l.set i y).set j x
  | _, _ => l

theorem swapAt_eq {α} {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    swapAt l i j = (l.set i l[j]).set j l[i] := by
  simp [swapAt, hi, hj]

@[simp] theorem swapAt_length {α} (l : List α) (i j : Nat) : (swapAt l i j).length = l.length := by
  unfold swapAt; split <;> simp

theorem swapAt_get {α} {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length) (k : Nat) :
    (swapAt l i j)[k]? = if k = j then l[i]? else if k = i then l[j]? else l[k]? := by
  rw [swapAt_eq hi hj]
  simp only [List.getElem?_set, List.length_set]
  by_cases h1 : k = j
  · subst h1; simp [hj, hi]
  · by_cases h2 : k = i
    · subst h2; simp [h1, Ne.symm h1, hi, hj]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- `D` sends every position of `xs` to its place in `T`, and no two to the same one. -/
structure Routes {α} (T xs : List α) (D : List Nat) : Prop where
  size : D.length = T.length
  same : xs.length = T.length
  bound : ∀ i d : Nat, D[i]? = .some d → d < T.length
  inj : ∀ i j d : Nat, D[i]? = .some d → D[j]? = .some d → i = j
  goes : ∀ i d : Nat, D[i]? = .some d → xs[i]? = T[d]?

/-- How many positions are not in place. -/
def loose (D : List Nat) : Nat := ((List.range D.length).filter fun i => D[i]? != .some i).length

theorem loose_le (D : List Nat) : loose D ≤ D.length := by
  have := List.length_filter_le (fun i => D[i]? != .some i) (List.range D.length)
  simpa [loose] using this

variable {α : Type} {T xs : List α} {D : List Nat}

theorem Routes.swap (h : Routes T xs D) {i d : Nat} (hd : D[i]? = .some d) :
    Routes T (swapAt xs i d) (swapAt D i d) := by
  have hi : i < D.length := (List.getElem?_eq_some_iff.mp hd).1
  have hb := h.bound i d hd
  have e1 := h.size
  have e2 := h.same
  have gD := swapAt_get hi (show d < D.length by omega)
  have gx := swapAt_get (l := xs) (i := i) (j := d) (by omega) (by omega)
  refine ⟨by simpa using e1, by simpa using e2, ?_, ?_, ?_⟩
  · intro k e he
    rw [gD] at he
    split at he
    · exact h.bound _ _ he
    · split at he <;> exact h.bound _ _ he
  · intro k l e hk hl
    rw [gD] at hk hl
    have inj := h.inj
    split at hk <;> split at hl <;> try split at hk
    all_goals try split at hl
    all_goals first
      | omega
      | (have := inj _ _ _ hk hl; omega)
  · intro k e he
    rw [gD] at he
    rw [gx]
    split at he
    · rename_i hk; rw [ite_eq_left hk]; exact h.goes _ _ he
    · rename_i hk; rw [ite_eq_right hk]
      split at he
      · rename_i hk; rw [ite_eq_left hk]; exact h.goes _ _ he
      · rename_i hk; rw [ite_eq_right hk]; exact h.goes _ _ he

/-- What is in place stays there. -/
theorem Routes.fixed (h : Routes T xs D) {i d j : Nat} (hd : D[i]? = .some d) (hne : d ≠ i)
    (hj : D[j]? = .some j) : (swapAt D i d)[j]? = .some j := by
  have hi : i < D.length := (List.getElem?_eq_some_iff.mp hd).1
  have hb := h.bound i d hd
  rw [swapAt_get hi (by have := h.size; omega)]
  have h1 : j ≠ i := by rintro rfl; rw [hj] at hd; exact hne (Option.some.inj hd).symm
  have h2 : j ≠ d := by rintro rfl; exact h1 (h.inj _ _ _ hj hd)
  rw [ite_eq_right h2, ite_eq_right h1, hj]

theorem filter_lt {β : Type} (p q : β → Bool) (l : List β) (h : ∀ x ∈ l, p x = true → q x = true)
    {a : β} (ha : a ∈ l) (h1 : p a = false) (h2 : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hl : (l.filter p).length ≤ (l.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [List.filter_cons, h1, h2]
      simp; omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ha
      simp only [List.filter_cons]
      cases hp : p b <;> cases hq : q b <;> simp_all
      omega

/-- Each swap puts at least one more position in place. -/
theorem Routes.fewer (h : Routes T xs D) {i d : Nat} (hd : D[i]? = .some d) (hne : d ≠ i) :
    loose (swapAt D i d) < loose D := by
  have hi : i < D.length := (List.getElem?_eq_some_iff.mp hd).1
  have hb := h.bound i d hd
  have hs := h.size
  unfold loose
  rw [swapAt_length]
  refine filter_lt _ _ _ ?_ (a := d) (List.mem_range.mpr (by omega)) ?_ ?_
  · intro j _ hj
    simp only [bne_iff_ne, ne_eq] at hj ⊢
    exact fun e => hj (h.fixed hd hne e)
  · rw [swapAt_get hi (by omega), ite_eq_left rfl, hd]; simp
  · simp only [bne_iff_ne, ne_eq]
    exact fun e => hne (h.inj _ _ _ e hd)

/-- Once every position is in place, the list is the target. -/
theorem Routes.done (h : Routes T xs D) (hf : ∀ j, j < D.length → D[j]? = .some j) : xs = T := by
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < D.length
  · exact h.goes _ _ (hf j hj)
  · rw [List.getElem?_eq_none (by have := h.size; have := h.same; omega),
      List.getElem?_eq_none (by have := h.size; omega)]

/-! ## Filling the table -/

/-- Where each source ends up, given the sources in target order. -/
def table (ss : List Nat) : List Nat := (List.range ss.length).map fun s => ss.idxOf s

theorem fill {β : Type} (v : Nat → β) (ss : List Nat) (hn : ss.Nodup) (k : Nat) (D : List β)
    (hb : ∀ s ∈ ss, s < D.length) (s : Nat) :
    ((ss.zipIdx k).foldl (fun D p => D.set p.1 (v p.2)) D)[s]? =
      if s ∈ ss then .some (v (k + ss.idxOf s)) else D[s]? := by
  induction ss generalizing k D with
  | nil => simp
  | cons a ss ih =>
    have hn := List.nodup_cons.mp hn
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih hn.2 _ _ (fun s hs => by simpa using hb s (List.mem_cons_of_mem _ hs))]
    by_cases h1 : s = a
    · subst h1
      rw [ite_eq_right hn.1, ite_eq_left List.mem_cons_self]
      simp [hb s List.mem_cons_self]
    · have e : (a == s) = false := by simpa using fun h => h1 h.symm
      by_cases h2 : s ∈ ss
      · rw [ite_eq_left h2, ite_eq_left (List.mem_cons_of_mem _ h2), List.idxOf_cons, e, ite_eq_right (by simp),
          Nat.add_assoc, Nat.add_comm 1]
      · rw [ite_eq_right h2, ite_eq_right (by simp [h1, h2])]
        rw [List.getElem?_set_ne (Ne.symm h1)]

theorem fill_all {β : Type} (v : Nat → β) (z : β) (ss : List Nat)
    (hp : ss.Perm (List.range ss.length)) :
    ss.zipIdx.foldl (fun D p => D.set p.1 (v p.2)) (List.replicate ss.length z) = (table ss).map v := by
  have hn : ss.Nodup := hp.nodup_iff.mpr List.nodup_range
  refine List.ext_getElem? fun s => ?_
  rw [fill v ss hn 0 _ (by intro s hs; simpa using hp.mem_iff.mp hs)]
  by_cases h : s < ss.length
  · rw [ite_eq_left (hp.mem_iff.mpr (List.mem_range.mpr h))]
    simp [table, h]
  · rw [ite_eq_right (fun m => h (List.mem_range.mp (hp.mem_iff.mp m)))]
    simp [table, h]

/-- The table of a permutation of `cs` with positions routes `cs` to that permutation. -/
theorem routes_table (cs : List α) (M : List (α × Nat)) (hp : M.Perm cs.zipIdx) :
    Routes (M.map (·.1)) cs (table (M.map (·.2))) := by
  have hl : M.length = cs.length := by simpa using hp.length_eq
  have hs : (M.map (·.2)).Perm (List.range cs.length) := by
    simpa [List.range_eq_range'] using hp.map (·.2)
  have at_ : ∀ i d, (table (M.map (·.2)))[i]? = .some d →
      ∃ h : d < M.length, (M[d]).2 = i := by
    intro i d h
    simp only [table, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_range] at e
    subst e
    have hm : i ∈ M.map (·.2) := hs.mem_iff.mpr (by simpa [hl] using hi)
    have hd := List.idxOf_lt_length_iff.mpr hm
    refine ⟨by simpa using hd, ?_⟩
    have := List.getElem_idxOf hd
    rwa [List.getElem_map] at this
  refine ⟨by simp [table], by simp [hl], ?_, ?_, ?_⟩
  · intro i d h; simpa using (at_ i d h).1
  · intro i j d hi hj
    obtain ⟨_, a⟩ := at_ i d hi
    obtain ⟨_, b⟩ := at_ j d hj
    omega
  · intro i d h
    obtain ⟨hd, e⟩ := at_ i d h
    have hm := hp.mem_iff.mp (List.getElem_mem hd)
    have := (List.mem_zipIdx_iff_getElem?).mp hm
    rw [e] at this
    rw [this]; simp [hd]

/-! ## Stable sorts are unique -/

/-- `out` is `xs` with every pair in order and with equal elements in input order. -/
structure IsStableSort (le : α → α → Bool) (xs out : List α) : Prop where
  perm : out.Perm xs
  ordered : out.Pairwise fun a b => le a b = true
  ties : ∀ c, out.filter (fun a => le a c && le c a) = xs.filter fun a => le a c && le c a

theorem IsStableSort.unique {le : α → α → Bool} {xs l₁ l₂ : List α}
    (refl : ∀ a ∈ xs, le a a = true) (h₁ : IsStableSort le xs l₁) (h₂ : IsStableSort le xs l₂) :
    l₁ = l₂ := by
  have mem : ∀ a ∈ l₁, le a a = true := fun a ha => refl a (h₁.perm.mem_iff.mp ha)
  have ties : ∀ c, l₁.filter (fun a => le a c && le c a) = l₂.filter fun a => le a c && le c a :=
    fun c => (h₁.ties c).trans (h₂.ties c).symm
  have o₁ := h₁.ordered
  have o₂ := h₂.ordered
  have hp := h₁.perm.trans h₂.perm.symm
  clear h₁ h₂ refl
  induction l₁ generalizing l₂ with
  | nil => exact (List.nil_perm.mp hp).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hp
    | cons b t₂ =>
      have ra := mem a List.mem_cons_self
      have rb : le b b = true := mem b (hp.mem_iff.mpr List.mem_cons_self)
      have p₁ := List.pairwise_cons.mp o₁
      have p₂ := List.pairwise_cons.mp o₂
      have ab : le a b = true := by
        rcases List.mem_cons.mp (hp.mem_iff.mpr List.mem_cons_self) with rfl | h
        · exact rb
        · exact p₁.1 b h
      have ba : le b a = true := by
        rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | h
        · exact ra
        · exact p₂.1 a h
      have e : a = b := by
        have := ties a
        simp only [List.filter_cons, ra, ab, ba, Bool.and_self, ite_true, List.cons.injEq] at this
        exact this.1
      subst e
      congr 1
      refine ih (fun x hx => mem x (List.mem_cons_of_mem _ hx)) (fun c => ?_) p₁.2 p₂.2
        (List.perm_cons a |>.mp hp)
      have := ties c
      simp only [List.filter_cons] at this
      split at this
      · exact (List.cons.inj this).2
      · exact this

theorem mergeSort_stable {le : α → α → Bool} (xs : List α)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) : IsStableSort le xs (xs.mergeSort le) := by
  have hp := List.mergeSort_perm xs le
  refine ⟨hp, List.pairwise_mergeSort trans total xs, fun c => ?_⟩
  symm
  refine List.Sublist.eq_of_length ?_ (hp.filter _).length_eq.symm
  have sub : (xs.filter fun a => le a c && le c a).Sublist (xs.mergeSort le) := by
    refine List.sublist_mergeSort trans total ?_ List.filter_sublist
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    simp only [List.mem_filter, Bool.and_eq_true] at ha hb
    exact trans _ _ _ ha.2.1 hb.2.2
  have := sub.filter fun a => le a c && le c a
  rwa [List.filter_filter, List.filter_congr (q := fun a => le a c && le c a) (by simp)] at this

end SelectorProof
