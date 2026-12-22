import Pipeline

/-! Arithmetic behind the fair-share loops: sorting by remainder, and why the
leftover loop always gives its slots to the first groups in that order. No Rust
here. -/
namespace Bridge.Fair

abbrev Rem := Nat × Nat

/-- `right.0.cmp(&left.0).then(left.1.cmp(&right.1))` -/
def cmpR (a b : Rem) : Ordering :=
  if compare b.1 a.1 = .eq then compare a.2 b.2 else compare b.1 a.1

def le (a b : Rem) : Bool := a.1 > b.1 || (a.1 == b.1 && a.2 ≤ b.2)

theorem cmpR_le (a b : Rem) : (cmpR a b != .gt) = le a b := by
  simp only [cmpR, le, Nat.compare_eq_ite_lt]
  grind

theorem cmpR_swap (a b : Rem) : cmpR b a = (cmpR a b).swap := by
  simp only [cmpR, Nat.compare_eq_ite_lt]
  grind [Ordering.swap]

theorem le_trans (a b c : Rem) : le a b = true → le b c = true → le a c = true := by
  simp only [le]; grind
theorem le_total (a b : Rem) : (le a b || le b a) = true := by
  simp only [le]; grind
theorem le_antisymm (a b : Rem) : le a b = true → le b a = true → a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
  simp only [le]; grind

theorem insertRem_eq (a b : Rem) (bs : List Rem) :
    ForYou.insertRem a (b :: bs) = if le a b then a :: b :: bs else b :: ForYou.insertRem a bs := rfl

theorem insertRem_perm (a : Rem) (xs : List Rem) : (ForYou.insertRem a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    rw [insertRem_eq]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap a b bs)

theorem insertRem_sorted (a : Rem) (xs : List Rem) (h : xs.Pairwise fun a b => le a b = true) :
    (ForYou.insertRem a xs).Pairwise fun a b => le a b = true := by
  induction xs with
  | nil => simp [ForYou.insertRem]
  | cons b bs ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rw [insertRem_eq]
    split
    · rename_i hab
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_, h⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact le_trans _ _ _ hab (h1 c hc)
    · rename_i hab
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih h2⟩
      rcases List.mem_cons.mp ((insertRem_perm a bs).mem_iff.mp hc) with rfl | hc
      · have := le_total c b; simp_all
      · exact h1 c hc

def sorted (xs : List Rem) : List Rem := xs.foldr ForYou.insertRem []

theorem sorted_perm (xs : List Rem) : (sorted xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact (insertRem_perm a _).trans (ih.cons a)

theorem sorted_pairwise (xs : List Rem) : (sorted xs).Pairwise fun a b => le a b = true := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact insertRem_sorted a _ ih

/-- Any stable merge sort by this order is the insertion sort of `ForYou`. -/
theorem mergeSort_eq (xs : List Rem) : xs.mergeSort le = sorted xs :=
  ((List.mergeSort_perm xs le).trans (sorted_perm xs).symm).eq_of_pairwise
    (fun a b _ _ => le_antisymm a b)
    (List.pairwise_mergeSort le_trans le_total xs) (sorted_pairwise xs)

/-! ### The leftover loop -/

/-- The loop with `break`, as a recursion over group indexes. -/
def bump (ds : List Nat) : List Nat → List Nat → Nat → List Nat
  | [], a, _ => a
  | _ :: _, a, 0 => a
  | i :: is, a, L + 1 =>
    if a[i]?.getD 0 < ds[i]?.getD 0 then bump ds is (a.set i (a[i]?.getD 0 + 1)) L
    else bump ds is a (L + 1)

/-- The slots still left when the loop ends. -/
def left (ds : List Nat) : List Nat → List Nat → Nat → Nat
  | [], _, L => L
  | _ :: _, _, 0 => 0
  | i :: is, a, L + 1 =>
    if a[i]?.getD 0 < ds[i]?.getD 0 then left ds is (a.set i (a[i]?.getD 0 + 1)) L
    else left ds is a (L + 1)

theorem bump_get (ds : List Nat) (is a : List Nat) (L : Nat) (nd : is.Nodup)
    (h : ∀ i ∈ is.take L, a[i]?.getD 0 < ds[i]?.getD 0) (j : Nat) :
    (bump ds is a L)[j]? = a[j]?.map fun k => if (is.take L).contains j then k + 1 else k := by
  induction is generalizing a L with
  | nil => simp [bump]
  | cons i is ih =>
    cases L with
    | zero => simp [bump]
    | succ L =>
      have ⟨n1, n2⟩ := List.nodup_cons.mp nd
      rw [bump, ite_eq_left (h i (by simp)), ih _ L n2]
      · simp only [List.getElem?_set, List.take_succ_cons, List.contains_cons]
        by_cases e : i = j
        · subst e
          have : (is.take L).contains i = false := by
            simpa using fun hc => n1 (List.mem_of_mem_take hc)
          by_cases hl : i < a.length <;> simp [hl]
          exact fun hc => absurd (List.mem_of_mem_take hc) n1
        · have e' : ¬ j = i := fun h => e h.symm
          simp [e, e']
      · intro k hk
        have : i ≠ k := by rintro rfl; exact n1 (List.mem_of_mem_take hk)
        rw [List.getElem?_set_ne this]
        exact h k (by simp [hk])

theorem le_sum {d : Nat} {ds : List Nat} (h : d ∈ ds) : d ≤ ds.sum := by
  induction ds with
  | nil => simp at h
  | cons a ds ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- In a decreasing list below `n` with sum at least `L * n`, the first `L`
entries are positive. -/
theorem take_pos (n : Nat) (xs : List Nat) (L : Nat) (hs : xs.Pairwise (· ≥ ·))
    (hn : ∀ x ∈ xs, x < n) (h : L * n ≤ xs.sum) : ∀ x ∈ xs.take L, 0 < x := by
  induction xs generalizing L with
  | nil => simp
  | cons a xs ih =>
    cases L with
    | zero => simp
    | succ L =>
      have ⟨h1, h2⟩ := List.pairwise_cons.mp hs
      have ha := hn a (by simp)
      rw [List.sum_cons, Nat.succ_mul] at h
      intro x hx
      rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · rcases Nat.eq_zero_or_pos x with h0 | h0
        · have : xs.sum = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun y hy => by
            have := h1 y hy; omega
          omega
        · exact h0
      · exact ih L h2 (fun y hy => hn y (by simp [hy])) (by omega) x hx

theorem sum_div_mod (ds : List Nat) (b n : Nat) :
    n * (ds.map fun d => d * b / n).sum + (ds.map fun d => d * b % n).sum = ds.sum * b := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    have := Nat.div_add_mod (d * b) n
    omega

def rems (ds : List Nat) (b : Nat) : List Rem :=
  ds.zipIdx.map fun (d, i) => (d * b % ds.sum, i)
def floors (ds : List Nat) (b : Nat) : List Nat := ds.map fun d => d * b / ds.sum

theorem floors_le (ds : List Nat) (b : Nat) : (floors ds b).sum ≤ b := by
  rcases Nat.eq_zero_or_pos ds.sum with h | h
  · simp [floors, h, List.map_const', List.sum_replicate_nat]
  · have := sum_div_mod ds b ds.sum
    exact Nat.le_of_mul_le_mul_left (by rw [floors]; omega) h

/-- The source's loops compute `ForYou.allocate`. -/
theorem bump_allocate (ds : List Nat) (b : Nat) (h : b < ds.sum) :
    bump ds ((sorted (rems ds b)).map Prod.snd) (floors ds b) (b - (floors ds b).sum) =
      ForYou.allocate ds b := by
  have hp := sorted_perm (rems ds b)
  have hi : (rems ds b).map Prod.snd = List.range' 0 ds.length := by
    rw [rems, List.map_map, ← List.zipIdx_map_snd 0 ds]; rfl
  have hf : (rems ds b).map Prod.fst = ds.map fun d => d * b % ds.sum := by
    have := congrArg (List.map fun d => d * b % ds.sum) (List.zipIdx_map_fst 0 ds)
    rw [List.map_map] at this
    rw [rems, List.map_map, ← this]; rfl
  have nd : ((sorted (rems ds b)).map Prod.snd).Nodup := by
    rw [(hp.map _).nodup_iff, hi]; exact List.nodup_range'
  have pos := take_pos ds.sum ((sorted (rems ds b)).map Prod.fst) (b - (floors ds b).sum)
    (List.pairwise_map.mpr ((sorted_pairwise _).imp fun h => by simp only [le] at h; grind))
    (by
      intro x hx
      rw [(hp.map _).mem_iff, hf] at hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ (by omega))
    (by
      rw [(hp.map _).sum_nat, hf]
      have := sum_div_mod ds b ds.sum
      have := floors_le ds b
      rw [Nat.sub_mul, Nat.mul_comm b, Nat.mul_comm (floors ds b).sum]
      simp only [floors] at *; omega)
  have key : ∀ i ∈ ((sorted (rems ds b)).map Prod.snd).take (b - (floors ds b).sum),
      (floors ds b)[i]?.getD 0 < ds[i]?.getD 0 := by
    intro i hi'
    rw [← List.map_take] at hi' pos
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi'
    have h0 := pos _ (List.mem_map_of_mem hx)
    have hm := hp.mem_iff.mp (List.mem_of_mem_take hx)
    obtain ⟨⟨d, i⟩, hd, rfl⟩ := List.mem_map.mp hm
    have := List.mem_zipIdx_iff_getElem?.mp hd
    simp only at this h0 ⊢
    simp only [floors, List.getElem?_map, this, Option.map_some, Option.getD_some]
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h] at h0
      · exact h
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.mul_lt_mul_of_pos_left h hd0)
  apply List.ext_getElem?
  intro j
  rw [bump_get _ _ _ _ nd key]
  rw [← List.map_take] at key ⊢
  · simp only [ForYou.allocate, ite_eq_right (Nat.not_le.mpr h), List.getElem?_map,
      List.getElem?_zipIdx]
    simp only [floors, List.getElem?_map, Option.map_map] at key ⊢
    cases hd : ds[j]? with
    | none => simp
    | some d =>
      have hk := key j
      simp only [hd, Option.map_some, Option.getD_some] at hk
      simp only [Option.map_some, Function.comp, Nat.zero_add, hd, Option.getD_some]
      change some (if (((sorted (rems ds b)).take _).map Prod.snd).contains j = true then _ else _) =
        some (if ((((sorted (rems ds b)).take _).map Prod.snd).contains j && _) = true then _ else _)
      by_cases hc : (((sorted (rems ds b)).take (b - (floors ds b).sum)).map Prod.snd).contains j
      · have hc' := hc
        simp only [floors] at hc'
        rw [hc', Bool.true_and, decide_eq_true (hk (by simpa [floors] using hc))]
      · have hc' := Bool.eq_false_iff.mpr hc
        simp only [floors] at hc'
        rw [hc', Bool.false_and]

end Bridge.Fair
