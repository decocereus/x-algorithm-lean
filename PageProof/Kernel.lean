import PageProof.Shown

/-! A stable sort that runs in the kernel. `List.mergeSort` does not, so the examples use this one. It is the same function as the
evaluator's `sortV`, so it keeps the contracts of the library sorts. -/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

def insert {A : Type} (le : A → A → Bool) (a : A) : List A → List A
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: insert le a l
def isort {A : Type} (le : A → A → Bool) : List A → List A
  | [] => []
  | a :: l => insert le a (isort le l)

theorem isort_map {A B : Type} (f : A → B) (le : B → B → Bool) (l : List A) : isort le (l.map f) = (isort (fun a b => le (f a) (f b)) l).map f := by
  have i : ∀ a (l : List A), insert le (f a) (l.map f) = (insert (fun a b => le (f a) (f b)) a l).map f := by
    intro a l
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, insert, ih]; split <;> rfl
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, isort, ih, i]

theorem isort_total {A : Type} {le : A → A → Bool} (tr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (to : ∀ a b, (le a b || le b a) = true) (l : List A) : isort le l = l.mergeSort le := by
  induction l with
  | nil => simp [isort]
  | cons a l ih =>
    obtain ⟨l1, l2, e1, e2, h⟩ := List.mergeSort_cons tr to a l
    have s := List.pairwise_mergeSort tr to (a :: l)
    rw [isort, ih, e2, e1]
    rw [e1, List.pairwise_append] at s
    have m := (List.pairwise_cons.mp s.2.1).1
    clear e1 e2 ih s
    induction l1 with
    | nil => cases l2 with
      | nil => rfl
      | cons b l2 => simp [insert, m b (by simp)]
    | cons b l1 ih =>
      have := h b (by simp)
      simp only [List.cons_append, insert]
      rw [ite_eq_right (by simpa using this), ih fun b m => h b (by simp [m])]

/-- The same if `le` is an order on the elements of the list only. -/
theorem isort_on {A : Type} {le : A → A → Bool} {l : List A} (tr : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, le a b = true → le b c = true → le a c = true)
    (to : ∀ a ∈ l, ∀ b ∈ l, (le a b || le b a) = true) : isort le l = l.mergeSort le := by
  conv => lhs; rw [← List.attach_map_subtype_val l]
  conv => rhs; rw [← List.attach_map_subtype_val l]
  rw [isort_map, isort_total (fun a b c => tr a.1 a.2 b.1 b.2 c.1 c.2) (fun a b => to a.1 a.2 b.1 b.2),
    List.map_mergeSort (f := Subtype.val) (s := le) (fun _ _ _ _ => rfl)]

/-- `sortV`, with this sort. -/
def isortV (c : Val F → Val F → Option Ordering) (l : List (Val F)) : Option (List (Val F)) :=
  if totalOn c l then .some (isort (fun a b => c a b != .some .gt) l) else .none

theorem isortV_eq : @isortV F = sortV := by
  funext c l
  unfold isortV sortV
  split
  · rename_i t
    simp only [totalOn, Bool.and_eq_true, List.all_eq_true] at t
    obtain ⟨sw, tr⟩ := t
    congr 1
    refine isort_on (fun a ma b mb d md h1 h2 => ?_) (fun a ma b mb => ?_)
    · have := tr a ma b mb d md
      revert this
      simp only [h1, h2]
      cases c a d != .some .gt <;> decide
    · have := sw a ma b mb
      simp only [beq_iff_eq] at this
      rw [this.2]
      cases h : c a b with
      | none => rfl
      | some o => cases o <;> rfl
  · rfl

/-! The chosen orders, with this sort. -/

theorem ranks_isort {fm : FloatModel F} (H : FloatLaws fm) {xs : List (Option F)} (hc : Clean fm xs) :
    ranks fm xs = isort (ixLE fm xs) (List.range xs.length) := by
  have m : ∀ i, i ∈ List.range xs.length → i < xs.length := fun _ => List.mem_range.mp
  refine (isort_on (le := ixLE fm xs) (fun a ma b mb d md => ixLE_trans H hc (m a ma) (m b mb) (m d md)) fun a _ b _ => ?_).symm
  rw [Bool.or_eq_true]; exact ixLE_total fm xs a b
theorem picked_isort (slots : List (Option Nat)) : picked slots = (isort slotLE (slotted slots)).map (·.2) := by
  rw [isort_total slotLE_trans slotLE_total]; rfl

/-- Sorting all of the slice is one way to do what `select_nth_unstable_by` promises. -/
def nthV : NthFn F := fun c _ l => isortV c l

theorem kernel_contracts : StableSort (isortV (F := F)) ∧ UnstableSort (isortV (F := F)) ∧ Nth (nthV (F := F)) := by
  have u := SelectorOrder.sortV_contracts (F := F)
  rw [← isortV_eq] at u
  refine ⟨u.1, u.2, fun c k l t _ => ?_, fun c k l l' h => u.2.keeps c l l' h⟩
  obtain ⟨l', e, p⟩ := u.2.sorts c l t
  refine ⟨l', e, fun a ma b mb => ?_⟩
  rw [← List.take_append_drop k l', List.pairwise_append] at p
  exact p.2.2 a ma b mb
end PageProof
