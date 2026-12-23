import ContentProof.Model

/-! The order in which the posts are visited, and that the sort of the text gives it. -/
namespace ContentProof
open Bridge
open ForYou.Scoring (Arith RankCand Payload)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α]


def pairV (p : Nat × α) : Val α := .tup [usz p.1, .flt p.2]

/-- The comparison of the text: `sb.total_cmp(sa).then_with(|| ia.cmp(ib))`. -/
def cmp (fm : FloatModel α) (a b : Nat × α) : Ordering := (fm.total b.2 a.2).then (compare a.1 b.1)

theorem cmp_swap {fm : FloatModel α} (T : Machine.Totals fm) (a b : Nat × α) : cmp fm b a = (cmp fm a b).swap := by
  unfold cmp
  rw [Ordering.swap_then, ← T.swap, ← Nat.compare_swap a.1 b.1]
theorem cmp_before {fm : FloatModel α} (T : Machine.Totals fm) (a b : Nat × α) : (cmp fm a b != .gt) = before a b := by
  have h1 := T.le b.2 a.2
  have h2 := T.le a.2 b.2
  rw [T.swap b.2 a.2] at h2
  unfold cmp before
  rw [← h1, ← h2]
  have h3 : (compare a.1 b.1 != .gt) = decide (a.1 ≤ b.1) := by
    rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, decide_eq_true (by omega : a.1 ≤ b.1)]; rfl
    · rw [Nat.compare_eq_eq.mpr h, decide_eq_true (by omega : a.1 ≤ b.1)]; rfl
    · rw [Nat.compare_eq_gt.mpr h, decide_eq_false (by omega : ¬a.1 ≤ b.1)]; rfl
  rw [← h3]
  cases fm.total b.2 a.2 <;> cases compare a.1 b.1 <;> rfl

theorem before_trans {fm : FloatModel α} (T : Machine.Totals fm) {a b c : Nat × α} (h : before a b = true) (k : before b c = true) : before a c = true := by
  have tr : ∀ x y z : α, Arith.totalLe x y = true → Arith.totalLe y z = true → Arith.totalLe x z = true := by
    intro x y z; rw [← T.le, ← T.le, ← T.le]; exact T.trans x y z
  simp only [before, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h k ⊢
  refine ⟨tr _ _ _ k.1 h.1, ?_⟩
  cases e : (Arith.totalLe a.2 c.2 : Bool) with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    have h' := h.2.resolve_left (by rw [tr _ _ _ e k.1]; simp)
    have k' := k.2.resolve_left (by rw [tr _ _ _ h.1 e]; simp)
    omega
theorem before_total {fm : FloatModel α} (T : Machine.Totals fm) (a b : Nat × α) : before a b = true ∨ before b a = true := by
  rw [← cmp_before T, ← cmp_before T b a, cmp_swap T a b]
  cases cmp fm a b <;> simp [Ordering.swap]
/-- Two posts never compare as equal, because no index occurs twice. -/
theorem before_antisymm {a b : Nat × α} (h : before a b = true) (k : before b a = true) : a.1 = b.1 := by
  simp only [before, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h k
  have := h.2.resolve_left (by rw [k.1]; simp)
  have := k.2.resolve_left (by rw [h.1]; simp)
  omega

theorem insert_perm (x : Nat × α) (l : List (Nat × α)) : (insert x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold insert
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y l)
theorem ranked_perm (l : List (Option α)) : (ranked l).Perm (present l) := by
  unfold ranked
  induction present l with
  | nil => exact .refl _
  | cons x l ih => exact (insert_perm x _).trans (ih.cons x)

theorem insert_sorted {fm : FloatModel α} (T : Machine.Totals fm) (x : Nat × α) (l : List (Nat × α)) (h : l.Pairwise fun a b => before a b = true) :
    (insert x l).Pairwise fun a b => before a b = true := by
  induction l with
  | nil => simp [insert]
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold insert
    split
    · next e => exact List.pairwise_cons.mpr ⟨fun z m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact e
        · exact before_trans T e (h1 z m), h⟩
    · next e => exact List.pairwise_cons.mpr ⟨fun z m => by
        rcases List.mem_cons.mp ((insert_perm x l).mem_iff.mp m) with rfl | m
        · exact (before_total T z y).resolve_left e
        · exact h1 z m, ih h2⟩
theorem ranked_sorted {fm : FloatModel α} (T : Machine.Totals fm) (l : List (Option α)) : (ranked l).Pairwise fun a b => before a b = true := by
  unfold ranked
  induction present l with
  | nil => exact .nil
  | cons x l ih => exact insert_sorted T x _ ih

/-- A post is in `present` iff it has a finite score. -/
theorem mem_present (l : List (Option α)) (i : Nat) (x : α) : (i, x) ∈ present l ↔ l[i]? = some (some x) ∧ Arith.fin x = true := by
  unfold present
  simp only [List.mem_filterMap, Prod.exists, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨s, j, m, y, e, rfl, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at m
    obtain ⟨e', f⟩ := Option.filter_eq_some_iff.mp e
    subst e'
    exact ⟨m, f⟩
  · rintro ⟨e, f⟩
    exact ⟨some x, i, List.mem_zipIdx_iff_getElem?.mpr e, x, by simp [f], rfl, rfl⟩

theorem present_nodup (l : List (Option α)) : ((present l).map (·.1)).Nodup := by
  have key : (present l).map (·.1) = (l.zipIdx.filter fun p => (p.1.filter Arith.fin).isSome).map (·.2) := by
    unfold present
    induction l.zipIdx with
    | nil => rfl
    | cons p t ih =>
      obtain ⟨s, i⟩ := p
      cases s with
      | none => simpa [List.filterMap_cons, List.filter_cons] using ih
      | some x => cases f : (Arith.fin x : Bool) <;> simpa [List.filterMap_cons, List.filter_cons, Option.filter, f] using ih
  rw [key]
  have := List.nodup_range' (s := 0) (n := l.length)
  rw [← List.zipIdx_map_snd] at this
  exact this.sublist (List.filter_sublist.map _)

/-- **The sort of the text gives the order of the model.** The result does not depend on the algorithm. -/
theorem sorted_is {fm : FloatModel α} (T : Machine.Totals fm) (l : List (Option α)) : ((present l).mergeSort fun a b => cmp fm a b != .gt) = ranked l := by
  have e : (fun a b : Nat × α => cmp fm a b != .gt) = before := by funext a b; exact cmp_before T a b
  rw [e]
  have tr : ∀ a b c : Nat × α, before a b = true → before b c = true → before a c = true := fun a b c => before_trans T
  have to : ∀ a b : Nat × α, (before a b || before b a) = true := fun a b => by rw [Bool.or_eq_true]; exact before_total T a b
  refine ((List.mergeSort_perm _ _).trans (ranked_perm l).symm).eq_of_pairwise ?_
    (List.pairwise_mergeSort tr to _) (ranked_sorted T l)
  intro a b ma mb h k
  have i := before_antisymm h k
  have ma := (List.mergeSort_perm (present l) before).mem_iff.mp ma
  have mb := (ranked_perm l).mem_iff.mp mb
  obtain ⟨i1, x1⟩ := a; obtain ⟨i2, x2⟩ := b
  simp only at i; subst i
  have := ((mem_present l _ _).mp ma).1.symm.trans ((mem_present l _ _).mp mb).1
  simp only [Option.some.injEq] at this
  rw [this]

end ContentProof
