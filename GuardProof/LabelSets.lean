import GuardProof.Patch

/-! # `LabelSet`: `contains` is membership -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

/-- Whether a label has a place in the four words. -/
def fits (k : Int) : Prop := 0 ≤ k ∧ k < 2 ^ 32 ∧ k.toNat / 64 < 4
instance (k : Int) : Decidable (fits k) := inferInstanceAs (Decidable (_ ∧ _))
def RawSet.has (r : RawSet) (k : Int) : Bool :=
  if fits k then r.word (k.toNat / 64) &&& 2 ^ (k.toNat % 64) != 0 else r.overflow.contains k

theorem insert_has (r : RawSet) (j k : Int) : (r.insert j).has k = (r.has k || j == k) := by
  have inj (hj : fits j) (hk : fits k) (a : j.toNat / 64 = k.toNat / 64) (b : j.toNat % 64 = k.toNat % 64) : j = k := by
    have := Nat.div_add_mod j.toNat 64; have := Nat.div_add_mod k.toNat 64
    have := hj.1; have := hk.1; omega
  unfold RawSet.insert
  by_cases hj : fits j
  · have hj' := hj; unfold fits at hj'
    rw [ite_eq_left hj']
    by_cases hk : fits k
    · by_cases s : j.toNat / 64 = k.toNat / 64
      · have t (n : Nat) : ((n ||| 2 ^ (j.toNat % 64)) &&& 2 ^ (k.toNat % 64) != 0) =
            ((n &&& 2 ^ (k.toNat % 64) != 0) || j == k) := by
          rw [and_two_pow_ne, and_two_pow_ne, Nat.testBit_or, Nat.testBit_two_pow]
          congr 1; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq]
          exact ⟨inj hj hk s, fun e => by rw [e]⟩
        simp only [RawSet.has, ite_eq_left hk, ← s]
        have := hj.2.2
        rcases (by omega : j.toNat / 64 = 0 ∨ j.toNat / 64 = 1 ∨ j.toNat / 64 = 2 ∨ j.toNat / 64 = 3) with e | e | e | e <;>
          rw [e] <;> exact t _
      · have ne : (j == k) = false := by simp only [beq_eq_false_iff_ne]; intro e; exact s (by rw [e])
        simp only [RawSet.has, ite_eq_left hk, ne, Bool.or_false]
        have := hj.2.2; have := hk.2.2
        rcases (by omega : j.toNat / 64 = 0 ∨ j.toNat / 64 = 1 ∨ j.toNat / 64 = 2 ∨ j.toNat / 64 = 3) with e | e | e | e <;>
        rcases (by omega : k.toNat / 64 = 0 ∨ k.toNat / 64 = 1 ∨ k.toNat / 64 = 2 ∨ k.toNat / 64 = 3) with f | f | f | f <;>
          first | (exact absurd (e.trans f.symm) s) | (rw [e, f]; rfl)
    · have ne : (j == k) = false := by simp only [beq_eq_false_iff_ne]; intro e; exact hk (e ▸ hj)
      simp only [RawSet.has, ite_eq_right hk, ne, Bool.or_false]
      split <;> rfl
  · have hj' := hj; unfold fits at hj'
    rw [ite_eq_right hj']
    by_cases hk : fits k
    · have ne : (j == k) = false := by simp only [beq_eq_false_iff_ne]; intro e; exact hj (e ▸ hk)
      simp only [RawSet.has, ite_eq_left hk, ne, Bool.or_false]
      split <;> rfl
    · simp only [RawSet.has, ite_eq_right hk]
      split
      next h =>
        cases e : j == k
        · simp
        · rw [← eq_of_beq e, h]; rfl
      next =>
        rw [List.contains_append]; congr 1; rw [List.contains_cons, List.contains_nil, Bool.or_false, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
theorem set_has (w : World) (ls : List Label) (l : Label) : (w.set ls).has (w.code l) = ls.contains l := by
  have h : ∀ (ls : List Label) (r : RawSet), (ls.foldl (fun r l => r.insert (w.code l)) r).has (w.code l) =
      (r.has (w.code l) || ls.contains l) := by
    intro ls; induction ls with
    | nil => intro r; simp
    | cons a ls ih =>
      intro r
      rw [List.foldl_cons, ih, insert_has, List.contains_cons, Bool.or_assoc, label_beq]
      congr 2; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  rw [World.set, h]
  have : RawSet.has ⟨0, 0, 0, 0, []⟩ (w.code l) = false := by
    unfold RawSet.has; split
    · have : ∀ k, RawSet.word ⟨0, 0, 0, 0, []⟩ k = 0 := by
        intro k; match k with | 0 | 1 | 2 | _ + 3 => rfl
      rw [this]; simp
    · rfl
  rw [this, Bool.false_or]

theorem label_slot (n : Nat) (k : Int) : (G (n + 2)).call "LabelSet::slot" [wrap "SafetyLabelType" (.i32 k)] =
    some (.opt (if fits k then some (.tup [.int (k.toNat / 64), .int (2 ^ (k.toNat % 64))]) else none)) := by
  have l : k.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have p : 1 <<< (k.toNat % 64) < 2 ^ 64 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) l
  have u : (G (n + 1)).call "u32::try_from" [.i32 k] =
    some (.opt (if 0 ≤ k ∧ k < 2 ^ 32 then some (.int k.toNat) else none)) := by krfl
  have z (m : Nat) (h : m < 2 ^ 64) : (G (n + 1)).call "usize::try_from" [.int m] = some (.opt (some (.int m))) := by
    refine Eq.trans (b := some (.opt (if m < 2 ^ 64 then some (.int m) else none))) (by krfl) ?_
    rw [ite_eq_left h]
  have d (a : Nat) : (if 64 = 0 then none else some (Val.int a)) = some (.int a) := ite_eq_right (by decide)
  have s : (if k.toNat % 64 < 64 then u64 (1 <<< (k.toNat % 64)) else none) = some (.int (2 ^ (k.toNat % 64))) := by
    rw [ite_eq_left l, u64, ite_eq_left p, Nat.one_shiftLeft]
  rw [call_eq (n + 1) _ (r := Src.labelSetSlot.code) (by krfl), Src.labelSetSlot.code_eq, wrap]
  rust
  rw [u]
  by_cases c : 0 ≤ k ∧ k < 2 ^ 32
  · rw [ite_eq_left c]; rust
    rw [d]; rust
    rw [z _ (by omega)]; rust
    by_cases e : k.toNat / 64 < 4
    · rw [ite_eq_left (show fits k from ⟨c.1, c.2, e⟩), decide_eq_true e]; rust
      rw [d]; rust; rw [s]; rust
    · rw [ite_eq_right fun f : fits k => e f.2.2, decide_eq_false e]; rust
  · rw [ite_eq_right c, ite_eq_right fun f : fits k => c ⟨f.1, f.2.1⟩]; rust
theorem raw_contains (n : Nat) (r : RawSet) (k : Int) :
    (G (n + 3)).call "LabelSet::contains" [r.val, wrap "SafetyLabelType" (.i32 k)] = some (.bool (r.has k)) := by
  have s := label_slot n k
  rw [call_eq (n + 2) _ (r := Src.labelSetContains.code) (by krfl), Src.labelSetContains.code_eq, RawSet.val]
  rust
  rw [s]
  by_cases h : fits k
  · simp only [ite_eq_left h, RawSet.has]
    have := h.2.2
    rcases (by omega : k.toNat / 64 = 0 ∨ k.toNat / 64 = 1 ∨ k.toNat / 64 = 2 ∨ k.toNat / 64 = 3) with e | e | e | e <;>
      rw [e] <;> krfl
  · have t : hasV (wrap "SafetyLabelType" (.i32 k)) (r.overflow.map fun k => wrap "SafetyLabelType" (.i32 k)) =
        some (r.overflow.contains k) := hasV_enc (fun k => wrap "SafetyLabelType" (.i32 k)) (fun a b => rfl) k r.overflow
    simp only [ite_eq_right h, RawSet.has]
    rust
    exact congrArg (Option.map Val.bool) t
theorem has_label (w : World) (n : Nat) (m : Labels) (l : Label) :
    (G (n + 4)).call "SafetyLabelMap::has_label" [labelsV w m, labelV w l] = some (.bool (m.has l)) := by
  rw [Labels.has, ← set_has w]
  have := raw_contains n (w.set m.types) (w.code l)
  rw [call_eq (n + 3) _ (r := Src.safetyLabelMapHasLabel.code) (by krfl)]
  exact through (f := "LabelSet::contains") (us := [(w.set m.types).val, labelV w l]) (fun h => by krfl) this (by krfl)
end GuardProof
