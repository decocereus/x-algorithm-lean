import GuardProof.CandidatePost
import GuardProof.CompileRule
import GuardProof.RuleGuard

/-!
# The mask test

`engine.rs` skips a rule when `((facts ^ expected) & mask) != 0`. Here that test on the words of
`request_facts` and `candidate_facts` is the model's test on the facts themselves.
-/
namespace GuardProof
open Visibility

/-- The first and second word of `RuleGuard::compile`. -/
def Guard.mask (g : Guard) : Nat := bits g.must ||| bits g.mustNot
def Guard.expected (g : Guard) : Nat := bits g.must

theorem testBit_word (p : Fact → Bool) (f : Fact) : (word p).testBit f.ctorIdx = p f := by
  rw [word, testBit_bitsOf, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨g, m, e⟩
    cases Fact.idx_inj g f (by simpa using e); exact (List.mem_filter.1 m).2
  · exact fun h => ⟨f, List.mem_filter.2 ⟨mem_allFacts f, h⟩, by simp⟩
theorem testBit_bits (l : List Fact) (f : Fact) : (bits l).testBit f.ctorIdx = l.contains f := by
  rw [testBit_bitsOf, Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨g, m, e⟩; cases Fact.idx_inj g f (by simpa using e); exact m
  · exact fun h => ⟨f, h, by simp⟩
theorem mask_lt (g : Guard) : Guard.mask g < 2 ^ 64 :=
  Nat.or_lt_two_pow (bitsOf_lt Fact.idx_lt _) (bitsOf_lt Fact.idx_lt _)
theorem expected_lt (g : Guard) : Guard.expected g < 2 ^ 64 := bitsOf_lt Fact.idx_lt _

/-- The two halves together keep every bit of the mask. -/
theorem halves {m u₁ u₂ : Nat} (hm : m < 2 ^ 64) (h₁ : m &&& u₁ = m) (h₂ : m &&& u₂ = m) (W : Nat) :
    ((W &&& (u₁ &&& (2 ^ 27 - 1))) ||| (W &&& (u₂ &&& notRequest))) &&& m = W &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  have a := congrArg (·.testBit i) h₁
  have b := congrArg (·.testBit i) h₂
  simp only [Nat.testBit_and] at a b
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases k : m.testBit i with
  | false => simp
  | true =>
    have l : i < 64 := by
      refine Nat.lt_of_not_le fun h => ?_
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) h))] at k
      cases k
    have c : ((2 ^ 27 - 1).testBit i || notRequest.testBit i) = true :=
      (by decide : ∀ i < 64, ((2 ^ 27 - 1).testBit i || notRequest.testBit i) = true) i l
    simp only [k, Bool.true_and] at a b
    rw [a, b]
    cases W.testBit i
    · simp
    · simpa using c

theorem xor_mask (a e m : Nat) : (a ^^^ e) &&& m = ((a &&& m) ^^^ e) &&& m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit i <;> simp

/-- The test on whole words is the test on the facts, if no fact is asked for both ways. -/
theorem mask_test (g : Guard) (d : g.must.any g.mustNot.contains = false) (p : Fact → Bool) :
    ((word p ^^^ Guard.expected g) &&& Guard.mask g = 0) ↔
      (g.must.all p && g.mustNot.all (!p ·)) = true := by
  rw [List.any_eq_false] at d
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h
    have t (f : Fact) := congrArg (·.testBit f.ctorIdx) h
    simp only [Guard.expected, Guard.mask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, testBit_word,
      testBit_bits, Nat.zero_testBit] at t
    refine ⟨fun f m => ?_, fun f m => ?_⟩
    · have := t f; simp only [List.contains_iff_mem.2 m, Bool.true_or, Bool.and_true] at this
      cases k : p f <;> simp_all
    · have := t f
      have n : g.must.contains f = false := by
        cases k : g.must.contains f with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.2 m) (d f (List.contains_iff_mem.1 k))
      simp only [List.contains_iff_mem.2 m, n, Bool.or_true, Bool.and_true, Bool.xor_false] at this
      simp [this]
  · rintro ⟨a, b⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit, Nat.testBit_and]
    cases k : (Guard.mask g).testBit i with
    | false => simp
    | true =>
      have : ∃ f : Fact, f ∈ g.must ++ g.mustNot ∧ f.ctorIdx = i := by
        rw [Guard.mask, ← bits_append, testBit_bitsOf, List.any_eq_true] at k
        obtain ⟨f, m, e⟩ := k; exact ⟨f, m, by simpa using e⟩
      obtain ⟨f, m, rfl⟩ := this
      rw [Bool.and_true, Nat.testBit_xor, testBit_word, Guard.expected, testBit_bits]
      cases q : g.must.contains f with
      | true => simp [a f (List.contains_iff_mem.1 q)]
      | false =>
        rcases List.mem_append.1 m with m | m
        · rw [List.contains_iff_mem.2 m] at q; cases q
        · simpa using b f m

/-- `RuleGuard::compile` replaces a guard that asks for a fact both ways. -/
theorem guard_disjoint (r : Rule) : r.guard.must.any r.guard.mustNot.contains = false := by
  simp only [Rule.guard]
  split
  · rfl
  · rename_i h; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h; exact h.2

theorem passes_split (g : Guard) (c : Ctx) :
    g.passes c = ((g.must.all c.fact && g.mustNot.all (!c.fact ·)) && hasLabels g c.author c.post) := by
  simp only [Guard.passes, hasLabels, Bool.and_assoc]

end GuardProof
