import ScoringInputProof.Lists

/-! `set_author_exploration_bonuses`, run from source. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- `rules` is what `AuthorRulesEvaluator::get(author, AuthorExplorationBonus)` returns. -/
def bonusFn (fm : FloatModel α) (rules : Nat → α) : Fn α :=
  callFn { fm := fm, consts := features, rules := rules } "Self" setBonuses

/-- The hash map after the authors `ks` were looked up. -/
def book (rules : Nat → α) (ks : List Nat) : List (Val α × Val α) :=
  ks.map fun a : Nat => (.int .u64 (a : Int), .flt (rules a))

theorem book_get (rules : Nat → α) (ks : List Nat) (k : Nat) :
    mapGet (.int .u64 (k : Int)) (book rules ks) = some (if k ∈ ks then some (.flt (rules k)) else none) := by
  induction ks with
  | nil => simp [book, mapGet]
  | cons a ks h =>
    unfold book at h ⊢
    by_cases e : a = k
    · simp [mapGet, e]
    · have e' : ¬ k = a := fun x => e x.symm
      have e'' : ¬ (a : Int) = k := by omega
      simp only [List.map_cons, mapGet, e'', ite_false, h, List.mem_cons, e', false_or]

theorem book_add (rules : Nat → α) (ks : List Nat) (k : Nat) :
    book rules (ks ++ [k]) = book rules ks ++ [(.int .u64 (k : Int), .flt (rules k))] := by simp [book]

theorem bonus_eq (h : Reads fm m) (rules : Nat → α) (cs : List (Cand α)) (hl : cs.length < 2 ^ 64) :
    bonusFn fm rules [.ctor "AuthorRules" [], .list (cs.map candV)] =
      .ok (unit, [none, some (.list ((cs.map (ForYou.Scoring.setBonus rules)).map candV))]) := by
  simp [bonusFn, sir, setBonuses]
  generalize hf : roundW _ _ = f
  generalize hr : ("inputs", Ent.val (Val.list (cs.map candV))) :: _ = rest
  obtain ⟨s, q, ty, w, ks, rfl, hty, hw⟩ := loopW_inv (f := f) (e := candV) (g := fun c => candV (ForYou.Scoring.setBonus rules c))
    (P := fun n s => ∃ (ty : Bridge.IntTy) (w : Nat) (ks : List Nat), s = ("with_bonus", Ent.val (Val.int ty (w : Int))) ::
      ("by_author", Ent.val (Val.map (book rules ks))) :: rest ∧ (ty = .lit ∨ ty = .u64) ∧ w + n ≤ cs.length)
    (by
      rintro n s c ⟨ty, w, ks, rfl, hty, hw⟩
      have u : (Bridge.unify ty .u64) = some .u64 := by rcases hty with rfl | rfl <;> rfl
      have g := book_get rules ks c.author_id
      have k0 := fits (α := α) .u64 (w : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
      have k1 := fits (α := α) .u64 ((w : Int) + 1) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
      let b := if Arith.fin (rules c.author_id) then rules c.author_id else ForYou.Scoring.zero
      refine ⟨_, ?_, .u64, w + (if Arith.beq b ForYou.Scoring.zero then 0 else 1),
        if c.author_id ∈ ks then ks else ks ++ [c.author_id], rfl, .inr rfl, by split <;> omega⟩
      subst hf hr
      by_cases mem : c.author_id ∈ ks <;> simp only [mem, ite_true, ite_false] at g <;>
      cases z : Arith.beq (ForYou.Scoring.zero : α) ForYou.Scoring.zero <;> cases fi : Arith.fin (rules c.author_id) <;> cases nz : Arith.beq (rules c.author_id) ForYou.Scoring.zero <;>
        simp [b, roundW, sir, enclose, candV, ofC, Bridge.Inputs.enc, Bridge.Inputs.fields, ForYou.Scoring.setBonus, u64,
          g, mem, fi, nz, z, u, k0, k1, h.finite, h.eq, h.lit, h.zero, book_add])
    cs 0 _ ⟨.lit, 0, [], rfl, .inl rfl, by omega⟩
  rw [show ((0 : Nat) : Int) = 0 from rfl, show book rules [] = [] from rfl] at q
  rw [q]
  subst hr
  have wr := wrap_fits .u64 (cs.length : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have k := fits (α := α) .u64 ((cs.length : Int) - w) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  rcases hty with rfl | rfl <;> simp [sir, wr, k]
    <;> rw [List.drop_eq_nil_of_le (by simp), List.append_nil] <;> rfl

end ScoringInputs
