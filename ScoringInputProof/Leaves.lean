import ScoringInputProof.Encode

/-! `snowflake_creation_ms`, `ClassFactors::new` and `class_factors`, run from source. -/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- The value of a parsed `const` whose initialiser is a literal. -/
def constV (fm : FloatModel α) : Bridge.Rs → Val α
  | .const _ (.ty t _) (.int n _) => match Bridge.intTyOf t with | some t => .int t n | none => .none
  | .const _ _ (.flt a b) => .flt (fm.lit a b)
  | _ => .none
sir_eqns constV

/-! ### `snowflake_creation_ms` -/

def snowFn (fm : FloatModel α) : Fn α := callFn { fm, consts :=
  [("FIRST_SNOWFLAKE_ID", constV fm firstSnowflake), ("SNOWFLAKE_TIMESTAMP_SHIFT", constV fm snowflakeShift),
   ("TWEPOCH_MS", constV fm twepoch)] } "Self" snowflakeCreationMs

omit [Arith α] in
theorem fits (t : Bridge.IntTy) (n : Int) (h : t.lo ≤ n ∧ n < t.hi) : (Bridge.mkInt t n : Option (Val α)) = some (.int t n) := by
  unfold Bridge.mkInt; simp [h]

theorem wrap_fits (t : Bridge.IntTy) (n : Int) (h : t.lo ≤ n ∧ n < t.hi) : Bridge.wrap t n = n := by
  unfold Bridge.wrap; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

omit [Arith α] in
theorem snow_eq (fm : FloatModel α) (id : Nat) (h : id < 2 ^ 64) :
    snowFn fm [u64 id] = .ok (optV i64V (ForYou.Scoring.snowflakeMs id), [none]) := by
  have b : id >>> 22 < 2 ^ 42 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have w := wrap_fits .i64 ((id >>> 22 : Nat) : Int) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have k := fits (α := α) .i64 (((id >>> 22 : Nat) : Int) + 1288834974657) (by simp only [Bridge.IntTy.lo, Bridge.IntTy.hi]; omega)
  have n : ¬ (id : Int) < 0 := by omega
  unfold ForYou.Scoring.snowflakeMs
  by_cases c : 362387865600000 ≤ id
  · have c' : (362387865600000 : Int) ≤ id := by omega
    simp [snowFn, sir, enclose, snowflakeCreationMs, firstSnowflake, snowflakeShift, twepoch, u64, c, c', w, k, n, optV, i64V,
      -Int.natCast_shiftRight]
  · have c' : ¬ (362387865600000 : Int) ≤ id := by omega
    simp [snowFn, sir, enclose, snowflakeCreationMs, firstSnowflake, snowflakeShift, twepoch, u64, c, c', optV]

/-! ### `ClassFactors::new` and `class_factors` -/

def factorsFn (fm : FloatModel α) : Fn α := callFn { fm } "ClassFactors" factorsNew

theorem factors_eq (h : Reads fm m) (e d : α) :
    factorsFn fm [.flt e, .flt d] = .ok (optV factorV (Factors.new e d), [none, none]) := by
  unfold Factors.new
  cases a : Arith.fin e <;> cases b : Arith.le ForYou.Scoring.zero e <;> cases c : Arith.fin d <;>
    cases g : Arith.le ForYou.Scoring.zero d <;>
    simp [factorsFn, sir, enclose, factorsNew, h.lit, h.zero, h.finite, h.le, a, b, c, g, optV, factorV]

omit [Arith α] in
theorem named_factors (s : String) (o : Option (Factors α)) : named s (optV factorV o) = optV factorV o := by
  cases o <;> simp [optV, factorV, named]

def classFn (fm : FloatModel α) : Fn α :=
  callFn { fm, fns := [("ClassFactors::new", factorsFn fm)] } "Self" classFactors

theorem class_eq (h : Reads fm m) (e d single : α) :
    classFn fm [.flt e, .flt d, .flt single] =
      .ok (optV factorV (ForYou.Scoring.classFactors e d single), [none, none, none]) := by
  unfold ForYou.Scoring.classFactors
  cases a : Arith.fin e <;> cases b : Arith.le ForYou.Scoring.zero e <;> cases c : Arith.fin d <;>
    cases g : Arith.le ForYou.Scoring.zero d <;>
    simp [classFn, sir, enclose, classFactors, factors_eq h, h.lit, h.zero, h.finite, h.le, a, b, c, g, named_factors]
    <;> simp [optV]

end ScoringInputs
