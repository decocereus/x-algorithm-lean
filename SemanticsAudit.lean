import Bridge.Semantics
import Bridge.SourceFilters
import Bridge.SourceValue
import Bridge.SourceParams

/-!
An independent audit of `Bridge/Semantics.lean`. See `notes/SemanticsAudit.md`.

`eval` is a definition someone wrote, so nothing here proves it equal to Rust.
This file narrows what a reader must trust, in two ways.

1. `eval` once disagreed with Rust on programs its parser accepted. `accepts` now
   refuses them or `eval` is stuck. `hazards` is a second scan for the same syntax,
   written apart from `accepts`, and `embedded_hazards` lists every occurrence in
   the embedded upstream code. A new occurrence breaks the proof. Neither rules
   out a fault that nobody has found.
2. Integer arithmetic, casts, hash maps and sorting are proved equal to
   descriptions that do not mention `eval`: Lean's `BitVec`, a function on keys,
   and the documented contract of `slice::sort_by`.
-/
namespace SemanticsAudit
open Bridge
variable {F : Type}

/-! ## Constructs that `eval` got wrong, or would without `accepts` -/

def note (b : Bool) (s : String) : List String := if b then [s] else []

/-- Names of the parameters whose type satisfies `p`. -/
def paramsWith (p : Rs → Bool) : Rs → List String
  | .cons (.param (.var x) t) r => if p t then x :: paramsWith p r else paramsWith p r
  | .cons (.param (.bindMut x) t) r => if p t then x :: paramsWith p r else paramsWith p r
  | .cons _ r => paramsWith p r
  | _ => []

/-- A `&mut` below the top of a parameter type, as in `Option<&mut T>`. -/
def hiddenMut : Rs → Bool
  | .cons (.param _ (.addrMut t)) r | .cons (.param _ t) r => hasMutRef t || hiddenMut r
  | _ => false

def isVar : Rs → Bool
  | .var _ => true
  | _ => false

def varIn (xs : List String) : Rs → Bool
  | .var x => xs.contains x
  | _ => false

/-- A method that `eval` implements itself. -/
def libName (m : String) : Bool :=
  isMutName m || (libMeths (F := Unit)).any (·.1 == m)

/-- A constructor name without its type. `eval` compares constructors by name and
would tell `Less` from `Ordering::Less`, so it is stuck on such a name. Names in
capitals are constants, which are stuck unless linked. -/
def bareName (p : String) : Bool :=
  p != "None" && p != "Some" && !p.toList.contains ':' && !constName p

/-- Methods whose closure Rust runs later, or as often as it likes. -/
def lazyMeths : List String := ["map", "filter", "filter_map", "sort_by"]

/-- Methods that return a `&mut` into their receiver, or something holding one. -/
def borrowing : List String := ["entry", "get_mut", "split_at_mut"]

/-- Syntax on which `eval` needs a rule in `accepts`, or a reader. `ms` are the
`&mut` parameters in scope and `ps` all parameters. `lz` holds inside a closure
that Rust runs lazily. -/
def hazards (ms ps : List String) (lz : Bool) : Rs → List String
  | .var x => note (ms.contains x) "&mut parameter as a value"
  | .path p => note (bareName p) "bare name"
  -- reading, writing or calling through a variable is fine
  | .deref a | .field a _ | .addr a => if isVar a then [] else hazards ms ps lz a
  | .index a b => (if isVar a then [] else hazards ms ps lz a) ++ hazards ms ps lz b
  | .addrMut a => "&mut outside a call" :: (if isVar a then [] else hazards ms ps lz a)
  | .cons a b | .and a b | .or a b | .bin _ a b | .mtch a b | .letc a b | .assign a b
  | .clos a b | .opAssign _ a b | .range a b | .rep a b | .alt a b => hazards ms ps lz a ++ hazards ms ps lz b
  | .not a | .neg a | .cast a _ | .tryE a | .semi a | .ret a | .tup a | .arr a | .blk a
  | .init _ a | .feature _ _ a | .const _ _ a => hazards ms ps lz a
  | .call f as =>
      note (lz && varIn ps f) "effect in lazy closure" ++
      note (f == .var "Default::default") "Default::default as a value" ++
      hazards ms ps lz f ++ callArgs ms ps lz (isVar f) as
  | .mcall r m _ as =>
      note (borrowing.contains m) "borrowing method" ++
      note (lz && !libName m) "linked method in lazy closure" ++
      (if isVar r then [] else hazards ms ps lz r) ++
      (match m, as with
        | "get", .cons (.path _) .nil => []
        | m, as => callArgs ms ps (lz || lazyMeths.contains m) (m == "append") as)
  | .ite a b c | .arm a b c | .forE a b c =>
      hazards ms ps lz a ++ hazards ms ps lz b ++ hazards ms ps lz c
  | .letS p t i e =>
      note (t == .nil && match i with | .mcall _ m _ _ => m == "collect" | _ => false)
        "collect without a type" ++
      hazards ms ps lz p ++ hazards ms ps lz i ++ hazards ms ps lz e
  | .struct _ a b => hazards ms ps lz a ++
      (if b == .call (.var "Default::default") .nil then [] else hazards ms ps lz b)
  | .fn _ qs _ b => note (hiddenMut qs) "&mut inside a parameter type" ++
      hazards (paramsWith isMutRef qs) (paramsWith (fun _ => true) qs) false b
  | _ => []
where
  /-- Arguments, where `ok` says that a direct `&mut` is written back. -/
  callArgs (ms ps : List String) (lz ok : Bool) : Rs → List String
    | .cons (.addrMut a) t =>
      note (!ok) "&mut outside a call" ++ (if isVar a then [] else hazards ms ps lz a) ++
        callArgs ms ps lz ok t
    | .cons a t => hazards ms ps lz a ++ callArgs ms ps lz ok t
    | _ => []

open Lean Elab Command Term Meta in
/-- Define the list of every embedded item, read from the environment. -/
elab "collect_embedded " trees:ident texts:ident : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`Bridge.Src).isPrefixOf n && env.contains (n ++ `parses) then acc.push n else acc
  let names := names.qsort Name.lt
  let ns ← getCurrNamespace
  let add (n : Name) (α : Expr) (xs : List Expr) := do
    let val ← mkListLit α xs
    addAndCompile <| .defnDecl {
      name := ns ++ n, levelParams := [], type := ← mkAppM ``List #[α]
      value := val, hints := .abbrev, safety := .safe }
  liftTermElabM do
    add trees.getId (← mkAppM ``Prod #[mkConst ``String, mkConst ``Rs])
      (← names.toList.mapM fun n => mkAppM ``Prod.mk
        #[mkStrLit (n.getString!), mkConst n])
    add texts.getId (mkConst ``String) (names.toList.map fun n => mkConst (n ++ `src))

collect_embedded embedded embeddedText

set_option maxRecDepth 100000 in
/-- Every occurrence in the embedded code. Each was read by hand.
* `Default::default()` is only the hasher argument, which `eval` ignores.
* The `&mut` from `entry`, `get_mut` and `split_at_mut` is only dereferenced,
  indexed or called through. It is never stored or passed on.
* The two untyped `collect` calls fill fields declared as `Vec`.
  `vecFields` lists them and `checks/SemanticsAudit.py` compares both declarations
  with upstream.
* The linked methods in lazy closures, `apply` and `combined`, take `&self`. -/
theorem embedded_hazards :
    (embedded.map fun x => (x.1, (hazards [] [] false x.2).eraseDups)).filter (·.2 != []) =
      [("dedupConversationFilter", ["Default::default as a value", "borrowing method"]),
       ("deduplicate", ["Default::default as a value", "borrowing method"]),
       ("filterResultPartition", ["collect without a type"]),
       ("scoresWithAdjustment", ["linked method in lazy closure", "collect without a type"])] := by
  decide +kernel

/-- The type part of every `Type::Name` constructor in an expression or pattern. -/
def owners : Rs → List String
  | .path p => if p.toList.contains ':' then [String.ofList (p.toList.takeWhile (· != ':'))] else []
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b
  | .cast a b | .letc a b | .mtch a b | .assign a b | .opAssign _ a b | .struct _ a b
  | .range a b | .rep a b | .alt a b => owners a ++ owners b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a
  | .semi a | .ret a | .init _ a | .tup a | .arr a | .feature _ _ a | .const _ _ a
  | .fn _ _ _ a => owners a
  | .mcall a _ b c | .ite a b c | .arm a b c | .forE a b c => owners a ++ owners b ++ owners c
  | .letS a _ b c => owners a ++ owners b ++ owners c
  | _ => []

def reviewedOwners : List String := ["Ordering", "Entry", "ServedType", "Action"]

set_option maxRecDepth 100000 in
/-- Constructors are compared by name. So each type must have one name, its
members must be variants and not constants, and its equality must be derived.
The check confirms that no file renames one of these four on import and that
`Action` derives `PartialEq`. `ServedType` is not published. `eval` is stuck on a
name outside `variants`: see `unknown_name`. -/
theorem embedded_owners :
    (embedded.flatMap fun x => owners x.2).eraseDups = reviewedOwners := by decide +kernel

/-- The lexer refuses block comments. It once read `a /* b // */` as `a / *b`. -/
def noBlockComment : List Char → Bool
  | '/' :: '*' :: _ => false
  | _ :: r => noBlockComment r
  | [] => true

def textOk (s : String) : Bool := noBlockComment s.toList

set_option maxRecDepth 100000 in
theorem embedded_text : embeddedText.all textOk = true := by decide +kernel

/-! ## Names -/

/-- `accepts` decides by name which methods write and which run their closure later.
Its two lists are those of the tables that `eval` uses. -/
theorem library_names :
    (libMeths (F := F)).map (·.1) = readNames ∧ (libMutMeths (F := F)).map (·.1) = writeNames ∧
    ∀ m, isMutName m = writeNames.contains m := ⟨rfl, rfl, fun _ => rfl⟩

/-- A name in capitals that is neither linked nor listed in `variants` has no value,
makes no value and matches nothing. -/
theorem unknown_name (G : Ctx F) (p : String) (s : Env F) (hn : p ≠ "None") (hs : p ≠ "Some")
    (hv : isVariant p = false) (hc : assoc p G.consts = .none) :
    eval G (.path p) s = .stuck p ∧ (∀ as v s', eval G (.call (.path p) as) s ≠ .ok v s') ∧
    ∀ v ps, bindPat G.fm s (.path p) v = .none ∧ bindPat G.fm s (.call (.path p) ps) v = .none := by
  refine ⟨by simp [eval, hn, hv, hc], fun as v s' => ?_, fun v ps => by simp [bindPat, hn, hs, hv]⟩
  simp only [eval, hs, hv]
  cases args G as s with
  | ok l t => simp only [Res.bind]; cases vArgs l <;> simp
  | _ => simp [Res.bind]

/-! ## NaN and the author-rank theorems -/

/-- If a number `n` is unordered with `x` and with some `y > x`, the comparator
of `author_pool_counts` is not transitive. `f64` has such an `n`, namely NaN.
This is the negation of `Bridge.Sortable.trans`, so the theorems that assume
`Sortable` say nothing about a model that contains NaN, even for pools without it.
`MachineBridge.lean` proves versions for `f64` that assume an order on one pool. -/
theorem nan_breaks_order (fm : FloatModel F) (x y n : F)
    (h1 : partialCmp fm n x = .none) (h2 : partialCmp fm y n = .none)
    (h3 : partialCmp fm y x = .some .gt) :
    let c := fun a b : Nat × F => (partialCmp fm b.2 a.2).getD .eq
    ¬ ∀ a b d, (c a b != .gt) = true → (c b d != .gt) = true → (c a d != .gt) = true := by
  intro c h
  have := h (0, x) (0, n) (0, y) (by simp [c, h1]) (by simp [c, h2])
  simp [c, h3] at this

/-! ## Integers -/

/-- `t` is the unsigned type of width `w`. -/
def Unsigned (t : IntTy) (w : Nat) : Prop := t ≠ .lit ∧ t.lo = 0 ∧ t.hi = 2 ^ w
/-- `t` is the signed two's complement type of width `w`. -/
def Signed (t : IntTy) (w : Nat) : Prop := t ≠ .lit ∧ 0 < w ∧ t.lo = -2 ^ (w - 1) ∧ t.hi = 2 ^ (w - 1)

theorem unsigned_types : Unsigned .u8 8 ∧ Unsigned .u32 32 ∧ Unsigned .u64 64 ∧
    Unsigned .usize 64 ∧ Unsigned .u128 128 := by
  simp [Unsigned, IntTy.lo, IntTy.hi]
theorem signed_types : Signed .i32 32 ∧ Signed .i64 64 := by
  simp [Signed, IntTy.lo, IntTy.hi]

/-- The panic-or-value outcome of a checked operation. -/
def checked (overflow : Bool) (v : Val F) (s : Env F) : Res F (Val F) :=
  if overflow then .panic else .ok v s

def uV {w : Nat} (t : IntTy) (a : BitVec w) : Val F := .int t a.toNat
def sV {w : Nat} (t : IntTy) (a : BitVec w) : Val F := .int t a.toInt

section
variable {w : Nat} {t : IntTy} (fm : FloatModel F) (a b : BitVec w) (s : Env F)

theorem mkInt_nat {t : IntTy} (h : Unsigned t w) (n : Nat) (s : Env F) :
    orPanic (mkInt t n) s = checked (decide (2 ^ w ≤ n)) (.int t n) s := by
  obtain ⟨-, hl, hh⟩ := h
  have hw : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  simp only [mkInt, hl, hh, ← hw, Int.ofNat_lt]
  by_cases hn : n < 2 ^ w
  · have : ¬ 2 ^ w ≤ n := by omega
    simp [hn, this, orPanic, checked]
  · have : 2 ^ w ≤ n := by omega
    simp [hn, this, orPanic, checked]

theorem arith_unsigned (h : Unsigned t w) :
    arith fm "+" (uV t a) (uV t b) s = checked (a.uaddOverflow b) (uV t (a + b)) s ∧
    arith fm "-" (uV t a) (uV t b) s = checked (a.usubOverflow b) (uV t (a - b)) s ∧
    arith fm "*" (uV t a) (uV t b) s = checked (a.umulOverflow b) (uV t (a * b)) s ∧
    arith fm "/" (uV t a) (uV t b) s = checked (b == 0#w) (uV t (a / b)) s ∧
    arith fm "%" (uV t a) (uV t b) s = checked (b == 0#w) (uV t (a % b)) s ∧
    arith fm "<" (uV t a) (uV t b) s = .ok (.bool (a.ult b)) s ∧
    arith fm "<=" (uV t a) (uV t b) s = .ok (.bool (a.ule b)) s := by
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [arith, uV, unify, ite_true, ← Int.natCast_add, mkInt_nat h, BitVec.uaddOverflow]
    by_cases ho : 2 ^ w ≤ a.toNat + b.toNat
    · simp [checked, ho]
    · rw [BitVec.toNat_add_of_not_uaddOverflow (by simpa [BitVec.uaddOverflow] using ho)]
  · by_cases ho : a.toNat < b.toNat
    · have hn : ¬ b.toNat ≤ a.toNat := by omega
      simp [arith, uV, unify, mkInt, h.2.1, hn, orPanic, checked, BitVec.usubOverflow, ho]
    · have e : (a.toNat : Int) - b.toNat = ((a.toNat - b.toNat : Nat) : Int) := by omega
      have : ¬ 2 ^ w ≤ a.toNat - b.toNat := by omega
      simp only [arith, uV, unify, ite_true, e]
      rw [BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using ho)]
      simp [mkInt_nat h, checked, BitVec.usubOverflow, ho, this]
  · simp only [arith, uV, unify, ite_true, ← Int.natCast_mul, mkInt_nat h, BitVec.umulOverflow]
    by_cases ho : 2 ^ w ≤ a.toNat * b.toNat
    · simp [checked, ho]
    · rw [BitVec.toNat_mul_of_not_umulOverflow (by simpa [BitVec.umulOverflow] using ho)]
      simp [checked, ho]
  · by_cases h0 : b = 0#w
    · subst h0; simp [arith, uV, unify, checked]
    · have hb0 : b.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have : ¬ 2 ^ w ≤ a.toNat / b.toNat := by
        have := Nat.div_le_self a.toNat b.toNat; omega
      have e : Int.tdiv a.toNat b.toNat = ((a.toNat / b.toNat : Nat) : Int) := rfl
      simp only [arith, uV, unify, ite_true, e, mkInt_nat h]
      simp [checked, h0, hb0, this]
  · by_cases h0 : b = 0#w
    · subst h0; simp [arith, uV, unify, checked]
    · have hb0 : b.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have : ¬ 2 ^ w ≤ a.toNat % b.toNat := by
        have := Nat.mod_le a.toNat b.toNat; omega
      have e : Int.tmod a.toNat b.toNat = ((a.toNat % b.toNat : Nat) : Int) := rfl
      simp only [arith, uV, unify, ite_true, e, mkInt_nat h]
      simp [checked, h0, hb0, this]
  · simp [arith, uV, unify, BitVec.ult]
  · simp [arith, uV, unify, BitVec.ule]

theorem mkInt_signed {t : IntTy} (h : Signed t w) (n : Int) (s : Env F) :
    orPanic (mkInt t n) s = checked (decide (2 ^ (w - 1) ≤ n) || decide (n < -2 ^ (w - 1)))
      (.int t n) s := by
  obtain ⟨-, -, hl, hh⟩ := h
  simp only [mkInt, hl, hh]
  by_cases h1 : 2 ^ (w - 1) ≤ n <;> by_cases h2 : n < -2 ^ (w - 1) <;>
    simp [h1, h2, orPanic, checked, Int.not_lt.mpr, Int.not_le.mpr, Int.not_le.mp, Int.not_lt.mp]

theorem arith_signed (h : Signed t w) :
    arith fm "+" (sV t a) (sV t b) s = checked (a.saddOverflow b) (sV t (a + b)) s ∧
    arith fm "-" (sV t a) (sV t b) s = checked (a.ssubOverflow b) (sV t (a - b)) s ∧
    arith fm "*" (sV t a) (sV t b) s = checked (a.smulOverflow b) (sV t (a * b)) s ∧
    arith fm "<" (sV t a) (sV t b) s = .ok (.bool (a.slt b)) s ∧
    arith fm "<=" (sV t a) (sV t b) s = .ok (.bool (a.sle b)) s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := mkInt_signed h (a.toInt + b.toInt) s
    simp only [arith, sV, unify, ite_true, String.reduceEq, ite_false, e, BitVec.saddOverflow]
    by_cases ho : a.saddOverflow b
    · simp only [BitVec.saddOverflow] at ho; simp [checked, ho]
    · rw [BitVec.toInt_add_of_not_saddOverflow ho]
  · have e := mkInt_signed h (a.toInt - b.toInt) s
    simp only [arith, sV, unify, ite_true, String.reduceEq, ite_false, e, BitVec.ssubOverflow]
    by_cases ho : a.ssubOverflow b
    · simp only [BitVec.ssubOverflow] at ho; simp [checked, ho]
    · rw [BitVec.toInt_sub_of_not_ssubOverflow ho]
  · have e := mkInt_signed h (a.toInt * b.toInt) s
    simp only [arith, sV, unify, ite_true, String.reduceEq, ite_false, e, BitVec.smulOverflow]
    by_cases ho : a.smulOverflow b
    · simp only [BitVec.smulOverflow] at ho; simp [checked, ho]
    · rw [BitVec.toInt_mul_of_not_smulOverflow ho]
  · simp [arith, sV, unify, BitVec.slt]
  · simp [arith, sV, unify, BitVec.sle]
end

/-- `x as T` keeps the low bits of `x`. -/
theorem wrap_unsigned {t : IntTy} {w : Nat} (h : Unsigned t w) (n : Int) :
    wrap t n = (BitVec.ofInt w n).toNat := by
  obtain ⟨-, hl, hh⟩ := h
  have : (0 : Int) < 2 ^ w := Int.pow_pos (by omega)
  have := Int.emod_nonneg n (b := 2 ^ w) (by omega)
  simp [wrap, hl, hh, BitVec.toNat_ofInt]; omega

theorem wrap_signed {t : IntTy} {w : Nat} (h : Signed t w) (n : Int) :
    wrap t n = (BitVec.ofInt w n).toInt := by
  obtain ⟨-, h0, hl, hh⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by omega)
  have e : ((2 ^ (k + 1) : Nat) : Int) = 2 * 2 ^ k := by simp [Int.pow_succ]; omega
  simp only [wrap, hl, hh, BitVec.toInt_ofInt, Int.bmod_def, e, Nat.add_sub_cancel]
  generalize (2 : Int) ^ k = p at *
  have h1 : p - -p = 2 * p := by omega
  have h2 : (2 * p + 1) / 2 = p := by omega
  rw [h1, h2]
  have h3 := Int.emod_nonneg n (b := 2 * p) (by omega)
  have h4 := Int.emod_lt_of_pos n (b := 2 * p) (by omega)
  have h5 : (n - -p) % (2 * p) = (n % (2 * p) + p) % (2 * p) := by
    rw [Int.emod_add_emod, Int.sub_neg]
  rw [h5]
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-! ## Sorting -/

/-- When `sort_by` returns, the comparator was a total order on the elements,
and the result is a stable sort: a permutation, in order, in which any sublist
already in order keeps its order. -/
theorem sortV_contract (c : Val F → Val F → Option Ordering) (l r : List (Val F))
    (h : sortV c l = .some r) :
    r.Perm l ∧ r.Pairwise (fun a b => c a b ≠ .some .gt) ∧
    ∀ k : List (Val F), k.Sublist l → k.Pairwise (fun a b => c a b ≠ .some .gt) →
      k.Sublist r := by
  simp only [sortV] at h
  split at h
  case isFalse => cases h
  case isTrue ht =>
  cases h
  let le := fun a b => c a b != .some .gt
  simp only [totalOn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  obtain ⟨h1, h2⟩ := ht
  let le' := fun a b : {x // x ∈ l} => le a.1 b.1
  have trans : ∀ a b d, le' a b → le' b d → le' a d := fun a b d hab hbd => by
    have := h2 a.1 a.2 b.1 b.2 d.1 d.2
    simp only [le', le, bne_iff_ne] at hab hbd ⊢
    rcases this with h | h
    · simp [hab, hbd] at h
    · simpa using h
  have total : ∀ a b, (le' a b || le' b a) = true := fun a b => by
    obtain ⟨hs, hsw⟩ := h1 a.1 a.2 b.1 b.2
    simp only [le', le, hsw]
    cases ho : c a.1 b.1 with
    | none => simp [ho] at hs
    | some o => cases o <;> simp [Ordering.swap]
  have e : (l.attach.mergeSort le').map (·.1) = l.mergeSort le := by
    rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl)]; simp
  refine ⟨List.mergeSort_perm .., ?_, ?_⟩
  · show (l.mergeSort le).Pairwise _
    rw [← e, List.pairwise_map]
    exact (List.pairwise_mergeSort trans total _).imp fun h => by simpa [le', le] using h
  · intro k hk hp
    show k.Sublist (l.mergeSort le)
    obtain ⟨k', hk', rfl⟩ : ∃ k' : List {x // x ∈ l}, k'.Sublist l.attach ∧ k'.map (·.1) = k := by
      have : k.Sublist (l.attach.map (·.1)) := by simpa using hk
      obtain ⟨k', h1, h2⟩ := List.sublist_map_iff.mp this
      exact ⟨k', h1, h2.symm⟩
    rw [← e]
    refine (List.sublist_mergeSort trans total ?_ hk').map _
    rw [List.pairwise_map] at hp
    exact hp.imp fun h => by simpa [le', le] using h

/-! ## Hash maps -/

/-- What a lookup of the `u64` key `k` returns. -/
def look (fm : FloatModel F) (es : List (Val F × Val F)) (k : Nat) : Option (Val F) :=
  lookupKey fm (.int .u64 k) es

theorem eqTrue_key (fm : FloatModel F) (a b : Nat) :
    eqTrue fm (.int .u64 a) (.int .u64 b) = decide (a = b) := by
  simp only [eqTrue, valEq, unify, ite_true, Option.map_some]
  by_cases h : a = b
  · simp [h]
  · have : ¬ (a : Int) = b := by omega
    simp [h, this]

/-- Maps with `u64` keys. -/
def Keyed (es : List (Val F × Val F)) : Prop := ∀ e ∈ es, ∃ n : Nat, e.1 = .int .u64 n

theorem look_setKey (fm : FloatModel F) (k : Nat) (v : Val F) (es : List (Val F × Val F))
    (hk : Keyed es) : match setKey fm (.int .u64 k) v es with
      | .none => look fm es k = .none
      | .some es' => (look fm es k).isSome ∧ Keyed es' ∧
          ∀ j, look fm es' j = if j = k then .some v else look fm es j := by
  induction es with
  | nil => simp [setKey, look, lookupKey]
  | cons e es ih =>
    obtain ⟨x, u⟩ := e
    obtain ⟨n, hn⟩ := hk (x, u) (by simp)
    simp only at hn; subst hn
    have ht : Keyed es := fun e he => hk e (by simp [he])
    have ih := ih ht
    simp only [setKey, eqTrue_key]
    by_cases h : n = k
    · subst h
      simp only [decide_true, ite_true]
      refine ⟨by simp [look, lookupKey, eqTrue_key], ?_, fun j => ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨_, rfl⟩
        · exact ht e he
      · by_cases hj : j = n
        · subst hj; simp [look, lookupKey, eqTrue_key]
        · have : ¬ n = j := fun h => hj h.symm
          simp [look, lookupKey, eqTrue_key, hj, this]
    · simp only [h, decide_false]
      cases hs : setKey fm (.int .u64 k) v es with
      | none => rw [hs] at ih; simpa [look, lookupKey, eqTrue_key, h] using ih
      | some es' =>
        rw [hs] at ih
        obtain ⟨i1, i2, i3⟩ := ih
        refine ⟨by simpa [look, lookupKey, eqTrue_key, h] using i1, ?_, fun j => ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨_, rfl⟩
          · exact i2 e he
        · have := i3 j
          simp only [look, lookupKey, eqTrue_key] at this ⊢
          by_cases hj : n = j
          · subst hj; simp [h]
          · simp [hj, this]

theorem look_append (fm : FloatModel F) (k j : Nat) (v : Val F) (es : List (Val F × Val F))
    (hk : Keyed es) (hn : look fm es k = .none) :
    look fm (es ++ [(.int .u64 k, v)]) j = if j = k then .some v else look fm es j := by
  induction es with
  | nil =>
    by_cases h : j = k
    · subst h; simp [look, lookupKey, eqTrue_key]
    · have : ¬ k = j := fun e => h e.symm
      simp [look, lookupKey, eqTrue_key, h, this]
  | cons e es ih =>
    obtain ⟨x, u⟩ := e
    obtain ⟨n, hn'⟩ := hk (x, u) (by simp)
    simp only at hn'; subst hn'
    simp only [look, List.cons_append, lookupKey, eqTrue_key] at hn ih ⊢
    by_cases h : n = k
    · simp [h] at hn
    · simp only [h, decide_false] at hn
      have := ih (fun e he => hk e (by simp [he])) hn
      by_cases hj : n = j
      · subst hj; simp [h]
      · simpa [hj] using this

/-- `HashMap::insert` returns the old value and updates the map at one key. -/
theorem insert_contract (fm : FloatModel F) (pl : Option (Place F)) (k : Nat) (v : Val F)
    (es : List (Val F × Val F)) (s : Env F) (hk : Keyed es) :
    ∃ es', MM.insert fm pl (.map es) [.val (.int .u64 k), .val v] s =
        .ok (.map es', match look fm es k with | .some u => .some u | .none => .none) s ∧
      ∀ j, look fm es' j = if j = k then .some v else look fm es j := by
  have h := look_setKey fm k v es hk
  cases hs : setKey fm (.int .u64 k) v es with
  | none =>
    rw [hs] at h
    have h' := h
    simp only [look] at h'
    exact ⟨_, by simp only [MM.insert, hs, h, h'],
      fun j => look_append fm k j v es hk h⟩
  | some es' =>
    rw [hs] at h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h.1
    refine ⟨es', ?_, h.2.2⟩
    have hu' := hu
    simp only [look] at hu'
    simp only [MM.insert, hs, hu, hu']

end SemanticsAudit
