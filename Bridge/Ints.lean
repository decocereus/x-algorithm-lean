import Bridge.Filters

/-! Checked machine arithmetic on unsigned values, and `for` loops. -/
namespace Bridge
variable {F : Type}

/-- A `for` loop without early exit is a fold over the loop state. -/
theorem forLoop_inv {α σ} (f : Val F → Env F → Res F (Val F)) (e : α → Val F) (st : σ → Env F)
    (step : σ → α → σ) (Inv : σ → List α → Prop)
    (h : ∀ t a l, Inv t (a :: l) → f (e a) (st t) = .ok .unit (st (step t a)) ∧ Inv (step t a) l)
    (l : List α) (t : σ) (hi : Inv t l) :
    forLoop f (l.map e) (st t) = .ok .unit (st (l.foldl step t)) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have ⟨h1, h2⟩ := h t a l hi
    simp only [List.map_cons, forLoop, h1, List.foldl_cons]
    exact ih _ h2

theorem hi_usize : IntTy.usize.hi = ((2 ^ 64 : Nat) : Int) := by simp [IntTy.hi]
theorem hi_u128 : IntTy.u128.hi = ((2 ^ 128 : Nat) : Int) := by simp [IntTy.hi]

theorem mkInt_nat (t : IntTy) (n k : Nat) (lo : t.lo = 0) (hi : t.hi = (k : Int))
    (h : n < k) :
    (mkInt t n : Option (Val F)) = .some (.int t n) := by
  exact ite_eq_left (by rw [lo, hi]; omega)

theorem wrap_nat (t : IntTy) (n k : Nat) (lo : t.lo = 0) (hi : t.hi = (k : Int))
    (h : n < k) :
    wrap t n = n := by
  rw [wrap, lo, hi, Int.sub_zero, Int.sub_zero, Int.add_zero]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr h)

/-! Generic in the type, so that no proof computes with `2 ^ 64`. -/
theorem arith_add (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "+" (.int t x) (.int t y) s = orPanic (mkInt t (x + y)) s := by simp [arith, unify]
theorem arith_sub (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "-" (.int t x) (.int t y) s = orPanic (mkInt t (x - y)) s := by simp [arith, unify]
theorem arith_mul (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "*" (.int t x) (.int t y) s = orPanic (mkInt t (x * y)) s := by simp [arith, unify]
theorem arith_div (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) (h : y ≠ 0) :
    arith fm "/" (.int t x) (.int t y) s = orPanic (mkInt t (x.tdiv y)) s := by
  simp [arith, unify, h]
theorem arith_mod (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) (h : y ≠ 0) :
    arith fm "%" (.int t x) (.int t y) s = orPanic (mkInt t (x.tmod y)) s := by
  simp [arith, unify, h]
theorem arith_add_lit (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "+" (.int .lit x) (.int t y) s = orPanic (mkInt t (x + y)) s := by
  cases t <;> simp [arith, unify]
theorem arith_lit_add (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "+" (.int t x) (.int .lit y) s = orPanic (mkInt t (x + y)) s := by
  cases t <;> simp [arith, unify]
theorem arith_lit_sub (fm : FloatModel F) (s : Env F) (t : IntTy) (x y : Int) :
    arith fm "-" (.int t x) (.int .lit y) s = orPanic (mkInt t (x - y)) s := by
  cases t <;> simp [arith, unify]

theorem arithL_eq (fm : FloatModel F) (op : String) (s : Env F) (t u : IntTy) (x y : Int)
    (h : t ≠ .lit ∨ u ≠ .lit) (hy : y ≠ -1) :
    arithL fm op (.int t x) (.int u y) s = arith fm op (.int t x) (.int u y) s := by
  cases t <;> cases u <;> simp_all [arithL]

/-- The same for the operands below, which are never negative. -/
theorem arithL_nat (fm : FloatModel F) (op : String) (s : Env F) (t u : IntTy) (x : Int) (y : Nat)
    (h : t ≠ .lit ∨ u ≠ .lit) :
    arithL fm op (.int t x) (.int u y) s = arith fm op (.int t x) (.int u y) s :=
  arithL_eq fm op s t u x y h (by omega)

theorem add_usz (fm : FloatModel F) (s : Env F) (a b : Nat) (h : a + b < 2 ^ 64) :
    arithL fm "+" (usz a) (usz b) s = .ok (usz (a + b)) s := by
  have := mkInt_nat (F := F) .usize (a + b) (2 ^ 64) rfl hi_usize h
  rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp), arith_add, ← Int.natCast_add, this]; rfl

theorem sub_usz (fm : FloatModel F) (s : Env F) (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    arithL fm "-" (usz a) (usz b) s = .ok (usz (a - b)) s := by
  have := mkInt_nat (F := F) .usize (a - b) (2 ^ 64) rfl hi_usize
    (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)
  rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp), arith_sub, ← Int.natCast_sub h, this]; rfl

theorem succ_usz (fm : FloatModel F) (s : Env F) (a : Nat) (h : a + 1 < 2 ^ 64) :
    arithL fm "+" (usz a) (.int .lit 1) s = .ok (usz (a + 1)) s := by
  have := mkInt_nat (F := F) .usize (a + 1) (2 ^ 64) rfl hi_usize h
  rw [usz, arithL_eq _ _ _ _ _ _ _ (by simp) (by omega), arith_lit_add, ← Int.natCast_one, ← Int.natCast_add, this]; rfl

theorem pred_usz (fm : FloatModel F) (s : Env F) (a : Nat) (h : a + 1 < 2 ^ 64) :
    arithL fm "-" (usz (a + 1)) (.int .lit 1) s = .ok (usz a) s := by
  have := mkInt_nat (F := F) .usize a (2 ^ 64) rfl hi_usize (Nat.lt_of_succ_lt h)
  rw [usz, arithL_eq _ _ _ _ _ _ _ (by simp) (by omega), arith_lit_sub, Int.natCast_add, Int.natCast_one, Int.add_sub_cancel, this]; rfl

theorem sumInts_usz (fm : FloatModel F) (s : Env F) (ds : List Nat) (a : Nat)
    (h : a + ds.sum < 2 ^ 64) :
    sumInts fm s (usz a) (ds.map usz) = .ok (usz (a + ds.sum)) s := by
  induction ds generalizing a with
  | nil => simp [sumInts]
  | cons d ds ih =>
    rw [List.sum_cons] at h
    simp only [List.map_cons, sumInts, add_usz fm s a d (Nat.lt_of_le_of_lt (by omega) h), bind_ok]
    rw [ih _ (by rw [Nat.add_assoc]; exact h), List.sum_cons, Nat.add_assoc]

/-- `let total: usize = counts.iter().sum()` -/
theorem sum_usz (fm : FloatModel F) (s : Env F) (ds : List Nat) (h : ds.sum < 2 ^ 64) :
    ∃ v, sumV fm (ds.map usz) s = .ok v s ∧ coerce (.ty "usize" .nil) v = usz ds.sum := by
  cases ds with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons d ds =>
    refine ⟨usz (d + ds.sum), ?_, by simp [usz, coerce]⟩
    rw [List.sum_cons] at h
    have hm := mkInt_nat (F := F) .usize d (2 ^ 64) rfl hi_usize (Nat.lt_of_le_of_lt (by omega) h)
    have : arithL fm "+" (.int .lit 0) (usz d) s = .ok (usz d) s := by
      rw [usz, arithL_nat _ _ _ _ _ _ _ (by simp), arith_add_lit, Int.zero_add, hm]; rfl
    change sumInts fm s (.int .lit 0) (usz d :: ds.map usz) = _
    rw [sumInts, this, bind_ok, sumInts_usz fm s ds d h]

def u128V (n : Nat) : Val F := .int .u128 n
@[rust] theorem rd_usz (fm : FloatModel F) (s : Env F) (n : Nat) :
    rd fm s (usz n) = .some (usz n) := rfl
@[rust] theorem rd_u128 (fm : FloatModel F) (s : Env F) (n : Nat) :
    rd fm s (u128V n) = .some (u128V n) := rfl
@[rust] theorem coerce_usz (n : Nat) :
    coerce (.ty "usize" .nil) (usz n : Val F) = usz n := by simp [usz, coerce]
@[rust] theorem lit_usz (n : Nat) :
    (Val.int .usize (n : Int) : Val F) = usz n := rfl
@[rust] theorem lit_usz0 : (Val.int .usize 0 : Val F) = usz 0 := rfl
@[rust] theorem eq_usz (fm : FloatModel F) (a b : Nat) :
    valEq fm (usz a) (usz b) = .some (decide (a = b)) := by
  simp [usz, valEq, unify, Int.natCast_inj]
@[rust] theorem eq_usz_lit0 (fm : FloatModel F) (a : Nat) :
    valEq fm (usz a) (.int .lit 0) = .some (decide (a = 0)) := by simp [usz, valEq, unify]
@[rust] theorem le_usz (fm : FloatModel F) (s : Env F) (a b : Nat) :
    arithL fm "<=" (usz a) (usz b) s = .ok (.bool (decide (a ≤ b))) s := by
  rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp)]; simp [arith, unify]
@[rust] theorem lt_usz (fm : FloatModel F) (s : Env F) (a b : Nat) :
    arithL fm "<" (usz a) (usz b) s = .ok (.bool (decide (a < b))) s := by
  rw [usz, usz, arithL_nat _ _ _ _ _ _ _ (by simp)]; simp [arith, unify]

@[rust] theorem place_usz (l n : Nat) : varPlace l (usz n : Val F) = (l, []) := rfl
@[rust] theorem place_u128 (l n : Nat) : varPlace l (u128V n : Val F) = (l, []) := rfl
@[rust] theorem idx_usz (n : Nat) : idxOf (usz n : Val F) = .some n := rfl
theorem compare_nat (a b : Nat) : compare (a : Int) (b : Int) = compare a b := by
  simp only [compare, compareOfLessAndEq, Int.ofNat_lt, Int.natCast_inj]
@[rust] theorem cmp_usz (fm : FloatModel F) (s : Env F) (a b : Nat) :
    M.cmp fm (usz a) [.val (usz b)] s = .ok (ordV (compare a b)) s := by
  rw [usz, usz, M.cmp, compare_nat]
@[rust] theorem cmp_u128 (fm : FloatModel F) (s : Env F) (a b : Nat) :
    M.cmp fm (u128V a) [.val (u128V b)] s = .ok (ordV (compare a b)) s := by
  rw [u128V, u128V, M.cmp, compare_nat]

theorem cast_u128 (fm : FloatModel F) (n : Nat) (h : n < 2 ^ 64) :
    castV fm "u128" (usz n) = .some (u128V n) := by
  have := wrap_nat .u128 n (2 ^ 128) rfl hi_u128
    (Nat.lt_trans h (Nat.pow_lt_pow_right (by omega) (by omega)))
  simp [castV, usz, intTyOf, this, u128V]
theorem cast_usz (fm : FloatModel F) (n : Nat) (h : n < 2 ^ 64) :
    castV fm "usize" (u128V n) = .some (usz n) := by
  have := wrap_nat .usize n (2 ^ 64) rfl hi_usize h
  simp [castV, usz, intTyOf, this, u128V]
theorem mul_u128 (fm : FloatModel F) (s : Env F) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    arithL fm "*" (u128V a) (u128V b) s = .ok (u128V (a * b)) s := by
  have h : a * b < 2 ^ 128 := by
    calc a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  have := mkInt_nat (F := F) .u128 (a * b) (2 ^ 128) rfl hi_u128 h
  rw [u128V, u128V, arithL_nat _ _ _ _ _ _ _ (by simp), arith_mul, ← Int.natCast_mul, this]; rfl
theorem div_u128 (fm : FloatModel F) (s : Env F) (a b : Nat) (ha : a < 2 ^ 128) (hb : 0 < b) :
    arithL fm "/" (u128V a) (u128V b) s = .ok (u128V (a / b)) s := by
  have := mkInt_nat (F := F) .u128 (a / b) (2 ^ 128) rfl hi_u128
    (Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha)
  rw [u128V, u128V, arithL_nat _ _ _ _ _ _ _ (by simp), arith_div _ _ _ _ _ (by omega), ← Int.ofNat_tdiv, this]; rfl
theorem mod_u128 (fm : FloatModel F) (s : Env F) (a b : Nat) (ha : a < 2 ^ 128) (hb : 0 < b) :
    arithL fm "%" (u128V a) (u128V b) s = .ok (u128V (a % b)) s := by
  have := mkInt_nat (F := F) .u128 (a % b) (2 ^ 128) rfl hi_u128
    (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)
  rw [u128V, u128V, arithL_nat _ _ _ _ _ _ _ (by simp), arith_mod _ _ _ _ _ (by omega), ← Int.ofNat_tmod, this]; rfl

end Bridge
