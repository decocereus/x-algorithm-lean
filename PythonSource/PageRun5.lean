import PythonSource.PageTools

/-! `page_serve_weighted_score`: the optional discount and the result. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

/-- Statements from number `i` on. -/
def rest (i : Nat) : Py := (body.toList.drop i).foldr .cons .nil

/-- `jnp.where(a, b, d)` once its arguments are known. -/
theorem where_call (N K : Nat) (hN : K + 15 ≤ N) (env : Env) (kj : get "jnp" env = none) (a b d) (x y z r : Val)
    (ha : ∀ n, 10 ≤ n → eval (ctx c.L) n env a = .ok x) (hb : ∀ n, 10 ≤ n → eval (ctx c.L) n env b = .ok y)
    (hd : ∀ n, K ≤ n → eval (ctx c.L) n env d = .ok z) (hw : where3 x y z = .ok r)
    (pa : ∀ x v, a ≠ .kwarg x v) (pb : ∀ x v, b ≠ .kwarg x v) (pd : ∀ x v, d ≠ .kwarg x v) :
    eval (ctx c.L) N env (.call (.attr (.name "jnp") "where") (.cons a (.cons b (.cons d .nil)))) = .ok r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 15 ≤ N by omega)
  have f : eval (ctx c.L) (n+14) env (.attr (.name "jnp") "where") = .ok (.lib ["where", "numpy", "jax"]) := by run_page [kj]
  rw [eval_call, f, ok_bind, args_pos _ _ _ _ _ pa, ha _ (by omega), ok_bind, args_pos _ _ _ _ _ pb, hb _ (by omega), ok_bind,
    args_pos _ _ _ _ _ pd, hd _ (by omega), ok_bind]
  exact hw
/-- `x is not None` for an optional argument. -/
theorem given_test (N : Nat) (hN : 5 ≤ N) (env : Env) (x v) (k : get x env = some (optV c.B v)) :
    eval (ctx c.L) N env (.cmp "is not" (.name x) .none) = .ok (.e (.b v.isSome)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [eval_cmp, eval_name, k, look_opt, ok_bind, eval_none, ok_bind, cmp_is_not]
  cases v <;> rfl
theorem s30 (_ : InRange c) : exec (ctx c.L) (m+120) (env30 c) (rest 30) = exec (ctx c.L) (m+119) (env31 c) (rest 31) := by
  rw [show rest 30 = .cons (reduced% (body.toList.getD 30 .nil)) (rest 31) from rfl]
  have k__row_or_default : get "_row_or_default" (env30 c) = none := rfl
  have k_jnp : get "jnp" (env30 c) = none := rfl
  have k_not_dwelled_linear_weight : get "not_dwelled_linear_weight" (env30 c) = some (optV c.B c.linear) := rfl
  have k_not_dwelled_p : get "not_dwelled_p" (env30 c) = some (mq c fun i j => (P i j).notDwelled) := rfl
  have k_skip : get "skip" (env30 c) = some (mq c fun i j => skip0 c.L.rpow (P i j) (O i)) := rfl
  have k_use_mult : get "use_mult" (env30 c) = some (par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) := rfl
  have result : ∀ v, c.linear = v → env31 c = match v with
      | none => env30 c
      | some _ => ("skip", mq c fun i j => skip c.L.rpow (P i j) (O i)) :: ("lam", par c.B (rowP c.linear 0)) :: env30 c := by
    intro v hv; subst hv; rfl
  generalize env30 c = e at *
  cases hl : c.linear with
  | none =>
    have := result _ hl
    rw [this]
    rw [exec_cons, stmt_ifs, given_test c _ (by omega) e _ _ k_not_dwelled_linear_weight, ok_bind, hl]
    rw [show truth (.e (.b (none : Option (Nat → Option Rat)).isSome)) = .ok false from rfl, ok_bind, ite_eq_right (by decide), exec_nil,
      ok_bind, next_go]
  | some v =>
    have := result _ hl
    rw [this]
    have q : mat c.B c.K (M3 E.sel ((Par.map2 E.gt (rowP c.mult 0) (.of (.q (1/2)))).map2 E.and ((rowP c.linear 0).map2 E.gt (.of (.q 0)))).m
        (M2 E.sub (cst (.q 1)) (M2 E.mul (rowP c.linear 0).m fun i j => .q (P i j).notDwelled))
        fun i j => .q (skip0 c.L.rpow (P i j) (O i))) = mq c fun i j => skip c.L.rpow (P i j) (O i) := by
      refine mat_ext fun i j _ _ => ?_
      simp only [M1, M2, M3, cst, Par.m, Par.map2, Par.of, rowP_f, sub_q, mul_q, gt_q, and_b, sel_b, ite_q, E.q.injEq]
      rfl
    generalize rest 31 = r
    rw [exec_cons, stmt_ifs, given_test c _ (by omega) e _ _ k_not_dwelled_linear_weight, ok_bind]
    have t1 : truth (.e (.b c.linear.isSome)) = .ok true := by rw [hl]; rfl
    rw [t1, ok_bind, ite_eq_left rfl, exec_cons, stmt_name]
    have e1 : eval (ctx c.L) (m+116) e (.call (.name "_row_or_default") (.cons (.name "not_dwelled_linear_weight") (.cons (.flt 0 1) .nil))) =
        .ok (par c.B (rowP c.linear 0)) := by run_page [k__row_or_default, k_not_dwelled_linear_weight]
    rw [e1]
    rw [ok_bind, store_name, ite_eq_left (st_par ..), ok_bind, ok_bind, next_go]
    have e2 (N) (hN : 10 ≤ N) (e' : Env) (h1 : get "use_mult" e' = get "use_mult" e) (h2 : get "lam" e' = some (par c.B (rowP c.linear 0))) :
        eval (ctx c.L) N e' (.bin "&" (.name "use_mult") (.cmp ">" (.name "lam") (.flt 0 1))) =
        .ok (par c.B (((rowP c.mult 0).map2 E.gt (.of (.q (1/2)))).map2 E.and ((rowP c.linear 0).map2 E.gt (.of (.q 0))))) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
      run_page [h1, h2, k_use_mult]
    have e3 (N) (hN : 10 ≤ N) (e' : Env) (h1 : get "not_dwelled_p" e' = get "not_dwelled_p" e) (h2 : get "lam" e' = some (par c.B (rowP c.linear 0))) :
        eval (ctx c.L) N e' (.bin "-" (.flt 10 1) (.bin "*" (.name "lam") (.name "not_dwelled_p"))) =
        .ok (mat c.B c.K (M2 E.sub (cst (.q 1)) (M2 E.mul (rowP c.linear 0).m fun i j => .q (P i j).notDwelled))) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
      run_page [h1, h2, k_not_dwelled_p]
    rw [exec_cons, stmt_name, where_call c _ 10 (by omega) (("lam", par c.B (rowP c.linear 0)) :: e) k_jnp _ _ _ _ _ _ _
      (fun n h => e2 n h _ rfl rfl) (fun n h => e3 n h _ rfl rfl)
      (fun n h => show eval _ n _ (.name "skip") = _ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [eval_name, show get "skip" (("lam", par c.B (rowP c.linear 0)) :: e) = _ from k_skip]; rfl)
      (w_pmm ..) nofun nofun nofun, q]
    rw [ok_bind, store_name, ite_eq_left (show storable (mq c _) = true from rfl), ok_bind, ok_bind, next_go, exec_nil, ok_bind, next_go]

theorem addPositive_f (i) : (addPositiveP c).f i = .q (addPositive (W i)) := by
  simp only [addPositiveP, Par.map2, Par.of, rowP_f, add_q, max_q]; rfl
theorem positive_f (i) : (positiveP c).f i = .q (positiveSum (W i) (O i)) := by
  simp only [positiveP, mulPositiveP, Par.map3, Par.map2, Par.of, rowP_f, addPositive_f, add_q, sub_q, max_q, gt_q, sel_b, ite_q]
  rfl
theorem negative_f (i) : (negativeP c).f i = .q (negativeSum (W i) (O i)) := by
  simp only [negativeP, mulNegativeP, addNegativeP, Par.map3, Par.map2, Par.map1, Par.of, rowP_f, add_q, neg_q, min_q, gt_q, sel_b, ite_q]
  rfl
theorem total_f (i) : (totalP c).f i = .q (positiveSum (W i) (O i) + negativeSum (W i) (O i)) := by
  simp only [totalP, Par.map2, positive_f, negative_f, add_q]
/-- Division by a zero total happens only in the branch that is not selected. -/
theorem squash_eq (t n r o : Rat) : E.sel (E.eq (.q t) (.q 0)) (E.max (.q r) (.q 0)) (E.sel (E.lt (.q r) (.q 0))
    (E.mul (E.div (E.add (.q r) (.q n)) (.q t)) (.q o)) (E.add (.q r) (.q o))) = .q (squash o n t r) := by
  unfold squash
  by_cases h : t = 0
  · simp only [eq_q, h, decide_true, sel_b, ite_true, max_q]
  · by_cases k : r < 0 <;>
      simp only [eq_q, lt_q, h, k, decide_true, decide_false, sel_b, ite_true, ite_false, Bool.false_eq_true, add_q, div_q, mul_q]

theorem s50 (_ : InRange c) : exec (ctx c.L) (m+100) (env50 c) (rest 50) =
    .ok (.ret (mq c fun i j => score c.L.rpow (W i) (P i j) (O i) c.offset)) := by
  rw [show rest 50 = reduced% (rest 50) from rfl]
  have k_cfg : get "cfg" (env50 c) = some (config c.w c.offset) := (show get "cfg" (env50 c) = get "cfg" (env31 c) from rfl).trans <| (get_31 c "cfg" (by decide) (by decide)).trans rfl
  have k_jnp : get "jnp" (env50 c) = none := (show get "jnp" (env50 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_negative_sum : get "negative_sum" (env50 c) = some (par c.B (negativeP c)) := rfl
  have k_raw : get "raw" (env50 c) = some (mq c fun i j => raw c.L.rpow (W i) (P i j) (O i)) := rfl
  have k_total_sum : get "total_sum" (env50 c) = some (par c.B (totalP c)) := rfl
  have cf : attrV (ctx c.L) (config c.w c.offset) "negative_offset" = .ok (.e (.q c.offset)) := rfl
  generalize env50 c = e at *
  have e1 (N) (hN : 10 ≤ N) : eval (ctx c.L) N e (.cmp "==" (.name "total_sum") (.flt 0 1)) = .ok (par c.B ((totalP c).map2 E.eq (.of (.q 0)))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    run_page [k_total_sum]
  have e2 (N) (hN : 10 ≤ N) : eval (ctx c.L) N e (.call (.attr (.name "jnp") "maximum") (.cons (.name "raw") (.cons (.flt 0 1) .nil))) =
      .ok (mat c.B c.K (M2 E.max (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q 0)))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    run_page [k_raw, k_jnp]
  have e3 (N) (hN : 10 ≤ N) : eval (ctx c.L) N e (.cmp "<" (.name "raw") (.flt 0 1)) = .ok (mat c.B c.K (M2 E.lt (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q 0)))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    run_page [k_raw]
  have e4 (N) (hN : 10 ≤ N) : eval (ctx c.L) N e (.bin "*" (.bin "/" (.bin "+" (.name "raw") (.name "negative_sum")) (.name "total_sum")) (.attr (.name "cfg") "negative_offset")) =
      .ok (mat c.B c.K (M2 E.mul (M2 E.div (M2 E.add (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (negativeP c).m) (totalP c).m) (cst (.q c.offset)))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    run_page [k_raw, k_negative_sum, k_total_sum, k_cfg, cf]
  have e5 (N) (hN : 10 ≤ N) : eval (ctx c.L) N e (.bin "+" (.name "raw") (.attr (.name "cfg") "negative_offset")) =
      .ok (mat c.B c.K (M2 E.add (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q c.offset)))) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    run_page [k_raw, k_cfg, cf]
  have q : mat c.B c.K (M3 E.sel ((totalP c).map2 E.eq (.of (.q 0))).m (M2 E.max (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q 0)))
      (M3 E.sel (M2 E.lt (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q 0)))
        (M2 E.mul (M2 E.div (M2 E.add (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (negativeP c).m) (totalP c).m) (cst (.q c.offset)))
        (M2 E.add (fun i j => .q (raw c.L.rpow (W i) (P i j) (O i))) (cst (.q c.offset))))) =
      mq c fun i j => score c.L.rpow (W i) (P i j) (O i) c.offset := by
    refine mat_ext fun i j _ _ => ?_
    simp only [M2, M3, cst, Par.m, Par.map2, Par.of, total_f, negative_f, squash_eq]; rfl
  have e6 (N) (hN : 25 ≤ N) := where_call c N 10 hN e k_jnp _ _ _ _ _ _ _ e3 e4 e5 (w_mmm ..) nofun nofun nofun
  rw [exec_cons, stmt_ret, where_call c _ 25 (by omega) e k_jnp _ _ _ _ _ _ _ e1 e2 e6 (w_pmm ..) nofun nofun nofun, q]
  rfl
end PythonBridge.Page
