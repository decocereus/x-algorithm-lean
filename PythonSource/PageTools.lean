import PythonSource.PageSteps

/-! `page_serve_weighted_score`: tools for its statements. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

def rhs (i : Nat) : Py := match body.toList.getD i .nil with
  | .assign _ e => e
  | _ => .nil

theorem ctx_lib (L : Lib) : (ctx L).lib = L := rfl
theorem look_head (n x) : look (ctx c.L) n x (some (headF (env1 c))) = .ok (headF (env1 c)) := rfl
theorem look_weight (n x) : look (ctx c.L) n x (some (weightF (env2 c))) = .ok (weightF (env2 c)) := rfl
theorem look_config (n x) : look (ctx c.L) n x (some (config c.w c.offset)) = .ok (config c.w c.offset) := rfl
theorem look_opt (n x v) : look (ctx c.L) n x (some (optV c.B v)) = .ok (optV c.B v) := by cases v <;> rfl
theorem g_done (N : Nat) (h : 5 ≤ N) : look (ctx c.L) N "VIDEO_COMPLETED_ACTION" none =
    .ok (.e (.q (c.L.enum "ActionName" "CLIENT_NOTIFICATION_SENT" : Nat))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [look_code (e := .attr (.attr (.name "recsys_pb2") "ActionName") "CLIENT_NOTIFICATION_SENT") _ _ rfl]
  py_run [g_pb]; rfl
theorem g_min (N : Nat) (h : 5 ≤ N) : look (ctx c.L) N "COMPLETION_MIN_VIDEO_DURATION_MS" none = .ok (.e (.q 30000)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [look_code (e := .flt 300000 1) _ _ rfl]
  py_run []
  rw [show ((300000 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 30000 by decide +kernel]
theorem row_call (N : Nat) (h : 30 ≤ N) (v) (d : Rat) :
    apply (ctx c.L) N (.glob "_row_or_default") [optV c.B v, .e (.q d)] [] = .ok (par c.B (rowP v d)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h; exact row_or_default c.L n c.B v d

theorem lit0 : ((0 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 0 := by decide +kernel
theorem lit05 : ((5 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 1/2 := by decide +kernel
theorem lit1 : ((10 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 1 := by decide +kernel
theorem lit60 : ((600 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 60 := by decide +kernel
theorem lit1000 : ((10000 : Nat) : Rat) / ((10 ^ 1 : Nat) : Rat) = 1000 := by decide +kernel
theorem litc : ((1 : Nat) : Rat) / ((10 ^ 2 : Nat) : Rat) = 1/100 := by decide +kernel
theorem litm : ((1 : Nat) : Rat) / ((10 ^ 6 : Nat) : Rat) = 1/1000000 := by decide +kernel

/-- Evaluate one right-hand side. -/
macro "run_page" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| py_deep [ctx_lib, look_head, look_weight, look_config, look_opt, head_call, row_call, w_favorite, w_reply, w_retweet, w_click,
    w_profileClick, w_vqv, w_share, w_quot, w_dwell, w_notInterested, w_report, w_notDwelled, w_minVideo, w_shareDm,
    w_shareLink, w_completion, g_jnp, g_jax, g_pb, g_row, g_done, g_min, index_last, lit0, lit05, lit1, lit60, lit1000, litc, litm,
    $ls,*])
theorem row_w (k d i) : (rowP (column c.request k) d).f i = .q (given (column c.request k) d i) := rowP_f ..
theorem pow_pos (x y : Rat) (h : 0 < x) : E.pow c.L (.q x) (.q y) = .q (power c.L.rpow x y) := by
  simp only [E.pow, E.num, E.powR, power, h, ite_true]; split <;> rfl
theorem ite_q (p : Prop) [Decidable p] (a b : Rat) : (if p then E.q a else .q b) = .q (if p then a else b) := by split <;> rfl
theorem pow_base (a y : Rat) : E.pow c.L (.q (max a (1/1000000))) (.q y) = .q (power c.L.rpow (max a (1/1000000)) y) :=
  pow_pos c _ _ (by have : (0 : Rat) < 1/1000000 := by decide +kernel
                    grind)
theorem div1000 (a : Rat) : E.div (.q a) (.q 1000) = .q (a / 1000) := by
  rw [div_q, ite_eq_right (by decide +kernel)]
/-- Compare one element with the model: first compute with numbers, then unfold the model. -/
macro "pointwise" : tactic => `(tactic|
  (simp only [M1, M2, M3, cst, Par.m, Par.map1, Par.map2, Par.map3, Par.of, Par.col, rowP_f, num_q, add_q, sub_q, mul_q,
    max_q, min_q, neg_q, lt_q, gt_q, ge_q, eq_q, and_b, sel_b, pow_base, div1000, decide_eq_true_eq, ite_q, E.q.injEq, E.b.injEq]
   try first
    | rfl
    | (simp only [vqvTerm, engage, rawAdd, watchTerm, time, rawMul, raw, skip0, Page.cap, useMult, weights, post, options,
        decide_eq_true_eq]
       try rfl)))

theorem get_31 (x : String) (h : ("skip" = x) = False) (h' : ("lam" = x) = False) : get x (env31 c) = get x (env30 c) := by
  unfold env31; split
  · rfl
  · simp only [get, h, h', ite_false]
/-- The two branches of the `if` leave the same `skip`: an absent weight acts as zero. -/
theorem get_skip : get "skip" (env31 c) = some (mq c fun i j => skip c.L.rpow (P i j) (O i)) := by
  unfold env31; split
  · rename_i h
    show some (mq c _) = _
    congr 1; refine mat_ext fun i j _ _ => ?_
    congr 1
    have : (O i).linear = 0 := by simp only [options, h, given]
    simp only [skip, skip0, this, Rat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
  · rfl
end PythonBridge.Page
