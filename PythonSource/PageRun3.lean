import PythonSource.PageTools

/-! `page_serve_weighted_score`: the multiplicative score. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

/-- `use_mult = _row_or_default(multiplicative, 0.0) > 0.5` -/
theorem s26 (h : InRange c) : eval (ctx c.L) (m+122) (env26 c) (reduced% (rhs 26)) =
    .ok (par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) := by
  have k__row_or_default : get "_row_or_default" (env26 c) = none := rfl
  have k_multiplicative : get "multiplicative" (env26 c) = some (optV c.B c.mult) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env26 c = e at *
  run_page [k__row_or_default, k_multiplicative]

/-- `exp = _row_or_default(power_exponent, 0.0)` -/
theorem s27 (h : InRange c) : eval (ctx c.L) (m+121) (env27 c) (reduced% (rhs 27)) =
    .ok (par c.B (rowP c.exponent 0)) := by
  have k__row_or_default : get "_row_or_default" (env27 c) = none := rfl
  have k_power_exponent : get "power_exponent" (env27 c) = some (optV c.B c.exponent) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env27 c = e at *
  run_page [k__row_or_default, k_power_exponent]

/-- `off = jnp.maximum(_row_or_default(power_offset, 0.0), 0.01)` -/
theorem s28 (h : InRange c) : eval (ctx c.L) (m+120) (env28 c) (reduced% (rhs 28)) =
    .ok (par c.B ((rowP c.powerOffset 0).map2 E.max (.of (.q (1/100))))) := by
  have k__row_or_default : get "_row_or_default" (env28 c) = none := rfl
  have k_jnp : get "jnp" (env28 c) = none := rfl
  have k_power_offset : get "power_offset" (env28 c) = some (optV c.B c.powerOffset) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env28 c = e at *
  run_page [k__row_or_default, k_jnp, k_power_offset]

/-- `skip = jnp.where(exp == 0.0, 1.0, jnp.power((not_dwelled_p + off).clip(min=1e-06), exp))` -/
theorem s29 (h : InRange c) : eval (ctx c.L) (m+119) (env29 c) (reduced% (rhs 29)) =
    .ok (mq c fun i j => skip0 c.L.rpow (P i j) (O i)) := by
  have k_exp : get "exp" (env29 c) = some (par c.B (rowP c.exponent 0)) := rfl
  have k_jnp : get "jnp" (env29 c) = none := rfl
  have k_not_dwelled_p : get "not_dwelled_p" (env29 c) = some (mq c fun i j => (P i j).notDwelled) := rfl
  have k_off : get "off" (env29 c) = some (par c.B ((rowP c.powerOffset 0).map2 E.max (.of (.q (1/100))))) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env29 c = e at *
  run_page [k_exp, k_jnp, k_not_dwelled_p, k_off]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `engage_b = engage + _row_or_default(engage_bias, 0.0)` -/
theorem s31 (h : InRange c) : eval (ctx c.L) (m+117) (env31 c) (reduced% (rhs 31)) =
    .ok (mq c fun i j => engage (W i) (P i j) + (O i).bias) := by
  have k__row_or_default : get "_row_or_default" (env31 c) = none := (get_31 c "_row_or_default" (by decide) (by decide)).trans rfl
  have k_engage : get "engage" (env31 c) = some (mq c fun i j => engage (W i) (P i j)) := (get_31 c "engage" (by decide) (by decide)).trans rfl
  have k_engage_bias : get "engage_bias" (env31 c) = some (optV c.B c.bias) := (get_31 c "engage_bias" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env31 c = e at *
  run_page [k__row_or_default, k_engage, k_engage_bias]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `exp_w = _row_or_default(expected_watch_weight, 0.0)` -/
theorem s32 (h : InRange c) : eval (ctx c.L) (m+116) (env32 c) (reduced% (rhs 32)) =
    .ok (par c.B (rowP c.watch 0)) := by
  have k__row_or_default : get "_row_or_default" (env32 c) = none := (show get "_row_or_default" (env32 c) = get "_row_or_default" (env31 c) from rfl).trans <| (get_31 c "_row_or_default" (by decide) (by decide)).trans rfl
  have k_expected_watch_weight : get "expected_watch_weight" (env32 c) = some (optV c.B c.watch) := (show get "expected_watch_weight" (env32 c) = get "expected_watch_weight" (env31 c) from rfl).trans <| (get_31 c "expected_watch_weight" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env32 c = e at *
  run_page [k__row_or_default, k_expected_watch_weight]

/-- `cap = _row_or_default(expected_watch_cap_secs, 60.0)` -/
theorem s33 (h : InRange c) : eval (ctx c.L) (m+115) (env33 c) (reduced% (rhs 33)) =
    .ok (par c.B (rowP c.cap 60)) := by
  have k__row_or_default : get "_row_or_default" (env33 c) = none := (show get "_row_or_default" (env33 c) = get "_row_or_default" (env31 c) from rfl).trans <| (get_31 c "_row_or_default" (by decide) (by decide)).trans rfl
  have k_expected_watch_cap_secs : get "expected_watch_cap_secs" (env33 c) = some (optV c.B c.cap) := (show get "expected_watch_cap_secs" (env33 c) = get "expected_watch_cap_secs" (env31 c) from rfl).trans <| (get_31 c "expected_watch_cap_secs" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env33 c = e at *
  run_page [k__row_or_default, k_expected_watch_cap_secs]

/-- `cap = jnp.where(cap > 0.0, cap, 60.0)` -/
theorem s34 (h : InRange c) : eval (ctx c.L) (m+114) (env34 c) (reduced% (rhs 34)) =
    .ok (par c.B (.map3 E.sel ((rowP c.cap 60).map2 E.gt (.of (.q 0))) (rowP c.cap 60) (.of (.q 60)))) := by
  have k_cap : get "cap" (env34 c) = some (par c.B (rowP c.cap 60)) := rfl
  have k_jnp : get "jnp" (env34 c) = none := (show get "jnp" (env34 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env34 c = e at *
  run_page [k_cap, k_jnp]

/-- `duration_secs = video_duration_ms.astype(jnp.float32) / 1000.0` -/
theorem s35 (h : InRange c) : eval (ctx c.L) (m+113) (env35 c) (reduced% (rhs 35)) =
    .ok (mq c fun i j => (P i j).duration / 1000) := by
  have k_jnp : get "jnp" (env35 c) = none := (show get "jnp" (env35 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_video_duration_ms : get "video_duration_ms" (env35 c) = some (mat c.B c.K fun i j => .q (c.dur i j)) := (show get "video_duration_ms" (env35 c) = get "video_duration_ms" (env31 c) from rfl).trans <| (get_31 c "video_duration_ms" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env35 c = e at *
  run_page [k_jnp, k_video_duration_ms]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `eligible = video_duration_ms.astype(jnp.float32) > weight('min_video_duration_ms')` -/
theorem s36 (h : InRange c) : eval (ctx c.L) (m+112) (env36 c) (reduced% (rhs 36)) =
    .ok (mat c.B c.K fun i j => .b (decide ((W i).minVideo < (P i j).duration))) := by
  have k_jnp : get "jnp" (env36 c) = none := (show get "jnp" (env36 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_video_duration_ms : get "video_duration_ms" (env36 c) = some (mat c.B c.K fun i j => .q (c.dur i j)) := (show get "video_duration_ms" (env36 c) = get "video_duration_ms" (env31 c) from rfl).trans <| (get_31 c "video_duration_ms" (by decide) (by decide)).trans rfl
  have k_weight : get "weight" (env36 c) = some (weightF (env2 c)) := (show get "weight" (env36 c) = get "weight" (env31 c) from rfl).trans <| (get_31 c "weight" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env36 c = e at *
  run_page [k_jnp, k_video_duration_ms, k_weight]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

theorem s37 (h : InRange c) : eval (ctx c.L) (m+111) (env37 c) (reduced% (rhs 37)) =
    .ok (mq c fun i j => (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i))) := by
  have k_an : get "an" (env37 c) = some (.lib ["ActionName", "recsys_pb2", "xai_proto"]) := (show get "an" (env37 c) = get "an" (env31 c) from rfl).trans <| (get_31 c "an" (by decide) (by decide)).trans rfl
  have k_cap : get "cap" (env37 c) = some (par c.B (.map3 E.sel ((rowP c.cap 60).map2 E.gt (.of (.q 0))) (rowP c.cap 60) (.of (.q 60)))) := rfl
  have k_duration_secs : get "duration_secs" (env37 c) = some (mq c fun i j => (P i j).duration / 1000) := rfl
  have k_exp_w : get "exp_w" (env37 c) = some (par c.B (rowP c.watch 0)) := rfl
  have k_head : get "head" (env37 c) = some (headF (env1 c)) := (show get "head" (env37 c) = get "head" (env31 c) from rfl).trans <| (get_31 c "head" (by decide) (by decide)).trans rfl
  have k_jnp : get "jnp" (env37 c) = none := (show get "jnp" (env37 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env37 c = e at *
  run_page [k_an, k_cap, k_duration_secs, k_exp_w, k_head, k_jnp]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `expected_term = jnp.where(eligible, expected_term, 0.0)` -/
theorem s38 (h : InRange c) : eval (ctx c.L) (m+110) (env38 c) (reduced% (rhs 38)) =
    .ok (mq c fun i j => if (W i).minVideo < (P i j).duration then (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i)) else 0) := by
  have k_eligible : get "eligible" (env38 c) = some (mat c.B c.K fun i j => .b (decide ((W i).minVideo < (P i j).duration))) := rfl
  have k_expected_term : get "expected_term" (env38 c) = some (mq c fun i j => (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i))) := rfl
  have k_jnp : get "jnp" (env38 c) = none := (show get "jnp" (env38 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env38 c = e at *
  run_page [k_eligible, k_expected_term, k_jnp]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `vqv_or_expected = jnp.where(exp_w > 0.0, expected_term, vqv_term)` -/
theorem s39 (h : InRange c) : eval (ctx c.L) (m+109) (env39 c) (reduced% (rhs 39)) =
    .ok (mq c fun i j => watchTerm (W i) (P i j) (O i)) := by
  have k_exp_w : get "exp_w" (env39 c) = some (par c.B (rowP c.watch 0)) := rfl
  have k_expected_term : get "expected_term" (env39 c) = some (mq c fun i j => if (W i).minVideo < (P i j).duration then (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i)) else 0) := rfl
  have k_jnp : get "jnp" (env39 c) = none := (show get "jnp" (env39 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_vqv_term : get "vqv_term" (env39 c) = some (mq c fun i j => vqvTerm (W i) (P i j)) := (show get "vqv_term" (env39 c) = get "vqv_term" (env31 c) from rfl).trans <| (get_31 c "vqv_term" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env39 c = e at *
  run_page [k_exp_w, k_expected_term, k_jnp, k_vqv_term]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `time = 1.0 + jnp.maximum(dwell_term, 0.0) + jnp.maximum(vqv_or_expected, 0.0)` -/
theorem s40 (h : InRange c) : eval (ctx c.L) (m+108) (env40 c) (reduced% (rhs 40)) =
    .ok (mq c fun i j => time (W i) (P i j) (O i)) := by
  have k_dwell_term : get "dwell_term" (env40 c) = some (mq c fun i j => (W i).dwell * (P i j).dwell) := (show get "dwell_term" (env40 c) = get "dwell_term" (env31 c) from rfl).trans <| (get_31 c "dwell_term" (by decide) (by decide)).trans rfl
  have k_jnp : get "jnp" (env40 c) = none := (show get "jnp" (env40 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_vqv_or_expected : get "vqv_or_expected" (env40 c) = some (mq c fun i j => watchTerm (W i) (P i j) (O i)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env40 c = e at *
  run_page [k_dwell_term, k_jnp, k_vqv_or_expected]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `raw_mul = jnp.where(engage_b >= 0.0, skip * engage_b * time, engage_b)` -/
theorem s41 (h : InRange c) : eval (ctx c.L) (m+107) (env41 c) (reduced% (rhs 41)) =
    .ok (mq c fun i j => rawMul c.L.rpow (W i) (P i j) (O i)) := by
  have k_engage_b : get "engage_b" (env41 c) = some (mq c fun i j => engage (W i) (P i j) + (O i).bias) := rfl
  have k_jnp : get "jnp" (env41 c) = none := (show get "jnp" (env41 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_skip : get "skip" (env41 c) = some (mq c fun i j => skip c.L.rpow (P i j) (O i)) := (show get "skip" (env41 c) = get "skip" (env31 c) from rfl).trans <| (get_skip c)
  have k_time : get "time" (env41 c) = some (mq c fun i j => time (W i) (P i j) (O i)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env41 c = e at *
  run_page [k_engage_b, k_jnp, k_skip, k_time]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `raw = jnp.where(use_mult, raw_mul, raw_add)` -/
theorem s42 (h : InRange c) : eval (ctx c.L) (m+106) (env42 c) (reduced% (rhs 42)) =
    .ok (mq c fun i j => raw c.L.rpow (W i) (P i j) (O i)) := by
  have k_jnp : get "jnp" (env42 c) = none := (show get "jnp" (env42 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_raw_add : get "raw_add" (env42 c) = some (mq c fun i j => rawAdd (W i) (P i j)) := (show get "raw_add" (env42 c) = get "raw_add" (env31 c) from rfl).trans <| (get_31 c "raw_add" (by decide) (by decide)).trans rfl
  have k_raw_mul : get "raw_mul" (env42 c) = some (mq c fun i j => rawMul c.L.rpow (W i) (P i j) (O i)) := rfl
  have k_use_mult : get "use_mult" (env42 c) = some (par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) := (show get "use_mult" (env42 c) = get "use_mult" (env31 c) from rfl).trans <| (get_31 c "use_mult" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env42 c = e at *
  run_page [k_jnp, k_raw_add, k_raw_mul, k_use_mult]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

end PythonBridge.Page
