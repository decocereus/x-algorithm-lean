import PythonSource.PageTools

/-! `page_serve_weighted_score`: the additive score. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

theorem s18 (h : InRange c) : eval (ctx c.L) (m+130) (env18 c) (reduced% (rhs 18)) =
    .ok (mq c fun i j => if (W i).minVideo < (P i j).duration then (W i).vqv else 0) := by
  have k_jnp : get "jnp" (env18 c) = none := rfl
  have k_video_duration_ms : get "video_duration_ms" (env18 c) = some (mat c.B c.K fun i j => .q (c.dur i j)) := rfl
  have k_vqv : get "vqv" (env18 c) = some (par c.B (rowP (column c.request 5) c.w.vqv)) := rfl
  have k_weight : get "weight" (env18 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env18 c = e at *
  run_page [k_jnp, k_video_duration_ms, k_vqv, k_weight]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `vqv_term = vqv_w * head(an.CLIENT_TWEET_VIDEO_QUALITY_VIEW)` -/
theorem s19 (h : InRange c) : eval (ctx c.L) (m+129) (env19 c) (reduced% (rhs 19)) =
    .ok (mq c fun i j => vqvTerm (W i) (P i j)) := by
  have k_an : get "an" (env19 c) = some (.lib ["ActionName", "recsys_pb2", "xai_proto"]) := rfl
  have k_head : get "head" (env19 c) = some (headF (env1 c)) := rfl
  have k_vqv_w : get "vqv_w" (env19 c) = some (mq c fun i j => if (W i).minVideo < (P i j).duration then (W i).vqv else 0) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env19 c = e at *
  run_page [k_an, k_head, k_vqv_w]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

theorem s20 (h : InRange c) : eval (ctx c.L) (m+128) (env20 c) (reduced% (rhs 20)) =
    .ok (mq c fun i j => if 30000 < (P i j).duration then (W i).completion else 0) := by
  have k_COMPLETION_MIN_VIDEO_DURATION_MS : get "COMPLETION_MIN_VIDEO_DURATION_MS" (env20 c) = none := rfl
  have k_completion : get "completion" (env20 c) = some (par c.B (rowP (column c.request 15) c.w.completion)) := rfl
  have k_jnp : get "jnp" (env20 c) = none := rfl
  have k_video_duration_ms : get "video_duration_ms" (env20 c) = some (mat c.B c.K fun i j => .q (c.dur i j)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env20 c = e at *
  run_page [k_COMPLETION_MIN_VIDEO_DURATION_MS, k_completion, k_jnp, k_video_duration_ms]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `completion_term = completion_w * head(VIDEO_COMPLETED_ACTION)` -/
theorem s21 (h : InRange c) : eval (ctx c.L) (m+127) (env21 c) (reduced% (rhs 21)) =
    .ok (mq c fun i j => (if 30000 < (P i j).duration then (W i).completion else 0) * (P i j).completed) := by
  have k_VIDEO_COMPLETED_ACTION : get "VIDEO_COMPLETED_ACTION" (env21 c) = none := rfl
  have k_completion_w : get "completion_w" (env21 c) = some (mq c fun i j => if 30000 < (P i j).duration then (W i).completion else 0) := rfl
  have k_head : get "head" (env21 c) = some (headF (env1 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env21 c = e at *
  run_page [k_VIDEO_COMPLETED_ACTION, k_completion_w, k_head]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

theorem bin_ok {C : Ctx} {n : Nat} {env : Env} {op a b x y z} (ha : eval C n env a = .ok x) (hb : eval C n env b = .ok y)
    (h : binV C.lib op x y = .ok z) : eval C (n+1) env (.bin op a b) = .ok z := by
  rw [eval_bin, ha, ok_bind, hb, ok_bind, h]
/-- One product `weight * head(an.ACTION)`. -/
theorem term (N : Nat) (hN : 45 ≤ N) (env : Env) (x y : String) (v d) (kx : get x env = some (par c.B (rowP v d)))
    (ka : get "an" env = some (.lib ["ActionName", "recsys_pb2", "xai_proto"])) (kh : get "head" env = some (headF (env1 c)))
    (h : c.L.enum "ActionName" y < c.A) :
    eval (ctx c.L) N env (.bin "*" (.name x) (.call (.name "head") (.cons (.attr (.name "an") y) .nil))) =
      .ok (mq c fun i j => given v d i * c.L.sigmoid (c.logit i j (c.L.enum "ActionName" y))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  run_page [kx, ka, kh]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  simp only [M2, Par.m, rowP_f, mul_q]
theorem plus {n : Nat} {env : Env} {a b f g} (ha : eval (ctx c.L) n env a = .ok (mq c f)) (hb : eval (ctx c.L) n env b = .ok (mq c g)) :
    eval (ctx c.L) (n+1) env (.bin "+" a b) = .ok (mq c fun i j => f i j + g i j) :=
  bin_ok ha hb (by py_run []; rfl)

/-- `engage`, the sum of twelve products. -/
theorem s22 (h : InRange c) : eval (ctx c.L) (m+126) (env22 c) (reduced% (rhs 22)) =
    .ok (mq c fun i j => engage (W i) (P i j)) := by
  have k_an : get "an" (env22 c) = some (.lib ["ActionName", "recsys_pb2", "xai_proto"]) := rfl
  have k_click : get "click" (env22 c) = some (par c.B (rowP (column c.request 3) c.w.click)) := rfl
  have k_completion_term : get "completion_term" (env22 c) = some (mq c fun i j => (if 30000 < (P i j).duration then (W i).completion else 0) * (P i j).completed) := rfl
  have k_favorite : get "favorite" (env22 c) = some (par c.B (rowP (column c.request 0) c.w.favorite)) := rfl
  have k_head : get "head" (env22 c) = some (headF (env1 c)) := rfl
  have k_not_interested : get "not_interested" (env22 c) = some (par c.B (rowP (column c.request 9) c.w.notInterested)) := rfl
  have k_profile_click : get "profile_click" (env22 c) = some (par c.B (rowP (column c.request 4) c.w.profileClick)) := rfl
  have k_quote : get "quote" (env22 c) = some (par c.B (rowP (column c.request 7) c.w.quot)) := rfl
  have k_reply : get "reply" (env22 c) = some (par c.B (rowP (column c.request 1) c.w.reply)) := rfl
  have k_report : get "report" (env22 c) = some (par c.B (rowP (column c.request 10) c.w.report)) := rfl
  have k_retweet : get "retweet" (env22 c) = some (par c.B (rowP (column c.request 2) c.w.retweet)) := rfl
  have k_share : get "share" (env22 c) = some (par c.B (rowP (column c.request 6) c.w.share)) := rfl
  have k_share_via_copy_link : get "share_via_copy_link" (env22 c) = some (par c.B (rowP (column c.request 14) c.w.shareLink)) := rfl
  have k_share_via_dm : get "share_via_dm" (env22 c) = some (par c.B (rowP (column c.request 13) c.w.shareDm)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env22 c = e at *
  exact (plus c (plus c (plus c (plus c (plus c (plus c (plus c (plus c (plus c (plus c (plus c (term c _ (by omega) e _ _ _ _ k_favorite k_an k_head (by assumption)) (term c _ (by omega) e _ _ _ _ k_reply k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_retweet k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_click k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_profile_click k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_share k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_share_via_dm k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_share_via_copy_link k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_quote k_an k_head (by assumption))) (by run_page [k_completion_term])) (term c _ (by omega) e _ _ _ _ k_not_interested k_an k_head (by assumption))) (term c _ (by omega) e _ _ _ _ k_report k_an k_head (by assumption)))

theorem s23 (h : InRange c) : eval (ctx c.L) (m+125) (env23 c) (reduced% (rhs 23)) =
    .ok (mq c fun i j => (W i).dwell * (P i j).dwell) := by
  have k_cont_dwell_time : get "cont_dwell_time" (env23 c) = some (par c.B (rowP (column c.request 8) c.w.dwell)) := rfl
  have k_cont_preds : get "cont_preds" (env23 c) = some (cube c.B c.K c.D fun i j a => .q (c.cont i j a)) := rfl
  have k_jnp : get "jnp" (env23 c) = none := rfl
  have k_recsys_pb2 : get "recsys_pb2" (env23 c) = none := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env23 c = e at *
  run_page [k_cont_dwell_time, k_cont_preds, k_jnp, k_recsys_pb2]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `not_dwelled_p = head(an.CLIENT_TWEET_RECAP_NOT_DWELLED)` -/
theorem s24 (h : InRange c) : eval (ctx c.L) (m+124) (env24 c) (reduced% (rhs 24)) =
    .ok (mq c fun i j => (P i j).notDwelled) := by
  have k_an : get "an" (env24 c) = some (.lib ["ActionName", "recsys_pb2", "xai_proto"]) := rfl
  have k_head : get "head" (env24 c) = some (headF (env1 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env24 c = e at *
  run_page [k_an, k_head]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

/-- `raw_add = engage + vqv_term + dwell_term + not_dwelled * not_dwelled_p` -/
theorem s25 (h : InRange c) : eval (ctx c.L) (m+123) (env25 c) (reduced% (rhs 25)) =
    .ok (mq c fun i j => rawAdd (W i) (P i j)) := by
  have k_dwell_term : get "dwell_term" (env25 c) = some (mq c fun i j => (W i).dwell * (P i j).dwell) := rfl
  have k_engage : get "engage" (env25 c) = some (mq c fun i j => engage (W i) (P i j)) := rfl
  have k_not_dwelled : get "not_dwelled" (env25 c) = some (par c.B (rowP (column c.request 11) c.w.notDwelled)) := rfl
  have k_not_dwelled_p : get "not_dwelled_p" (env25 c) = some (mq c fun i j => (P i j).notDwelled) := rfl
  have k_vqv_term : get "vqv_term" (env25 c) = some (mq c fun i j => vqvTerm (W i) (P i j)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env25 c = e at *
  run_page [k_dwell_term, k_engage, k_not_dwelled, k_not_dwelled_p, k_vqv_term]
  refine congrArg Except.ok (mat_ext fun i j _ _ => ?_)
  pointwise

end PythonBridge.Page
