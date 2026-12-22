import PythonSource.PageTools

/-! `page_serve_weighted_score`: sums of weights. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

theorem s43 (h : InRange c) : eval (ctx c.L) (m+105) (env43 c) (reduced% (rhs 43)) =
    .ok (par c.B (addPositiveP c)) := by
  have k_click : get "click" (env43 c) = some (par c.B (rowP (column c.request 3) c.w.click)) := (show get "click" (env43 c) = get "click" (env31 c) from rfl).trans <| (get_31 c "click" (by decide) (by decide)).trans rfl
  have k_completion : get "completion" (env43 c) = some (par c.B (rowP (column c.request 15) c.w.completion)) := (show get "completion" (env43 c) = get "completion" (env31 c) from rfl).trans <| (get_31 c "completion" (by decide) (by decide)).trans rfl
  have k_favorite : get "favorite" (env43 c) = some (par c.B (rowP (column c.request 0) c.w.favorite)) := (show get "favorite" (env43 c) = get "favorite" (env31 c) from rfl).trans <| (get_31 c "favorite" (by decide) (by decide)).trans rfl
  have k_jnp : get "jnp" (env43 c) = none := (show get "jnp" (env43 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_not_dwelled : get "not_dwelled" (env43 c) = some (par c.B (rowP (column c.request 11) c.w.notDwelled)) := (show get "not_dwelled" (env43 c) = get "not_dwelled" (env31 c) from rfl).trans <| (get_31 c "not_dwelled" (by decide) (by decide)).trans rfl
  have k_profile_click : get "profile_click" (env43 c) = some (par c.B (rowP (column c.request 4) c.w.profileClick)) := (show get "profile_click" (env43 c) = get "profile_click" (env31 c) from rfl).trans <| (get_31 c "profile_click" (by decide) (by decide)).trans rfl
  have k_quote : get "quote" (env43 c) = some (par c.B (rowP (column c.request 7) c.w.quot)) := (show get "quote" (env43 c) = get "quote" (env31 c) from rfl).trans <| (get_31 c "quote" (by decide) (by decide)).trans rfl
  have k_reply : get "reply" (env43 c) = some (par c.B (rowP (column c.request 1) c.w.reply)) := (show get "reply" (env43 c) = get "reply" (env31 c) from rfl).trans <| (get_31 c "reply" (by decide) (by decide)).trans rfl
  have k_retweet : get "retweet" (env43 c) = some (par c.B (rowP (column c.request 2) c.w.retweet)) := (show get "retweet" (env43 c) = get "retweet" (env31 c) from rfl).trans <| (get_31 c "retweet" (by decide) (by decide)).trans rfl
  have k_share : get "share" (env43 c) = some (par c.B (rowP (column c.request 6) c.w.share)) := (show get "share" (env43 c) = get "share" (env31 c) from rfl).trans <| (get_31 c "share" (by decide) (by decide)).trans rfl
  have k_share_via_copy_link : get "share_via_copy_link" (env43 c) = some (par c.B (rowP (column c.request 14) c.w.shareLink)) := (show get "share_via_copy_link" (env43 c) = get "share_via_copy_link" (env31 c) from rfl).trans <| (get_31 c "share_via_copy_link" (by decide) (by decide)).trans rfl
  have k_share_via_dm : get "share_via_dm" (env43 c) = some (par c.B (rowP (column c.request 13) c.w.shareDm)) := (show get "share_via_dm" (env43 c) = get "share_via_dm" (env31 c) from rfl).trans <| (get_31 c "share_via_dm" (by decide) (by decide)).trans rfl
  have k_vqv : get "vqv" (env43 c) = some (par c.B (rowP (column c.request 5) c.w.vqv)) := (show get "vqv" (env43 c) = get "vqv" (env31 c) from rfl).trans <| (get_31 c "vqv" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env43 c = e at *
  run_page [k_click, k_completion, k_favorite, k_jnp, k_not_dwelled, k_profile_click, k_quote, k_reply, k_retweet, k_share, k_share_via_copy_link, k_share_via_dm, k_vqv]
  rfl

/-- `add_negative = -(not_interested + report + jnp.minimum(not_dwelled, 0.0))` -/
theorem s44 (h : InRange c) : eval (ctx c.L) (m+104) (env44 c) (reduced% (rhs 44)) =
    .ok (par c.B (addNegativeP c)) := by
  have k_jnp : get "jnp" (env44 c) = none := (show get "jnp" (env44 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_not_dwelled : get "not_dwelled" (env44 c) = some (par c.B (rowP (column c.request 11) c.w.notDwelled)) := (show get "not_dwelled" (env44 c) = get "not_dwelled" (env31 c) from rfl).trans <| (get_31 c "not_dwelled" (by decide) (by decide)).trans rfl
  have k_not_interested : get "not_interested" (env44 c) = some (par c.B (rowP (column c.request 9) c.w.notInterested)) := (show get "not_interested" (env44 c) = get "not_interested" (env31 c) from rfl).trans <| (get_31 c "not_interested" (by decide) (by decide)).trans rfl
  have k_report : get "report" (env44 c) = some (par c.B (rowP (column c.request 10) c.w.report)) := (show get "report" (env44 c) = get "report" (env31 c) from rfl).trans <| (get_31 c "report" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env44 c = e at *
  run_page [k_jnp, k_not_dwelled, k_not_interested, k_report]
  rfl

theorem s45 (h : InRange c) : eval (ctx c.L) (m+103) (env45 c) (reduced% (rhs 45)) =
    .ok (par c.B (mulPositiveP c)) := by
  have k__row_or_default : get "_row_or_default" (env45 c) = none := (show get "_row_or_default" (env45 c) = get "_row_or_default" (env31 c) from rfl).trans <| (get_31 c "_row_or_default" (by decide) (by decide)).trans rfl
  have k_add_positive : get "add_positive" (env45 c) = some (par c.B (addPositiveP c)) := rfl
  have k_engage_bias : get "engage_bias" (env45 c) = some (optV c.B c.bias) := (show get "engage_bias" (env45 c) = get "engage_bias" (env31 c) from rfl).trans <| (get_31 c "engage_bias" (by decide) (by decide)).trans rfl
  have k_jnp : get "jnp" (env45 c) = none := (show get "jnp" (env45 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_not_dwelled : get "not_dwelled" (env45 c) = some (par c.B (rowP (column c.request 11) c.w.notDwelled)) := (show get "not_dwelled" (env45 c) = get "not_dwelled" (env31 c) from rfl).trans <| (get_31 c "not_dwelled" (by decide) (by decide)).trans rfl
  have k_vqv : get "vqv" (env45 c) = some (par c.B (rowP (column c.request 5) c.w.vqv)) := (show get "vqv" (env45 c) = get "vqv" (env31 c) from rfl).trans <| (get_31 c "vqv" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env45 c = e at *
  run_page [k__row_or_default, k_add_positive, k_engage_bias, k_jnp, k_not_dwelled, k_vqv]
  rfl

/-- `mul_negative = -(not_interested + report)` -/
theorem s46 (h : InRange c) : eval (ctx c.L) (m+102) (env46 c) (reduced% (rhs 46)) =
    .ok (par c.B (mulNegativeP c)) := by
  have k_not_interested : get "not_interested" (env46 c) = some (par c.B (rowP (column c.request 9) c.w.notInterested)) := (show get "not_interested" (env46 c) = get "not_interested" (env31 c) from rfl).trans <| (get_31 c "not_interested" (by decide) (by decide)).trans rfl
  have k_report : get "report" (env46 c) = some (par c.B (rowP (column c.request 10) c.w.report)) := (show get "report" (env46 c) = get "report" (env31 c) from rfl).trans <| (get_31 c "report" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env46 c = e at *
  run_page [k_not_interested, k_report]
  rfl

/-- `positive_sum = jnp.where(use_mult, mul_positive, add_positive)` -/
theorem s47 (h : InRange c) : eval (ctx c.L) (m+101) (env47 c) (reduced% (rhs 47)) =
    .ok (par c.B (positiveP c)) := by
  have k_add_positive : get "add_positive" (env47 c) = some (par c.B (addPositiveP c)) := rfl
  have k_jnp : get "jnp" (env47 c) = none := (show get "jnp" (env47 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_mul_positive : get "mul_positive" (env47 c) = some (par c.B (mulPositiveP c)) := rfl
  have k_use_mult : get "use_mult" (env47 c) = some (par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) := (show get "use_mult" (env47 c) = get "use_mult" (env31 c) from rfl).trans <| (get_31 c "use_mult" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env47 c = e at *
  run_page [k_add_positive, k_jnp, k_mul_positive, k_use_mult]
  rfl

/-- `negative_sum = jnp.where(use_mult, mul_negative, add_negative)` -/
theorem s48 (h : InRange c) : eval (ctx c.L) (m+100) (env48 c) (reduced% (rhs 48)) =
    .ok (par c.B (negativeP c)) := by
  have k_add_negative : get "add_negative" (env48 c) = some (par c.B (addNegativeP c)) := rfl
  have k_jnp : get "jnp" (env48 c) = none := (show get "jnp" (env48 c) = get "jnp" (env31 c) from rfl).trans <| (get_31 c "jnp" (by decide) (by decide)).trans rfl
  have k_mul_negative : get "mul_negative" (env48 c) = some (par c.B (mulNegativeP c)) := rfl
  have k_use_mult : get "use_mult" (env48 c) = some (par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) := (show get "use_mult" (env48 c) = get "use_mult" (env31 c) from rfl).trans <| (get_31 c "use_mult" (by decide) (by decide)).trans rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env48 c = e at *
  run_page [k_add_negative, k_jnp, k_mul_negative, k_use_mult]
  rfl

/-- `total_sum = positive_sum + negative_sum` -/
theorem s49 (h : InRange c) : eval (ctx c.L) (m+99) (env49 c) (reduced% (rhs 49)) =
    .ok (par c.B (totalP c)) := by
  have k_negative_sum : get "negative_sum" (env49 c) = some (par c.B (negativeP c)) := rfl
  have k_positive_sum : get "positive_sum" (env49 c) = some (par c.B (positiveP c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env49 c = e at *
  run_page [k_negative_sum, k_positive_sum]
  rfl

end PythonBridge.Page
