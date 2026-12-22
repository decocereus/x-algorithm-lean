import PythonSource.PageTools

/-! `page_serve_weighted_score`: the calls of `weight`. -/
namespace PythonBridge.Page
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (c : Call) (m : Nat)
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

/-- `favorite = weight('favorite_weight')` -/
theorem s3 (h : InRange c) : eval (ctx c.L) (m+145) (env3 c) (reduced% (rhs 3)) =
    .ok (par c.B (rowP (column c.request 0) c.w.favorite)) := by
  have k_weight : get "weight" (env3 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env3 c = e at *
  run_page [k_weight]

/-- `reply = weight('reply_weight')` -/
theorem s4 (h : InRange c) : eval (ctx c.L) (m+144) (env4 c) (reduced% (rhs 4)) =
    .ok (par c.B (rowP (column c.request 1) c.w.reply)) := by
  have k_weight : get "weight" (env4 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env4 c = e at *
  run_page [k_weight]

/-- `retweet = weight('retweet_weight')` -/
theorem s5 (h : InRange c) : eval (ctx c.L) (m+143) (env5 c) (reduced% (rhs 5)) =
    .ok (par c.B (rowP (column c.request 2) c.w.retweet)) := by
  have k_weight : get "weight" (env5 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env5 c = e at *
  run_page [k_weight]

/-- `click = weight('click_weight')` -/
theorem s6 (h : InRange c) : eval (ctx c.L) (m+142) (env6 c) (reduced% (rhs 6)) =
    .ok (par c.B (rowP (column c.request 3) c.w.click)) := by
  have k_weight : get "weight" (env6 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env6 c = e at *
  run_page [k_weight]

/-- `profile_click = weight('profile_click_weight')` -/
theorem s7 (h : InRange c) : eval (ctx c.L) (m+141) (env7 c) (reduced% (rhs 7)) =
    .ok (par c.B (rowP (column c.request 4) c.w.profileClick)) := by
  have k_weight : get "weight" (env7 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env7 c = e at *
  run_page [k_weight]

/-- `vqv = weight('vqv_weight')` -/
theorem s8 (h : InRange c) : eval (ctx c.L) (m+140) (env8 c) (reduced% (rhs 8)) =
    .ok (par c.B (rowP (column c.request 5) c.w.vqv)) := by
  have k_weight : get "weight" (env8 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env8 c = e at *
  run_page [k_weight]

/-- `share = weight('share_weight')` -/
theorem s9 (h : InRange c) : eval (ctx c.L) (m+139) (env9 c) (reduced% (rhs 9)) =
    .ok (par c.B (rowP (column c.request 6) c.w.share)) := by
  have k_weight : get "weight" (env9 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env9 c = e at *
  run_page [k_weight]

/-- `share_via_dm = weight('share_via_dm_weight')` -/
theorem s10 (h : InRange c) : eval (ctx c.L) (m+138) (env10 c) (reduced% (rhs 10)) =
    .ok (par c.B (rowP (column c.request 13) c.w.shareDm)) := by
  have k_weight : get "weight" (env10 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env10 c = e at *
  run_page [k_weight]

/-- `share_via_copy_link = weight('share_via_copy_link_weight')` -/
theorem s11 (h : InRange c) : eval (ctx c.L) (m+137) (env11 c) (reduced% (rhs 11)) =
    .ok (par c.B (rowP (column c.request 14) c.w.shareLink)) := by
  have k_weight : get "weight" (env11 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env11 c = e at *
  run_page [k_weight]

/-- `quote = weight('quote_weight')` -/
theorem s12 (h : InRange c) : eval (ctx c.L) (m+136) (env12 c) (reduced% (rhs 12)) =
    .ok (par c.B (rowP (column c.request 7) c.w.quot)) := by
  have k_weight : get "weight" (env12 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env12 c = e at *
  run_page [k_weight]

/-- `completion = weight('completion_weight')` -/
theorem s13 (h : InRange c) : eval (ctx c.L) (m+135) (env13 c) (reduced% (rhs 13)) =
    .ok (par c.B (rowP (column c.request 15) c.w.completion)) := by
  have k_weight : get "weight" (env13 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env13 c = e at *
  run_page [k_weight]

/-- `cont_dwell_time = weight('cont_dwell_time_weight')` -/
theorem s14 (h : InRange c) : eval (ctx c.L) (m+134) (env14 c) (reduced% (rhs 14)) =
    .ok (par c.B (rowP (column c.request 8) c.w.dwell)) := by
  have k_weight : get "weight" (env14 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env14 c = e at *
  run_page [k_weight]

/-- `not_interested = weight('not_interested_weight')` -/
theorem s15 (h : InRange c) : eval (ctx c.L) (m+133) (env15 c) (reduced% (rhs 15)) =
    .ok (par c.B (rowP (column c.request 9) c.w.notInterested)) := by
  have k_weight : get "weight" (env15 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env15 c = e at *
  run_page [k_weight]

/-- `report = weight('report_weight')` -/
theorem s16 (h : InRange c) : eval (ctx c.L) (m+132) (env16 c) (reduced% (rhs 16)) =
    .ok (par c.B (rowP (column c.request 10) c.w.report)) := by
  have k_weight : get "weight" (env16 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env16 c = e at *
  run_page [k_weight]

/-- `not_dwelled = weight('not_dwelled_weight')` -/
theorem s17 (h : InRange c) : eval (ctx c.L) (m+131) (env17 c) (reduced% (rhs 17)) =
    .ok (par c.B (rowP (column c.request 11) c.w.notDwelled)) := by
  have k_weight : get "weight" (env17 c) = some (weightF (env2 c)) := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  generalize env17 c = e at *
  run_page [k_weight]

end PythonBridge.Page
