import PythonSource.PageParts

/-! `page_serve_weighted_score`: calls of its two helpers, and its variables after each statement. -/
namespace PythonBridge.Page
variable (c : Call)

theorem head_call (N a : Nat) (hN : 20 ≤ N) (h : a < c.A) : apply (ctx c.L) N (headF (env1 c)) [.e (.q (a : Rat))] [] =
    .ok (mat c.B c.K fun i j => .q (c.L.sigmoid (c.logit i j a))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact head_eq c.L n _ c.B c.K c.A c.logit a h rfl rfl rfl
theorem w_favorite (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "favorite_weight"] [] =
    .ok (par c.B (rowP (column c.request 0) c.w.favorite)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 0 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_reply (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "reply_weight"] [] =
    .ok (par c.B (rowP (column c.request 1) c.w.reply)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 1 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_retweet (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "retweet_weight"] [] =
    .ok (par c.B (rowP (column c.request 2) c.w.retweet)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 2 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_click (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "click_weight"] [] =
    .ok (par c.B (rowP (column c.request 3) c.w.click)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 3 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_profileClick (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "profile_click_weight"] [] =
    .ok (par c.B (rowP (column c.request 4) c.w.profileClick)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 4 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_vqv (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "vqv_weight"] [] =
    .ok (par c.B (rowP (column c.request 5) c.w.vqv)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 5 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_share (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "share_weight"] [] =
    .ok (par c.B (rowP (column c.request 6) c.w.share)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 6 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_quot (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "quote_weight"] [] =
    .ok (par c.B (rowP (column c.request 7) c.w.quot)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 7 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_dwell (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "cont_dwell_time_weight"] [] =
    .ok (par c.B (rowP (column c.request 8) c.w.dwell)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 8 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_notInterested (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "not_interested_weight"] [] =
    .ok (par c.B (rowP (column c.request 9) c.w.notInterested)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 9 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_report (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "report_weight"] [] =
    .ok (par c.B (rowP (column c.request 10) c.w.report)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 10 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_notDwelled (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "not_dwelled_weight"] [] =
    .ok (par c.B (rowP (column c.request 11) c.w.notDwelled)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 11 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_minVideo (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "min_video_duration_ms"] [] =
    .ok (par c.B (rowP (column c.request 12) c.w.minVideo)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 12 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_shareDm (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "share_via_dm_weight"] [] =
    .ok (par c.B (rowP (column c.request 13) c.w.shareDm)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 13 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_shareLink (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "share_via_copy_link_weight"] [] =
    .ok (par c.B (rowP (column c.request 14) c.w.shareLink)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 14 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl
theorem w_completion (N : Nat) (hN : 60 ≤ N) : apply (ctx c.L) N (weightF (env2 c)) [.str "completion_weight"] [] =
    .ok (par c.B (rowP (column c.request 15) c.w.completion)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact weight_eq c.L n _ c.B c.w c.offset c.request _ 15 _ (by decide) rfl (fun _ => rfl) rfl rfl rfl rfl rfl

/-- Weights in force for request `i`. Columns follow `RANKING_SCORE_WEIGHT_FIELDS`. -/
def weights (i : Nat) : Weights where
  favorite := given (column c.request 0) c.w.favorite i
  reply := given (column c.request 1) c.w.reply i
  retweet := given (column c.request 2) c.w.retweet i
  click := given (column c.request 3) c.w.click i
  profileClick := given (column c.request 4) c.w.profileClick i
  vqv := given (column c.request 5) c.w.vqv i
  share := given (column c.request 6) c.w.share i
  quot := given (column c.request 7) c.w.quot i
  dwell := given (column c.request 8) c.w.dwell i
  notInterested := given (column c.request 9) c.w.notInterested i
  report := given (column c.request 10) c.w.report i
  notDwelled := given (column c.request 11) c.w.notDwelled i
  minVideo := given (column c.request 12) c.w.minVideo i
  shareDm := given (column c.request 13) c.w.shareDm i
  shareLink := given (column c.request 14) c.w.shareLink i
  completion := given (column c.request 15) c.w.completion i
/-- Predictions for post `j` of request `i`: `sigmoid` of the logit of each named action. -/
def post (i j : Nat) : Post where
  favorite := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "SERVER_TWEET_FAV"))
  reply := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "SERVER_TWEET_REPLY"))
  retweet := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "SERVER_TWEET_RETWEET"))
  click := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_CLICK"))
  profileClick := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_CLICK_PROFILE"))
  vqv := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_VIDEO_QUALITY_VIEW"))
  share := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_SHARE"))
  shareDm := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_CLICK_SEND_VIA_DIRECT_MESSAGE"))
  shareLink := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_SHARE_VIA_COPY_LINK"))
  quot := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "SERVER_TWEET_QUOTE"))
  completed := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_NOTIFICATION_SENT"))
  notInterested := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_NOT_INTERESTED_IN"))
  report := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_REPORT"))
  notDwelled := c.L.sigmoid (c.logit i j (c.L.enum "ActionName" "CLIENT_TWEET_RECAP_NOT_DWELLED"))
  dwell := c.cont i j (c.L.enum "ContinuousActionName" "DWELL_TIME")
  duration := c.dur i j
/-- Options of request `i`. -/
def options (i : Nat) : Options where
  exponent := given c.exponent 0 i
  offset := given c.powerOffset 0 i
  bias := given c.bias 0 i
  multiplicative := given c.mult 0 i
  watch := given c.watch 0 i
  cap := given c.cap 60 i
  linear := given c.linear 0 i
local notation "W" => weights c
local notation "P" => post c
local notation "O" => options c

/-- The enum numbers that the source uses lie inside the arrays. -/
structure InRange : Prop where
  favorite : c.L.enum "ActionName" "SERVER_TWEET_FAV" < c.A
  reply : c.L.enum "ActionName" "SERVER_TWEET_REPLY" < c.A
  retweet : c.L.enum "ActionName" "SERVER_TWEET_RETWEET" < c.A
  click : c.L.enum "ActionName" "CLIENT_TWEET_CLICK" < c.A
  profileClick : c.L.enum "ActionName" "CLIENT_TWEET_CLICK_PROFILE" < c.A
  vqv : c.L.enum "ActionName" "CLIENT_TWEET_VIDEO_QUALITY_VIEW" < c.A
  share : c.L.enum "ActionName" "CLIENT_TWEET_SHARE" < c.A
  shareDm : c.L.enum "ActionName" "CLIENT_TWEET_CLICK_SEND_VIA_DIRECT_MESSAGE" < c.A
  shareLink : c.L.enum "ActionName" "CLIENT_TWEET_SHARE_VIA_COPY_LINK" < c.A
  quot : c.L.enum "ActionName" "SERVER_TWEET_QUOTE" < c.A
  completed : c.L.enum "ActionName" "CLIENT_NOTIFICATION_SENT" < c.A
  notInterested : c.L.enum "ActionName" "CLIENT_TWEET_NOT_INTERESTED_IN" < c.A
  report : c.L.enum "ActionName" "CLIENT_TWEET_REPORT" < c.A
  notDwelled : c.L.enum "ActionName" "CLIENT_TWEET_RECAP_NOT_DWELLED" < c.A
  dwell : c.L.enum "ContinuousActionName" "DWELL_TIME" < c.D

abbrev mq (f : Nat → Nat → Rat) : Val := mat c.B c.K fun i j => .q (f i j)
/-- `skip` before the optional linear discount. -/
def skip0 (rpow : Rat → Rat → Rat) (p : Post) (o : Options) : Rat :=
  if o.exponent = 0 then 1 else power rpow (max (p.notDwelled + max o.offset (1/100)) (1/1000000)) o.exponent

/-! Sums of weights, one number for each request. -/
def addPositiveP : Par := ((((((((((((rowP (column c.request 0) c.w.favorite).map2 E.add (rowP (column c.request 1) c.w.reply)).map2 E.add (rowP (column c.request 2) c.w.retweet)).map2 E.add (rowP (column c.request 3) c.w.click)).map2 E.add (rowP (column c.request 4) c.w.profileClick)).map2 E.add (rowP (column c.request 5) c.w.vqv)).map2 E.add (rowP (column c.request 6) c.w.share)).map2 E.add (rowP (column c.request 13) c.w.shareDm)).map2 E.add (rowP (column c.request 14) c.w.shareLink)).map2 E.add (rowP (column c.request 7) c.w.quot)).map2 E.add (rowP (column c.request 15) c.w.completion)).map2 E.add ((rowP (column c.request 11) c.w.notDwelled).map2 E.max (.of (.q 0))))
def addNegativeP : Par := ((((rowP (column c.request 9) c.w.notInterested).map2 E.add (rowP (column c.request 10) c.w.report)).map2 E.add ((rowP (column c.request 11) c.w.notDwelled).map2 E.min (.of (.q 0)))).map1 E.neg)
def mulPositiveP : Par := ((((addPositiveP c).map2 E.sub ((rowP (column c.request 11) c.w.notDwelled).map2 E.max (.of (.q 0)))).map2 E.sub (rowP (column c.request 5) c.w.vqv)).map2 E.add (rowP c.bias 0))
def mulNegativeP : Par := (((rowP (column c.request 9) c.w.notInterested).map2 E.add (rowP (column c.request 10) c.w.report)).map1 E.neg)
def positiveP : Par := (.map3 E.sel ((rowP c.mult 0).map2 E.gt (.of (.q (1/2)))) (mulPositiveP c) (addPositiveP c))
def negativeP : Par := (.map3 E.sel ((rowP c.mult 0).map2 E.gt (.of (.q (1/2)))) (mulNegativeP c) (addNegativeP c))
def totalP : Par := ((positiveP c).map2 E.add (negativeP c))

/-! ## Variables after each statement -/

def env3 : Env := ("weight", weightF (env2 c)) :: env2 c
def env4 : Env := ("favorite", par c.B (rowP (column c.request 0) c.w.favorite)) :: env3 c
def env5 : Env := ("reply", par c.B (rowP (column c.request 1) c.w.reply)) :: env4 c
def env6 : Env := ("retweet", par c.B (rowP (column c.request 2) c.w.retweet)) :: env5 c
def env7 : Env := ("click", par c.B (rowP (column c.request 3) c.w.click)) :: env6 c
def env8 : Env := ("profile_click", par c.B (rowP (column c.request 4) c.w.profileClick)) :: env7 c
def env9 : Env := ("vqv", par c.B (rowP (column c.request 5) c.w.vqv)) :: env8 c
def env10 : Env := ("share", par c.B (rowP (column c.request 6) c.w.share)) :: env9 c
def env11 : Env := ("share_via_dm", par c.B (rowP (column c.request 13) c.w.shareDm)) :: env10 c
def env12 : Env := ("share_via_copy_link", par c.B (rowP (column c.request 14) c.w.shareLink)) :: env11 c
def env13 : Env := ("quote", par c.B (rowP (column c.request 7) c.w.quot)) :: env12 c
def env14 : Env := ("completion", par c.B (rowP (column c.request 15) c.w.completion)) :: env13 c
def env15 : Env := ("cont_dwell_time", par c.B (rowP (column c.request 8) c.w.dwell)) :: env14 c
def env16 : Env := ("not_interested", par c.B (rowP (column c.request 9) c.w.notInterested)) :: env15 c
def env17 : Env := ("report", par c.B (rowP (column c.request 10) c.w.report)) :: env16 c
def env18 : Env := ("not_dwelled", par c.B (rowP (column c.request 11) c.w.notDwelled)) :: env17 c
def env19 : Env := ("vqv_w", mq c fun i j => if (W i).minVideo < (P i j).duration then (W i).vqv else 0) :: env18 c
def env20 : Env := ("vqv_term", mq c fun i j => vqvTerm (W i) (P i j)) :: env19 c
def env21 : Env := ("completion_w", mq c fun i j => if 30000 < (P i j).duration then (W i).completion else 0) :: env20 c
def env22 : Env := ("completion_term", mq c fun i j => (if 30000 < (P i j).duration then (W i).completion else 0) * (P i j).completed) :: env21 c
def env23 : Env := ("engage", mq c fun i j => engage (W i) (P i j)) :: env22 c
def env24 : Env := ("dwell_term", mq c fun i j => (W i).dwell * (P i j).dwell) :: env23 c
def env25 : Env := ("not_dwelled_p", mq c fun i j => (P i j).notDwelled) :: env24 c
def env26 : Env := ("raw_add", mq c fun i j => rawAdd (W i) (P i j)) :: env25 c
def env27 : Env := ("use_mult", par c.B ((rowP c.mult 0).map2 E.gt (.of (.q (1/2))))) :: env26 c
def env28 : Env := ("exp", par c.B (rowP c.exponent 0)) :: env27 c
def env29 : Env := ("off", par c.B ((rowP c.powerOffset 0).map2 E.max (.of (.q (1/100))))) :: env28 c
def env30 : Env := ("skip", mq c fun i j => skip0 c.L.rpow (P i j) (O i)) :: env29 c
def env31 : Env := match c.linear with
  | none => env30 c
  | some _ => ("skip", mq c fun i j => skip c.L.rpow (P i j) (O i)) :: ("lam", par c.B (rowP c.linear 0)) :: env30 c
def env32 : Env := ("engage_b", mq c fun i j => engage (W i) (P i j) + (O i).bias) :: env31 c
def env33 : Env := ("exp_w", par c.B (rowP c.watch 0)) :: env32 c
def env34 : Env := ("cap", par c.B (rowP c.cap 60)) :: env33 c
def env35 : Env := ("cap", par c.B (.map3 E.sel ((rowP c.cap 60).map2 E.gt (.of (.q 0))) (rowP c.cap 60) (.of (.q 60)))) :: env34 c
def env36 : Env := ("duration_secs", mq c fun i j => (P i j).duration / 1000) :: env35 c
def env37 : Env := ("eligible", mat c.B c.K fun i j => .b (decide ((W i).minVideo < (P i j).duration))) :: env36 c
def env38 : Env := ("expected_term", mq c fun i j => (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i))) :: env37 c
def env39 : Env := ("expected_term", mq c fun i j => if (W i).minVideo < (P i j).duration then (O i).watch * (P i j).vqv * min ((P i j).duration / 1000) (Page.cap (O i)) else 0) :: env38 c
def env40 : Env := ("vqv_or_expected", mq c fun i j => watchTerm (W i) (P i j) (O i)) :: env39 c
def env41 : Env := ("time", mq c fun i j => time (W i) (P i j) (O i)) :: env40 c
def env42 : Env := ("raw_mul", mq c fun i j => rawMul c.L.rpow (W i) (P i j) (O i)) :: env41 c
def env43 : Env := ("raw", mq c fun i j => raw c.L.rpow (W i) (P i j) (O i)) :: env42 c
def env44 : Env := ("add_positive", par c.B (addPositiveP c)) :: env43 c
def env45 : Env := ("add_negative", par c.B (addNegativeP c)) :: env44 c
def env46 : Env := ("mul_positive", par c.B (mulPositiveP c)) :: env45 c
def env47 : Env := ("mul_negative", par c.B (mulNegativeP c)) :: env46 c
def env48 : Env := ("positive_sum", par c.B (positiveP c)) :: env47 c
def env49 : Env := ("negative_sum", par c.B (negativeP c)) :: env48 c
def env50 : Env := ("total_sum", par c.B (totalP c)) :: env49 c
end PythonBridge.Page
