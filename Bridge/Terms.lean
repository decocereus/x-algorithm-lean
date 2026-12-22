import Bridge.Value

/-! `weighted_terms`, `compute_weighted_score` and `fuse_heads`, for every
floating-point model. -/
namespace Bridge
open Src
variable {F : Type}

@[rust] theorem rd_i32V (fm : FloatModel F) (s : Env F) (n : Int) :
    rd fm s (i32V n) = .some (i32V n) := rfl
@[rust] theorem arith_gt_i32 (fm : FloatModel F) (s : Env F) (a b : Int) :
    arithL fm ">" (i32V a) (i32V b) s = .ok (.bool (decide (b < a))) s := by
  simp [i32V, rust]

def futureTerm (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  let t := term fm c.future_time_5m_centered_secs w.future_time_5m
  if fm.finite t then t else fm.lit 0 1

def futureFn (fm : FloatModel F) := callFn { fm, fns := [("apply", applyFn fm)] } "Self" futureTimeTerm
@[rust] theorem future_eq (fm : FloatModel F) (w : Weights F) (c : Inputs F) (s : Env F) :
    futureFn fm [.val w.enc, .val c.enc] s = .ok (.flt (futureTerm fm w c)) s := by
  simp [futureFn, rust, futureTimeTerm, futureTerm]

/-- The completion probability, clamped, or `0.0` when the video is too short. -/
def completion (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  match c.phoenix_scores.completion_score, c.min_video_duration_ms with
  | .some p, .some ms =>
    if fm.finite p && decide (w.completion_min_video_duration_ms < ms) then
      let x := if fm.lt p (fm.lit 0 1) then fm.lit 0 1 else p
      if fm.lt (fm.lit 10 1) x then fm.lit 10 1 else x
    else fm.lit 0 1
  | _, _ => fm.lit 0 1

/-- The 31 weighted heads, in source order. -/
def terms (fm : FloatModel F) (w : Weights F) (c : Inputs F) : List (String × F) :=
  let p := c.phoenix_scores
  let zero := fm.lit 0 1
  [("favorite", term fm p.favorite_score w.favorite),
   ("reply", term fm p.reply_score (replyWeight fm w c)),
   ("retweet", term fm p.retweet_score w.retweet),
   ("photo_expand", term fm p.photo_expand_score w.photo_expand),
   ("video_open", term fm p.video_open_score w.video_open),
   ("click", term fm p.click_score w.click),
   ("open_link", term fm p.open_link_score w.open_link),
   ("profile_click", term fm p.profile_click_score w.profile_click),
   ("vqv", term fm p.vqv_score (if c.vqv_eligible then w.vqv else zero)),
   ("share", term fm p.share_score w.share),
   ("share_via_dm", term fm p.share_via_dm_score w.share_via_dm),
   ("share_via_copy_link", term fm p.share_via_copy_link_score w.share_via_copy_link),
   ("dwell", term fm p.dwell_score (dwellWeight fm w c)),
   ("quote", term fm p.quote_score w.quote),
   ("quoted_click", term fm p.quoted_click_score w.quoted_click),
   ("quoted_vqv", term fm p.quoted_vqv_score
     (if c.quoted_vqv_eligible then w.quoted_vqv else zero)),
   ("dwell_time", term fm p.dwell_time w.cont_dwell_time),
   ("click_dwell_time", term fm p.click_dwell_time w.cont_click_dwell_time),
   ("video_continuation", fm.mul
     (term fm (prod fm p.video_open_score p.home_video_continuation_secs) w.video_continuation)
     (fm.add (fm.lit 10 1) (fm.mul w.completion (completion fm w c)))),
   ("user_video_continuation", term fm (prod fm p.video_open_score c.user_video_continuation_secs)
     w.user_video_continuation),
   ("profile_visit_secs", term fm (prod fm p.profile_click_score p.home_profile_visit_secs)
     w.profile_visit_secs),
   ("follow_author", term fm p.follow_author_score w.follow_author),
   ("not_interested", term fm p.not_interested_score w.not_interested),
   ("block_author", term fm p.block_author_score w.block_author),
   ("mute_author", term fm p.mute_author_score w.mute_author),
   ("report", term fm p.report_score w.report),
   ("not_dwelled", term fm p.not_dwelled_score w.not_dwelled),
   ("post_unexplored", term fm p.post_unexplored_score
     (if w.post_unexplored_include_out_of_network || c.in_network == .some true
      then w.post_unexplored else zero)),
   ("post_video", term fm p.post_video_score w.post_video),
   ("grok_analyze", term fm p.grok_analyze_score w.grok_analyze),
   ("future_time_5m", futureTerm fm w c)]

def pairV (x : String × F) : Val F := .tup [.str x.1, .flt x.2]

def termsFn (fm : FloatModel F) := callFn
  { fm, fns := [("apply", applyFn fm), ("product", productFn fm),
      ("future_time_5m_term", futureFn fm)]
    meths := [("reply_weight_for", false, replyWeightFn fm),
      ("dwell_weight_for", false, dwellWeightFn fm)] } "Self" weightedTerms

/-- `0.0 <= 1.0`, which `clamp(0.0, 1.0)` asserts. -/
def UnitOrdered (fm : FloatModel F) : Prop := fm.le (fm.lit 0 1) (fm.lit 10 1) = true

set_option maxHeartbeats 1000000 in
theorem terms_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (w : Weights F) (c : Inputs F)
    (s : Env F) :
    termsFn fm [.val w.enc, .val c.enc] s = .ok (.list ((terms fm w c).map pairV)) s := by
  simp only [UnitOrdered] at h01
  cases hc : c.phoenix_scores.completion_score with
  | none => simp [termsFn, rust, weightedTerms, terms, pairV, completion, hc]
  | some p =>
    cases hm : c.min_video_duration_ms with
    | none => simp [termsFn, rust, weightedTerms, terms, pairV, completion, hc, hm]
    | some ms =>
      by_cases hf : fm.finite p = true ∧ w.completion_min_video_duration_ms < ms
      · simp [termsFn, rust, weightedTerms, terms, pairV, completion, hc, hm, h01, hf]
      · simp [termsFn, rust, weightedTerms, terms, pairV, completion, hc, hm, hf]

/-! ### Folding the heads -/

def weightedSum (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  ((terms fm w c).map (·.2)).foldl fm.add fm.sum0

theorem asFlts_map (xs : List F) : asFlts (xs.map .flt) = .some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [asFlts, ih]

theorem sumV_flt (fm : FloatModel F) (x : F) (xs : List F) (s : Env F) :
    sumV fm ((x :: xs).map .flt) s = .ok (.flt ((x :: xs).foldl fm.add fm.sum0)) s := by
  have h := asFlts_map (x :: xs)
  simp only [List.map_cons] at h ⊢
  simp only [sumV, h, need, Option.map_some]

def weightedScoreFn (fm : FloatModel F) :=
  callFn { fm, fns := [("weighted_terms", termsFn fm)] } "Self" computeWeightedScore

theorem weightedScore_eq (fm : FloatModel F) (h01 : UnitOrdered fm) (w : Weights F)
    (c : Inputs F) (s : Env F) :
    weightedScoreFn fm [.val w.enc, .val c.enc] s = .ok (.flt (weightedSum fm w c)) s := by
  simp [weightedScoreFn, rust, computeWeightedScore, terms_eq fm h01]
  rw [mapF_eq _ pairV (·.2) .flt]
  · simp only [Res.lazy, bind_ok]
    have h := sumV_flt fm ((terms fm w c).head (by simp [terms])).2
      ((terms fm w c).tail.map (·.2))
    rw [← List.map_cons (f := fun x : String × F => x.2), List.cons_head_tail] at h
    simp only [List.map_map] at h
    simp [rust, weightedSum, h]
  · intro x _; simp [rust, pairV]

end Bridge
