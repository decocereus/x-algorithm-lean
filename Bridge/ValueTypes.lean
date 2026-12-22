import Bridge.Filters2
import Bridge.SourceValue

/-!
Lean records for the three structures the value model reads. Field names,
order and types are checked against the parsed Rust declarations below.
-/
namespace Bridge
open Src
variable {F : Type}

def u32V (n : Nat) : Val F := .int .u32 n

/-- `ValueModelWeights`. -/
structure Weights (F : Type) where
  favorite : F
  reply : F
  retweet : F
  photo_expand : F
  video_open : F
  click : F
  open_link : F
  profile_click : F
  vqv : F
  share : F
  share_via_dm : F
  share_via_copy_link : F
  dwell : F
  quote : F
  quoted_click : F
  quoted_vqv : F
  follow_author : F
  post_unexplored : F
  post_unexplored_include_out_of_network : Bool
  post_video : F
  grok_analyze : F
  completion : F
  completion_min_video_duration_ms : Int
  not_interested : F
  block_author : F
  mute_author : F
  report : F
  not_dwelled : F
  cont_dwell_time : F
  cont_click_dwell_time : F
  video_continuation : F
  user_video_continuation : F
  profile_visit_secs : F
  future_time_5m : F
  min_video_duration_ms : Int
  enable_quoted_vqv_duration_check : Bool
  bidirectional_follow_reply_weight_boost : F
  bidirectional_follow_dwell_weight_boost : F
  enable_author_diversity : Bool
  author_diversity_decay : F
  author_diversity_floor : F
  oon_rescore_in_network_replies_retweets : Bool
  multiplier_pre_offset : Bool
  multiplicative : Bool
  not_dwelled_power_exponent : F
  not_dwelled_power_offset : F
  engage_bias : F

def Weights.fields (w : Weights F) : List (String × Val F) :=
  [("favorite", .flt w.favorite), ("reply", .flt w.reply), ("retweet", .flt w.retweet),
   ("photo_expand", .flt w.photo_expand), ("video_open", .flt w.video_open),
   ("click", .flt w.click), ("open_link", .flt w.open_link),
   ("profile_click", .flt w.profile_click), ("vqv", .flt w.vqv), ("share", .flt w.share),
   ("share_via_dm", .flt w.share_via_dm), ("share_via_copy_link", .flt w.share_via_copy_link),
   ("dwell", .flt w.dwell), ("quote", .flt w.quote), ("quoted_click", .flt w.quoted_click),
   ("quoted_vqv", .flt w.quoted_vqv), ("follow_author", .flt w.follow_author),
   ("post_unexplored", .flt w.post_unexplored),
   ("post_unexplored_include_out_of_network", boolV w.post_unexplored_include_out_of_network),
   ("post_video", .flt w.post_video), ("grok_analyze", .flt w.grok_analyze),
   ("completion", .flt w.completion),
   ("completion_min_video_duration_ms", i32V w.completion_min_video_duration_ms),
   ("not_interested", .flt w.not_interested), ("block_author", .flt w.block_author),
   ("mute_author", .flt w.mute_author), ("report", .flt w.report),
   ("not_dwelled", .flt w.not_dwelled), ("cont_dwell_time", .flt w.cont_dwell_time),
   ("cont_click_dwell_time", .flt w.cont_click_dwell_time),
   ("video_continuation", .flt w.video_continuation),
   ("user_video_continuation", .flt w.user_video_continuation),
   ("profile_visit_secs", .flt w.profile_visit_secs),
   ("future_time_5m", .flt w.future_time_5m),
   ("min_video_duration_ms", i32V w.min_video_duration_ms),
   ("enable_quoted_vqv_duration_check", boolV w.enable_quoted_vqv_duration_check),
   ("bidirectional_follow_reply_weight_boost", .flt w.bidirectional_follow_reply_weight_boost),
   ("bidirectional_follow_dwell_weight_boost", .flt w.bidirectional_follow_dwell_weight_boost),
   ("enable_author_diversity", boolV w.enable_author_diversity),
   ("author_diversity_decay", .flt w.author_diversity_decay),
   ("author_diversity_floor", .flt w.author_diversity_floor), ("oon_rescore_in_network_replies_retweets", boolV w.oon_rescore_in_network_replies_retweets),
   ("multiplier_pre_offset", boolV w.multiplier_pre_offset),
   ("multiplicative", boolV w.multiplicative),
   ("not_dwelled_power_exponent", .flt w.not_dwelled_power_exponent),
   ("not_dwelled_power_offset", .flt w.not_dwelled_power_offset),
   ("engage_bias", .flt w.engage_bias)]
def Weights.enc (w : Weights F) : Val F := .struct "ValueModelWeights" w.fields

/-- `PhoenixScores`. -/
structure Scores (F : Type) where
  favorite_score : Option F
  reply_score : Option F
  retweet_score : Option F
  photo_expand_score : Option F
  video_open_score : Option F
  click_score : Option F
  open_link_score : Option F
  profile_click_score : Option F
  vqv_score : Option F
  share_score : Option F
  share_via_dm_score : Option F
  share_via_copy_link_score : Option F
  dwell_score : Option F
  quote_score : Option F
  quoted_click_score : Option F
  quoted_vqv_score : Option F
  follow_author_score : Option F
  not_interested_score : Option F
  block_author_score : Option F
  mute_author_score : Option F
  report_score : Option F
  not_dwelled_score : Option F
  post_unexplored_score : Option F
  post_video_score : Option F
  grok_analyze_score : Option F
  completion_score : Option F
  dwell_time : Option F
  click_dwell_time : Option F
  home_video_continuation_secs : Option F
  home_profile_visit_secs : Option F
  home_future_time_5m_secs : Option F

def Scores.fields (p : Scores F) : List (String × Val F) :=
  [("favorite_score", optV .flt p.favorite_score), ("reply_score", optV .flt p.reply_score),
   ("retweet_score", optV .flt p.retweet_score),
   ("photo_expand_score", optV .flt p.photo_expand_score),
   ("video_open_score", optV .flt p.video_open_score),
   ("click_score", optV .flt p.click_score), ("open_link_score", optV .flt p.open_link_score),
   ("profile_click_score", optV .flt p.profile_click_score),
   ("vqv_score", optV .flt p.vqv_score), ("share_score", optV .flt p.share_score),
   ("share_via_dm_score", optV .flt p.share_via_dm_score),
   ("share_via_copy_link_score", optV .flt p.share_via_copy_link_score),
   ("dwell_score", optV .flt p.dwell_score), ("quote_score", optV .flt p.quote_score),
   ("quoted_click_score", optV .flt p.quoted_click_score),
   ("quoted_vqv_score", optV .flt p.quoted_vqv_score),
   ("follow_author_score", optV .flt p.follow_author_score),
   ("not_interested_score", optV .flt p.not_interested_score),
   ("block_author_score", optV .flt p.block_author_score),
   ("mute_author_score", optV .flt p.mute_author_score),
   ("report_score", optV .flt p.report_score),
   ("not_dwelled_score", optV .flt p.not_dwelled_score),
   ("post_unexplored_score", optV .flt p.post_unexplored_score),
   ("post_video_score", optV .flt p.post_video_score),
   ("grok_analyze_score", optV .flt p.grok_analyze_score),
   ("completion_score", optV .flt p.completion_score), ("dwell_time", optV .flt p.dwell_time),
   ("click_dwell_time", optV .flt p.click_dwell_time),
   ("home_video_continuation_secs", optV .flt p.home_video_continuation_secs),
   ("home_profile_visit_secs", optV .flt p.home_profile_visit_secs),
   ("home_future_time_5m_secs", optV .flt p.home_future_time_5m_secs)]
def Scores.enc (p : Scores F) : Val F := .struct "PhoenixScores" p.fields

/-- `CandidateScoringInputs`. -/
structure Inputs (F : Type) where
  phoenix_scores : Scores F
  author_id : Nat
  in_network : Option Bool
  is_reply : Bool
  is_retweet : Bool
  is_mutual_follow_author : Bool
  vqv_eligible : Bool
  quoted_vqv_eligible : Bool
  min_video_duration_ms : Option Int
  cold_start_lift_to_rank : Option Nat
  weighted_score : Option F
  author_exploration_bonus : F
  user_video_continuation_secs : Option F
  future_time_5m_centered_secs : Option F

def Inputs.fields (c : Inputs F) : List (String × Val F) :=
  [("phoenix_scores", c.phoenix_scores.enc), ("author_id", u64 c.author_id),
   ("in_network", optV boolV c.in_network), ("is_reply", boolV c.is_reply),
   ("is_retweet", boolV c.is_retweet),
   ("is_mutual_follow_author", boolV c.is_mutual_follow_author),
   ("vqv_eligible", boolV c.vqv_eligible),
   ("quoted_vqv_eligible", boolV c.quoted_vqv_eligible),
   ("min_video_duration_ms", optV i32V c.min_video_duration_ms),
   ("cold_start_lift_to_rank", optV u32V c.cold_start_lift_to_rank),
   ("weighted_score", optV .flt c.weighted_score),
   ("author_exploration_bonus", .flt c.author_exploration_bonus),
   ("user_video_continuation_secs", optV .flt c.user_video_continuation_secs),
   ("future_time_5m_centered_secs", optV .flt c.future_time_5m_centered_secs)]
def Inputs.enc (c : Inputs F) : Val F := .struct "CandidateScoringInputs" c.fields

/-- Whether a value has a declared field type. Collections are not needed here. -/
def hasTy : Rs → Val F → Bool
  | .ty n as, v =>
    if n = "Option" then match v, as with
      | .none, _ => true
      | .some u, .cons t _ => hasTy t u
      | _, _ => false
    else match v with
      | .flt _ => n == "f64"
      | .bool _ => n == "bool"
      | .int t _ => intTyOf n == .some t
      | .struct m _ => n == m
      | _ => false
  | _, _ => false

/-- The record has exactly the declared fields, in order, with declared types. -/
def conforms : Rs → List (String × Val F) → Bool
  | .nil, [] => true
  | .cons (.param (.var f) t) r, (g, v) :: fs => f == g && hasTy t v && conforms r fs
  | _, _ => false

def declFields : Rs → Rs
  | .structDecl _ fs => fs
  | _ => .nil

theorem hasTy_optF (x : Option F) : hasTy (.ty "Option" (.cons (.ty "f64" .nil) .nil)) (optV .flt x) = true := by
  cases x <;> simp [hasTy, optV]
theorem hasTy_optB (x : Option Bool) :
    hasTy (.ty "Option" (.cons (.ty "bool" .nil) .nil)) (optV boolV x : Val F) = true := by
  cases x <;> simp [hasTy, optV, boolV]
theorem hasTy_optI (x : Option Int) :
    hasTy (.ty "Option" (.cons (.ty "i32" .nil) .nil)) (optV i32V x : Val F) = true := by
  cases x <;> simp [hasTy, optV, i32V, intTyOf]
theorem hasTy_optU (x : Option Nat) :
    hasTy (.ty "Option" (.cons (.ty "u32" .nil) .nil)) (optV u32V x : Val F) = true := by
  cases x <;> simp [hasTy, optV, u32V, intTyOf]

theorem weights_conform (w : Weights F) : conforms (declFields weightsDecl) w.fields = true := by
  simp [weightsDecl, declFields, Weights.fields, conforms, hasTy, boolV, i32V, intTyOf]
theorem scores_conform (p : Scores F) : conforms (declFields scoresDecl) p.fields = true := by
  simp [scoresDecl, declFields, Scores.fields, conforms, hasTy_optF]
theorem inputs_conform (c : Inputs F) : conforms (declFields inputsDecl) c.fields = true := by
  simp [inputsDecl, declFields, Inputs.fields, conforms, hasTy_optF, hasTy_optB, hasTy_optI,
    hasTy_optU, hasTy, u64, boolV, Scores.enc, intTyOf]

/-! Field access and opacity, so that symbolic execution keeps records folded. -/
section
variable (fm : FloatModel F) (s : Env F) (f : String) (t : Rs)
@[rust] theorem fieldV_weights (w : Weights F) : fieldV f w.enc = assoc f w.fields := rfl
@[rust] theorem fieldV_scores (w : Scores F) : fieldV f w.enc = assoc f w.fields := rfl
@[rust] theorem fieldV_inputs (w : Inputs F) : fieldV f w.enc = assoc f w.fields := rfl
@[rust] theorem rd_weights (w : Weights F) : rd fm s w.enc = .some w.enc := rfl
@[rust] theorem rd_scores (w : Scores F) : rd fm s w.enc = .some w.enc := rfl
@[rust] theorem rd_inputs (w : Inputs F) : rd fm s w.enc = .some w.enc := rfl
@[rust] theorem coerce_weights (w : Weights F) : coerce t w.enc = w.enc := by
  induction t with | addr t ih => exact ih | _ => rfl
@[rust] theorem coerce_scores (w : Scores F) : coerce t w.enc = w.enc := by
  induction t with | addr t ih => exact ih | _ => rfl
@[rust] theorem coerce_inputs (w : Inputs F) : coerce t w.enc = w.enc := by
  induction t with | addr t ih => exact ih | _ => rfl
@[rust] theorem coerce_flt (x : F) : coerce t (.flt x) = .flt x := by
  induction t with | addr t ih => exact ih | _ => rfl
@[rust] theorem coerce_optFlt (x : Option F) : coerce t (optV .flt x) = optV .flt x := by
  induction t with
  | addr t ih => exact ih
  | ty n as => cases x with
    | none => rfl
    | some x => cases as <;> simp [optV, coerce, coerce_flt]
  | _ => rfl
@[rust] theorem rd_boolV (b : Bool) : rd fm s (boolV b) = .some (.bool b) := rfl
@[rust] theorem asBool_boolV (b : Bool) : asBool (boolV b) s = .ok b s := rfl
end
attribute [rust] Weights.fields Scores.fields Inputs.fields

end Bridge
