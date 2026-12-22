import Bridge.Terms
import Bridge.SourceParams

/-! The declared parameter defaults, run through `weights_from_params`. -/
namespace Bridge
open Src
variable {F : Type}

/-- The parameter table given by a file of `param!` declarations. -/
def featureTable (fm : FloatModel F) : Rs → List (String × Val F)
  | .cons (.feature n t e) r => match eval { fm } e [] with
    | .ok v _ => (n, coerce t v) :: featureTable fm r
    | _ => featureTable fm r
  | _ => []

/-- The weights that result from every default. -/
def defaults (fm : FloatModel F) : Weights F where
  favorite := fm.lit 708 3
  reply := fm.lit 50 1
  retweet := fm.lit 10 1
  photo_expand := fm.lit 5 2
  video_open := fm.lit 0 1
  click := fm.lit 274 3
  open_link := fm.lit 2 1
  profile_click := fm.lit 0 1
  vqv := fm.lit 0 1
  share := fm.lit 2118 3
  share_via_dm := fm.lit 50 1
  share_via_copy_link := fm.lit 200 1
  dwell := fm.lit 5 2
  quote := fm.lit 70 1
  quoted_click := fm.lit 5 2
  quoted_vqv := fm.lit 0 1
  follow_author := fm.lit 40 1
  post_unexplored := fm.lit 2 2
  post_unexplored_include_out_of_network := true
  post_video := fm.lit 250 1
  grok_analyze := fm.lit 0 1
  completion := fm.lit 0 1
  completion_min_video_duration_ms := 30000
  not_interested := fm.neg (fm.lit 618 1)
  block_author := fm.neg (fm.lit 312 1)
  mute_author := fm.neg (fm.lit 588 1)
  report := fm.neg (fm.lit 2340 1)
  not_dwelled := fm.neg (fm.lit 2 2)
  cont_dwell_time := fm.lit 75 4
  cont_click_dwell_time := fm.lit 385 3
  video_continuation := fm.lit 5 3
  user_video_continuation := fm.lit 0 1
  profile_visit_secs := fm.lit 1 2
  future_time_5m := fm.lit 225 6
  min_video_duration_ms := 10000
  enable_quoted_vqv_duration_check := false
  bidirectional_follow_reply_weight_boost := fm.lit 150 1
  bidirectional_follow_dwell_weight_boost := fm.lit 0 1
  enable_author_diversity := true
  author_diversity_decay := fm.lit 5 1
  author_diversity_floor := fm.lit 25 2
  oon_rescore_in_network_replies_retweets := true
  multiplier_pre_offset := false
  multiplicative := false
  not_dwelled_power_exponent := fm.lit 0 1
  not_dwelled_power_offset := fm.max (fm.lit 0 1) (fm.lit 1 2)
  engage_bias := fm.lit 0 1

/-- What `set_multiplicative` does to the weights. -/
def withMode (fm : FloatModel F) (w : Weights F) (mode : String) (e o b : F) : Weights F :=
  { w with
    multiplicative := decide (mode = "multiplicative")
    not_dwelled_power_exponent := if fm.finite e then e else fm.lit 0 1
    not_dwelled_power_offset := fm.max o (fm.lit 1 2)
    engage_bias := if fm.finite b then b else fm.lit 0 1 }

def setMultFn (fm : FloatModel F) := callFn { fm, consts := vmConsts fm } "Self" setMultiplicative
theorem setMult_eq (fm : FloatModel F) (w : Weights F) (m : String) (a b c : F)
    (e₁ e₂ : String × Val F) :
    setMultFn fm [.val (.ref 2 []), .val (.str m), .val (.flt a), .val (.flt b), .val (.flt c)]
      [("weights", w.enc), e₁, e₂] =
        .ok .unit [("weights", (withMode fm w m a b c).enc), e₁, e₂] := by
  cases h1 : fm.finite a <;> cases h2 : fm.finite c <;>
  simp [setMultFn, setMultiplicative, vmConsts, rust, withMode, h1, h2, Weights.enc,
    Weights.fields, boolV]

@[rust] theorem isRef_weights (w : Weights F) : isRef w.enc = false := rfl
@[rust] theorem isRef_flt (x : F) : isRef (.flt x) = false := rfl
@[rust] theorem isRef_str (x : String) : isRef (.str x : Val F) = false := rfl

def perturbedFn (fm : FloatModel F) := callFn { fm } "Self" perturbed
theorem perturbed_eq (fm : FloatModel F) (w : Weights F) (s : Env F) (salt : String) (v : Nat)
    (x : F) (h : fm.le x (fm.lit 0 1) = true) :
    perturbedFn fm [.val w.enc, .val (.flt x), .val (.str salt), .val (u64 v)] s =
      .ok w.enc s := by
  simp [perturbedFn, perturbed, rust, h]

def paramCtx (fm : FloatModel F) : Ctx F :=
  { fm
    decls := [("ValueModelWeights", declFields weightsDecl)]
    meths := [("set_multiplicative", true, setMultFn fm), ("perturbed", false, perturbedFn fm)] }

/-- The weights before `set_multiplicative`: `Default::default()` for its four fields. -/
def initial (fm : FloatModel F) : Weights F :=
  { defaults fm with
    not_dwelled_power_exponent := fm.lit 0 0, not_dwelled_power_offset := fm.lit 0 0
    engage_bias := fm.lit 0 0 }

def paramEnv (fm : FloatModel F) (viewer : Nat) : Env F :=
  [("viewer_id", u64 viewer), ("params", .struct "Params" (featureTable fm vmParams))]

/-- `h0` is `0.0 <= 0.0` and `hf` is `(0.0).is_finite()`. -/
theorem defaults_source (fm : FloatModel F) (h0 : fm.le (fm.lit 0 1) (fm.lit 0 1) = true)
    (hf : fm.finite (fm.lit 0 1) = true) (viewer : Nat) :
    run (paramCtx fm) weightsFromParams
      [.struct "Params" (featureTable fm vmParams), u64 viewer] = .some (defaults fm).enc := by
  rw [weightsFromParams]
  generalize hi : Rs.struct "ValueModelWeights" _ _ = init
  have h : eval (paramCtx fm) init (paramEnv fm viewer) =
      .ok (initial fm).enc (paramEnv fm viewer) := by
    subst hi
    simp [paramCtx, paramEnv, vmParams, featureTable, rust, weightsDecl, declFields]
    rfl
  have p1 : assoc "ValueModelMode" (featureTable fm vmParams) = .some (.str "weighted") := rfl
  have p2 : assoc "NotDwelledPowerExponent" (featureTable fm vmParams) =
    .some (.flt (fm.lit 0 1)) := rfl
  have p3 : assoc "NotDwelledPowerOffset" (featureTable fm vmParams) =
    .some (.flt (fm.lit 0 1)) := rfl
  have p4 : assoc "MultiplicativeVmEngageBias" (featureTable fm vmParams) =
    .some (.flt (fm.lit 0 1)) := rfl
  have p5 : assoc "WeightPerturbationSigma" (featureTable fm vmParams) =
    .some (.flt (fm.lit 0 1)) := rfl
  have p6 : assoc "WeightPerturbationSalt" (featureTable fm vmParams) = .some (.str "") := rfl
  clear hi
  have hw : withMode fm (initial fm) "weighted" (fm.lit 0 1) (fm.lit 0 1) (fm.lit 0 1) =
      defaults fm := by simp [withMode, initial, hf, defaults]
  have hs := setMult_eq fm (initial fm) "weighted" (fm.lit 0 1) (fm.lit 0 1) (fm.lit 0 1)
  have hp := fun s salt v => perturbed_eq fm (defaults fm) s salt v (fm.lit 0 1) h0
  rw [hw] at hs
  simp only [paramCtx, paramEnv, Weights.enc] at h hs hp ⊢
  generalize (initial fm).fields = w₀ at *
  generalize (defaults fm).fields = w₁ at *
  generalize featureTable fm vmParams = t at *
  simp [rust, h, hs, hp, p1, p2, p3, p4, p5, p6]

end Bridge
