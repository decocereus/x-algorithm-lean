import LocalValueProof.Source
import LocalValueProof.Fuse
import ScoringInputProof.Encode

/-!
The home mixer's `weights_for`, `scoring_inputs` and `weighted_score`, and the ranker's `weights_from_params`, run from their
text on **one parameter table**.

A record is any list of fields that has the ones read here, so the results apply to the encodings of other modules.
-/
namespace LocalValueProof
open Bridge Bridge.Machine
open ForYou.Scoring (Arith Libm Post')
open ScoringInputs (ofS ofC)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-! ## 1. One parameter table for both sides -/

/-- The value-model parameters. `raw` has one field for each parameter that is a weight or a gate. Its last four fields are not
parameters and nobody reads them. -/
structure Knobs (α : Type) where
  raw : Weights α
  mode : String
  exponent : α
  offset : α
  bias : α
  sigma : α
  salt : String

/-- The parameters that both sides read. -/
structure Shared (t : List (String × Val α)) (K : Knobs α) : Prop where
  favorite : assoc "FavoriteWeight" t = some (.flt K.raw.favorite)
  reply : assoc "ReplyWeight" t = some (.flt K.raw.reply)
  retweet : assoc "RetweetWeight" t = some (.flt K.raw.retweet)
  photo_expand : assoc "PhotoExpandWeight" t = some (.flt K.raw.photo_expand)
  video_open : assoc "VideoOpenWeight" t = some (.flt K.raw.video_open)
  click : assoc "ClickWeight" t = some (.flt K.raw.click)
  open_link : assoc "OpenLinkWeight" t = some (.flt K.raw.open_link)
  profile_click : assoc "ProfileClickWeight" t = some (.flt K.raw.profile_click)
  vqv : assoc "VqvWeight" t = some (.flt K.raw.vqv)
  share : assoc "ShareWeight" t = some (.flt K.raw.share)
  share_via_dm : assoc "ShareViaDmWeight" t = some (.flt K.raw.share_via_dm)
  share_via_copy_link : assoc "ShareViaCopyLinkWeight" t = some (.flt K.raw.share_via_copy_link)
  dwell : assoc "DwellWeight" t = some (.flt K.raw.dwell)
  quote : assoc "QuoteWeight" t = some (.flt K.raw.quote)
  quoted_click : assoc "QuotedClickWeight" t = some (.flt K.raw.quoted_click)
  quoted_vqv : assoc "QuotedVqvWeight" t = some (.flt K.raw.quoted_vqv)
  follow_author : assoc "FollowAuthorWeight" t = some (.flt K.raw.follow_author)
  post_unexplored : assoc "PostUnexploredWeight" t = some (.flt K.raw.post_unexplored)
  post_video : assoc "PostVideoWeight" t = some (.flt K.raw.post_video)
  grok_analyze : assoc "GrokAnalyzeWeight" t = some (.flt K.raw.grok_analyze)
  completion : assoc "CompletionWeight" t = some (.flt K.raw.completion)
  completion_min : assoc "CompletionMinVideoDurationMs" t = some (i32V K.raw.completion_min_video_duration_ms)
  not_interested : assoc "NotInterestedWeight" t = some (.flt K.raw.not_interested)
  block_author : assoc "BlockAuthorWeight" t = some (.flt K.raw.block_author)
  mute_author : assoc "MuteAuthorWeight" t = some (.flt K.raw.mute_author)
  report : assoc "ReportWeight" t = some (.flt K.raw.report)
  not_dwelled : assoc "NotDwelledWeight" t = some (.flt K.raw.not_dwelled)
  cont_dwell_time : assoc "ContDwellTimeWeight" t = some (.flt K.raw.cont_dwell_time)
  cont_click_dwell_time : assoc "ContClickDwellTimeWeight" t = some (.flt K.raw.cont_click_dwell_time)
  min_video : assoc "MinVideoDurationMs" t = some (i32V K.raw.min_video_duration_ms)
  quoted_check : assoc "EnableQuotedVqvDurationCheck" t = some (boolV K.raw.enable_quoted_vqv_duration_check)
  reply_boost : assoc "BidirectionalFollowReplyWeightBoost" t = some (.flt K.raw.bidirectional_follow_reply_weight_boost)
  dwell_boost : assoc "BidirectionalFollowDwellWeightBoost" t = some (.flt K.raw.bidirectional_follow_dwell_weight_boost)
  mode : assoc "ValueModelMode" t = some (.str K.mode)
  exponent : assoc "NotDwelledPowerExponent" t = some (.flt K.exponent)
  offset : assoc "NotDwelledPowerOffset" t = some (.flt K.offset)
  bias : assoc "MultiplicativeVmEngageBias" t = some (.flt K.bias)

/-- And those that only the ranker reads. -/
structure Full (t : List (String × Val α)) (K : Knobs α) : Prop extends Shared t K where
  unexplored_out : assoc "PostUnexploredIncludeOutOfNetwork" t = some (boolV K.raw.post_unexplored_include_out_of_network)
  video_continuation : assoc "VideoContinuationWeight" t = some (.flt K.raw.video_continuation)
  user_video_continuation : assoc "UserVideoContinuationWeight" t = some (.flt K.raw.user_video_continuation)
  profile_visit_secs : assoc "ProfileVisitSecsWeight" t = some (.flt K.raw.profile_visit_secs)
  future_time_5m : assoc "FutureTime5mWeight" t = some (.flt K.raw.future_time_5m)
  diversity : assoc "EnableAuthorDiversity" t = some (boolV K.raw.enable_author_diversity)
  decay : assoc "AuthorDiversityDecay" t = some (.flt K.raw.author_diversity_decay)
  floor : assoc "AuthorDiversityFloor" t = some (.flt K.raw.author_diversity_floor)
  rescore : assoc "EnableOonRescoreForInNetworkRepliesRetweets" t = some (boolV K.raw.oon_rescore_in_network_replies_retweets)
  pre_offset : assoc "MultiplierPreOffset" t = some (boolV K.raw.multiplier_pre_offset)
  sigma : assoc "WeightPerturbationSigma" t = some (.flt K.sigma)
  salt : assoc "WeightPerturbationSalt" t = some (.str K.salt)

/-! ## 2. The two weight records -/

/-- `..Default::default()` for the fields that no parameter gives. -/
def unset (fm : FloatModel α) (w : Weights α) : Weights α :=
  { w with multiplicative := false, not_dwelled_power_exponent := fm.lit 0 0, not_dwelled_power_offset := fm.lit 0 0, engage_bias := fm.lit 0 0 }

/-- The ten fields that `weights_for` fixes. -/
def fixed (fm : FloatModel α) (w : Weights α) : Weights α :=
  { w with
    post_unexplored_include_out_of_network := false
    video_continuation := fm.lit 0 1
    user_video_continuation := fm.lit 0 1
    profile_visit_secs := fm.lit 0 1
    future_time_5m := fm.lit 0 1
    enable_author_diversity := false
    author_diversity_decay := fm.lit 10 1
    author_diversity_floor := fm.lit 10 1
    oon_rescore_in_network_replies_retweets := false
    multiplier_pre_offset := false }

/-- What `weights_for` returns. -/
def homeW (fm : FloatModel α) (K : Knobs α) : Weights α := withMode fm (unset fm (fixed fm K.raw)) K.mode K.exponent K.offset K.bias
/-- What `weights_from_params` returns without a perturbation. -/
def rankW (fm : FloatModel α) (K : Knobs α) : Weights α := withMode fm (unset fm K.raw) K.mode K.exponent K.offset K.bias

def homeCtx (fm : FloatModel α) : Ctx α :=
  { fm, decls := [("ValueModelWeights", declFields Bridge.Src.weightsDecl)], meths := [("set_multiplicative", true, setMultFn fm)] }

/-- The parsed `weights_for`. -/
def weightsFn (fm : FloatModel α) := callFn (homeCtx fm) "Self" Src.weightsFor

/-- A query, as far as the scorer reads it: the parameters and the follower count of the viewer. -/
structure QueryHas (fq : List (String × Val α)) (t : List (String × Val α)) (followers : Option Int) : Prop where
  params : assoc "params" fq = some (.struct "Params" t)
  user : ∃ n fu, assoc "user_features" fq = some (.struct n fu) ∧ assoc "follower_count" fu = some (optV i64V followers)

set_option maxRecDepth 20000 in
/-- **The parsed `weights_for`** reads the shared parameters and fixes the other ten fields. -/
theorem weights_for_run {t : List (String × Val α)} {K : Knobs α} (S : Shared t K) {nq : String} {fq : List (String × Val α)}
    (hq : assoc "params" fq = some (.struct "Params" t)) (s : Env α) :
    weightsFn fm [.val (.struct nq fq)] s = .ok (homeW fm K).enc s := by
  rw [weightsFn, Src.weightsFor]
  generalize hi : Rs.struct "ValueModelWeights" _ _ = init
  have h : ∀ e : Env α, eval (homeCtx fm) init (("params", .struct "Params" t) :: e) =
      .ok (unset fm (fixed fm K.raw)).enc (("params", .struct "Params" t) :: e) := by
    intro e
    subst hi
    simp (maxSteps := 2000000) [homeCtx, rust, Bridge.Src.weightsDecl, declFields, unset, fixed, Weights.enc,
      S.favorite, S.reply, S.retweet, S.photo_expand, S.video_open, S.click, S.open_link, S.profile_click, S.vqv, S.share,
      S.share_via_dm, S.share_via_copy_link, S.dwell, S.quote, S.quoted_click, S.quoted_vqv, S.follow_author, S.post_unexplored,
      S.post_video, S.grok_analyze, S.completion, S.completion_min, S.not_interested, S.block_author, S.mute_author, S.report,
      S.not_dwelled, S.cont_dwell_time, S.cont_click_dwell_time, S.min_video, S.quoted_check, S.reply_boost, S.dwell_boost, S.mode,
      S.exponent, S.offset, S.bias]
    rfl
  clear hi
  have hs := setMult_eq fm (unset fm (fixed fm K.raw)) K.mode K.exponent K.offset K.bias
  have p1 := S.mode
  have p2 := S.exponent
  have p3 := S.offset
  have p4 := S.bias
  change ∀ e₁ e₂, _ = Res.ok Val.unit [("weights", (homeW fm K).enc), e₁, e₂] at hs
  simp only [homeCtx, Weights.enc] at h hs ⊢
  generalize (unset fm (fixed fm K.raw)).fields = w₀ at *
  generalize (homeW fm K).fields = w₁ at *
  simp [rust, hq, h, hs, p1, p2, p3, p4]

set_option maxRecDepth 20000 in
/-- **The parsed `weights_from_params`** on any table with its parameters, if the perturbation is off. `Bridge.defaults_source` is this
for the declared defaults. -/
theorem weights_from_params_run {t : List (String × Val α)} {K : Knobs α} (S : Full t K) (off : fm.le K.sigma (fm.lit 0 1) = true)
    (viewer : Nat) : run (paramCtx fm) Bridge.Src.weightsFromParams [.struct "Params" t, u64 viewer] = some (rankW fm K).enc := by
  rw [Bridge.Src.weightsFromParams]
  generalize hi : Rs.struct "ValueModelWeights" _ _ = init
  have h : ∀ e : Env α, eval (paramCtx fm) init (("viewer_id", u64 viewer) :: ("params", .struct "Params" t) :: e) =
      .ok (unset fm K.raw).enc (("viewer_id", u64 viewer) :: ("params", .struct "Params" t) :: e) := by
    intro e
    subst hi
    simp (maxSteps := 2000000) [paramCtx, rust, Bridge.Src.weightsDecl, declFields, unset, Weights.enc,
      S.favorite, S.reply, S.retweet, S.photo_expand, S.video_open, S.click, S.open_link, S.profile_click, S.vqv, S.share,
      S.share_via_dm, S.share_via_copy_link, S.dwell, S.quote, S.quoted_click, S.quoted_vqv, S.follow_author, S.post_unexplored,
      S.post_video, S.grok_analyze, S.completion, S.completion_min, S.not_interested, S.block_author, S.mute_author, S.report,
      S.not_dwelled, S.cont_dwell_time, S.cont_click_dwell_time, S.min_video, S.quoted_check, S.reply_boost, S.dwell_boost, S.mode,
      S.exponent, S.offset, S.bias, S.unexplored_out, S.video_continuation, S.user_video_continuation, S.profile_visit_secs,
      S.future_time_5m, S.diversity, S.decay, S.floor, S.rescore, S.pre_offset, S.sigma, S.salt]
    rfl
  clear hi
  have hs := setMult_eq fm (unset fm K.raw) K.mode K.exponent K.offset K.bias
  have hp := fun s salt v => perturbed_eq fm (rankW fm K) s salt v K.sigma off
  have p1 := S.mode
  have p2 := S.exponent
  have p3 := S.offset
  have p4 := S.bias
  have p5 := S.sigma
  have p6 := S.salt
  change ∀ e₁ e₂, _ = Res.ok Val.unit [("weights", (rankW fm K).enc), e₁, e₂] at hs
  simp only [paramCtx, Weights.enc] at h hs hp ⊢
  generalize (unset fm K.raw).fields = w₀ at *
  generalize (rankW fm K).fields = w₁ at *
  simp [rust, h, hs, hp, p1, p2, p3, p4, p5, p6]

/-! ## 3. One post -/

/-- The home mixer's `PhoenixScores` has the same 31 heads and `more`, for example `continuous_values`. -/
def homeScoresV (s : ForYou.Scoring.Scores α) (more : List (String × Val α)) : Val α := .struct "PhoenixScores" ((ofS s).fields ++ more)

/-- A post, as far as the scorer reads it. -/
structure PostHas (fc : List (String × Val α)) (c : Post' α) (lift : Option Nat) : Prop where
  scores : ∃ more, assoc "phoenix_scores" fc = some (homeScoresV c.phoenix_scores more)
  author : assoc "author_id" fc = some (u64 c.author_id)
  network : assoc "in_network" fc = some (optV boolV c.in_network)
  reply : assoc "in_reply_to_tweet_id" fc = some (optV u64 c.in_reply_to)
  repost : assoc "retweeted_tweet_id" fc = some (optV u64 c.retweeted)
  mutual_follow : assoc "is_mutual_follow_author" fc = some (optV boolV c.mutual_follow)
  video : assoc "min_video_duration_ms" fc = some (optV i32V c.min_video_duration_ms)
  quoted : assoc "quoted_video_duration_ms" fc = some (optV i32V c.quoted_video_duration_ms)
  lift : assoc "cold_start_lift_to_rank" fc = some (optV u32V lift)

/-- The viewer has 10,000 followers or more. -/
def big (followers : Option Int) : Bool := followers.any (10000 ≤ ·)

def limits : List (String × Val α) := [("MAX_FOLLOWERS_THRESHOLD", i64V 10000)]
/-- The threshold is the parsed one. -/
theorem limits_source (fm : FloatModel α) : limits = (constV fm Src.maxFollowers).toList.map fun v => ("MAX_FOLLOWERS_THRESHOLD", v) := by
  have h : IntTy.i64.fits 10000 = true := by decide
  simp [constV, rust, Src.maxFollowers, i64V, limits, h]

def vqvFn (fm : FloatModel α) := callFn { fm, consts := limits } "Self" Src.vqvEligible
def quotedFn (fm : FloatModel α) := callFn { fm } "Self" Src.quotedVqvEligible

theorem vqv_run {t fq fc : List (String × Val α)} {n : Option Int} {c : Post' α} {l : Option Nat} (hq : QueryHas fq t n) (hc : PostHas fc c l)
    (nq nc : String) (min : Int) (s : Env α) : vqvFn fm [.val (.struct nq fq), .val (.struct nc fc), .val (i32V min)] s =
      .ok (.bool (!big n && c.min_video_duration_ms.any (· > min))) s := by
  obtain ⟨u, fu, h1, h2⟩ := hq.user
  have h3 := hc.video
  cases n with
  | none => cases hv : c.min_video_duration_ms <;> simp [vqvFn, rust, Src.vqvEligible, limits, h1, h2, h3, hv, big, i32V, i64V]
  | some n => by_cases g : 10000 ≤ n <;> cases hv : c.min_video_duration_ms <;>
      simp [vqvFn, rust, Src.vqvEligible, limits, h1, h2, h3, hv, big, i32V, i64V, g]

theorem quoted_run {fc : List (String × Val α)} {c : Post' α} {l : Option Nat} (hc : PostHas fc c l) (nc : String) (min : Int) (b : Bool)
    (s : Env α) : quotedFn fm [.val (.struct nc fc), .val (i32V min), .val (boolV b)] s =
      .ok (.bool (!b || c.quoted_video_duration_ms.any (· > min))) s := by
  have h := hc.quoted
  cases b <;> cases hv : c.quoted_video_duration_ms <;> simp [quotedFn, rust, Src.quotedVqvEligible, h, hv, i32V, boolV]

/-- `value_model.rs` names the crate's record by its full path, `xai_value_model::PhoenixScores`. It is the type `PhoenixScores` there. -/
def asCrate : Val α → Val α
  | .struct n fs => .struct (if n = "xai_value_model::PhoenixScores" then "PhoenixScores" else n) fs
  | v => v
def sharedFn (fm : FloatModel α) (as : List (Arg α)) (s : Env α) : Res α (Val α) :=
  match callFn { fm } "Self" Src.sharedScores as s with
  | .ok v s => .ok (asCrate v) s
  | r => r

set_option maxRecDepth 20000 in
/-- All 31 heads are copied. -/
theorem shared_run (p : ForYou.Scoring.Scores α) (more : List (String × Val α)) (s : Env α) :
    sharedFn fm [.val (homeScoresV p more)] s = .ok (ofS p).enc s := by
  simp [sharedFn, homeScoresV, rust, Src.sharedScores, asCrate, Scores.enc]

def inputsCtx (fm : FloatModel α) : Ctx α := { fm, fns := [("shared_phoenix_scores", sharedFn fm), ("vqv_eligible", vqvFn fm), ("quoted_vqv_eligible", quotedFn fm)] }
/-- The parsed `scoring_inputs`. -/
def inputsFn (fm : FloatModel α) := callFn (inputsCtx fm) "Self" Src.scoringInputs

/-- The value-model input of the local scorer. -/
def homeInput (w : ForYou.Scoring.Weights α) (n : Option Int) (l : Option Nat) (c : Post' α) : ForYou.Scoring.Cand α :=
  { ForYou.Scoring.localInput w (big n) c with cold_start_lift_to_rank := l }

/-- **The parsed `scoring_inputs`** is `Scoring.localInput`, with the lift that the post already had. -/
theorem inputs_run (R : Reads fm m) {t fq fc : List (String × Val α)} {n : Option Int} {c : Post' α} {l : Option Nat} (hq : QueryHas fq t n)
    (hc : PostHas fc c l) (nq nc : String) (w : Weights α) (s : Env α) :
    inputsFn fm [.val (.struct nq fq), .val w.enc, .val (.struct nc fc)] s = .ok (ofC (homeInput (toW w) n l c)).enc s := by
  obtain ⟨more, h1⟩ := hc.scores
  have v := fun s => vqv_run (fm := fm) hq hc nq nc w.min_video_duration_ms s
  have q := fun s => quoted_run (fm := fm) hc nc w.min_video_duration_ms w.enable_quoted_vqv_duration_check s
  simp only [boolV] at q
  have p := fun s => shared_run (fm := fm) c.phoenix_scores more s
  have e0 : fm.lit 0 1 = ForYou.Scoring.zero := by rw [R.lit, R.zero]
  obtain ⟨-, a1, a2, a3, a4, a5, a6, -, a8⟩ := hc
  cases r1 : c.in_reply_to <;> cases r2 : c.retweeted <;> cases r3 : c.mutual_follow with
  | none => simp [inputsFn, inputsCtx, rust, Src.scoringInputs, h1, p, v, q, a1, a2, a3, a4, a5, a6, a8, r1, r2, r3, e0,
      Inputs.enc, ofC, homeInput, ForYou.Scoring.localInput, toW, boolV]
  | some b => cases b <;> simp [inputsFn, inputsCtx, rust, Src.scoringInputs, h1, p, v, q, a1, a2, a3, a4, a5, a6, a8, r1, r2, r3, e0,
      Inputs.enc, ofC, homeInput, ForYou.Scoring.localInput, toW, boolV]

/-- The parsed `weighted_score`, with the parsed `fuse_heads` of the crate that the ranker uses too. -/
def scoreFn (fm : FloatModel α) := callFn { fm, fns := [("fuse_heads", fuseFn fm (multFn fm)), ("scoring_inputs", inputsFn fm)] } "Self" Src.weightedScore

/-- **The parsed local `weighted_score`** is `Scoring.fuseHeads` on the local input, in both modes and for any arithmetic. -/
theorem score_run (R : Reads fm m) (h01 : UnitOrdered fm) {t fq fc : List (String × Val α)} {n : Option Int} {c : Post' α} {l : Option Nat}
    (hq : QueryHas fq t n) (hc : PostHas fc c l) (nq nc : String) (w : Weights α) (s : Env α) :
    scoreFn fm [.val (.struct nq fq), .val w.enc, .val (.struct nc fc)] s =
      .ok (.flt (ForYou.Scoring.fuseHeads m (toW w) (ForYou.Scoring.localInput (toW w) (big n) c))) s := by
  have i := fun s => inputs_run R hq hc nq nc w s
  have f := fun s => fuse_run R h01 w (ofC (homeInput (toW w) n l c)) s
  simp [scoreFn, rust, Src.weightedScore, i, f]
  rfl

end LocalValueProof
