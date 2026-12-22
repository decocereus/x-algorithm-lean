import Ranking

/-!
Value scoring, its adjustments and the local fallback at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

Every definition below is written once, over an abstract `Arith` type, in the
operation order of the Rust source. It is then read three ways.

* `Rat`     exact arithmetic. Most theorems are about this reading.
* `Rd fl`   rationals with every operation rounded by an arbitrary `fl`.
            `rounding_bound` compares it with `Rat`.
* `Float`   IEEE binary64. checks/Scoring.py runs it against the pinned Rust
            and compares bits. Nothing about `Float` is proved except the
            theorems stated for every `Arith` type.

powf, exp, ln and sqrt are fields of `Libm`. Theorems hold for every choice
of these functions that satisfies the hypotheses written in the statement.
See notes/Scoring.md for the source map and the limits.
-/
namespace ForYou.Scoring
set_option maxHeartbeats 2000000
set_option autoImplicit false

/-! ## Arithmetic -/

class Arith (α : Type) where
  /-- The decimal literal m * 10^-e. -/
  lit : Nat → Nat → α
  ofInt : Int → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  lt : α → α → Bool
  le : α → α → Bool
  beq : α → α → Bool
  fin : α → Bool
  /-- `total_cmp(a, b) != Greater`. -/
  totalLe : α → α → Bool
  /-- Start value of Rust's `Sum for f64`, negative zero. -/
  sumZero : α

infixl:65 " ⊞ " => Arith.add
infixl:65 " ⊟ " => Arith.sub
infixl:70 " ⊠ " => Arith.mul
infixl:70 " ⊘ " => Arith.div
prefix:max "⊖" => Arith.neg

structure Libm (α : Type) where
  pow : α → α → α
  exp : α → α
  ln : α → α
  sqrt : α → α

instance : Arith Rat where
  lit m e := (m : Rat) / (10 : Rat) ^ e
  ofInt i := (i : Rat)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  beq a b := decide (a = b)
  fin _ := true
  totalLe a b := decide (a ≤ b)
  sumZero := 0

/-- Rationals in which `fl` rounds the result of every operation. -/
def Rd (_ : Rat → Rat) := Rat

instance (fl : Rat → Rat) : Arith (Rd fl) where
  lit m e := fl ((m : Rat) / (10 : Rat) ^ e)
  ofInt i := fl (i : Rat)
  add (a b : Rat) := fl (a + b)
  sub (a b : Rat) := fl (a - b)
  mul (a b : Rat) := fl (a * b)
  div (a b : Rat) := fl (a / b)
  neg (a : Rat) := (-a : Rat)
  lt (a b : Rat) := decide (a < b)
  le (a b : Rat) := decide (a ≤ b)
  beq (a b : Rat) := decide (a = b)
  fin _ := true
  totalLe (a b : Rat) := decide (a ≤ b)
  sumZero := (0 : Rat)

/-- The integer whose order is IEEE totalOrder. -/
def totalKey (x : Float) : Int :=
  let b := x.toBits.toNat
  if b < 2^63 then (b : Int) else -((b - 2^63 : Nat) : Int) - 1

instance : Arith Float where
  lit m e := Float.ofScientific m true e
  ofInt := Float.ofInt
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  lt a b := a < b
  le a b := a ≤ b
  beq a b := a == b
  fin := Float.isFinite
  totalLe a b := decide (totalKey a ≤ totalKey b)
  sumZero := -0.0

def floatLibm : Libm Float := ⟨Float.pow, Float.exp, Float.log, Float.sqrt⟩

section Generic
variable {α : Type} [Arith α]
open Arith

abbrev zero : α := lit 0 0
abbrev one : α := lit 1 0

/-- `f64::max`: a NaN operand is ignored. -/
def rmax (a b : α) : α := if lt a b then b else if beq a a then a else b

/-- `f64::clamp`: NaN passes through. -/
def clamp (x lo hi : α) : α := if lt x lo then lo else if lt hi x then hi else x

def sum (xs : List α) : α := xs.foldl (· ⊞ ·) sumZero

/-! ## xai-value-model/weights.rs, phoenix_scores.rs, inputs.rs

Field names are the Rust names. The check script reads them from the source
and fails if either side has a field the other lacks. -/

structure Weights (α : Type) where
  favorite : α
  reply : α
  retweet : α
  photo_expand : α
  video_open : α
  click : α
  open_link : α
  profile_click : α
  vqv : α
  share : α
  share_via_dm : α
  share_via_copy_link : α
  dwell : α
  quote : α
  quoted_click : α
  quoted_vqv : α
  follow_author : α
  post_unexplored : α
  post_unexplored_include_out_of_network : Bool
  post_video : α
  grok_analyze : α
  completion : α
  completion_min_video_duration_ms : Int
  not_interested : α
  block_author : α
  mute_author : α
  report : α
  not_dwelled : α
  cont_dwell_time : α
  cont_click_dwell_time : α
  video_continuation : α
  user_video_continuation : α
  profile_visit_secs : α
  future_time_5m : α
  min_video_duration_ms : Int
  enable_quoted_vqv_duration_check : Bool
  bidirectional_follow_reply_weight_boost : α
  bidirectional_follow_dwell_weight_boost : α
  enable_author_diversity : Bool
  author_diversity_decay : α
  author_diversity_floor : α
  oon_rescore_in_network_replies_retweets : Bool
  multiplier_pre_offset : Bool
  multiplicative : Bool
  not_dwelled_power_exponent : α
  not_dwelled_power_offset : α
  engage_bias : α

structure Scores (α : Type) where
  favorite_score : Option α := none
  reply_score : Option α := none
  retweet_score : Option α := none
  photo_expand_score : Option α := none
  video_open_score : Option α := none
  click_score : Option α := none
  open_link_score : Option α := none
  profile_click_score : Option α := none
  vqv_score : Option α := none
  share_score : Option α := none
  share_via_dm_score : Option α := none
  share_via_copy_link_score : Option α := none
  dwell_score : Option α := none
  quote_score : Option α := none
  quoted_click_score : Option α := none
  quoted_vqv_score : Option α := none
  follow_author_score : Option α := none
  not_interested_score : Option α := none
  block_author_score : Option α := none
  mute_author_score : Option α := none
  report_score : Option α := none
  not_dwelled_score : Option α := none
  post_unexplored_score : Option α := none
  post_video_score : Option α := none
  grok_analyze_score : Option α := none
  completion_score : Option α := none
  dwell_time : Option α := none
  click_dwell_time : Option α := none
  home_video_continuation_secs : Option α := none
  home_profile_visit_secs : Option α := none
  home_future_time_5m_secs : Option α := none

structure Cand (α : Type) [Arith α] where
  phoenix_scores : Scores α := {}
  author_id : Nat := 0
  in_network : Option Bool := none
  is_reply : Bool := false
  is_retweet : Bool := false
  is_mutual_follow_author : Bool := false
  vqv_eligible : Bool := false
  quoted_vqv_eligible : Bool := false
  min_video_duration_ms : Option Int := none
  cold_start_lift_to_rank : Option Nat := none
  weighted_score : Option α := none
  author_exploration_bonus : α := zero
  user_video_continuation_secs : Option α := none
  future_time_5m_centered_secs : Option α := none

structure Factors (α : Type) where
  engagement : α
  dwell_time : α

structure Ctx (α : Type) [Arith α] where
  effective_oon_weight : α := one
  oon_factors : Option (Factors α) := none
  in_network_factors : Option (Factors α) := none

def Factors.new (e d : α) : Option (Factors α) :=
  let valid := fun f : α => fin f && le zero f
  if valid e && valid d then some ⟨e, d⟩ else none

def negOffset : α := lit 1 3        -- NEGATIVE_SCORES_OFFSET
def minPowerOffset : α := lit 1 2   -- MIN_NOT_DWELLED_POWER_OFFSET
def minSkipBase : α := lit 1 6      -- MIN_SKIP_BASE

def positiveSum (w : Weights α) : α :=
  w.favorite ⊞ w.reply ⊞ w.retweet ⊞ w.photo_expand ⊞ w.video_open ⊞ w.click ⊞
  w.open_link ⊞ w.profile_click ⊞ w.vqv ⊞ w.share ⊞ w.share_via_dm ⊞
  w.share_via_copy_link ⊞ w.dwell ⊞ w.quote ⊞ w.quoted_click ⊞ w.quoted_vqv ⊞
  w.follow_author ⊞ w.post_unexplored ⊞ w.post_video ⊞ w.grok_analyze

def negativeSum (w : Weights α) : α :=
  ⊖(w.not_interested ⊞ w.block_author ⊞ w.mute_author ⊞ w.report ⊞ w.not_dwelled)

def multNegativeSum (w : Weights α) : α :=
  ⊖(w.not_interested ⊞ w.block_author ⊞ w.mute_author ⊞ w.report)

def offsetNegativeSum (w : Weights α) : α :=
  if w.multiplicative then multNegativeSum w else negativeSum w

def offsetTotalSum (w : Weights α) : α :=
  if w.multiplicative then positiveSum w ⊞ w.engage_bias ⊞ multNegativeSum w
  else positiveSum w ⊞ negativeSum w

def setMultiplicative (w : Weights α) (mode : String) (exponent offset bias : α) : Weights α :=
  { w with
    multiplicative := mode == "multiplicative"
    not_dwelled_power_exponent := if fin exponent then exponent else zero
    not_dwelled_power_offset := rmax offset minPowerOffset
    engage_bias := if fin bias then bias else zero }

def boostEligible (c : Cand α) : Bool :=
  !c.is_reply && !c.is_retweet && c.is_mutual_follow_author

def replyWeightFor (w : Weights α) (c : Cand α) : α :=
  if !beq w.bidirectional_follow_reply_weight_boost zero && boostEligible c
  then w.reply ⊞ w.bidirectional_follow_reply_weight_boost else w.reply

def dwellWeightFor (w : Weights α) (c : Cand α) : α :=
  if !beq w.bidirectional_follow_dwell_weight_boost zero && boostEligible c
  then w.dwell ⊞ w.bidirectional_follow_dwell_weight_boost else w.dwell

/-- `perturbed`. `sign head` is the MD5 parity, an input here. -/
def perturbed (m : Libm α) (sigma : α) (sign : String → α) (w : Weights α) : Weights α :=
  if le sigma zero then w else
    let p := fun (head : String) (x : α) => x ⊠ m.exp (sigma ⊠ sign head)
    { w with
      favorite := p "favorite" w.favorite
      reply := p "reply" w.reply
      retweet := p "retweet" w.retweet
      photo_expand := p "photo_expand" w.photo_expand
      video_open := p "video_open" w.video_open
      click := p "click" w.click
      open_link := p "open_link" w.open_link
      profile_click := p "profile_click" w.profile_click
      vqv := p "vqv" w.vqv
      share := p "share" w.share
      share_via_dm := p "share_via_dm" w.share_via_dm
      share_via_copy_link := p "share_via_copy_link" w.share_via_copy_link
      dwell := p "dwell" w.dwell
      quote := p "quote" w.quote
      quoted_click := p "quoted_click" w.quoted_click
      quoted_vqv := p "quoted_vqv" w.quoted_vqv
      cont_dwell_time := p "dwell_time" w.cont_dwell_time
      cont_click_dwell_time := p "click_dwell_time" w.cont_click_dwell_time
      video_continuation := p "video_continuation" w.video_continuation
      user_video_continuation := p "user_video_continuation" w.user_video_continuation
      profile_visit_secs := p "profile_visit_secs" w.profile_visit_secs
      follow_author := p "follow_author" w.follow_author
      post_unexplored := p "post_unexplored" w.post_unexplored
      post_video := p "post_video" w.post_video
      grok_analyze := p "grok_analyze" w.grok_analyze
      completion := p "completion" w.completion
      not_interested := p "not_interested" w.not_interested
      block_author := p "block_author" w.block_author
      mute_author := p "mute_author" w.mute_author
      report := p "report" w.report
      not_dwelled := p "not_dwelled" w.not_dwelled }

/-- `applied_weights_map`, as an association list. -/
def appliedWeights (w : Weights α) : List (String × α) :=
  [("favorite", w.favorite), ("reply", w.reply), ("retweet", w.retweet),
   ("photo_expand", w.photo_expand), ("video_open", w.video_open), ("click", w.click),
   ("open_link", w.open_link), ("profile_click", w.profile_click), ("vqv", w.vqv),
   ("share", w.share), ("share_via_dm", w.share_via_dm),
   ("share_via_copy_link", w.share_via_copy_link), ("dwell", w.dwell), ("quote", w.quote),
   ("quoted_click", w.quoted_click), ("quoted_vqv", w.quoted_vqv),
   ("follow_author", w.follow_author), ("post_unexplored", w.post_unexplored),
   ("pdwell", w.post_unexplored), ("post_video", w.post_video),
   ("grok_analyze", w.grok_analyze), ("not_interested", w.not_interested),
   ("block_author", w.block_author), ("mute_author", w.mute_author), ("report", w.report),
   ("not_dwelled", w.not_dwelled), ("dwell_time", w.cont_dwell_time),
   ("click_dwell_time", w.cont_click_dwell_time),
   ("boost.bidirectional_follow_reply", w.bidirectional_follow_reply_weight_boost),
   ("boost.bidirectional_follow_dwell", w.bidirectional_follow_dwell_weight_boost),
   ("gate.quoted_vqv_duration_check", if w.enable_quoted_vqv_duration_check then one else zero),
   ("gate.min_video_duration_ms", ofInt w.min_video_duration_ms)]

/-! ## xai-value-model/scoring.rs -/

def apply (score : Option α) (weight : α) : α := score.getD zero ⊠ weight

def product : Option α → Option α → Option α
  | some p, some v => some (p ⊠ v)
  | _, _ => none

def futureTerm (w : Weights α) (c : Cand α) : α :=
  let t := apply c.future_time_5m_centered_secs w.future_time_5m
  if fin t then t else zero

def completionOf (w : Weights α) (c : Cand α) : α :=
  match c.phoenix_scores.completion_score with
  | some p =>
    if fin p && c.min_video_duration_ms.any (· > w.completion_min_video_duration_ms)
    then clamp p zero one else zero
  | none => zero

def unexploredWeight (w : Weights α) (c : Cand α) : α :=
  if w.post_unexplored_include_out_of_network || c.in_network == some true
  then w.post_unexplored else zero

def weightedTerms (w : Weights α) (c : Cand α) : List (String × α) :=
  let s := c.phoenix_scores
  [("favorite", apply s.favorite_score w.favorite),
   ("reply", apply s.reply_score (replyWeightFor w c)),
   ("retweet", apply s.retweet_score w.retweet),
   ("photo_expand", apply s.photo_expand_score w.photo_expand),
   ("video_open", apply s.video_open_score w.video_open),
   ("click", apply s.click_score w.click),
   ("open_link", apply s.open_link_score w.open_link),
   ("profile_click", apply s.profile_click_score w.profile_click),
   ("vqv", apply s.vqv_score (if c.vqv_eligible then w.vqv else zero)),
   ("share", apply s.share_score w.share),
   ("share_via_dm", apply s.share_via_dm_score w.share_via_dm),
   ("share_via_copy_link", apply s.share_via_copy_link_score w.share_via_copy_link),
   ("dwell", apply s.dwell_score (dwellWeightFor w c)),
   ("quote", apply s.quote_score w.quote),
   ("quoted_click", apply s.quoted_click_score w.quoted_click),
   ("quoted_vqv", apply s.quoted_vqv_score (if c.quoted_vqv_eligible then w.quoted_vqv else zero)),
   ("dwell_time", apply s.dwell_time w.cont_dwell_time),
   ("click_dwell_time", apply s.click_dwell_time w.cont_click_dwell_time),
   ("video_continuation",
     apply (product s.video_open_score s.home_video_continuation_secs) w.video_continuation
       ⊠ (one ⊞ w.completion ⊠ completionOf w c)),
   ("user_video_continuation",
     apply (product s.video_open_score c.user_video_continuation_secs) w.user_video_continuation),
   ("profile_visit_secs",
     apply (product s.profile_click_score s.home_profile_visit_secs) w.profile_visit_secs),
   ("follow_author", apply s.follow_author_score w.follow_author),
   ("not_interested", apply s.not_interested_score w.not_interested),
   ("block_author", apply s.block_author_score w.block_author),
   ("mute_author", apply s.mute_author_score w.mute_author),
   ("report", apply s.report_score w.report),
   ("not_dwelled", apply s.not_dwelled_score w.not_dwelled),
   ("post_unexplored", apply s.post_unexplored_score (unexploredWeight w c)),
   ("post_video", apply s.post_video_score w.post_video),
   ("grok_analyze", apply s.grok_analyze_score w.grok_analyze),
   ("future_time_5m", futureTerm w c)]

def weightedScore (w : Weights α) (c : Cand α) : α := sum ((weightedTerms w c).map (·.2))

def offsetScore (x : α) (w : Weights α) : α :=
  let total := offsetTotalSum w
  if beq total zero then rmax x zero
  else if lt x zero then (x ⊞ offsetNegativeSum w) ⊘ total ⊠ negOffset
  else x ⊞ negOffset

def unoffsetScore (s : α) (w : Weights α) : α :=
  let total := offsetTotalSum w
  if beq total zero then s
  else if lt s negOffset then s ⊘ negOffset ⊠ total ⊟ offsetNegativeSum w
  else s ⊟ negOffset

def skipScore (m : Libm α) (w : Weights α) (c : Cand α) : α :=
  match c.phoenix_scores.not_dwelled_score with
  | none => one
  | some p =>
    if !fin p || beq w.not_dwelled_power_exponent zero then one
    else m.pow (rmax (p ⊞ rmax w.not_dwelled_power_offset minPowerOffset) minSkipBase)
      w.not_dwelled_power_exponent

def engageSum (w : Weights α) (c : Cand α) : α :=
  sum (((weightedTerms w c).filter fun t => t.1 != "dwell_time" && t.1 != "not_dwelled").map (·.2))

def timeFactor (w : Weights α) (c : Cand α) : α :=
  one ⊞ rmax (apply c.phoenix_scores.dwell_time w.cont_dwell_time) zero

def multiplicativeScore (m : Libm α) (w : Weights α) (c : Cand α) : α :=
  let engage := engageSum w c ⊞ w.engage_bias
  if lt engage zero then offsetScore engage w
  else offsetScore (skipScore m w c ⊠ engage ⊠ timeFactor w c) w

def fuseHeads (m : Libm α) (w : Weights α) (c : Cand α) : α :=
  if w.multiplicative then multiplicativeScore m w c else offsetScore (weightedScore w c) w

def userSecs (cs : List (Cand α)) : Option α :=
  let pairs := cs.filterMap fun c =>
    match c.phoenix_scores.video_open_score, c.phoenix_scores.home_video_continuation_secs with
    | some o, some k => some (o, k)
    | _, _ => none
  let r := pairs.foldl (fun (a : α × α) p => (a.1 ⊞ p.1 ⊠ p.2, a.2 ⊞ p.1)) (zero, zero)
  if lt zero r.2 then some (r.1 ⊘ r.2) else none

def setUserVideoContinuation (cs : List (Cand α)) : List (Cand α) :=
  cs.map fun c => { c with user_video_continuation_secs := userSecs cs }

def futureSecs (c : Cand α) : Option α := c.phoenix_scores.home_future_time_5m_secs.filter fin

def futureMean (cs : List (Cand α)) : Option α :=
  let r := (cs.filterMap futureSecs).foldl (fun (a : α × Nat) x => (a.1 ⊞ x, a.2 + 1)) (zero, 0)
  if r.2 > 0 then some (r.1 ⊘ ofInt r.2) else none

def setFutureCentered (cs : List (Cand α)) : List (Cand α) :=
  cs.map fun c => { c with
    future_time_5m_centered_secs :=
      match futureSecs c, futureMean cs with
      | some x, some mean => some (x ⊟ mean)
      | _, _ => none }

def diversityMultiplier (m : Libm α) (decay floor : α) (k : Nat) : α :=
  (one ⊟ floor) ⊠ m.pow decay (ofInt k) ⊞ floor

/-- Stable descending order of `partial_cmp(..).unwrap_or(Equal)`. -/
def descOrder (scores : List α) : List (α × Nat) :=
  scores.zipIdx.mergeSort fun a b => !lt a.1 b.1

/-- The author hash map is represented by the authors already passed. -/
def countAuthors (authors : List Nat) (passed : List Nat) : List (α × Nat) → List (Nat × Nat)
  | [] => []
  | (_, i) :: rest =>
    let a := authors[i]?.getD 0
    (i, passed.count a) :: countAuthors authors (a :: passed) rest

def authorPoolCounts (authors : List Nat) (scores : List α) : List Nat :=
  let table := countAuthors authors [] (descOrder scores)
  (List.range authors.length).map fun i => (table.lookup i).getD 0

def oonApplies (w : Weights α) (c : Cand α) : Bool :=
  match c.in_network with
  | some false => true
  | some true => w.oon_rescore_in_network_replies_retweets && (c.is_reply || c.is_retweet)
  | none => false

def classFactorScore (w : Weights α) (ctx : Ctx α) (c : Cand α) (score : α) : Option α :=
  if w.multiplicative then none else
    let chosen : Option (Factors α × α) :=
      match c.in_network with
      | none => none
      | some true => ctx.in_network_factors.map fun f =>
          (f, if oonApplies w c then ctx.effective_oon_weight else one)
      | some false => ctx.oon_factors.map fun f => (f, one)
    chosen.map fun (f, level) =>
      let d := apply c.phoenix_scores.dwell_time w.cont_dwell_time
      let d := if le negOffset score && fin d then clamp d zero score else zero
      level ⊠ (f.engagement ⊠ (score ⊟ d) ⊞ f.dwell_time ⊠ d)

structure Multiplier (α : Type) where
  author_diversity : α
  oon : α

def Multiplier.combined (m : Multiplier α) : α := m.author_diversity ⊠ m.oon
def Multiplier.app (m : Multiplier α) (score : α) : α := score ⊠ m.author_diversity ⊠ m.oon

def multipliers (m : Libm α) (w : Weights α) (ctx : Ctx α) (cs : List (Cand α))
    (ordering : List α) : List (Multiplier α) :=
  let div := if w.enable_author_diversity then
      (authorPoolCounts (cs.map (·.author_id)) ordering).map
        (diversityMultiplier m w.author_diversity_decay w.author_diversity_floor)
    else cs.map fun _ => one
  List.zipWith (fun c d => ⟨d, if oonApplies w c then ctx.effective_oon_weight else one⟩) cs div

def firstLift (cs : List (Cand α)) : Option (Nat × Nat) :=
  cs.zipIdx.findSome? fun (c, i) => c.cold_start_lift_to_rank.map fun r => (i, r)

def sortDesc (scores : List α) : List α := scores.mergeSort fun a b => totalLe b a

def coldStart (cs : List (Cand α)) (scores : List α) : List α :=
  match firstLift cs with
  | none => scores
  | some (i, rank) =>
    match (sortDesc scores)[rank]?, scores[i]? with
    | some t, some s => scores.set i (rmax s t)
    | _, _ => scores

def addBonus (s bonus : α) (w : Weights α) : α :=
  if beq bonus zero then s else offsetScore (unoffsetScore s w ⊞ bonus) w

def baseWeighted (m : Libm α) (w : Weights α) (c : Cand α) : α :=
  match c.weighted_score with
  | some s => if !w.multiplicative then s else fuseHeads m w c
  | none => fuseHeads m w c

def preOffset (w : Weights α) (s : α) (c : Cand α) (mu : Multiplier α) : α :=
  let net := unoffsetScore s w ⊞ c.author_exploration_bonus
  offsetScore (if le zero net then mu.combined ⊠ net else net) w

def postOffset (w : Weights α) (ctx : Ctx α) (s : α) (c : Cand α) (mu : Multiplier α) : α :=
  match classFactorScore w ctx c s with
  | some x => x ⊠ mu.author_diversity
  | none => mu.app s

def zip3 {β γ δ ε : Type} (f : β → γ → δ → ε) (xs : List β) (ys : List γ) (zs : List δ) : List ε :=
  List.zipWith (fun x (p : γ × δ) => f x p.1 p.2) xs (ys.zip zs)

structure Out (α : Type) where
  weighted : List α
  scores : List α

def valueScoresWith (m : Libm α) (w : Weights α) (ctx : Ctx α) (cs : List (Cand α))
    (adjust : List α → List α) : Out α :=
  let weighted := cs.map (baseWeighted m w)
  if w.multiplier_pre_offset then
    ⟨weighted, adjust (zip3 (preOffset w) weighted cs (multipliers m w ctx cs weighted))⟩
  else
    let base := List.zipWith (fun s (c : Cand α) => addBonus s c.author_exploration_bonus w) weighted cs
    let adjusted := adjust base
    ⟨weighted, zip3 (postOffset w ctx) adjusted cs (multipliers m w ctx cs adjusted)⟩

def valueScores (m : Libm α) (w : Weights α) (ctx : Ctx α) (cs : List (Cand α)) : Out α :=
  valueScoresWith m w ctx cs (coldStart cs)

/-! ## vm-ranker/ranking_config.rs -/

def snowflakeMs (id : Nat) : Option Int :=
  if id ≥ 362387865600000 then some ((id >>> 22 : Nat) + 1288834974657) else none

structure Recipient where
  account_age_days : Int
  account_creation_date : Int
  account_age_minutes : Option Int
  user_resurrected_date : Option Int
  days_since_resurrection : Option Int
  minutes_since_resurrection : Option Int
  deriving Repr, DecidableEq

/-- The derived integers that feature-switch rules can read. Rust `/` truncates. -/
def recipient (id : Nat) (nowMs : Int) (resurrection : Option Int) : Recipient :=
  let created := snowflakeMs id
  let age := (created.map (nowMs - ·)).filter (· ≥ 0)
  let res := resurrection.filter (· ≥ 0)
  { account_age_days := (age.map (·.tdiv 86400000)).getD 9223372036854775807
    account_creation_date := (created.map (·.tdiv 86400000)).getD 0
    account_age_minutes := age.map (·.tdiv 60000)
    user_resurrected_date := res.map (·.tdiv 86400000)
    days_since_resurrection := res.map fun t => (nowMs - t).tdiv 86400000
    minutes_since_resurrection := res.map fun t => (nowMs - t).tdiv 60000 }

/-! ## vm-ranker/scoring/value_model.rs -/

structure CtxParams (α : Type) where
  topic_oon : α
  new_user_age_secs : Nat
  new_user_oon : α
  oon : α
  oon_engagement : α
  oon_dwell : α
  in_engagement : α
  in_dwell : α

def classFactors (e d single : α) : Option (Factors α) :=
  let configured := fun f : α => fin f && le zero f
  if !configured e && !configured d then none
  else Factors.new (if configured e then e else single) (if configured d then d else single)

def newUser (p : CtxParams α) (viewer : Nat) (nowMs : Int) (following : Nat) : Bool :=
  (((snowflakeMs viewer).map (nowMs - ·)).filter (· ≥ 0)).any
    (fun age => (age.tdiv 1000).toNat < p.new_user_age_secs) && following ≥ 5

def scoringContext (p : CtxParams α) (topic : Bool) (viewer : Nat) (nowMs : Int)
    (following : Nat) : Ctx α :=
  if topic then { effective_oon_weight := p.topic_oon }
  else if newUser p viewer nowMs following then { effective_oon_weight := p.new_user_oon }
  else { effective_oon_weight := p.oon
         oon_factors := classFactors p.oon_engagement p.oon_dwell p.oon
         in_network_factors := classFactors p.in_engagement p.in_dwell one }

/-- The CandidatePayload fields read by scoring. `none` covers both an empty
payload and one that does not decode. -/
structure Payload (α : Type) where
  reply_ineligible : Bool := false
  share_ineligible : Bool := false
  click_ineligible : Bool := false
  quoted_tweet_id : Nat := 0
  source_post_ids : List Nat := []
  media_ids : List Nat := []
  md5s : List String := []
  critic : Option α := none

structure RankCand (α : Type) where
  tweet_id : Nat := 0
  author_id : Nat := 0
  retweeted_tweet_id : Nat := 0
  score : Option α := none
  in_network : Bool := false
  is_reply : Bool := false
  is_retweet : Bool := false
  is_mutual_follow_author : Bool := false
  cold_start_lift_to_rank : Option Nat := none
  min_video_duration_ms : Option Int := none
  phoenix_scores : Option (Scores α) := none
  weighted_score : Option α := none
  fav_count : Option Int := none
  repost_count : Option Int := none
  payload : Option (Payload α) := none

def excludeHeads (p : Option (Payload α)) (s : Scores α) : Scores α :=
  match p with
  | none => s
  | some p =>
    let s := if p.reply_ineligible then { s with reply_score := none } else s
    let s := if p.share_ineligible then { s with share_score := none, share_via_dm_score := none,
                                                  share_via_copy_link_score := none } else s
    if p.click_ineligible then { s with click_score := none, click_dwell_time := none } else s

/-- `from_rank_candidate`, then `candidate_inputs`. -/
def candInput (w : Weights α) (exclude : Bool) (c : RankCand α) : Cand α :=
  let s := c.phoenix_scores.getD {}
  { phoenix_scores := if exclude then excludeHeads c.payload s else s
    author_id := c.author_id
    in_network := some c.in_network
    is_reply := c.is_reply
    is_retweet := c.is_retweet
    is_mutual_follow_author := c.is_mutual_follow_author
    vqv_eligible := c.min_video_duration_ms.any (· > w.min_video_duration_ms)
    quoted_vqv_eligible := true
    min_video_duration_ms := c.min_video_duration_ms
    cold_start_lift_to_rank := c.cold_start_lift_to_rank
    weighted_score := c.weighted_score }

def setBonus (rules : Nat → α) (c : Cand α) : Cand α :=
  let b := rules c.author_id
  { c with author_exploration_bonus := if fin b then b else zero }

/-- `debiased_probability` in xai-user-debias/src/lib.rs. -/
def debiasedProbability (m : Libm α) (p user global clip : α) : α :=
  let delta := clamp (user ⊟ global) (⊖clip) clip
  let z := m.ln (p ⊘ (one ⊟ p)) ⊟ delta
  one ⊘ (one ⊞ m.exp (⊖z))

def probFloor : α := lit 1 7

structure HeadBias (α : Type) where
  head : String
  user : α
  global : α
  alpha : α
  clip : α

/-- `recenter_probability`, with the debiased value already computed. -/
def blend (alpha p debiased : α) : α :=
  if !(le probFloor p && le p (one ⊟ probFloor)) then p
  else if !fin debiased then p
  else clamp ((one ⊟ alpha) ⊠ p ⊞ alpha ⊠ debiased) probFloor (one ⊟ probFloor)

def recenterProbability (m : Libm α) (h : HeadBias α) (p : α) : α :=
  blend h.alpha p (debiasedProbability m p h.user h.global h.clip)

def mapHead (head : String) (f : Option α → Option α) (s : Scores α) : Scores α :=
  match head with
  | "fav" => { s with favorite_score := f s.favorite_score }
  | "reply" => { s with reply_score := f s.reply_score }
  | "quote" => { s with quote_score := f s.quote_score }
  | "retweet" => { s with retweet_score := f s.retweet_score }
  | "dwelled" => { s with dwell_score := f s.dwell_score }
  | "not_dwelled" => { s with not_dwelled_score := f s.not_dwelled_score }
  | "vqv" => { s with vqv_score := f s.vqv_score }
  | "photo_expand" => { s with photo_expand_score := f s.photo_expand_score }
  | "report" => { s with report_score := f s.report_score }
  | "not_interested" => { s with not_interested_score := f s.not_interested_score }
  | "follow_author" => { s with follow_author_score := f s.follow_author_score }
  | "block" => { s with block_author_score := f s.block_author_score }
  | "mute" => { s with mute_author_score := f s.mute_author_score }
  | "click" => { s with click_score := f s.click_score }
  | "profile_click" => { s with profile_click_score := f s.profile_click_score }
  | "share" => { s with share_score := f s.share_score }
  | "share_copylink" => { s with share_via_copy_link_score := f s.share_via_copy_link_score }
  | "share_dm" => { s with share_via_dm_score := f s.share_via_dm_score }
  | "open_link" => { s with open_link_score := f s.open_link_score }
  | "video_open" => { s with video_open_score := f s.video_open_score }
  | "post_unexplored" => { s with post_unexplored_score := f s.post_unexplored_score }
  | "quoted_click" => { s with quoted_click_score := f s.quoted_click_score }
  | "quoted_vqv" => { s with quoted_vqv_score := f s.quoted_vqv_score }
  | _ => s

def recenter (m : Libm α) (heads : List (HeadBias α)) (c : Cand α) : Cand α :=
  let step := fun s (h : HeadBias α) => mapHead h.head (Option.map (recenterProbability m h)) s
  { c with phoenix_scores := heads.foldl step c.phoenix_scores }

def fabs (x : α) : α := if lt x zero || beq x zero && !totalLe zero x then ⊖x else x

/-- `top_heads`: name, contribution, share. -/
def topHeads (w : Weights α) (c : Cand α) (all : Bool) : List (String × α × α) :=
  let terms := weightedTerms w c
  let total := sum (terms.map fun t => fabs t.2)
  let sorted := terms.mergeSort fun a b => totalLe (fabs b.2) (fabs a.2)
  let out := fun t : String × α => (t.1, t.2, fabs t.2 ⊘ total)
  if all then sorted.map out else
    let top := (sorted.take 3).takeWhile fun t => le (lit 1 1) (fabs t.2 ⊘ total)
    let top := if top.any (fun t => lt zero t.2) then top else
      match sorted.find? (fun t => lt zero t.2) with
      | some t => top.take 2 ++ [t]
      | none => top
    (top.filter (fun t => !le t.2 zero) ++ top.filter (fun t => le t.2 zero)).map out

structure VmParams (α : Type) where
  weights : Weights α            -- fields read straight from params
  mode : String
  exponent : α
  power_offset : α
  bias : α
  sigma : α
  ctx : CtxParams α
  exclude_ineligible : Bool
  compute : Bool
  demotion_enabled : Bool
  demotion_multiplier : α
  demotion_repost_ratio : α
  demotion_min_likes : Int
  demotion_open_link_ratio : α
  demotion_reference : Nat
  demotion_both : Bool
  dedup_enabled : Bool
  dedup_md5 : Bool
  critic_weight : α
  critic_top_k : Nat

structure Request (α : Type) where
  viewer_id : Nat := 0
  now_ms : Int := 0
  following : Nat := 0
  topic : Bool := false
  candidates : List (RankCand α) := []
  include_top_heads : Bool := false
  include_all_heads : Bool := false
  compute : Bool := false

def weightsFrom (m : Libm α) (p : VmParams α) (sign : String → α) : Weights α :=
  perturbed m p.sigma sign (setMultiplicative p.weights p.mode p.exponent p.power_offset p.bias)

def vmInputs (w : Weights α) (exclude : Bool) (rules : Option (Nat → α))
    (cs : List (RankCand α)) : List (Cand α) :=
  let xs := cs.map (candInput w exclude)
  let xs := if beq w.future_time_5m zero then xs else setFutureCentered xs
  let xs := if beq w.user_video_continuation zero then xs else setUserVideoContinuation xs
  match rules with | none => xs | some r => xs.map (setBonus r)

structure VmOut (α : Type) extends Out α where
  debiased : Bool
  top_heads : Option (List (List (String × α × α)))

/-- `compute_or_fallback` after params resolve. `bias` is `none` when
`debias::recenter` returns none, for any of its reasons. -/
def vmCompute (m : Libm α) (p : VmParams α) (sign : String → α) (rules : Option (Nat → α))
    (bias : Option (List (HeadBias α))) (req : Request α) : VmOut α :=
  let w := weightsFrom m p sign
  let ctx := scoringContext p.ctx req.topic req.viewer_id req.now_ms req.following
  let inputs := vmInputs w p.exclude_ineligible rules req.candidates
  let raw := valueScores m w ctx inputs
  let cached := !w.multiplicative && !inputs.isEmpty && inputs.all (·.weighted_score.isSome)
  if cached && !req.include_top_heads then ⟨raw, false, none⟩ else
    let recentered := bias.map fun h => inputs.map (recenter m h)
    let scored := recentered.getD inputs
    let heads := if req.include_top_heads
      then some (scored.map (topHeads w · req.include_all_heads)) else none
    if cached || recentered.isNone then ⟨raw, false, heads⟩
    else ⟨valueScores m w ctx scored, true, heads⟩

/-! ## vm-ranker/scoring: negativity_demotion.rs, content_dedup.rs, critic.rs -/

def median (xs : List α) : Option α :=
  if xs.isEmpty then none else
    let s := xs.mergeSort totalLe
    let mid := s.length / 2
    let at' := fun i => (s[i]?).getD zero
    some (if s.length % 2 == 0 then (at' (mid - 1) ⊞ at' mid) ⊘ lit 2 0 else at' mid)

def presentDesc (scores : List (Option α)) : List (Nat × α) :=
  (scores.zipIdx.filterMap fun (s, i) => s.map (i, ·)).mergeSort fun a b => totalLe b.2 a.2

def openLink (c : RankCand α) : Option α := c.phoenix_scores.bind (·.open_link_score)

def demotionMedian (p : VmParams α) (cs : List (RankCand α)) (scores : List (Option α)) : Option α :=
  (median (((presentDesc scores).take p.demotion_reference).filterMap
    fun x => cs[x.1]?.bind openLink)).filter (lt zero ·)

def demoteOne (p : VmParams α) (med : Option α) (c : RankCand α) (score : Option α) : Option α :=
  match score with
  | none => none
  | some s =>
    if c.in_network || le s zero then some s else
      let repostLike := match c.fav_count, c.repost_count with
        | some l, some r => decide (l ≥ max p.demotion_min_likes 1) &&
            lt p.demotion_repost_ratio (ofInt r ⊘ ofInt l)
        | _, _ => false
      let link := match med, openLink c with
        | some md, some x => lt p.demotion_open_link_ratio (x ⊘ md)
        | _, _ => false
      if repostLike && link || !p.demotion_both && (repostLike || link)
      then some (s ⊠ p.demotion_multiplier) else some s

def demote (p : VmParams α) (cs : List (RankCand α)) (scores : List (Option α)) : List (Option α) :=
  if p.demotion_enabled then List.zipWith (demoteOne p (demotionMedian p cs scores)) cs scores
  else scores

structure Seen where
  posts : List Nat := []
  media : List Nat := []
  md5s : List String := []

def postIds (c : RankCand α) : List Nat :=
  ((if c.retweeted_tweet_id != 0 then c.retweeted_tweet_id else c.tweet_id) ::
    (match c.payload with | none => [] | some p => p.quoted_tweet_id :: p.source_post_ids)).filter (· != 0)

def mediaIds (c : RankCand α) : List Nat :=
  (match c.payload with | none => [] | some p => p.media_ids).filter (· != 0)

def hashes (md5 : Bool) (c : RankCand α) : List String :=
  if md5 then (match c.payload with | none => [] | some p => p.md5s).filter (· != "") else []

def hit (md5 : Bool) (seen : Seen) (c : RankCand α) : Bool :=
  (postIds c).any seen.posts.contains || (mediaIds c).any seen.media.contains ||
    (hashes md5 c).any seen.md5s.contains

/-- Indices dropped, scanning best score first. -/
def dropScan (md5 : Bool) (cs : List (RankCand α)) (seen : Seen) : List Nat → List Nat
  | [] => []
  | i :: rest =>
    match cs[i]? with
    | none => dropScan md5 cs seen rest
    | some c =>
      if hit md5 seen c then i :: dropScan md5 cs seen rest
      else dropScan md5 cs ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media,
        hashes md5 c ++ seen.md5s⟩ rest

def dedup (p : VmParams α) (cs : List (RankCand α)) (scores : List (Option α)) : List (Option α) :=
  if !p.dedup_enabled then scores else
    let order := (presentDesc (scores.map (·.filter fin))).map (·.1)
    let dropped := dropScan p.dedup_md5 cs {} order
    scores.zipIdx.map fun (s, i) => if dropped.contains i then none else s

def mean (xs : List α) : α := sum xs ⊘ ofInt xs.length

def stdDev (m : Libm α) (xs : List α) : α :=
  if xs.length < 2 then zero else
    let mu := mean xs
    m.sqrt (sum (xs.map fun x => (x ⊟ mu) ⊠ (x ⊟ mu)) ⊘ ofInt xs.length)

def minAdjusted : α := lit 1 6      -- MIN_ADJUSTED_SCORE

def criticPool (p : VmParams α) (cs : List (RankCand α)) (scores : List (Option α)) :
    List (Nat × α × α) :=
  ((presentDesc (scores.map (·.filter fun v => fin v && lt zero v))).take p.critic_top_k).filterMap
    fun (i, s) => ((cs[i]?.bind (·.payload)).bind (·.critic)).filter fin |>.map (i, s, ·)

def critic (m : Libm α) (p : VmParams α) (cs : List (RankCand α)) (scores : List (Option α)) :
    List (Option α) :=
  let weight := p.critic_weight
  if !fin weight || beq weight zero || p.critic_top_k == 0 || scores.isEmpty then scores else
    let eligible := (presentDesc (scores.map (·.filter fun v => fin v && lt zero v))).take p.critic_top_k
    let sd := stdDev m (eligible.map (·.2))
    if eligible.length < 2 || beq sd zero then scores else
      let pool := criticPool p cs scores
      let mu := mean (pool.map (·.2.2))
      let cd := stdDev m (pool.map (·.2.2))
      if pool.length < 2 || beq cd zero then scores else
        scores.zipIdx.map fun (s, i) =>
          match pool.find? (·.1 == i) with
          | some (_, s, v) => some (rmax (s ⊞ weight ⊠ sd ⊠ (v ⊟ mu) ⊘ cd) minAdjusted)
          | none => s

/-- `rank` in scoring/mod.rs without a DPP context. `params = none` is a
service started without a ranking config. -/
def rankPlain (m : Libm α) (params : Option (VmParams α)) (sign : String → α)
    (rules : Option (Nat → α)) (bias : Option (List (HeadBias α))) (req : Request α) :
    Option (VmOut α) × List α :=
  match params with
  | none => (none, req.candidates.map fun c => c.score.getD zero)
  | some p =>
    let vm := if req.compute || p.compute then some (vmCompute m p sign rules bias req) else none
    let served := match vm with
      | some v => v.scores.map some
      | none => req.candidates.map (·.score)
    let served := critic m p req.candidates (dedup p req.candidates (demote p req.candidates served))
    (vm, served.map (·.getD zero))

/-! ## home-mixer: scorers/value_model.rs and the merge in scorers/vm_ranker.rs -/

/-- `weights_for`. Reads the shared params and fixes the rest. -/
def localWeights (w : Weights α) (mode : String) (exponent offset bias : α) : Weights α :=
  setMultiplicative { w with
    post_unexplored_include_out_of_network := false
    video_continuation := zero
    user_video_continuation := zero
    profile_visit_secs := zero
    future_time_5m := zero
    enable_author_diversity := false
    author_diversity_decay := one
    author_diversity_floor := one
    oon_rescore_in_network_replies_retweets := false
    multiplier_pre_offset := false } mode exponent offset bias

structure Post' (α : Type) where
  tweet_id : Nat := 0
  author_id : Nat := 0
  in_network : Option Bool := none
  in_reply_to : Option Nat := none
  retweeted : Option Nat := none
  mutual_follow : Option Bool := none
  min_video_duration_ms : Option Int := none
  quoted_video_duration_ms : Option Int := none
  weighted_score : Option α := none
  phoenix_scores : Scores α := {}

/-- `scoring_inputs`. `bigViewer` is the viewer follower-count gate of `vqv_eligible`. -/
def localInput (w : Weights α) (bigViewer : Bool) (c : Post' α) : Cand α :=
  { phoenix_scores := c.phoenix_scores
    author_id := c.author_id
    in_network := c.in_network
    is_reply := c.in_reply_to.isSome
    is_retweet := c.retweeted.isSome
    is_mutual_follow_author := c.mutual_follow == some true
    vqv_eligible := !bigViewer && c.min_video_duration_ms.any (· > w.min_video_duration_ms)
    quoted_vqv_eligible := !w.enable_quoted_vqv_duration_check ||
      c.quoted_video_duration_ms.any (· > w.min_video_duration_ms)
    min_video_duration_ms := c.min_video_duration_ms }

def localWeighted (m : Libm α) (w : Weights α) (bigViewer : Bool) (c : Post' α) : α :=
  match c.weighted_score with
  | some s => if !w.multiplicative then s else fuseHeads m w (localInput w bigViewer c)
  | none => fuseHeads m w (localInput w bigViewer c)

/-- The scoring fields of `RequestShape::candidate`. -/
def toRank (omitCached : Bool) (localScore : α) (lift : Option Nat) (c : Post' α) : RankCand α :=
  { tweet_id := c.tweet_id
    author_id := c.author_id
    retweeted_tweet_id := c.retweeted.getD 0
    score := some localScore
    in_network := c.in_network.getD false
    is_retweet := c.retweeted.isSome
    is_reply := c.in_reply_to.isSome
    is_mutual_follow_author := c.mutual_follow == some true
    cold_start_lift_to_rank := lift
    min_video_duration_ms := c.min_video_duration_ms
    phoenix_scores := some c.phoenix_scores
    weighted_score := if omitCached then none else c.weighted_score }

structure Served (α : Type) where
  tweet_id : Nat
  score : α
  weighted_score : Option α

/-- The response map: later duplicates overwrite, each id is consumed once. -/
def mergeServed (used : List Nat) (response : List (Served α)) :
    List (Served α) → List (Served α)
  | [] => []
  | x :: xs =>
    let found := if used.contains x.tweet_id then none
      else response.reverse.find? (·.tweet_id == x.tweet_id)
    (match found with
      | some r => ⟨x.tweet_id, r.score, r.weighted_score.or x.weighted_score⟩
      | none => x) :: mergeServed (x.tweet_id :: used) response xs

/-- `none` is an RPC error. -/
def finish (response : Option (List (Served α))) (locals : List (Served α)) : List (Served α) :=
  match response with
  | none => locals
  | some r => mergeServed [] r locals

end Generic

/-! ## Published defaults (vm-ranker/params.rs), checked against the source -/

def defaults : Weights Rat where
  favorite := 0.708
  reply := 5
  retweet := 1
  photo_expand := 0.05
  video_open := 0
  click := 0.274
  open_link := 0.2
  profile_click := 0
  vqv := 0
  share := 2.118
  share_via_dm := 5
  share_via_copy_link := 20
  dwell := 0.05
  quote := 7
  quoted_click := 0.05
  quoted_vqv := 0
  follow_author := 4
  post_unexplored := 0.02
  post_unexplored_include_out_of_network := true
  post_video := 25
  grok_analyze := 0
  completion := 0
  completion_min_video_duration_ms := 30000
  not_interested := -61.8
  block_author := -31.2
  mute_author := -58.8
  report := -234
  not_dwelled := -0.02
  cont_dwell_time := 0.0075
  cont_click_dwell_time := 0.385
  video_continuation := 0.005
  user_video_continuation := 0
  profile_visit_secs := 0.01
  future_time_5m := 0.000225
  min_video_duration_ms := 10000
  enable_quoted_vqv_duration_check := false
  bidirectional_follow_reply_weight_boost := 15
  bidirectional_follow_dwell_weight_boost := 0
  enable_author_diversity := true
  author_diversity_decay := 0.5
  author_diversity_floor := 0.25
  oon_rescore_in_network_replies_retweets := true
  multiplier_pre_offset := false
  multiplicative := false
  not_dwelled_power_exponent := 0
  not_dwelled_power_offset := 0.01
  engage_bias := 0

/-! ## Reading at `Rat` -/

section
variable (a b : Rat)
@[simp] theorem rat_add : a ⊞ b = a + b := rfl
@[simp] theorem rat_sub : a ⊟ b = a - b := rfl
@[simp] theorem rat_mul : a ⊠ b = a * b := rfl
@[simp] theorem rat_div : a ⊘ b = a / b := rfl
@[simp] theorem rat_neg : ⊖a = -a := rfl
@[simp] theorem rat_lt : Arith.lt a b = decide (a < b) := rfl
@[simp] theorem rat_le : Arith.le a b = decide (a ≤ b) := rfl
@[simp] theorem rat_beq : Arith.beq a b = decide (a = b) := rfl
@[simp] theorem rat_fin : Arith.fin a = true := rfl
@[simp] theorem rat_total : Arith.totalLe a b = decide (a ≤ b) := rfl
@[simp] theorem rat_int (i : Int) : (Arith.ofInt i : Rat) = (i : Rat) := rfl
@[simp] theorem rat_start : (Arith.sumZero : Rat) = 0 := rfl
end
@[simp] theorem rat_zero : (Arith.lit 0 0 : Rat) = 0 := by decide +kernel
@[simp] theorem rat_one : (Arith.lit 1 0 : Rat) = 1 := by decide +kernel
@[simp] theorem rat_offset : (negOffset : Rat) = 0.001 := by decide +kernel
@[simp] theorem rat_min_power : (minPowerOffset : Rat) = 0.01 := by decide +kernel
@[simp] theorem rat_min_base : (minSkipBase : Rat) = 0.000001 := by decide +kernel
@[simp] theorem rat_min_adjusted : (minAdjusted : Rat) = 0.000001 := by decide +kernel
@[simp] theorem rat_prob_floor : (probFloor : Rat) = 0.0000001 := by decide +kernel

theorem rmax_rat (a b : Rat) : rmax a b = if a < b then b else a := by simp [rmax]

theorem clamp_rat (x lo hi : Rat) :
    clamp x lo hi = if x < lo then lo else if hi < x then hi else x := by simp [clamp]

theorem mul_lt_left {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have := Rat.mul_lt_mul_of_pos_left h hc
  exact this

theorem mul_le_left {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem div_mul_self {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

theorem div_lt {a b c : Rat} (h : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr hc)

theorem div_le {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))

/-! ## What holds for every reading, `Float` included

These statements use no arithmetic law, so they apply to the IEEE reading that
the check script compares with Rust. -/

section Generic
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α]
open Arith

theorem mode_exact (w : Weights α) (mode : String) (e o b : α) :
    (setMultiplicative w mode e o b).multiplicative = true ↔ mode = "multiplicative" := by
  simp [setMultiplicative]

theorem cache_used (m : Libm α) (w : Weights α) (c : Cand α) (s : α)
    (h : w.multiplicative = false) (hc : c.weighted_score = some s) : baseWeighted m w c = s := by
  simp [baseWeighted, h, hc]

theorem cache_ignored_multiplicative (m : Libm α) (w : Weights α) (c : Cand α)
    (h : w.multiplicative = true) : baseWeighted m w c = fuseHeads m w c := by
  unfold baseWeighted
  split <;> simp [h]

/-- An additive cached score survives any change of weights, heads or libm. -/
theorem cache_stale (m m' : Libm α) (w w' : Weights α) (c c' : Cand α) (s : α)
    (h : w.multiplicative = false) (h' : w'.multiplicative = false)
    (hc : c.weighted_score = some s) (hc' : c'.weighted_score = some s) :
    baseWeighted m w c = baseWeighted m' w' c' := by
  rw [cache_used m w c s h hc, cache_used m' w' c' s h' hc']

theorem class_factors_off_multiplicative (w : Weights α) (ctx : Ctx α) (c : Cand α) (s : α)
    (h : w.multiplicative = true) : classFactorScore w ctx c s = none := by
  simp [classFactorScore, h]

theorem class_factors_off_pre_offset (m : Libm α) (w : Weights α) (ctx : Ctx α)
    (cs : List (Cand α)) (f g : Option (Factors α)) (h : w.multiplier_pre_offset = true) :
    valueScores m w { ctx with oon_factors := f, in_network_factors := g } cs
      = valueScores m w ctx cs := by
  simp [valueScores, valueScoresWith, h, multipliers]

theorem unknown_network_neutral (w : Weights α) (ctx : Ctx α) (c : Cand α) (s : α)
    (h : c.in_network = none) :
    oonApplies w c = false ∧ classFactorScore w ctx c s = none := by
  constructor
  · simp [oonApplies, h]
  · simp [classFactorScore, h]

theorem completion_missing (w : Weights α) (c : Cand α)
    (h : ∀ p, c.phoenix_scores.completion_score = some p → fin p = false) :
    completionOf w c = zero := by
  unfold completionOf
  split
  · next p hp => simp [h p hp]
  · rfl

theorem completion_needs_long_video (w : Weights α) (c : Cand α)
    (h : ∀ ms, c.min_video_duration_ms = some ms → ms ≤ w.completion_min_video_duration_ms) :
    completionOf w c = zero := by
  unfold completionOf
  split
  · cases hm : c.min_video_duration_ms with
    | none => simp
    | some ms =>
      have := h ms hm
      simp [Int.not_lt.mpr this]
  · rfl

theorem future_term_not_finite (w : Weights α) (c : Cand α)
    (h : fin (apply c.future_time_5m_centered_secs w.future_time_5m) = false) :
    futureTerm w c = zero := by simp [futureTerm, h]

theorem skip_neutral (m : Libm α) (w : Weights α) (c : Cand α)
    (h : c.phoenix_scores.not_dwelled_score = none ∨
      (∃ p, c.phoenix_scores.not_dwelled_score = some p ∧ fin p = false) ∨
      beq w.not_dwelled_power_exponent zero = true) : skipScore m w c = one := by
  unfold skipScore
  rcases h with h | ⟨p, h, hp⟩ | h
  · simp [h]
  · simp [h, hp]
  · split <;> simp [h]

theorem bonus_not_finite (rules : Nat → α) (c : Cand α) (h : fin (rules c.author_id) = false) :
    (setBonus rules c).author_exploration_bonus = zero := by simp [setBonus, h]

/-- A nonpositive sigma leaves the weights alone. The perturbation never
touches the follow-back boosts, the future-time weight or the engage bias. -/
theorem perturbation_off (m : Libm α) (sigma : α) (sign : String → α) (w : Weights α)
    (h : le sigma zero = true) : perturbed m sigma sign w = w := by simp [perturbed, h]

theorem perturbation_scope (m : Libm α) (sigma : α) (sign : String → α) (w : Weights α) :
    let p := perturbed m sigma sign w
    p.future_time_5m = w.future_time_5m ∧ p.engage_bias = w.engage_bias ∧
    p.bidirectional_follow_reply_weight_boost = w.bidirectional_follow_reply_weight_boost ∧
    p.bidirectional_follow_dwell_weight_boost = w.bidirectional_follow_dwell_weight_boost ∧
    p.not_dwelled_power_exponent = w.not_dwelled_power_exponent ∧
    p.multiplicative = w.multiplicative := by
  simp only [perturbed]
  split <;> simp

/-- The map published for display cannot distinguish these five weights. -/
theorem applied_weights_blind (w : Weights α) (a b c d e : α) :
    let w' := { w with
      video_continuation := a
      user_video_continuation := b
      profile_visit_secs := c
      future_time_5m := d
      completion := e }
    appliedWeights w' = appliedWeights w := rfl

/-- An ineligible head has no effect, whatever Phoenix predicted for it. -/
theorem ineligible_heads (p : Payload α) (s : Scores α) (r a b c k t : Option α) :
    (p.reply_ineligible = true →
      excludeHeads (some p) { s with reply_score := r } = excludeHeads (some p) s) ∧
    (p.share_ineligible = true →
      excludeHeads (some p) { s with
        share_score := a
        share_via_dm_score := b
        share_via_copy_link_score := c } = excludeHeads (some p) s) ∧
    (p.click_ineligible = true →
      excludeHeads (some p) { s with click_score := k, click_dwell_time := t }
        = excludeHeads (some p) s) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [excludeHeads, h, ite_true] <;>
    split <;> (try split) <;> rfl

theorem unreadable_payload (s : Scores α) : excludeHeads none s = s := rfl

/-- Topic and new-user requests drop the class factors. -/
theorem topic_context (p : CtxParams α) (v f : Nat) (now : Int) :
    scoringContext p true v now f = { effective_oon_weight := p.topic_oon } := rfl

theorem new_user_context (p : CtxParams α) (v f : Nat) (now : Int) (h : newUser p v now f = true) :
    scoringContext p false v now f = { effective_oon_weight := p.new_user_oon } := by
  simp [scoringContext, h]

/-- The published age threshold is 0, which no account age is below. -/
theorem new_user_default_off (p : CtxParams α) (h : p.new_user_age_secs = 0) (v f : Nat) (now : Int) :
    newUser p v now f = false := by
  unfold newUser
  cases ((snowflakeMs v).map (now - ·)).filter (· ≥ 0) <;> simp [h]

/-- Without a ranking config the service returns the caller's scores, reports
no weighted score, and runs none of the adjustments. -/
theorem rank_without_config (m : Libm α) (sign : String → α) (rules : Option (Nat → α))
    (bias : Option (List (HeadBias α))) (req : Request α) :
    rankPlain m none sign rules bias req = (none, req.candidates.map fun c => c.score.getD zero) := rfl

theorem adjustments_off (m : Libm α) (p : VmParams α) (cs : List (RankCand α)) (s : List (Option α))
    (h1 : p.demotion_enabled = false) (h2 : p.dedup_enabled = false)
    (h3 : beq p.critic_weight zero = true) : critic m p cs (dedup p cs (demote p cs s)) = s := by
  simp [demote, dedup, critic, h1, h2, h3]

/-- If every candidate arrives with a cached additive score, user debiasing
cannot change the ranking scores. -/
theorem debias_skipped_when_cached (m : Libm α) (p : VmParams α) (sign : String → α)
    (rules : Option (Nat → α)) (b b' : Option (List (HeadBias α))) (req : Request α)
    (hm : (weightsFrom m p sign).multiplicative = false)
    (hi : (vmInputs (weightsFrom m p sign) p.exclude_ineligible rules req.candidates).isEmpty = false)
    (hc : (vmInputs (weightsFrom m p sign) p.exclude_ineligible rules req.candidates).all
      (·.weighted_score.isSome) = true) :
    (vmCompute m p sign rules b req).scores = (vmCompute m p sign rules b' req).scores ∧
    (vmCompute m p sign rules b req).debiased = false := by
  unfold vmCompute
  simp only [hm, hi, hc]
  cases req.include_top_heads <;> simp

theorem rpc_error_serves_local (locals : List (Served α)) : finish none locals = locals := rfl

theorem missing_candidate_keeps_local (x : Served α) (xs : List (Served α)) (used : List Nat)
    (r : List (Served α)) (h : ∀ y ∈ r, y.tweet_id ≠ x.tweet_id) :
    (mergeServed used r (x :: xs)).head? = some x := by
  have : r.reverse.find? (·.tweet_id == x.tweet_id) = none := by
    simpa [List.find?_eq_none] using h
  simp [mergeServed, this]

theorem merge_keeps_pool (r : List (Served α)) (used : List Nat) (xs : List (Served α)) :
    (mergeServed used r xs).map (·.tweet_id) = xs.map (·.tweet_id) := by
  induction xs generalizing used with
  | nil => rfl
  | cons x xs ih =>
    simp only [mergeServed, List.map_cons, ih]
    congr 1
    split <;> rfl

/-- Lengths are preserved, so scores stay aligned with candidates. -/
theorem cold_start_length (cs : List (Cand α)) (s : List α) : (coldStart cs s).length = s.length := by
  unfold coldStart
  split
  · rfl
  · split <;> simp

/-- At most the first candidate that carries a lift changes. A later lift is
ignored, even when the first one names a rank outside the pool. -/
theorem cold_start_one (cs : List (Cand α)) (s : List α) (j : Nat)
    (h : (firstLift cs).map (·.1) ≠ some j) : (coldStart cs s)[j]? = s[j]? := by
  unfold coldStart
  split
  · rfl
  · next i r hl =>
    split
    · have : i ≠ j := by simpa [hl] using h
      simp [this]
    · rfl

theorem cold_start_rank_outside (cs : List (Cand α)) (s : List α) (i r : Nat)
    (h : firstLift cs = some (i, r)) (hr : s.length ≤ r) : coldStart cs s = s := by
  have : (sortDesc s)[r]? = none := by simp [sortDesc, hr]
  simp [coldStart, h, this]

theorem no_config_lift (w : Weights α) (e : Bool) (c : RankCand α) :
    (candInput w e c).in_network = some c.in_network := rfl

/-- The request encodes an unknown network as out of network. The local
scorer keeps it unknown, so the two sides treat the same post differently. -/
theorem unknown_network_translated (w w' : Weights α) (o e big : Bool) (s : α) (l : Option Nat)
    (c : Post' α) (h : c.in_network = none) :
    oonApplies w (candInput w e (toRank o s l c)) = true ∧
    oonApplies w' (localInput w' big c) = false := by
  constructor <;> simp [oonApplies, candInput, toRank, localInput, h]

end Generic

/-! ## vm-ranker/ranking_config.rs -/

theorem snowflake_unknown (id : Nat) (now : Int) (r : Option Int) (h : id < 362387865600000) :
    snowflakeMs id = none ∧ (recipient id now r).account_age_days = 9223372036854775807 ∧
    (recipient id now r).account_creation_date = 0 ∧
    (recipient id now r).account_age_minutes = none := by
  have : snowflakeMs id = none := by simp [snowflakeMs]; omega
  simp [recipient, this]

/-- Creation time is nondecreasing in the id, and fits i64 for every u64 id. -/
theorem snowflake_mono (a b : Nat) (x y : Int) (h : a ≤ b)
    (ha : snowflakeMs a = some x) (hb : snowflakeMs b = some y) : x ≤ y := by
  simp only [snowflakeMs, Nat.shiftRight_eq_div_pow] at ha hb
  split at ha <;> split at hb <;> simp at ha hb
  have := Nat.div_le_div_right (c := 2^22) h
  omega

theorem snowflake_fits (id : Nat) (x : Int) (h : id < 2^64) (hx : snowflakeMs id = some x) :
    1288834974657 + 86400000 ≤ x ∧ x < 2^43 := by
  simp only [snowflakeMs, Nat.shiftRight_eq_div_pow] at hx
  split at hx <;> simp at hx
  omega

/-- A clock behind the creation time reads as an unknown age: the day count
becomes the i64 maximum, not zero. -/
theorem future_account_reads_old (id : Nat) (now x : Int) (r : Option Int)
    (hx : snowflakeMs id = some x) (h : now < x) :
    (recipient id now r).account_age_days = 9223372036854775807 := by
  have : ¬ x ≤ now := by omega
  simp [recipient, hx, Option.filter, this]

theorem age_days_floor (id : Nat) (now x : Int) (r : Option Int)
    (hx : snowflakeMs id = some x) (h : x ≤ now) :
    let d := (recipient id now r).account_age_days
    d * 86400000 ≤ now - x ∧ now - x < (d + 1) * 86400000 := by
  have h' : now - x ≥ 0 := by omega
  simp only [recipient, hx, Option.map_some, Option.filter, h', decide_true, ite_true, Option.getD_some]
  rw [Int.tdiv_eq_ediv_of_nonneg h']
  omega

/-! ## Heads and the additive sum

`Head` names every prediction in `Scores` that enters the sum directly.
`slope` is its marginal effect, for any weights and any other predictions. -/

inductive Head
  | favorite | reply | retweet | photo_expand | video_open | click | open_link | profile_click
  | vqv | share | share_via_dm | share_via_copy_link | dwell | quote | quoted_click | quoted_vqv
  | dwell_time | click_dwell_time | video_secs | profile_secs | follow_author | not_interested
  | block_author | mute_author | report | not_dwelled | post_unexplored | post_video | grok_analyze
  deriving DecidableEq

def Head.set (h : Head) (x : Option Rat) (c : Cand Rat) : Cand Rat :=
  let s := c.phoenix_scores
  { c with phoenix_scores := match h with
    | .favorite => { s with favorite_score := x }
    | .reply => { s with reply_score := x }
    | .retweet => { s with retweet_score := x }
    | .photo_expand => { s with photo_expand_score := x }
    | .video_open => { s with video_open_score := x }
    | .click => { s with click_score := x }
    | .open_link => { s with open_link_score := x }
    | .profile_click => { s with profile_click_score := x }
    | .vqv => { s with vqv_score := x }
    | .share => { s with share_score := x }
    | .share_via_dm => { s with share_via_dm_score := x }
    | .share_via_copy_link => { s with share_via_copy_link_score := x }
    | .dwell => { s with dwell_score := x }
    | .quote => { s with quote_score := x }
    | .quoted_click => { s with quoted_click_score := x }
    | .quoted_vqv => { s with quoted_vqv_score := x }
    | .dwell_time => { s with dwell_time := x }
    | .click_dwell_time => { s with click_dwell_time := x }
    | .video_secs => { s with home_video_continuation_secs := x }
    | .profile_secs => { s with home_profile_visit_secs := x }
    | .follow_author => { s with follow_author_score := x }
    | .not_interested => { s with not_interested_score := x }
    | .block_author => { s with block_author_score := x }
    | .mute_author => { s with mute_author_score := x }
    | .report => { s with report_score := x }
    | .not_dwelled => { s with not_dwelled_score := x }
    | .post_unexplored => { s with post_unexplored_score := x }
    | .post_video => { s with post_video_score := x }
    | .grok_analyze => { s with grok_analyze_score := x } }

def videoRate (w : Weights Rat) (c : Cand Rat) : Rat :=
  w.video_continuation * (1 + w.completion * completionOf w c)

def Head.slope (h : Head) (w : Weights Rat) (c : Cand Rat) : Rat :=
  let s := c.phoenix_scores
  match h with
  | .favorite => w.favorite
  | .reply => replyWeightFor w c
  | .retweet => w.retweet
  | .photo_expand => w.photo_expand
  | .video_open => w.video_open + s.home_video_continuation_secs.getD 0 * videoRate w c
      + c.user_video_continuation_secs.getD 0 * w.user_video_continuation
  | .click => w.click
  | .open_link => w.open_link
  | .profile_click => w.profile_click + s.home_profile_visit_secs.getD 0 * w.profile_visit_secs
  | .vqv => if c.vqv_eligible then w.vqv else 0
  | .share => w.share
  | .share_via_dm => w.share_via_dm
  | .share_via_copy_link => w.share_via_copy_link
  | .dwell => dwellWeightFor w c
  | .quote => w.quote
  | .quoted_click => w.quoted_click
  | .quoted_vqv => if c.quoted_vqv_eligible then w.quoted_vqv else 0
  | .dwell_time => w.cont_dwell_time
  | .click_dwell_time => w.cont_click_dwell_time
  | .video_secs => s.video_open_score.getD 0 * videoRate w c
  | .profile_secs => s.profile_click_score.getD 0 * w.profile_visit_secs
  | .follow_author => w.follow_author
  | .not_interested => w.not_interested
  | .block_author => w.block_author
  | .mute_author => w.mute_author
  | .report => w.report
  | .not_dwelled => w.not_dwelled
  | .post_unexplored => unexploredWeight w c
  | .post_video => w.post_video
  | .grok_analyze => w.grok_analyze

theorem product_getD (a b : Option Rat) : (product a b).getD 0 = a.getD 0 * b.getD 0 := by
  cases a <;> cases b <;> simp [product]

/-- The additive sum in closed form, for arbitrary weights. -/
theorem weighted_closed (w : Weights Rat) (c : Cand Rat) :
    let s := c.phoenix_scores
    weightedScore w c =
      s.favorite_score.getD 0 * w.favorite + s.reply_score.getD 0 * replyWeightFor w c +
      s.retweet_score.getD 0 * w.retweet + s.photo_expand_score.getD 0 * w.photo_expand +
      s.video_open_score.getD 0 * w.video_open + s.click_score.getD 0 * w.click +
      s.open_link_score.getD 0 * w.open_link + s.profile_click_score.getD 0 * w.profile_click +
      s.vqv_score.getD 0 * (if c.vqv_eligible then w.vqv else 0) + s.share_score.getD 0 * w.share +
      s.share_via_dm_score.getD 0 * w.share_via_dm +
      s.share_via_copy_link_score.getD 0 * w.share_via_copy_link +
      s.dwell_score.getD 0 * dwellWeightFor w c + s.quote_score.getD 0 * w.quote +
      s.quoted_click_score.getD 0 * w.quoted_click +
      s.quoted_vqv_score.getD 0 * (if c.quoted_vqv_eligible then w.quoted_vqv else 0) +
      s.dwell_time.getD 0 * w.cont_dwell_time + s.click_dwell_time.getD 0 * w.cont_click_dwell_time +
      s.video_open_score.getD 0 * s.home_video_continuation_secs.getD 0 * w.video_continuation *
        (1 + w.completion * completionOf w c) +
      s.video_open_score.getD 0 * c.user_video_continuation_secs.getD 0 * w.user_video_continuation +
      s.profile_click_score.getD 0 * s.home_profile_visit_secs.getD 0 * w.profile_visit_secs +
      s.follow_author_score.getD 0 * w.follow_author +
      s.not_interested_score.getD 0 * w.not_interested + s.block_author_score.getD 0 * w.block_author +
      s.mute_author_score.getD 0 * w.mute_author + s.report_score.getD 0 * w.report +
      s.not_dwelled_score.getD 0 * w.not_dwelled + s.post_unexplored_score.getD 0 * unexploredWeight w c +
      s.post_video_score.getD 0 * w.post_video + s.grok_analyze_score.getD 0 * w.grok_analyze +
      c.future_time_5m_centered_secs.getD 0 * w.future_time_5m := by
  simp only [weightedScore, weightedTerms, sum, apply, futureTerm, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, rat_add, rat_mul, rat_zero, rat_one, rat_start, rat_fin,
    product_getD, Rat.zero_add, ite_true]

theorem gates_ignore_heads (h : Head) (x : Option Rat) (w : Weights Rat) (c : Cand Rat) :
    replyWeightFor w (h.set x c) = replyWeightFor w c ∧
    dwellWeightFor w (h.set x c) = dwellWeightFor w c ∧
    unexploredWeight w (h.set x c) = unexploredWeight w c ∧
    completionOf w (h.set x c) = completionOf w c := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every head is linear with the listed slope, for every configuration. -/
theorem head_gain (h : Head) (w : Weights Rat) (c : Cand Rat) (x d : Rat) :
    weightedScore w (h.set (some (x + d)) c) =
      weightedScore w (h.set (some x) c) + d * h.slope w c := by
  rw [weighted_closed, weighted_closed]
  simp only [gates_ignore_heads]
  cases h <;> simp only [Head.set, Head.slope, videoRate, Option.getD_some] <;> grind

/-- In the additive sum a missing direct head equals a prediction of zero. -/
theorem missing_is_zero (h : Head) (w : Weights Rat) (c : Cand Rat) :
    weightedScore w (h.set none c) = weightedScore w (h.set (some 0) c) := by
  rw [weighted_closed, weighted_closed]
  simp only [gates_ignore_heads]
  cases h <;> simp only [Head.set, Option.getD_some, Option.getD_none] <;> rfl

/-- Trading one head for another raises the sum exactly when the slopes say so. -/
theorem head_tradeoff (g h : Head) (w : Weights Rat) (c : Cand Rat) (x y d e : Rat)
    (hs : g.slope w (h.set (some y) c) = g.slope w c)
    (hc : ∀ u v, g.set u (h.set v c) = h.set v (g.set u c))
    (hs' : h.slope w (g.set (some (x + d)) c) = h.slope w c) :
    weightedScore w (g.set (some x) (h.set (some y) c)) <
      weightedScore w (g.set (some (x + d)) (h.set (some (y + e)) c)) ↔
    0 < d * g.slope w c + e * h.slope w c := by
  rw [hc (some (x + d)), head_gain, ← hc (some (x + d)), head_gain, hs, hs']
  grind

theorem reply_boost (w : Weights Rat) (c : Cand Rat) :
    replyWeightFor w c = w.reply +
      (if boostEligible c then w.bidirectional_follow_reply_weight_boost else 0) := by
  simp only [replyWeightFor, rat_beq, rat_add, rat_zero]
  by_cases h : w.bidirectional_follow_reply_weight_boost = 0 <;> cases boostEligible c <;> simp [h, Rat.add_zero]

theorem dwell_boost (w : Weights Rat) (c : Cand Rat) :
    dwellWeightFor w c = w.dwell +
      (if boostEligible c then w.bidirectional_follow_dwell_weight_boost else 0) := by
  simp only [dwellWeightFor, rat_beq, rat_add, rat_zero]
  by_cases h : w.bidirectional_follow_dwell_weight_boost = 0 <;> cases boostEligible c <;> simp [h, Rat.add_zero]

theorem completion_range (w : Weights Rat) (c : Cand Rat) :
    0 ≤ completionOf w c ∧ completionOf w c ≤ 1 := by
  unfold completionOf
  split
  · split
    · simp only [clamp_rat, rat_zero, rat_one]
      split <;> (try split) <;> grind
    · simp only [rat_zero]; decide
  · simp only [rat_zero]; decide

/-- What the display map cannot see still moves the score. -/
theorem applied_weights_incomplete :
    ∃ w w' : Weights Rat, appliedWeights w = appliedWeights w' ∧ ∃ c, weightedScore w c ≠ weightedScore w' c := by
  refine ⟨defaults, { defaults with video_continuation := 1 }, rfl,
    { phoenix_scores := { video_open_score := some 1, home_video_continuation_secs := some 1 } }, ?_⟩
  decide +kernel

/-! ### Pool-level inputs, where missing and zero differ -/

theorem future_centered_value (cs : List (Cand Rat)) (c : Cand Rat) (h : c ∈ cs) (x : Rat)
    (hx : c.phoenix_scores.home_future_time_5m_secs = some x) :
    ∃ mean, futureMean cs = some mean ∧ mean =
      (cs.filterMap futureSecs).foldl (· + ·) 0 / ((cs.filterMap futureSecs).length : Int) := by
  have fold (xs : List Rat) (a : Rat) (n : Nat) :
      xs.foldl (fun (a : Rat × Nat) x => (a.1 + x, a.2 + 1)) (a, n) = (xs.foldl (· + ·) a, n + xs.length) := by
    induction xs generalizing a n with
    | nil => simp
    | cons y ys ih => simp [ih]; omega
  have hm : x ∈ cs.filterMap futureSecs := by
    rw [List.mem_filterMap]
    exact ⟨c, h, by simp [futureSecs, hx, Option.filter]⟩
  have hp : 0 < (cs.filterMap futureSecs).length := List.length_pos_of_mem hm
  refine ⟨_, ?_, rfl⟩
  simp only [futureMean, rat_add, rat_zero, fold, Nat.zero_add]
  simp [hp]

theorem missing_future_differs :
    let c (x : Option Rat) : Cand Rat := { phoenix_scores := { home_future_time_5m_secs := x } }
    futureMean [c (some 60), c none] = some 60 ∧ futureMean [c (some 60), c (some 0)] = some 30 := by
  decide +kernel

theorem missing_video_secs_differs :
    let c (o k : Option Rat) : Cand Rat :=
      { phoenix_scores := { video_open_score := o, home_video_continuation_secs := k } }
    userSecs [c (some 0.5) (some 10), c (some 0.5) none] = some 10 ∧
    userSecs [c (some 0.5) (some 10), c (some 0.5) (some 0)] = some 5 := by decide +kernel

theorem missing_not_dwelled_differs (m : Libm Rat) (w : Weights Rat) (c c' : Cand Rat)
    (h : c.phoenix_scores.not_dwelled_score = none)
    (h' : c'.phoenix_scores.not_dwelled_score = some 0) (ho : 0.01 ≤ w.not_dwelled_power_offset)
    (he : w.not_dwelled_power_exponent ≠ 0) :
    skipScore m w c = 1 ∧
    skipScore m w c' = m.pow w.not_dwelled_power_offset w.not_dwelled_power_exponent := by
  constructor
  · simp [skipScore, h]
  · have a : ¬ w.not_dwelled_power_offset < 0.01 := by grind
    have b : ¬ w.not_dwelled_power_offset < 0.000001 := by grind
    simp [skipScore, h', he, rmax_rat, a, b, Rat.zero_add]

/-- Centering shifts every raw score that has the head by one constant, so it
cannot reorder raw additive scores among those posts. -/
theorem centering_keeps_raw_gap (w : Weights Rat) (a b : Cand Rat) (x y m m' : Rat) :
    let at' := fun (c : Cand Rat) (z : Rat) => { c with future_time_5m_centered_secs := some z }
    weightedScore w (at' a (x - m)) - weightedScore w (at' b (y - m)) =
    weightedScore w (at' a (x - m')) - weightedScore w (at' b (y - m')) := by
  simp only [weighted_closed]
  simp only [replyWeightFor, dwellWeightFor, unexploredWeight, completionOf, boostEligible, Option.getD_some]
  grind

/-! ## The offset and its inverse

`Healthy` is what the published weights satisfy: the discrete weights sum to a
positive total and the positive part is not negative. -/

structure Healthy (w : Weights Rat) : Prop where
  total : 0 < offsetTotalSum w
  positive : offsetNegativeSum w ≤ offsetTotalSum w

theorem offset_closed (x : Rat) (w : Weights Rat) (h : offsetTotalSum w ≠ 0) :
    offsetScore x w = if x < 0 then (x + offsetNegativeSum w) / offsetTotalSum w * 0.001 else x + 0.001 := by
  simp [offsetScore, h]

theorem default_sums : offsetNegativeSum defaults = 385.82 ∧ offsetTotalSum defaults = 456.29 := by
  decide +kernel

theorem defaults_healthy : Healthy defaults := by
  constructor <;> simp only [default_sums] <;> grind

theorem offset_default (x : Rat) : offsetScore x defaults = ForYou.offset x := by
  rw [offset_closed _ _ (by simp only [default_sums]; grind), default_sums.1, default_sums.2]
  rfl

theorem negative_below_offset (w : Weights Rat) (hw : Healthy w) (x : Rat) (h : x < 0) :
    offsetScore x w < 0.001 := by
  have ht := hw.total
  rw [offset_closed _ _ (by grind), ite_eq_left h]
  have hp := hw.positive
  have : (x + offsetNegativeSum w) / offsetTotalSum w < 1 := by
    have := div_lt (show x + offsetNegativeSum w < offsetTotalSum w by grind) ht
    rwa [Rat.div_def (offsetTotalSum w), Rat.mul_inv_cancel _ (by grind)] at this
  grind

/-- The offset is strictly increasing on all inputs. -/
theorem offset_strict (w : Weights Rat) (hw : Healthy w) (x y : Rat) (h : x < y) :
    offsetScore x w < offsetScore y w := by
  have ht := hw.total
  by_cases hy : y < 0
  · rw [offset_closed _ _ (by grind), offset_closed _ _ (by grind), ite_eq_left hy, ite_eq_left (by grind)]
    have := div_lt (show x + offsetNegativeSum w < y + offsetNegativeSum w by grind) ht
    grind
  · rw [offset_closed y _ (by grind), ite_eq_right hy]
    by_cases hx : x < 0
    · have := negative_below_offset w hw x hx
      grind
    · rw [offset_closed _ _ (by grind), ite_eq_right hx]
      grind

theorem offset_le_iff (w : Weights Rat) (hw : Healthy w) (x y : Rat) :
    offsetScore x w ≤ offsetScore y w ↔ x ≤ y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := offset_strict w hw y x (by grind)
    grind
  · intro h
    rcases Classical.em (x = y) with rfl | hne
    · exact Rat.le_refl
    · exact Rat.le_of_lt (offset_strict w hw x y (by grind))

/-- `unoffset_score` inverts `offset_score` exactly. In `f64` it does so only
up to rounding, see notes/Scoring.md. -/
theorem unoffset_offset (w : Weights Rat) (hw : Healthy w) (x : Rat) :
    unoffsetScore (offsetScore x w) w = x := by
  have ht := hw.total
  have hne : offsetTotalSum w ≠ 0 := by grind
  by_cases hx : x < 0
  · have hb := negative_below_offset w hw x hx
    have key : (x + offsetNegativeSum w) / offsetTotalSum w * offsetTotalSum w
        = x + offsetNegativeSum w := div_mul_self hne
    simp only [unoffsetScore, rat_beq, rat_zero, hne, decide_false, rat_lt, rat_offset, hb, decide_true,
      ite_true, rat_div, rat_mul, rat_sub]
    rw [offset_closed _ _ hne, ite_eq_left hx]
    have : (x + offsetNegativeSum w) / offsetTotalSum w * 0.001 / 0.001
        = (x + offsetNegativeSum w) / offsetTotalSum w := by grind
    simp only [this, key]
    simp
    grind
  · rw [offset_closed _ _ hne, ite_eq_right hx]
    have : ¬ x + 0.001 < 0.001 := by grind
    simp [unoffsetScore, hne, this]
    grind

/-- Sharp condition for a nonnegative result. -/
theorem offset_nonneg_iff (w : Weights Rat) (hw : Healthy w) (hn : 0 ≤ offsetNegativeSum w) (x : Rat) :
    0 ≤ offsetScore x w ↔ -offsetNegativeSum w ≤ x := by
  have ht := hw.total
  have z : offsetScore (-offsetNegativeSum w) w = 0 ∨ offsetNegativeSum w = 0 := by
    by_cases h0 : offsetNegativeSum w = 0
    · exact .inr h0
    · left
      rw [offset_closed _ _ (by grind), ite_eq_left (by grind), Rat.neg_add_cancel, Rat.div_def, Rat.zero_mul,
        Rat.zero_mul]
  rcases z with z | z
  · have := offset_le_iff w hw (-offsetNegativeSum w) x
    rw [z] at this
    exact this
  · constructor
    · intro h
      apply Classical.byContradiction
      intro hx
      rw [offset_closed _ _ (by grind), ite_eq_left (by grind), z, Rat.add_zero] at h
      have := div_lt (show x < 0 by grind) ht
      rw [Rat.div_def 0, Rat.zero_mul] at this
      grind
    · intro h
      rw [offset_closed _ _ (by grind), ite_eq_right (by grind)]
      grind

/-- Weights that sum to zero erase every negative score to a tie at zero. -/
theorem zero_total_collapses (w : Weights Rat) (h : offsetTotalSum w = 0) (x : Rat) (hx : x ≤ 0) :
    offsetScore x w = 0 := by
  simp [offsetScore, h, rmax_rat]
  grind

/-- Weights with a negative total rank negative scores backwards. -/
theorem negative_total_reverses (w : Weights Rat) (h : offsetTotalSum w < 0) (x y : Rat)
    (hxy : x < y) (hy : y < 0) : offsetScore y w < offsetScore x w := by
  rw [offset_closed _ _ (by grind), offset_closed _ _ (by grind), ite_eq_left hy, ite_eq_left (by grind)]
  have flip (a : Rat) : a / offsetTotalSum w = -a / -offsetTotalSum w := by
    grind
  have := div_lt (show -(y + offsetNegativeSum w) < -(x + offsetNegativeSum w) by grind)
    (show 0 < -offsetTotalSum w by grind)
  rw [← flip, ← flip] at this
  grind

/-- Such weights are expressible: one positive "negative" weight is enough. -/
theorem negative_total_exists : ∃ w : Weights Rat, offsetTotalSum w < 0 :=
  ⟨{ defaults with report := 1000 }, by decide +kernel⟩

/-! ## Multiplicative mode -/

theorem fuse_additive (m : Libm Rat) (w : Weights Rat) (c : Cand Rat) (h : w.multiplicative = false) :
    fuseHeads m w c = offsetScore (weightedScore w c) w := by simp [fuseHeads, h]

theorem weighted_split (w : Weights Rat) (c : Cand Rat) :
    weightedScore w c = engageSum w c + c.phoenix_scores.dwell_time.getD 0 * w.cont_dwell_time +
      c.phoenix_scores.not_dwelled_score.getD 0 * w.not_dwelled := by
  rw [weighted_closed]
  simp [engageSum, weightedTerms, sum, apply, futureTerm, product_getD]
  grind

theorem time_factor_ge (w : Weights Rat) (c : Cand Rat) : 1 ≤ timeFactor w c := by
  simp only [timeFactor, rmax_rat, rat_add, rat_one, rat_zero]
  split <;> grind

/-- Once engagement is negative, dwell time and the skip factor are not read. -/
theorem multiplicative_negative (m m' : Libm Rat) (w : Weights Rat) (c c' : Cand Rat)
    (h : engageSum w c + w.engage_bias < 0) (he : engageSum w c' = engageSum w c) :
    multiplicativeScore m w c = multiplicativeScore m' w c' := by
  simp [multiplicativeScore, h, he]

theorem multiplicative_positive (m : Libm Rat) (w : Weights Rat) (c : Cand Rat)
    (h : 0 ≤ engageSum w c + w.engage_bias) :
    multiplicativeScore m w c = offsetScore
      (skipScore m w c * (engageSum w c + w.engage_bias) * timeFactor w c) w := by
  have : ¬ engageSum w c + w.engage_bias < 0 := by grind
  simp [multiplicativeScore, this]

def PosPow (m : Libm Rat) : Prop := ∀ b e, 0 < b → 0 < m.pow b e

theorem skip_positive (m : Libm Rat) (hm : PosPow m) (w : Weights Rat) (c : Cand Rat) :
    0 < skipScore m w c := by
  unfold skipScore
  split
  · simp; decide
  · split
    · simp; decide
    · apply hm
      rw [rmax_rat, rat_min_base]
      split
      · decide +kernel
      · next h =>
        have : (0 : Rat) < 0.000001 := by decide +kernel
        grind

/-- More engagement, or a longer predicted dwell, never lowers the score. -/
theorem multiplicative_monotone (m : Libm Rat) (hm : PosPow m) (w : Weights Rat) (hw : Healthy w)
    (c c' : Cand Rat) (hskip : skipScore m w c = skipScore m w c')
    (he : engageSum w c ≤ engageSum w c') (ht : timeFactor w c ≤ timeFactor w c') :
    multiplicativeScore m w c ≤ multiplicativeScore m w c' := by
  have hp := skip_positive m hm w c
  have t1 := time_factor_ge w c
  by_cases h : engageSum w c + w.engage_bias < 0
  · by_cases h' : engageSum w c' + w.engage_bias < 0
    · simp only [multiplicativeScore, rat_add, rat_lt, rat_zero, h, h', decide_true, ite_true]
      exact (offset_le_iff w hw _ _).mpr (by grind)
    · rw [multiplicative_positive m w c' (by grind)]
      simp only [multiplicativeScore, rat_add, rat_lt, rat_zero, h, decide_true, ite_true]
      refine (offset_le_iff w hw _ _).mpr ?_
      have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hp)
        (show 0 ≤ engageSum w c' + w.engage_bias by grind)) (show 0 ≤ timeFactor w c' by grind)
      rw [hskip] at this
      grind
  · rw [multiplicative_positive m w c (by grind), multiplicative_positive m w c' (by grind)]
    refine (offset_le_iff w hw _ _).mpr ?_
    rw [← hskip]
    have a := mul_le_left (show engageSum w c + w.engage_bias ≤ engageSum w c' + w.engage_bias by grind)
      (Rat.le_of_lt hp)
    have b := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ timeFactor w c by grind)
    have nn := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ engageSum w c' + w.engage_bias by grind)
    exact Rat.le_trans b (mul_le_left ht nn)

/-- With a negative exponent a likelier skip lowers a positive score. -/
theorem skip_penalises (m : Libm Rat) (w : Weights Rat) (c c' : Cand Rat) (p q : Rat)
    (hanti : ∀ a b, 0 < a → a < b → m.pow b w.not_dwelled_power_exponent < m.pow a w.not_dwelled_power_exponent)
    (he : w.not_dwelled_power_exponent ≠ 0) (ho : 0.01 ≤ w.not_dwelled_power_offset)
    (hp : 0 ≤ p) (hpq : p < q)
    (hc : c.phoenix_scores.not_dwelled_score = some p)
    (hc' : c'.phoenix_scores.not_dwelled_score = some q) :
    skipScore m w c' < skipScore m w c := by
  have a : ¬ w.not_dwelled_power_offset < 0.01 := by grind
  have b : ¬ p + w.not_dwelled_power_offset < 0.000001 := by grind
  have d : ¬ q + w.not_dwelled_power_offset < 0.000001 := by grind
  simp only [skipScore, hc, hc', rat_fin, rat_beq, rat_zero, he, rmax_rat, rat_min_power, rat_min_base,
    rat_add, a, b, d, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  exact hanti _ _ (by grind) (by grind)

/-- In multiplicative mode the `not_dwelled` weight is dead: only the exponent acts. -/
theorem not_dwelled_weight_dead (m : Libm Rat) (w : Weights Rat) (x : Rat) (c : Cand Rat)
    (h : w.multiplicative = true) :
    fuseHeads m { w with not_dwelled := x } c = fuseHeads m w c := by
  cases w
  cases h
  rfl

/-- The two modes can disagree on order with the same weights and predictions. -/
theorem modes_disagree (m : Libm Rat) :
    ∃ a b : Cand Rat,
      fuseHeads m defaults a < fuseHeads m defaults b ∧
      fuseHeads m { defaults with multiplicative := true } b <
        fuseHeads m { defaults with multiplicative := true } a := by
  refine ⟨{ phoenix_scores := { favorite_score := some 1 } },
    { phoenix_scores := { dwell_time := some 1000 } }, ?_, ?_⟩ <;>
  · simp only [fuseHeads, multiplicativeScore, skipScore]
    decide +kernel

/-! ## Author diversity

`IntPow` asks the libm power to be exact at whole exponents. Only those occur,
because the exponent is a count. -/

def IntPow (m : Libm Rat) : Prop := ∀ (x : Rat) (k : Nat), m.pow x ((k : Int) : Rat) = x ^ k

theorem diversity_closed (m : Libm Rat) (hm : IntPow m) (d f : Rat) (k : Nat) :
    diversityMultiplier m d f k = (1 - f) * d ^ k + f := by
  simp [diversityMultiplier, hm d k]

theorem diversity_first (m : Libm Rat) (hm : IntPow m) (d f : Rat) :
    diversityMultiplier m d f 0 = 1 := by
  rw [diversity_closed m hm, Rat.pow_zero]
  grind

theorem pow_range (d : Rat) (h0 : 0 ≤ d) (h1 : d ≤ 1) (k : Nat) : 0 ≤ d ^ k ∧ d ^ k ≤ 1 := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih =>
    rw [Rat.pow_succ]
    refine ⟨Rat.mul_nonneg ih.1 h0, ?_⟩
    have := Rat.mul_le_mul_of_nonneg_right ih.2 h0
    grind

theorem diversity_range (m : Libm Rat) (hm : IntPow m) (d f : Rat) (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hf : f ≤ 1) (k : Nat) :
    f ≤ diversityMultiplier m d f k ∧ diversityMultiplier m d f k ≤ 1 := by
  rw [diversity_closed m hm]
  have hp := pow_range d h0 h1 k
  have a := Rat.mul_nonneg (show 0 ≤ 1 - f by grind) hp.1
  have b := mul_le_left hp.2 (show 0 ≤ 1 - f by grind)
  constructor <;> grind

theorem diversity_strict (m : Libm Rat) (hm : IntPow m) (d f : Rat) (h0 : 0 < d) (h1 : d < 1)
    (hf : f < 1) (j k : Nat) (h : j < k) :
    diversityMultiplier m d f k < diversityMultiplier m d f j := by
  have step (n : Nat) : diversityMultiplier m d f (n + 1) < diversityMultiplier m d f n := by
    rw [diversity_closed m hm, diversity_closed m hm, Rat.pow_succ]
    have hp : 0 < d ^ n := Rat.pow_pos h0
    have a := mul_lt_left h1 hp
    have b := mul_lt_left a (show 0 < 1 - f by grind)
    grind
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := step k
      have := ih h
      grind
    · exact step j

/-- A decay above one, which no check forbids, rewards repetition. -/
theorem large_decay_rewards (m : Libm Rat) (hm : IntPow m) :
    diversityMultiplier m 1.5 0.25 0 < diversityMultiplier m 1.5 0.25 1 := by
  rw [diversity_closed m hm, diversity_closed m hm]
  decide +kernel

/-! ### Counting posts by the same author -/

theorem countAuthors_lookup (authors : List Nat) (order : List (Rat × Nat)) (passed : List Nat)
    (i : Nat) (hi : i ∈ order.map (·.2)) :
    (countAuthors authors passed order).lookup i = some (passed.count (authors[i]?.getD 0) +
      ((order.takeWhile (·.2 != i)).filter (fun p => authors[p.2]?.getD 0 == authors[i]?.getD 0)).length) := by
  induction order generalizing passed with
  | nil => simp at hi
  | cons p rest ih =>
    obtain ⟨s, j⟩ := p
    by_cases h : j = i
    · subst h
      simp [countAuthors]
    · have hi' : i ∈ rest.map (·.2) := by simpa [Ne.symm h] using hi
      have hb : (i == j) = false := by simpa using Ne.symm h
      have hn : (j != i) = true := by simpa using h
      simp only [countAuthors, List.lookup, hb, ih _ hi', List.takeWhile_cons, hn, ite_true,
        List.filter_cons, List.count_cons]
      split <;> simp <;> omega

theorem desc_perm (scores : List Rat) : (descOrder scores).Perm scores.zipIdx := List.mergeSort_perm _ _

theorem desc_sorted (scores : List Rat) :
    (descOrder scores).Pairwise fun a b => b.1 ≤ a.1 := by
  have := List.pairwise_mergeSort (le := fun a b : Rat × Nat => !Arith.lt a.1 b.1)
    (by intro a b c; simp; grind) (by intro a b; simp; grind) scores.zipIdx
  refine List.Pairwise.imp ?_ this
  intro a b h
  simpa [Rat.not_lt] using h

theorem mem_desc (scores : List Rat) (i : Nat) (h : i < scores.length) :
    (scores[i], i) ∈ descOrder scores := by
  rw [(desc_perm scores).mem_iff, List.mk_mem_zipIdx_iff_getElem?]
  simp [h]

/-- `author_pool_counts` equals the number of same-author posts placed earlier
in the stable descending order. -/
theorem pool_count (authors : List Nat) (scores : List Rat) (hl : authors.length = scores.length)
    (i : Nat) (h : i < scores.length) :
    (authorPoolCounts authors scores)[i]? =
      some (((descOrder scores).takeWhile (·.2 != i)).filter
        (fun p => authors[p.2]?.getD 0 == authors[i]?.getD 0)).length := by
  have hm : i ∈ (descOrder scores).map (·.2) := List.mem_map.mpr ⟨_, mem_desc scores i h, rfl⟩
  have := countAuthors_lookup authors (descOrder scores) [] i hm
  simp only [authorPoolCounts, List.getElem?_map, List.getElem?_range (hl ▸ h), Option.map_some, this]
  simp

theorem takeWhile_split {β : Type} (p : β → Bool) (xs : List β) (x : β) (hx : x ∈ xs) (h : p x = false) :
    ∃ pre post y, xs = pre ++ y :: post ∧ pre = xs.takeWhile p ∧ p y = false := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases ha : p a = true
    · have hx' : x ∈ xs := by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [h] at ha
        · exact hx
      obtain ⟨pre, post, y, h1, h2, h3⟩ := ih hx'
      exact ⟨a :: pre, post, y, by simp [← h1], by simp [ha, h2], h3⟩
    · exact ⟨[], xs, a, rfl, by simp [ha], by simpa using ha⟩

theorem desc_nodup (scores : List Rat) : ((descOrder scores).map (·.2)).Nodup := by
  have : ((descOrder scores).map (·.2)).Perm (List.range scores.length) := by
    have h := (desc_perm scores).map (·.2)
    rwa [show scores.zipIdx.map (·.2) = List.range scores.length by
      simp [List.zipIdx_map_snd, List.range_eq_range']] at h
  exact this.nodup_iff.mpr List.nodup_range

/-- The author's better post always has the smaller count, wherever both
posts sit in the input. -/
theorem pool_count_strict (authors : List Nat) (scores : List Rat)
    (hl : authors.length = scores.length) (i j : Nat) (hi : i < scores.length) (hj : j < scores.length)
    (same : authors[i]?.getD 0 = authors[j]?.getD 0) (h : scores[j] < scores[i]) :
    ∃ a b, (authorPoolCounts authors scores)[i]? = some a ∧
      (authorPoolCounts authors scores)[j]? = some b ∧ a < b := by
  refine ⟨_, _, pool_count authors scores hl i hi, pool_count authors scores hl j hj, ?_⟩
  have hij : i ≠ j := by rintro rfl; exact absurd h (by grind)
  -- Cut the order at j. Then i lies before the cut.
  obtain ⟨pre, post, y, h1, h2, h3⟩ := takeWhile_split (fun p : Rat × Nat => p.2 != j) (descOrder scores)
    (scores[j], j) (mem_desc scores j hj) (by simp)
  have hy : y.2 = j := by simpa using h3
  have hyv : y.1 = scores[j] := by
    have hmem : y ∈ scores.zipIdx := by
      rw [← (desc_perm scores).mem_iff, h1]; simp
    obtain ⟨v, k⟩ := y
    rw [List.mk_mem_zipIdx_iff_getElem?] at hmem
    simp only at hy
    subst hy
    simpa [hj] using hmem.symm
  have hs := desc_sorted scores
  rw [h1, List.pairwise_append] at hs
  have hmi := mem_desc scores i hi
  rw [h1, List.mem_append, List.mem_cons] at hmi
  have hpre : (scores[i], i) ∈ pre := by
    rcases hmi with h' | h' | h'
    · exact h'
    · exact absurd (congrArg Prod.snd h') (by simp [hy, hij])
    · have := (List.pairwise_cons.mp hs.2.1).1 _ h'
      simp only [hyv] at this
      exact absurd this (Rat.not_le.mpr h)
  obtain ⟨p1, p2, z, k1, k2, k3⟩ := takeWhile_split (fun p : Rat × Nat => p.2 != i) pre _ hpre (by simp)
  have hz : z.2 = i := by simpa using k3
  have cut : (descOrder scores).takeWhile (fun p => p.2 != i) = p1 := by
    rw [h1, k1, List.append_assoc]
    have all : ∀ a ∈ p1, (a.2 != i) = true := by
      intro a ha
      rw [k2] at ha
      exact List.all_eq_true.mp (List.all_takeWhile) a ha
    rw [List.takeWhile_append_of_pos all]
    simp [hz]
  rw [cut, ← h2, k1, List.filter_append, List.length_append, ← same]
  have : (List.filter (fun p : Rat × Nat => authors[p.2]?.getD 0 == authors[i]?.getD 0) (z :: p2)).length
      = (List.filter (fun p : Rat × Nat => authors[p.2]?.getD 0 == authors[i]?.getD 0) p2).length + 1 := by
    simp [hz]
  omega

/-- Diversity never swaps two positively scored posts by one author that
share a network multiplier. -/
theorem diversity_keeps_author_order (m : Libm Rat) (hm : IntPow m) (d f : Rat) (h0 : 0 < d) (h1 : d < 1)
    (hf0 : 0 ≤ f) (hf : f < 1) (authors : List Nat) (scores : List Rat)
    (hl : authors.length = scores.length) (i j : Nat) (hi : i < scores.length) (hj : j < scores.length)
    (same : authors[i]?.getD 0 = authors[j]?.getD 0) (hp : 0 < scores[j]) (h : scores[j] < scores[i])
    (o : Rat) (ho : 0 < o) :
    ∃ a b, (authorPoolCounts authors scores)[i]? = some a ∧ (authorPoolCounts authors scores)[j]? = some b ∧
      (Multiplier.mk (diversityMultiplier m d f b) o).app scores[j] <
        (Multiplier.mk (diversityMultiplier m d f a) o).app scores[i] := by
  obtain ⟨a, b, ha, hb, hab⟩ := pool_count_strict authors scores hl i j hi hj same h
  refine ⟨a, b, ha, hb, ?_⟩
  have hs := diversity_strict m hm d f h0 h1 hf a b hab
  have hr := (diversity_range m hm d f (Rat.le_of_lt h0) (Rat.le_of_lt h1) (Rat.le_of_lt hf) b).1
  have x := mul_lt_left hs hp
  have y := Rat.mul_lt_mul_of_pos_right h (show 0 < diversityMultiplier m d f a by grind)
  have z : scores[j] * diversityMultiplier m d f b < scores[i] * diversityMultiplier m d f a := by grind
  exact Rat.mul_lt_mul_of_pos_right z ho

/-! ## Network and class factors -/

theorem network_multiplier (w : Weights Rat) (c : Cand Rat) :
    oonApplies w c = (c.in_network == some false ||
      (c.in_network == some true && w.oon_rescore_in_network_replies_retweets && (c.is_reply || c.is_retweet))) := by
  unfold oonApplies
  cases c.in_network with
  | none => rfl
  | some b => cases b <;> simp

/-- Setting both class factors to the single factor, and the in-network pair
to one, changes nothing. X tests seven candidates. This covers all of them. -/
theorem neutral_class_factors (w : Weights Rat) (o : Rat) (c : Cand Rat) (s : Rat) (mu : Multiplier Rat)
    (hmu : mu.oon = if oonApplies w c then o else 1) :
    postOffset w ⟨o, some ⟨o, o⟩, some ⟨1, 1⟩⟩ s c mu = postOffset w ⟨o, none, none⟩ s c mu := by
  have plain : postOffset w ⟨o, none, none⟩ s c mu = mu.app s := by
    unfold postOffset classFactorScore
    cases c.in_network with
    | none => simp
    | some b => cases b <;> simp
  rw [plain]
  unfold postOffset classFactorScore
  by_cases hm : w.multiplicative = true
  · simp [hm]
  · cases hn : c.in_network with
    | none => simp [hm]
    | some b =>
      cases b
      · have : oonApplies w c = true := by simp [oonApplies, hn]
        simp only [hm, Multiplier.app, hmu, this]
        simp
        grind
      · simp only [hm, Multiplier.app, hmu]
        simp
        grind

/-- `class_factor_score` before the level, with `t` the raw dwell-time term. -/
def classValue (e d t s : Rat) : Rat :=
  let x := if 0.001 ≤ s then clamp t 0 s else 0
  e * (s - x) + d * x

theorem class_factor_value (w : Weights Rat) (ctx : Ctx Rat) (c : Cand Rat) (s : Rat)
    (f : Factors Rat) (h : w.multiplicative = false) (hn : c.in_network = some false)
    (hf : ctx.oon_factors = some f) :
    classFactorScore w ctx c s = some (classValue f.engagement f.dwell_time
      (c.phoenix_scores.dwell_time.getD 0 * w.cont_dwell_time) s) := by
  simp [classFactorScore, h, hn, hf, classValue, apply]

/-- A higher base score never lowers the class score if the dwell-time factor
is at least the engagement factor. -/
theorem class_monotone (e d t s s' : Rat) (he : 0 ≤ e) (hd : e ≤ d) (h : s ≤ s') :
    classValue e d t s ≤ classValue e d t s' := by
  have key (x y : Rat) (hx : 0 ≤ x) : 0 ≤ (d - e) * x ∧ (y ≤ x → e * y ≤ e * x ∧ d * y ≤ d * x) :=
    ⟨Rat.mul_nonneg (by grind) hx, fun k => ⟨mul_le_left k he, mul_le_left k (by grind)⟩⟩
  have es := mul_le_left h he
  have ds := mul_le_left h (show 0 ≤ d by grind)
  simp only [classValue, clamp_rat]
  by_cases a : 0.001 ≤ s
  · have a' : 0.001 ≤ s' := by grind
    simp only [a, a', ite_true]
    by_cases t0 : t < 0
    · simp only [t0, ite_true]; grind
    · by_cases t1 : s < t
      · by_cases t2 : s' < t
        · simp only [t0, t1, t2, ite_true, ite_false]; grind
        · simp only [t0, t1, t2, ite_true, ite_false]
          have k1 := mul_le_left (show 0 ≤ s' - t by grind) he
          have k2 := mul_le_left (show s ≤ t by grind) (show 0 ≤ d by grind)
          grind
      · have t2 : ¬ s' < t := by grind
        simp only [t0, t1, t2, ite_false]; grind
  · by_cases a' : 0.001 ≤ s'
    · simp only [a, a', ite_true, ite_false]
      by_cases t0 : t < 0
      · simp only [t0, ite_true]; grind
      · by_cases t2 : s' < t
        · simp only [t0, t2, ite_true, ite_false]
          have := (key s' 0 (by grind)).1
          grind
        · simp only [t0, t2, ite_false]
          have := (key t 0 (by grind)).1
          grind
    · simp only [a, a', ite_false]; grind

/-- Otherwise the 0.001 threshold makes a dip: a better post can lose. -/
theorem class_dip : classValue 1 0 0.4 0.0009 > classValue 1 0 0.4 0.001 := by
  simp only [classValue, clamp_rat]
  decide +kernel

/-! ## Discounts, negative scores and the two offset modes -/

/-- The additive path multiplies after the offset. A discount on a score that
is still negative raises it. -/
theorem discount_raises_negative (s d o : Rat) (hs : s < 0) (hd : 0 < d) (hd1 : d ≤ 1) (ho : o < 1) :
    s < (Multiplier.mk d o).app s := by
  have a := mul_lt_left (show o < 1 from ho) (show 0 < -s * d from Rat.mul_pos (by grind) hd)
  have b := mul_le_left hd1 (show 0 ≤ -s by grind)
  simp only [Multiplier.app, rat_mul]
  grind

theorem discount_lowers_positive (s d o : Rat) (hs : 0 < s) (hd : 0 < d) (hd1 : d ≤ 1) (ho : o < 1) :
    (Multiplier.mk d o).app s < s := by
  have a := mul_lt_left (show o < 1 from ho) (show 0 < s * d from Rat.mul_pos hs hd)
  have b := mul_le_left hd1 (Rat.le_of_lt hs)
  simp only [Multiplier.app, rat_mul]
  grind

/-- With the published weights and inputs in range, a post can still have a
negative offset score: the centered session-time term is outside the
normalizer. Out of network then scores above in network. -/
theorem default_negative_reachable :
    let c (n : Bool) : Cand Rat :=
      { in_network := some n
        phoenix_scores := { not_interested_score := some 1, block_author_score := some 1,
                            mute_author_score := some 1, report_score := some 1, not_dwelled_score := some 1 }
        future_time_5m_centered_secs := some (-150) }
    let s := offsetScore (weightedScore defaults (c false)) defaults
    s < 0 ∧ (Multiplier.mk 1 1).app s < (Multiplier.mk 1 0.75).app s := by
  decide +kernel

theorem pre_offset_closed (w : Weights Rat) (hw : Healthy w) (x : Rat) (c : Cand Rat) (mu : Multiplier Rat) :
    preOffset w (offsetScore x w) c mu =
      offsetScore (if 0 ≤ x + c.author_exploration_bonus
        then mu.author_diversity * mu.oon * (x + c.author_exploration_bonus)
        else x + c.author_exploration_bonus) w := by
  simp [preOffset, unoffset_offset w hw, Multiplier.combined]

/-- Pre-offset mode never reads the multipliers for a post with negative net value. -/
theorem pre_offset_negative (w : Weights Rat) (hw : Healthy w) (x : Rat) (c : Cand Rat)
    (mu mu' : Multiplier Rat) (h : x + c.author_exploration_bonus < 0) :
    preOffset w (offsetScore x w) c mu = preOffset w (offsetScore x w) c mu' := by
  have : ¬ 0 ≤ x + c.author_exploration_bonus := by grind
  simp [pre_offset_closed w hw, this]

/-- In pre-offset mode discounts cannot push a post with nonnegative net value
below one with negative net value. -/
theorem pre_offset_keeps_sign (w : Weights Rat) (hw : Healthy w) (x y : Rat) (c c' : Cand Rat)
    (mu mu' : Multiplier Rat) (hm : 0 ≤ mu.author_diversity * mu.oon)
    (hx : 0 ≤ x + c.author_exploration_bonus) (hy : y + c'.author_exploration_bonus < 0) :
    preOffset w (offsetScore y w) c' mu' < preOffset w (offsetScore x w) c mu := by
  have hy' : ¬ 0 ≤ y + c'.author_exploration_bonus := by grind
  rw [pre_offset_closed w hw, pre_offset_closed w hw]
  simp only [hx, hy', ite_true, ite_false]
  apply offset_strict w hw
  have := Rat.mul_nonneg hm hx
  grind

/-- The published mode has no such guarantee. A neutral post, second from its
author and out of network, falls below one with a net predicted harm. -/
theorem post_offset_sign_inversion (m : Libm Rat) (hm : IntPow m) :
    let neutral := offsetScore 0 defaults
    let harmful := offsetScore (-1) defaults
    harmful < neutral ∧
    (Multiplier.mk (diversityMultiplier m 0.5 0.25 1) 0.75).app neutral < (Multiplier.mk 1 1).app harmful := by
  simp only [diversity_closed m hm]
  decide +kernel

/-! ## Cold start and the exploration bonus -/

theorem cold_start_never_lowers (cs : List (Cand Rat)) (s : List Rat) (i : Nat) (x y : Rat)
    (hx : s[i]? = some x) (hy : (coldStart cs s)[i]? = some y) : x ≤ y := by
  unfold coldStart at hy
  split at hy
  · rw [hx] at hy; simp at hy; grind
  · next j r hl =>
    split at hy
    · next t v ht hv =>
      by_cases hij : j = i
      · subst hij
        rw [hx] at hv
        have hlen : j < s.length := (List.getElem?_eq_some_iff.mp hx).1
        simp [hlen, rmax_rat] at hy hv
        grind
      · rw [List.getElem?_set_ne hij, hx] at hy
        simp at hy; grind
    · rw [hx] at hy; simp at hy; grind

/-- The lifted post reaches the score that held the drawn rank. -/
theorem cold_start_reaches (cs : List (Cand Rat)) (s : List Rat) (i r : Nat) (t : Rat)
    (hl : firstLift cs = some (i, r)) (hi : i < s.length) (ht : (sortDesc s)[r]? = some t) :
    ∃ y, (coldStart cs s)[i]? = some y ∧ t ≤ y := by
  refine ⟨rmax s[i] t, ?_, ?_⟩
  · simp [coldStart, hl, ht, hi]
  · rw [rmax_rat]; split <;> grind

/-- A first lift that points outside the pool blocks a valid second one. -/
theorem lift_blocked :
    let c (l : Option Nat) : Cand Rat := { cold_start_lift_to_rank := l }
    coldStart [c (some 9), c (some 0), c none] [1, 2, 3] = [1, 2, 3] ∧
    firstLift [c none, c (some 0), c none] = some (1, 0) := by
  constructor
  · apply cold_start_rank_outside (i := 0) (r := 9) <;> decide
  · decide

theorem bonus_closed (w : Weights Rat) (hw : Healthy w) (x b : Rat) :
    addBonus (offsetScore x w) b w = offsetScore (x + b) w := by
  unfold addBonus
  by_cases h : b = 0
  · simp [h, Rat.add_zero]
  · simp [h, unoffset_offset w hw]

theorem bonus_sign (w : Weights Rat) (hw : Healthy w) (x b : Rat) :
    offsetScore x w < addBonus (offsetScore x w) b w ↔ 0 < b := by
  rw [bonus_closed w hw]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hb
    have := (offset_le_iff w hw (x + b) x).mpr (by grind)
    grind
  · intro h
    exact offset_strict w hw _ _ (by grind)

/-! ## User debiasing -/

/-- Positivity of `exp` is all that the range bound needs. The value is
written here in odds form through `debiasedProbability` itself. -/
theorem debiased_range (m : Libm Rat) (hexp : ∀ x, 0 < m.exp x) (p u g c : Rat) :
    0 < debiasedProbability m p u g c ∧ debiasedProbability m p u g c < 1 := by
  simp only [debiasedProbability, rat_div, rat_add, rat_one]
  generalize hE : m.exp _ = E
  have h : 0 < E := hE ▸ hexp _
  constructor
  · exact div_pos (by decide) (by grind)
  · have := div_lt (show (1 : Rat) < 1 + E by grind) (show 0 < 1 + E by grind)
    rwa [Rat.div_def (1 + E), Rat.mul_inv_cancel _ (by grind)] at this

theorem clip_bound (x c : Rat) (hc : 0 ≤ c) : -c ≤ clamp x (-c) c ∧ clamp x (-c) c ≤ c := by
  rw [clamp_rat]
  split <;> (try split) <;> grind

/-- For one request and head, debiasing keeps the order of predictions,
given monotone `exp` and `ln`. -/
theorem debiased_monotone (m : Libm Rat) (hexp : ∀ x, 0 < m.exp x)
    (hmono : ∀ x y, x < y → m.exp x < m.exp y) (hln : ∀ x y, 0 < x → x < y → m.ln x < m.ln y)
    (p q u g c : Rat) (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    debiasedProbability m p u g c < debiasedProbability m q u g c := by
  have cross {a b x y : Rat} (hx : 0 < x) (hy : 0 < y) (h : a * y < b * x) : a / x < b / y := by
    have h1 := div_lt h (Rat.mul_pos hx hy)
    have e1 : a * y / (x * y) = a / x := by
      have : a / x * (x * y) = a * y := by rw [← Rat.mul_assoc, div_mul_self (by grind)]
      rw [← this, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by have := Rat.mul_pos hx hy; grind), Rat.mul_one]
    have e2 : b * x / (x * y) = b / y := by
      have : b / y * (x * y) = b * x := by rw [Rat.mul_comm x y, ← Rat.mul_assoc, div_mul_self (by grind)]
      rw [← this, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by have := Rat.mul_pos hx hy; grind), Rat.mul_one]
    rwa [e1, e2] at h1
  have odds : p / (1 - p) < q / (1 - q) := cross (by grind) (by grind) (by grind)
  have l := hln _ _ (div_pos hp (by grind)) odds
  simp only [debiasedProbability, rat_div, rat_add, rat_one, rat_sub, rat_neg]
  have e := hmono (-(m.ln (q / (1 - q)) - clamp (u - g) (-c) c)) (-(m.ln (p / (1 - p)) - clamp (u - g) (-c) c)) (by grind)
  have p1 := hexp (-(m.ln (q / (1 - q)) - clamp (u - g) (-c) c))
  have p2 := hexp (-(m.ln (p / (1 - p)) - clamp (u - g) (-c) c))
  exact cross (by grind) (by grind) (by grind)

/-- The blend leaves predictions near 0 or 1 alone and otherwise stays inside
the floor. That holds for any alpha, including values above one. -/
theorem blend_range (alpha p d : Rat) :
    blend alpha p d = p ∨ (0.0000001 ≤ blend alpha p d ∧ blend alpha p d ≤ 0.9999999) := by
  have e : (1 : Rat) - 0.0000001 = 0.9999999 := by decide +kernel
  have o : (0.0000001 : Rat) ≤ 0.9999999 := by decide +kernel
  simp only [blend, rat_le, rat_prob_floor, rat_sub, rat_one, e, rat_fin, clamp_rat, Bool.not_true]
  split
  · exact .inl rfl
  · right
    simp only [Bool.false_eq_true, ite_false]
    split
    · exact ⟨Rat.le_refl, o⟩
    · split
      · exact ⟨o, Rat.le_refl⟩
      · grind

theorem blend_alpha_zero (p d : Rat) : blend 0 p d = p := by
  have e : (1 : Rat) - 0 = 1 := by grind
  simp only [blend, rat_le, rat_prob_floor, rat_sub, rat_one, rat_fin, clamp_rat, rat_add, rat_mul]
  split
  · rfl
  · next h =>
    simp at h
    have x : (1 - 0) * p + 0 * d = p := by grind
    rw [x]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · grind
    · split <;> grind

/-- Debiasing never invents a prediction. -/
theorem debias_keeps_missing (m : Libm Rat) (heads : List (HeadBias Rat)) (c : Cand Rat)
    (h : c.phoenix_scores.favorite_score = none) :
    (recenter m heads c).phoenix_scores.favorite_score = none := by
  have step (hb : HeadBias Rat) (s : Scores Rat) (hs : s.favorite_score = none) :
      (mapHead hb.head (Option.map (recenterProbability m hb)) s).favorite_score = none := by
    unfold mapHead
    split <;> simp [hs]
  simp only [recenter]
  generalize c.phoenix_scores = s at h
  induction heads generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (step a s h)

/-! ## Adjustments after the value model -/

theorem demote_bound (p : VmParams Rat) (med : Option Rat) (c : RankCand Rat) (s y : Rat)
    (h0 : 0 ≤ p.demotion_multiplier) (h1 : p.demotion_multiplier ≤ 1)
    (h : demoteOne p med c (some s) = some y) : y ≤ s ∧ (0 ≤ s → 0 ≤ y) := by
  unfold demoteOne at h
  simp only at h
  split at h
  · simp at h; grind
  · next hs =>
    have hp : 0 < s := by simp at hs; grind
    have a := mul_le_left h1 (Rat.le_of_lt hp)
    have b := Rat.mul_nonneg (Rat.le_of_lt hp) h0
    split at h <;> simp at h <;> grind

theorem demote_exempt (p : VmParams Rat) (med : Option Rat) (c : RankCand Rat) (s : Rat)
    (h : c.in_network = true ∨ s ≤ 0) : demoteOne p med c (some s) = some s := by
  unfold demoteOne
  rcases h with h | h <;> simp [h]

theorem demote_needs_both (p : VmParams Rat) (c : RankCand Rat) (s : Rat)
    (h : p.demotion_both = true) : demoteOne p none c (some s) = some s := by
  simp [demoteOne, h]

/-- A configured multiplier above one is not rejected and promotes instead. -/
theorem demotion_can_promote (p : VmParams Rat) (hm : p.demotion_multiplier = 2)
    (hr : p.demotion_repost_ratio = 0.07) (hl : p.demotion_min_likes = 50) (hb : p.demotion_both = false) :
    demoteOne p none { fav_count := some 100, repost_count := some 50 } (some 1) = some 2 := by
  have a : (0.07 : Rat) < 50 / 100 := by decide +kernel
  have b : ¬ (1 : Rat) ≤ 0 := by decide +kernel
  simp [demoteOne, hm, hr, hl, hb, a, b, Rat.one_mul]
  decide

/-! ### Content deduplication

`kept` is the complement of `dropScan`, in scan order. -/

def kept (md5 : Bool) (cs : List (RankCand Rat)) (seen : Seen) : List Nat → List Nat
  | [] => []
  | i :: rest =>
    match cs[i]? with
    | none => kept md5 cs seen rest
    | some c =>
      if hit md5 seen c then kept md5 cs seen rest
      else i :: kept md5 cs ⟨postIds c ++ seen.posts, mediaIds c ++ seen.media,
        hashes md5 c ++ seen.md5s⟩ rest

theorem kept_or_dropped (md5 : Bool) (cs : List (RankCand Rat)) (seen : Seen) (order : List Nat) (i : Nat)
    (hi : i < cs.length) (h : i ∈ order) :
    i ∈ kept md5 cs seen order ∨ i ∈ dropScan md5 cs seen order := by
  induction order generalizing seen with
  | nil => simp at h
  | cons j rest ih =>
    simp only [kept, dropScan]
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.getElem?_eq_getElem hi]
      split <;> simp
    · cases cs[j]? with
      | none => exact ih _ h
      | some c =>
        simp only
        split
        · rcases ih seen h with k | k
          · exact .inl k
          · exact .inr (List.mem_cons_of_mem _ k)
        · rcases ih _ h with k | k
          · exact .inl (List.mem_cons_of_mem _ k)
          · exact .inr k

/-- Sharing an id, a media id or a file hash that dedup looks at. -/
def Collide (md5 : Bool) (a b : RankCand Rat) : Prop :=
  (∃ x, x ∈ postIds a ∧ x ∈ postIds b) ∨ (∃ x, x ∈ mediaIds a ∧ x ∈ mediaIds b) ∨
    (∃ x, x ∈ hashes md5 a ∧ x ∈ hashes md5 b)

theorem kept_avoid_seen (md5 : Bool) (cs : List (RankCand Rat)) (seen : Seen) (order : List Nat) (i : Nat)
    (h : i ∈ kept md5 cs seen order) : ∃ c, cs[i]? = some c ∧
      (∀ x ∈ postIds c, x ∉ seen.posts) ∧ (∀ x ∈ mediaIds c, x ∉ seen.media) ∧
      (∀ x ∈ hashes md5 c, x ∉ seen.md5s) := by
  induction order generalizing seen with
  | nil => simp [kept] at h
  | cons j rest ih =>
    simp only [kept] at h
    cases hj : cs[j]? with
    | none => simp only [hj] at h; exact ih _ h
    | some c =>
      simp only [hj] at h
      split at h
      · exact ih _ h
      · next hh =>
        rcases List.mem_cons.mp h with rfl | h
        · refine ⟨c, hj, ?_⟩
          simp only [hit, Bool.or_eq_true, not_or, List.any_eq_true, List.contains_iff_mem, not_exists,
            not_and] at hh
          exact ⟨hh.1.1, hh.1.2, hh.2⟩
        · obtain ⟨d, hd, a, b, e⟩ := ih _ h
          exact ⟨d, hd, fun x hx k => a x hx (List.mem_append_right _ k),
            fun x hx k => b x hx (List.mem_append_right _ k), fun x hx k => e x hx (List.mem_append_right _ k)⟩

/-- No two surviving scored candidates share a post, media id or hash. -/
theorem kept_disjoint (md5 : Bool) (cs : List (RankCand Rat)) (seen : Seen) (order : List Nat) :
    (kept md5 cs seen order).Pairwise fun i j =>
      ∀ a b, cs[i]? = some a → cs[j]? = some b → ¬ Collide md5 a b := by
  induction order generalizing seen with
  | nil => simp [kept]
  | cons i rest ih =>
    simp only [kept]
    cases hi : cs[i]? with
    | none => exact ih _
    | some c =>
      simp only
      split
      · exact ih _
      · refine List.pairwise_cons.mpr ⟨?_, ih _⟩
        intro j hj a b ha hb
        obtain ⟨d, hd, k1, k2, k3⟩ := kept_avoid_seen _ _ _ _ _ hj
        rw [hi] at ha; rw [hb] at hd
        cases ha; cases hd
        rintro (⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩)
        · exact k1 x h2 (List.mem_append_left _ h1)
        · exact k2 x h2 (List.mem_append_left _ h1)
        · exact k3 x h2 (List.mem_append_left _ h1)

theorem dedup_only_removes (p : VmParams Rat) (cs : List (RankCand Rat)) (s : List (Option Rat)) (i : Nat)
    (x : Option Rat) (h : s[i]? = some x) :
    (dedup p cs s)[i]? = some x ∨ (dedup p cs s)[i]? = some none := by
  unfold dedup
  split
  · exact .inl h
  · simp only [List.getElem?_map, List.getElem?_zipIdx, h, Option.map_some]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- The best scored candidate is always first in the scan, and is kept. -/
theorem dedup_keeps_first (md5 : Bool) (cs : List (RankCand Rat)) (i : Nat) (rest : List Nat)
    (c : RankCand Rat) (h : cs[i]? = some c) : i ∈ kept md5 cs {} (i :: rest) := by
  simp [kept, h, hit]

/-- Without the DPP stage a dropped duplicate is returned with score zero, not
removed. It then outranks every post whose score is negative. -/
theorem dropped_duplicate_outranks_negative (s : Rat) (h : s < 0) :
    (some s).getD (zero : Rat) < (none : Option Rat).getD zero := by simpa using h

/-! ### Critic -/

theorem critic_floor (m : Libm Rat) (p : VmParams Rat) (cs : List (RankCand Rat)) (s : List (Option Rat))
    (i : Nat) (y : Option Rat) (h : (critic m p cs s)[i]? = some y) :
    s[i]? = some y ∨ ∃ v, y = some v ∧ 0.000001 ≤ v := by
  unfold critic at h
  simp only at h
  split at h
  · exact .inl h
  · split at h
    · exact .inl h
    · split at h
      · exact .inl h
      · simp only [List.getElem?_map, List.getElem?_zipIdx] at h
        cases hs : s[i]? with
        | none => simp [hs] at h
        | some x =>
          simp only [hs, Option.map_some, Option.some.injEq] at h
          split at h
          · right
            refine ⟨_, h.symm, ?_⟩
            rw [rmax_rat, rat_min_adjusted]
            split <;> grind
          · left; rw [← h]

/-- Before the floor the critic only redistributes: its adjustments sum to
zero over the scored pool, for any weight and any spreads. -/
theorem critic_balanced (vs : List Rat) (hv : vs ≠ []) (k : Rat) :
    ((vs.map fun v => k * (v - vs.foldl (· + ·) 0 / ((vs.length : Int) : Rat))).foldl (· + ·) 0) = 0 := by
  have shift (xs : List Rat) (a : Rat) : xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    induction xs generalizing a with
    | nil => simp [Rat.add_zero]
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (a + x), ih (0 + x)]
      grind
  have lin (xs : List Rat) (mu : Rat) :
      (xs.map fun v => k * (v - mu)).foldl (· + ·) 0 =
        k * (xs.foldl (· + ·) 0 - ((xs.length : Int) : Rat) * mu) := by
    induction xs with
    | nil => simp; grind
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      rw [shift, ih, shift xs (0 + x)]
      have : (((xs.length + 1 : Nat) : Int) : Rat) = ((xs.length : Int) : Rat) + 1 := by
        simp [Rat.intCast_add]
      rw [this]
      grind
  rw [lin]
  have hn : ((vs.length : Int) : Rat) ≠ 0 := by
    have := List.length_pos_iff.mpr hv
    have : (vs.length : Int) ≠ 0 := by omega
    simpa [Rat.intCast_eq_zero_iff] using this
  have := div_mul_self (a := vs.foldl (· + ·) 0) hn
  grind

/-! ### Display heads -/

theorem top_heads_at_most_three (w : Weights Rat) (c : Cand Rat) : (topHeads w c false).length ≤ 3 := by
  unfold topHeads
  simp only [Bool.false_eq_true, ite_false, List.length_map]
  have part (p : String × Rat → Bool) (xs : List (String × Rat)) (h : xs.length ≤ 3) :
      (xs.filter (fun t => !p t) ++ xs.filter p).length ≤ 3 := by
    have : (xs.filter (fun t => !p t) ++ xs.filter p).length = xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have := ih (by simp at h; omega)
        simp only [List.length_append] at this ⊢
        cases hx : p x <;> simp [hx] <;> omega
    omega
  apply part (fun t => Arith.le t.2 zero)
  have t (q : String × Rat → Bool) (xs : List (String × Rat)) : ((xs.take 3).takeWhile q).length ≤ 3 :=
    Nat.le_trans (List.takeWhile_sublist _).length_le (List.length_take_le _ _)
  split
  · exact t _ _
  · split
    · simp only [List.length_append, List.length_take, List.length_singleton]; omega
    · exact t _ _

/-- If any term is positive the card shows at least one positive head. -/
theorem top_heads_show_a_positive (w : Weights Rat) (c : Cand Rat)
    (h : ∃ t ∈ weightedTerms w c, 0 < t.2) : ∃ t ∈ topHeads w c false, 0 < t.2.1 := by
  unfold topHeads
  simp only [Bool.false_eq_true, ite_false]
  have lift (top : List (String × Rat)) (k : ∃ t ∈ top, 0 < t.2) (f : String × Rat → String × Rat × Rat)
      (hf : ∀ t, (f t).2.1 = t.2) :
      ∃ t ∈ ((top.filter fun t => !Arith.le t.2 zero) ++ top.filter fun t => Arith.le t.2 zero).map f,
        0 < t.2.1 := by
    obtain ⟨t, ht, hp⟩ := k
    refine ⟨f t, List.mem_map.mpr ⟨t, ?_, rfl⟩, by rw [hf]; exact hp⟩
    apply List.mem_append_left
    rw [List.mem_filter]
    exact ⟨ht, by simpa [Rat.not_le] using hp⟩
  apply lift _ _ _ (fun _ => rfl)
  split
  · next hh =>
    obtain ⟨t, a, b⟩ := List.any_eq_true.mp hh
    exact ⟨t, a, by simpa using b⟩
  · split
    · next t ht =>
      exact ⟨t, List.mem_append_right _ (List.mem_singleton.mpr rfl), by simpa using List.find?_some ht⟩
    · next hn =>
      obtain ⟨t, a, b⟩ := h
      have := List.find?_eq_none.mp hn t ((List.mergeSort_perm _ _).mem_iff.mpr a)
      exact absurd b (by simpa using this)

/-! ## Rounding

`Rounds fl u` is the standard model of floating point: each result has relative
error at most `u`, and 1 is representable. IEEE binary64 round-to-nearest
satisfies it with u = 2^-53 as long as no operation overflows or underflows. -/

def mag (x : Rat) : Rat := if x < 0 then -x else x

structure Rounds (fl : Rat → Rat) (u : Rat) : Prop where
  unit : 0 ≤ u
  one : fl 1 = 1
  close : ∀ x, mag (fl x - x) ≤ u * mag x

theorem mag_nonneg (x : Rat) : 0 ≤ mag x := by unfold mag; split <;> grind
theorem mag_add (x y : Rat) : mag (x + y) ≤ mag x + mag y := by
  unfold mag; split <;> split <;> split <;> grind
theorem mag_mul (x y : Rat) : mag (x * y) = mag x * mag y := by
  have nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : ¬ a * b < 0 := Rat.not_lt.mpr (Rat.mul_nonneg ha hb)
  have np {a b : Rat} (ha : 0 ≤ a) (hb : b < 0) : a * b < 0 ∨ a * b = 0 := by
    have := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
    grind
  unfold mag
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp only [hx, hy, ite_true, ite_false]
  · have := nn (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    have : ¬ x * y < 0 := by grind
    simp only [this, ite_false]; grind
  · have := np (show 0 ≤ y by grind) hx
    split <;> grind
  · have := np (show 0 ≤ x by grind) hy
    split <;> grind
  · simp only [nn (show 0 ≤ x by grind) (show 0 ≤ y by grind), ite_false]

/-- Relative error allowance after `k` rounded operations. -/
def growth (u : Rat) (k : Nat) : Rat := (1 + u) ^ k - 1

theorem growth_nonneg (u : Rat) (hu : 0 ≤ u) (k : Nat) : 0 ≤ growth u k := by
  unfold growth
  induction k with
  | zero => rw [Rat.pow_zero]; decide +kernel
  | succ k ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_nonneg (show 0 ≤ (1 + u) ^ k by grind) hu
    grind

theorem growth_succ (u : Rat) (k : Nat) : growth u (k + 1) = growth u k + u * (1 + growth u k) := by
  unfold growth
  rw [Rat.pow_succ]
  grind

theorem growth_add (u : Rat) (j k : Nat) :
    growth u (j + k) = growth u j * growth u k + growth u j + growth u k := by
  have : (1 + u) ^ (j + k) = (1 + u) ^ j * (1 + u) ^ k := by
    induction k with
    | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
    | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]
  unfold growth
  rw [this]
  grind

/-- `x'` approximates `x` after `k` operations on data of total size `M`. -/
def Near (u : Rat) (k : Nat) (x x' M : Rat) : Prop :=
  mag (x' - x) ≤ growth u k * M ∧ mag x ≤ M

theorem Near.exact (u : Rat) (x : Rat) : Near u 0 x x (mag x) := by
  refine ⟨?_, Rat.le_refl⟩
  have : growth u 0 = 0 := by unfold growth; rw [Rat.pow_zero]; decide +kernel
  rw [this, Rat.sub_self, Rat.zero_mul]
  decide

theorem Near.weaken {u : Rat} (hu : 0 ≤ u) {j k : Nat} {x x' M : Rat} (h : Near u j x x' M) (hk : j ≤ k) :
    Near u k x x' M := by
  refine ⟨Rat.le_trans h.1 ?_, h.2⟩
  have hM : 0 ≤ M := Rat.le_trans (mag_nonneg x) h.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have a := growth_nonneg u hu j
  have b := growth_nonneg u hu d
  have c := Rat.mul_nonneg a b
  apply Rat.mul_le_mul_of_nonneg_right _ hM
  rw [growth_add]
  grind

theorem Near.round {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) {k : Nat} {x x' M : Rat}
    (h : Near u k x x' M) : Near u (k + 1) x (fl x') M := by
  refine ⟨?_, h.2⟩
  have a := mag_add (fl x' - x') (x' - x)
  have b := mag_add (x' - x) x
  have c := hf.close x'
  have d := mul_le_left (show mag x' ≤ growth u k * M + M by
    have : x' - x + x = x' := by grind
    rw [this] at b
    have := h.1
    have := h.2
    grind) hf.unit
  have e : fl x' - x' + (x' - x) = fl x' - x := by grind
  rw [e] at a
  rw [growth_succ]
  have := h.1
  grind

theorem Near.add {u : Rat} {k : Nat} {x x' M y y' N : Rat} (h : Near u k x x' M) (g : Near u k y y' N) :
    Near u k (x + y) (x' + y') (M + N) := by
  have a := mag_add (x' - x) (y' - y)
  have b := mag_add x y
  have e : x' - x + (y' - y) = x' + y' - (x + y) := by grind
  rw [e] at a
  have := h.1; have := h.2; have := g.1; have := g.2
  constructor <;> grind

theorem Near.mul {u : Rat} (hu : 0 ≤ u) {j k : Nat} {x x' M y y' N : Rat} (h : Near u j x x' M)
    (g : Near u k y y' N) : Near u (j + k) (x * y) (x' * y') (M * N) := by
  have hM : 0 ≤ M := Rat.le_trans (mag_nonneg x) h.2
  have hN : 0 ≤ N := Rat.le_trans (mag_nonneg y) g.2
  have gj := Rat.mul_nonneg (growth_nonneg u hu j) hM
  have prod {a b A B : Rat} (ha : mag a ≤ A) (hb : mag b ≤ B) (hB : 0 ≤ A) : mag (a * b) ≤ A * B := by
    rw [mag_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha (mag_nonneg b)) (mul_le_left hb hB)
  have p1 := prod h.1 g.1 gj
  have p2 := prod h.2 g.1 hM
  have p3 := prod h.1 g.2 gj
  have p4 := prod h.2 g.2 hM
  refine ⟨?_, p4⟩
  have s1 := mag_add ((x' - x) * (y' - y)) (x * (y' - y) + (x' - x) * y)
  have s2 := mag_add (x * (y' - y)) ((x' - x) * y)
  have e : (x' - x) * (y' - y) + (x * (y' - y) + (x' - x) * y) = x' * y' - x * y := by grind
  rw [e] at s1
  rw [growth_add]
  grind

/-- The same candidate and weights, read with rounded operations. -/
def Cand.rounded (fl : Rat → Rat) (c : Cand Rat) : Cand (Rd fl) where
  phoenix_scores := (c.phoenix_scores : Scores Rat)
  author_id := c.author_id
  in_network := c.in_network
  is_reply := c.is_reply
  is_retweet := c.is_retweet
  is_mutual_follow_author := c.is_mutual_follow_author
  vqv_eligible := c.vqv_eligible
  quoted_vqv_eligible := c.quoted_vqv_eligible
  min_video_duration_ms := c.min_video_duration_ms
  cold_start_lift_to_rank := c.cold_start_lift_to_rank
  weighted_score := (c.weighted_score : Option Rat)
  author_exploration_bonus := (c.author_exploration_bonus : Rat)
  user_video_continuation_secs := (c.user_video_continuation_secs : Option Rat)
  future_time_5m_centered_secs := (c.future_time_5m_centered_secs : Option Rat)

def roundedWeighted (fl : Rat → Rat) (w : Weights Rat) (c : Cand Rat) : Rat :=
  weightedScore (α := Rd fl) (w : Weights Rat) (c.rounded fl)

def boosted (w b : Rat) : Rat := mag w + mag b
def headMass (s : Option Rat) (w : Rat) : Rat := mag (s.getD 0) * w

/-- Total size of the terms, with every sign removed. -/
def termMass (w : Weights Rat) (c : Cand Rat) : List Rat :=
  let s := c.phoenix_scores
  [headMass s.favorite_score (mag w.favorite),
   headMass s.reply_score (boosted w.reply w.bidirectional_follow_reply_weight_boost),
   headMass s.retweet_score (mag w.retweet), headMass s.photo_expand_score (mag w.photo_expand),
   headMass s.video_open_score (mag w.video_open), headMass s.click_score (mag w.click),
   headMass s.open_link_score (mag w.open_link), headMass s.profile_click_score (mag w.profile_click),
   headMass s.vqv_score (mag w.vqv), headMass s.share_score (mag w.share),
   headMass s.share_via_dm_score (mag w.share_via_dm),
   headMass s.share_via_copy_link_score (mag w.share_via_copy_link),
   headMass s.dwell_score (boosted w.dwell w.bidirectional_follow_dwell_weight_boost),
   headMass s.quote_score (mag w.quote), headMass s.quoted_click_score (mag w.quoted_click),
   headMass s.quoted_vqv_score (mag w.quoted_vqv), headMass s.dwell_time (mag w.cont_dwell_time),
   headMass s.click_dwell_time (mag w.cont_click_dwell_time),
   mag (s.video_open_score.getD 0) * mag (s.home_video_continuation_secs.getD 0) * mag w.video_continuation *
     (1 + mag w.completion * mag (completionOf w c)),
   mag (s.video_open_score.getD 0) * mag (c.user_video_continuation_secs.getD 0) * mag w.user_video_continuation,
   mag (s.profile_click_score.getD 0) * mag (s.home_profile_visit_secs.getD 0) * mag w.profile_visit_secs,
   headMass s.follow_author_score (mag w.follow_author), headMass s.not_interested_score (mag w.not_interested),
   headMass s.block_author_score (mag w.block_author), headMass s.mute_author_score (mag w.mute_author),
   headMass s.report_score (mag w.report), headMass s.not_dwelled_score (mag w.not_dwelled),
   headMass s.post_unexplored_score (mag w.post_unexplored), headMass s.post_video_score (mag w.post_video),
   headMass s.grok_analyze_score (mag w.grok_analyze),
   headMass c.future_time_5m_centered_secs (mag w.future_time_5m)]

def mass (w : Weights Rat) (c : Cand Rat) : Rat := (termMass w c).foldl (· + ·) 0

/-- `Near`, with the computed value read at `Rd fl`. -/
def Approx {fl : Rat → Rat} (u : Rat) (k : Nat) (x : Rat) (x' : Rd fl) (M : Rat) : Prop := Near u k x x' M

def completionGo {α : Type} [Arith α] (s : Option α) (long : Bool) : α :=
  match s with
  | some p => if Arith.fin p && long then clamp p zero one else zero
  | none => zero

theorem completion_go {α : Type} [Arith α] (w : Weights α) (c : Cand α) :
    completionOf w c = completionGo c.phoenix_scores.completion_score
      (c.min_video_duration_ms.any (· > w.completion_min_video_duration_ms)) := rfl

section
variable {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u)
include hf

theorem fl_zero : fl 0 = 0 := by
  have := hf.close 0
  unfold mag at this
  split at this <;> grind

theorem rd_zero : @Eq Rat (zero : Rd fl) (zero : Rat) := by
  show fl (zero : Rat) = (zero : Rat)
  rw [show (zero : Rat) = 0 from rat_zero, fl_zero hf]

theorem rd_one : @Eq Rat (one : Rd fl) (one : Rat) := by
  show fl (one : Rat) = (one : Rat)
  rw [show (one : Rat) = 1 from rat_one, hf.one]

omit hf in
theorem approx_exact (x : Rat) : Approx (fl := fl) u 0 x x (mag x) := Near.exact u x

theorem approx_weaken {j k : Nat} {x : Rat} {x' : Rd fl} {M : Rat} (h : Approx u j x x' M) (hk : j ≤ k) :
    Approx u k x x' M := Near.weaken hf.unit h hk

theorem approx_mul {j k : Nat} {x y M N : Rat} {x' y' : Rd fl} (h : Approx u j x x' M) (g : Approx u k y y' N) :
    Approx u (j + k + 1) (x ⊠ y) (x' ⊠ y') (M * N) := (Near.mul hf.unit h g).round hf

theorem approx_add {k : Nat} {x y M N : Rat} {x' y' : Rd fl} (h : Approx u k x x' M) (g : Approx u k y y' N) :
    Approx u (k + 1) (x ⊞ y) (x' ⊞ y') (M + N) := (Near.add h g).round hf

theorem approx_zero (k : Nat) (M : Rat) (hM : 0 ≤ M) : Approx (fl := fl) u k zero zero M := by
  show Near u k (zero : Rat) (zero : Rd fl) M
  rw [rd_zero hf, show (zero : Rat) = 0 from rat_zero]
  have e : mag 0 = 0 := by decide +kernel
  refine ⟨?_, by rw [e]; exact hM⟩
  rw [Rat.sub_self, e]
  exact Rat.mul_nonneg (growth_nonneg u hf.unit k) hM

theorem approx_one : Approx (fl := fl) u 0 one one 1 := by
  show Near u 0 (one : Rat) (one : Rd fl) 1
  rw [rd_one hf, show (one : Rat) = 1 from rat_one]
  exact Near.exact u 1

theorem approx_value (s : Option Rat) :
    Approx (fl := fl) u 0 (s.getD zero) (Option.getD (α := Rd fl) s zero) (mag (s.getD 0)) := by
  cases s with
  | none => exact approx_zero hf 0 _ (mag_nonneg _)
  | some x => exact Near.exact u x

theorem approx_term (s : Option Rat) {x W : Rat} {x' : Rd fl} (h : Approx u 1 x x' W) :
    Approx u 5 (apply s x) (apply (α := Rd fl) s x') (headMass s W) :=
  approx_weaken hf (approx_mul hf (approx_value hf s) h) (by omega)

theorem approx_plain (s : Option Rat) (x : Rat) :
    Approx u 5 (apply s x) (apply (α := Rd fl) s x) (headMass s (mag x)) :=
  approx_term hf s (approx_weaken hf (approx_exact x) (by omega))

theorem approx_gate (b : Bool) (x : Rat) :
    Approx (fl := fl) u 1 (if b then x else zero) (if b then x else zero) (mag x) := by
  cases b
  · exact approx_zero hf 1 _ (mag_nonneg x)
  · exact approx_weaken hf (approx_exact x) (by omega)

theorem approx_boost (b : Bool) (x y : Rat) :
    Approx (fl := fl) u 1 (if !Arith.beq y zero && b then x ⊞ y else x)
      (if !Arith.beq (α := Rd fl) y zero && b then Arith.add (α := Rd fl) x y else x) (boosted x y) := by
  have same : Arith.beq (α := Rd fl) y zero = Arith.beq y (zero : Rat) :=
    congrArg (Arith.beq (α := Rat) y) (rd_zero hf)
  rw [same]
  cases (!Arith.beq y (zero : Rat) && b)
  · have h : Near u 1 x x (mag x) := (Near.exact u x).weaken hf.unit (by omega)
    have : mag x ≤ boosted x y := by
      have := mag_nonneg y
      unfold boosted; grind
    exact ⟨Rat.le_trans h.1 (mul_le_left this (growth_nonneg u hf.unit 1)), Rat.le_trans h.2 this⟩
  · exact approx_add hf (approx_exact x) (approx_exact y)

theorem approx_product (a b : Option Rat) :
    Approx u 1 ((product a b).getD zero) (Option.getD (α := Rd fl) (product (α := Rd fl) a b) zero)
      (mag (a.getD 0) * mag (b.getD 0)) := by
  have nn := Rat.mul_nonneg (mag_nonneg (a.getD 0)) (mag_nonneg (b.getD 0))
  cases a with
  | none => exact approx_zero hf 1 _ nn
  | some p =>
    cases b with
    | none => exact approx_zero hf 1 _ nn
    | some q => exact approx_mul (j := 0) (k := 0) hf (approx_exact p) (approx_exact q)

theorem approx_pair (a b : Option Rat) (x : Rat) :
    Approx u 2 (apply (product a b) x) (apply (α := Rd fl) (product (α := Rd fl) a b) x)
      (mag (a.getD 0) * mag (b.getD 0) * mag x) := by
  unfold apply
  exact approx_mul (j := 1) (k := 0) hf (approx_product hf a b) (approx_exact x)

theorem rd_completion (w : Weights Rat) (c : Cand Rat) :
    @Eq Rat (completionOf (α := Rd fl) w (c.rounded fl)) (completionOf w c) := by
  have hc (p : Rat) : @Eq Rat (clamp (α := Rd fl) p zero one) (clamp p zero one) := by
    show clamp (α := Rat) p (zero : Rd fl) (one : Rd fl) = clamp p zero one
    rw [rd_zero hf, rd_one hf]
  have key (s : Option Rat) (b : Bool) :
      @Eq Rat (completionGo (α := Rd fl) s b) (completionGo s b) := by
    cases s with
    | none => exact rd_zero hf
    | some p =>
      cases b
      · exact rd_zero hf
      · exact hc p
  show @Eq Rat (completionGo (α := Rd fl) c.phoenix_scores.completion_score
    (c.min_video_duration_ms.any (· > w.completion_min_video_duration_ms))) _
  rw [completion_go]
  exact key c.phoenix_scores.completion_score
    (c.min_video_duration_ms.any (· > w.completion_min_video_duration_ms))

end

inductive Aligned {fl : Rat → Rat} (u : Rat) (k : Nat) : List Rat → List (Rd fl) → List Rat → Prop
  | nil : Aligned u k [] [] []
  | cons {x M : Rat} {x' : Rd fl} {xs Ms : List Rat} {xs' : List (Rd fl)} : Approx u k x x' M →
      Aligned u k xs xs' Ms → Aligned u k (x :: xs) (x' :: xs') (M :: Ms)

theorem sum_near {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) {k : Nat} {xs Ms : List Rat} {xs' : List (Rd fl)}
    (h : Aligned u k xs xs' Ms) (j : Nat) (hj : k ≤ j) (a A : Rat) (a' : Rd fl) (ha : Approx u j a a' A) :
    Approx u (j + xs.length) (xs.foldl (· ⊞ ·) a) (xs'.foldl (· ⊞ ·) a') (Ms.foldl (· + ·) A) := by
  induction h generalizing j a a' A with
  | nil => exact ha
  | @cons x M x' xs Ms xs' hn _ ih =>
    have := ih (j + 1) (by omega) _ _ _ (approx_add hf ha (approx_weaken hf hn hj))
    simp only [List.foldl_cons, List.length_cons]
    rwa [show j + 1 + xs.length = j + (xs.length + 1) by omega] at this

theorem video_near {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (c : Cand Rat)
    (a b : Option Rat) (x : Rat) :
    Approx u 5 (apply (product a b) x ⊠ (one ⊞ w.completion ⊠ completionOf w c))
      (Arith.mul (α := Rd fl) (apply (α := Rd fl) (product (α := Rd fl) a b) x)
        (Arith.add (α := Rd fl) one (Arith.mul (α := Rd fl) w.completion
          (completionOf (α := Rd fl) w (c.rounded fl)))))
      (mag (a.getD 0) * mag (b.getD 0) * mag x * (1 + mag w.completion * mag (completionOf w c))) := by
  have hc : Approx (fl := fl) u 0 (completionOf w c) (completionOf (α := Rd fl) w (c.rounded fl))
      (mag (completionOf w c)) := by
    show Near u 0 _ (completionOf (α := Rd fl) w (c.rounded fl)) _
    rw [rd_completion hf]
    exact Near.exact u _
  exact approx_mul (j := 2) (k := 2) hf (approx_pair hf _ _ _)
    (approx_add (k := 1) hf (approx_weaken hf (approx_one hf) (by omega))
      (approx_mul (j := 0) (k := 0) hf (approx_exact _) hc))

theorem terms_near {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (c : Cand Rat) :
    Aligned (fl := fl) u 5 ((weightedTerms w c).map (·.2))
      ((weightedTerms (α := Rd fl) w (c.rounded fl)).map (·.2)) (termMass w c) := by
    simp only [weightedTerms, List.map_cons, List.map_nil, termMass]
    refine .cons (approx_plain hf _ _) <| .cons (approx_term hf _ (approx_boost hf _ _ _)) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <|
      .cons (approx_term hf _ (approx_gate hf _ _)) <| .cons (approx_plain hf _ _) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <|
      .cons (approx_term hf _ (approx_boost hf _ _ _)) <| .cons (approx_plain hf _ _) <|
      .cons (approx_plain hf _ _) <| .cons (approx_term hf _ (approx_gate hf _ _)) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <| .cons ?_ <|
      .cons (approx_weaken hf (approx_pair hf _ _ _) (by omega)) <|
      .cons (approx_weaken hf (approx_pair hf _ _ _) (by omega)) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) <|
      .cons (approx_term hf _ (approx_gate hf _ _)) <| .cons (approx_plain hf _ _) <|
      .cons (approx_plain hf _ _) <| .cons (approx_plain hf _ _) .nil
    exact video_near hf w c _ _ _

theorem weighted_near {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (c : Cand Rat) :
    Near u 36 (weightedScore w c) (roundedWeighted fl w c) (mass w c) := by
  have start : Approx (fl := fl) u 5 (Arith.sumZero : Rat) (Arith.sumZero : Rd fl) 0 := by
    show Near u 5 (0 : Rat) (0 : Rat) 0
    exact Near.weaken hf.unit (Near.exact u 0) (by omega)
  have total := sum_near hf (terms_near hf w c) 5 (by omega) _ _ _ start
  have count : ((weightedTerms w c).map (·.2)).length = 31 := by
    simp only [weightedTerms, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
  rw [count] at total
  unfold roundedWeighted weightedScore mass sum
  exact total

/-- The computed additive score is within ((1+u)^36 - 1) times the total size
of its terms, for any rounding that meets the standard model. -/
theorem rounding_bound {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (c : Cand Rat) :
    mag (roundedWeighted fl w c - weightedScore w c) ≤ growth u 36 * mass w c := (weighted_near hf w c).1

/-- For binary64 the factor is below 4e-15. -/
theorem binary64_factor : growth (1 / 2 ^ 53) 36 < 0.000000000000004 := by
  unfold growth; decide +kernel

/-- If two exact scores are further apart than the two bounds, rounding cannot swap them. -/
theorem rounding_keeps_order {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (a b : Cand Rat)
    (h : weightedScore w a + growth u 36 * (mass w a + mass w b) < weightedScore w b) :
    roundedWeighted fl w a < roundedWeighted fl w b := by
  have ha := rounding_bound hf w a
  have hb := rounding_bound hf w b
  unfold mag at ha hb
  split at ha <;> split at hb <;> grind

/-- The branch in `offset_score` is taken correctly outside the same margin. -/
theorem rounding_keeps_sign {fl : Rat → Rat} {u : Rat} (hf : Rounds fl u) (w : Weights Rat) (c : Cand Rat)
    (h : growth u 36 * mass w c < mag (weightedScore w c)) :
    (roundedWeighted fl w c < 0 ↔ weightedScore w c < 0) := by
  have hc := rounding_bound hf w c
  unfold mag at hc h
  split at hc <;> split at h <;> constructor <;> grind

/-- Exact arithmetic is the special case of no rounding. -/
theorem rounds_exact : Rounds id 0 := ⟨by decide, rfl, fun x => by unfold mag; simp [Rat.sub_self]⟩

/-! ## Ranking.lean is the published additive case of this model -/

def toCand (c : ForYou.Context) (p : ForYou.Heads) (cache : Option Rat := none) (author : Nat := 0) : Cand Rat where
  phoenix_scores := {
    favorite_score := some p.favorite
    reply_score := some p.reply
    retweet_score := some p.retweet
    photo_expand_score := some p.photo_expand
    video_open_score := some p.video_open
    click_score := some p.click
    open_link_score := some p.open_link
    profile_click_score := some p.profile_click
    vqv_score := some p.vqv
    share_score := some p.share
    share_via_dm_score := some p.share_via_dm
    share_via_copy_link_score := some p.share_via_copy_link
    dwell_score := some p.dwell
    quote_score := some p.quote
    quoted_click_score := some p.quoted_click
    quoted_vqv_score := some p.quoted_vqv
    follow_author_score := some p.follow_author
    not_interested_score := some p.not_interested
    block_author_score := some p.block_author
    mute_author_score := some p.mute_author
    report_score := some p.report
    not_dwelled_score := some p.not_dwelled
    post_unexplored_score := some p.post_unexplored
    post_video_score := some p.post_video
    grok_analyze_score := some p.grok_analyze
    completion_score := some p.completion
    dwell_time := some p.dwell_time
    click_dwell_time := some p.click_dwell_time
    home_video_continuation_secs := some p.home_video_continuation_secs
    home_profile_visit_secs := some p.home_profile_visit_secs }
  author_id := author
  in_network := some c.follows
  is_reply := c.reply
  is_retweet := c.repost
  is_mutual_follow_author := c.follows && c.followsBack
  weighted_score := cache
  user_video_continuation_secs := some p.user_video_continuation_secs
  future_time_5m_centered_secs := some p.future_time_5m_centered_secs

theorem raw_agrees (c : ForYou.Context) (p : ForYou.Heads) (cache : Option Rat) (a : Nat) :
    weightedScore defaults (toCand c p cache a) = ForYou.raw c p := by
  have hr : replyWeightFor defaults (toCand c p cache a) = ForYou.replyWeight c := by
    rw [reply_boost]
    cases c
    rename_i x1 x2 x3 x4
    simp only [boostEligible, toCand, defaults, ForYou.replyWeight, ForYou.original]
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp [Rat.add_zero] <;> decide +kernel
  have hd : dwellWeightFor defaults (toCand c p cache a) = 0.05 := by
    rw [dwell_boost]
    simp only [defaults]
    split <;> decide +kernel
  have hu : unexploredWeight defaults (toCand c p cache a) = 0.02 := rfl
  rw [weighted_closed]
  simp only [hr, hd, hu]
  simp only [toCand, defaults, Option.getD_some, ForYou.raw, ForYou.interactions, ForYou.attention,
    ForYou.feedback, ForYou.other]
  simp only [Bool.false_eq_true, ite_false]
  grind

theorem base_agrees (m : Libm Rat) (c : ForYou.Context) (p : ForYou.Heads) (cache : Option Rat) (a : Nat) :
    baseWeighted m defaults (toCand c p cache a) = ForYou.base c p cache := by
  cases cache with
  | some s => rfl
  | none =>
    show fuseHeads m defaults (toCand c p none a) = _
    rw [fuse_additive _ _ _ rfl, raw_agrees, offset_default]
    rfl

theorem count_congr {β : Type} (xs : List β) (p p' q q' : β → Bool)
    (hp : ∀ x ∈ xs, p x = p' x) (hq : ∀ x ∈ xs, q x = q' x) :
    ((xs.takeWhile p).filter q).length = ((xs.takeWhile p').filter q').length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := hp x (by simp)
    have h2 := hq x (by simp)
    have h3 := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (fun y hy => hq y (List.mem_cons_of_mem _ hy))
    simp only [List.takeWhile_cons, ← h1]
    split
    · simp only [List.filter_cons, ← h2]
      split <;> simp [h3]
    · rfl

/-- `earlier` in Ranking.lean is `author_pool_counts`. -/
theorem earlier_agrees (pool : List ForYou.Post) (hn : (pool.map (·.id)).Nodup) (i : Nat)
    (hi : i < pool.length) :
    (authorPoolCounts (pool.map (·.author)) (pool.map ForYou.strength))[i]? =
      some (ForYou.earlier pool[i] pool) := by
  rw [pool_count _ _ (by simp) i (by simpa using hi)]
  congr 1
  let Z := pool.zipIdx.mergeSort fun a b => ForYou.before a.1 b.1
  have h1 : Z.map (·.1) = pool.mergeSort ForYou.before := by
    have := List.map_mergeSort (r := fun a b : ForYou.Post × Nat => ForYou.before a.1 b.1)
      (s := ForYou.before) (f := (·.1)) (l := pool.zipIdx) (by simp)
    rw [this, List.zipIdx_map_fst]
  have h2 : Z.map (Prod.map ForYou.strength id) = descOrder (pool.map ForYou.strength) := by
    unfold descOrder
    rw [List.zipIdx_map]
    apply List.map_mergeSort
    intro a _ b _
    simp only [ForYou.before, Prod.map, rat_lt, ge_iff_le]
    by_cases h : ForYou.strength a.1 < ForYou.strength b.1
    · simp [h, Rat.not_le.mpr h]
    · simp [h, Rat.not_lt.mp h]
  have mem (x : ForYou.Post × Nat) (hx : x ∈ Z) : pool[x.2]? = some x.1 := by
    have := (List.mergeSort_perm _ _).mem_iff.mp hx
    exact List.mk_mem_zipIdx_iff_getElem?.mp this
  have hz : (ForYou.earlier pool[i] pool) =
      ((Z.takeWhile (fun x => x.1.id != pool[i].id)).filter (fun x => x.1.author == pool[i].author)).length := by
    unfold ForYou.earlier
    rw [← h1, List.takeWhile_map, List.filter_map, List.length_map]
    rfl
  rw [hz, ← h2, List.takeWhile_map, List.filter_map, List.length_map]
  apply count_congr
  · intro x hx
    have hm := mem x hx
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hm
    simp only [Function.comp, Prod.map, id]
    by_cases h : x.2 = i
    · subst h; simp [← he]
    · have : x.1.id ≠ pool[i].id := by
        intro k
        apply h
        exact (hn.getElem_inj (i := x.2) (j := i) (hi := by simpa using hl) (hj := by simpa using hi)).mp
          (by simp [he, k])
      exact (bne_iff_ne.mpr h).trans (bne_iff_ne.mpr this).symm
  · intro x hx
    have := mem x hx
    simp only [Function.comp, Prod.map, id, List.getElem?_map, this, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]

/-- For any pool with distinct post ids, X's published value model in exact
arithmetic returns `value` from Ranking.lean for every post. The lift is the
`adjust_base_scores` argument, supplied per post as in Ranking.lean. -/
theorem value_agrees (m : Libm Rat) (hm : IntPow m) (pool : List ForYou.Post)
    (hn : (pool.map (·.id)).Nodup) :
    let inputs := pool.map fun p => toCand p.ctx p.heads p.cache p.author
    let lifts := fun s : List Rat => List.zipWith ForYou.lift s (pool.map (·.target))
    (valueScoresWith m defaults { effective_oon_weight := 0.75 } inputs lifts).scores =
      pool.map (ForYou.value pool) := by
  intro inputs lifts
  have hw : inputs.map (baseWeighted m defaults) = pool.map fun p => ForYou.base p.ctx p.heads p.cache := by
    simp only [inputs, List.map_map]
    apply List.map_congr_left
    intro p _
    exact base_agrees m _ _ _ _
  have hb : List.zipWith (fun s (c : Cand Rat) => addBonus s c.author_exploration_bonus defaults)
      (pool.map fun p => ForYou.base p.ctx p.heads p.cache) inputs = pool.map fun p => ForYou.base p.ctx p.heads p.cache := by
    simp only [inputs, List.zipWith_map, List.zipWith_self]
    apply List.map_congr_left
    intro p _
    simp [addBonus, toCand]
  have hl : lifts (pool.map fun p => ForYou.base p.ctx p.heads p.cache) = pool.map ForYou.strength := by
    simp only [lifts, List.zipWith_map, List.zipWith_self]
    rfl
  have ha : inputs.map (·.author_id) = pool.map (·.author) := by simp [inputs, toCand]
  have pre : defaults.multiplier_pre_offset = false := rfl
  have on : defaults.enable_author_diversity = true := rfl
  simp only [valueScoresWith, pre, Bool.false_eq_true, ite_false, hw, hb, hl, multipliers, on, ite_true, ha]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < pool.length
  · have hc := earlier_agrees pool hn i hi
    simp only [zip3, List.getElem?_zipWith, List.zip, List.getElem?_map, hc,
      inputs, List.getElem?_eq_getElem hi, Option.map_some]
    congr 1
    have cls (c : Cand Rat) (s : Rat) :
        classFactorScore defaults { effective_oon_weight := 0.75 } c s = none := by
      unfold classFactorScore
      cases c.in_network with
      | none => simp
      | some b => cases b <;> simp
    simp only [postOffset, cls, Multiplier.app, ForYou.value, ForYou.adjusted, rat_mul]
    congr 1
    · congr 1
      rw [diversity_closed m hm]
      rfl
    · simp only [oonApplies, toCand, ForYou.network, defaults]
      generalize pool[i].ctx = k
      cases k
      rename_i x1 x2 x3 x4
      cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp
  · have hi' : pool.length ≤ i := by omega
    simp [zip3, inputs, hi']
    omega

/-! ## Local fallback against the service -/

/-- What the home-mixer sum leaves out at the published weights, for any post. -/
theorem local_gap (c : Post' Rat) (z : Rat) (s : Rat) (l : Option Nat) :
    let remote := { candInput defaults false (toRank false s l c) with future_time_5m_centered_secs := some z }
    let near := localInput (localWeights defaults "weighted" 0 0 0) false c
    weightedScore defaults remote - weightedScore (localWeights defaults "weighted" 0 0 0) near =
      0.005 * (c.phoenix_scores.video_open_score.getD 0 * c.phoenix_scores.home_video_continuation_secs.getD 0) +
      0.01 * (c.phoenix_scores.profile_click_score.getD 0 * c.phoenix_scores.home_profile_visit_secs.getD 0) +
      0.000225 * z +
      (if c.in_network = some true then 0 else 0.02 * c.phoenix_scores.post_unexplored_score.getD 0) := by
  intro remote near
  have h1 : replyWeightFor (localWeights defaults "weighted" 0 0 0) near = replyWeightFor defaults remote := rfl
  have h2 : dwellWeightFor (localWeights defaults "weighted" 0 0 0) near = dwellWeightFor defaults remote := rfl
  have h3 : unexploredWeight defaults remote = 0.02 := rfl
  have h4 : unexploredWeight (localWeights defaults "weighted" 0 0 0) near =
      if c.in_network = some true then 0.02 else 0 := by
    simp only [unexploredWeight, near, localInput]
    simp only [localWeights, setMultiplicative, defaults, Bool.false_or, beq_iff_eq, rat_zero]
  rw [weighted_closed, weighted_closed]
  simp only [h1, h2, h3, h4]
  simp only [remote, near, candInput, toRank, localInput, localWeights, setMultiplicative, defaults,
    Option.getD_some, Option.getD_none, rat_zero]
  split <;> simp <;> grind

/-- When only one of two equal out-of-network posts comes back, the missing
one keeps its undiscounted local score and wins. -/
theorem missing_candidate_wins (x : Rat) (hx : 0 < x) :
    let locals : List (Served Rat) := [⟨1, x, some x⟩, ⟨2, x, some x⟩]
    let out := finish (some [⟨1, x * 1 * 0.75, some x⟩]) locals
    out.map (·.score) = [x * 1 * 0.75, x] ∧ x * 1 * 0.75 < x := by
  constructor
  · rfl
  · grind

/-- After an RPC error the order can differ from the service's order, because
the discovery discount is not applied locally. -/
theorem rpc_error_reorders (outside inside : Rat) (h : inside < outside) (h' : 3 * outside < 4 * inside) :
    let posts : List (Served Rat) := [⟨1, outside, none⟩, ⟨2, inside, none⟩]
    (finish none posts).map (·.score) = [outside, inside] ∧
    (Multiplier.mk 1 0.75).app outside < (Multiplier.mk 1 1).app inside ∧ inside < outside := by
  refine ⟨rfl, ?_, h⟩
  simp only [Multiplier.app, rat_mul]
  grind

/-- A repeated id is consumed once. The second copy keeps its local score. -/
theorem duplicate_id_split (x y s : Rat) :
    (finish (some [⟨7, s, none⟩]) [⟨7, x, some x⟩, ⟨7, y, some y⟩]).map (·.score) = [s, y] := rfl

/-! ## The hypotheses are satisfiable

A libm stand-in on the rationals that meets every hypothesis used above, so
none of the theorems about `Libm` holds vacuously. -/

def standIn : Libm Rat where
  pow b e := b ^ (e.num / e.den)
  exp x := if x < 0 then 1 / (1 - x) else 1 + x
  ln x := x
  sqrt x := x

theorem hypotheses_satisfiable :
    IntPow standIn ∧ PosPow standIn ∧ (∀ x, 0 < standIn.exp x) ∧
    (∀ x y, x < y → standIn.exp x < standIn.exp y) ∧
    (∀ x y, 0 < x → x < y → standIn.ln x < standIn.ln y) ∧
    (∀ a b, 0 < a → a < b → standIn.pow b (-1) < standIn.pow a (-1)) := by
  have inv {a b : Rat} (ha : 0 < a) (h : a < b) : 1 / b < 1 / a := by
    have hb : 0 < b := by grind
    have h1 := div_lt h (Rat.mul_pos ha hb)
    have e1 : a / (a * b) = 1 / b := by grind
    have e2 : b / (a * b) = 1 / a := by grind
    rwa [e1, e2] at h1
  refine ⟨?_, ?_, ?_, ?_, fun x y _ h => h, ?_⟩
  · intro x k
    simp only [standIn, Rat.num_intCast, Rat.den_intCast, Int.natCast_one, Int.ediv_one, Rat.zpow_natCast]
  · intro b e hb
    exact Rat.zpow_pos hb
  · intro x
    simp only [standIn]
    split
    · exact div_pos (by decide) (by grind)
    · grind
  · intro x y h
    simp only [standIn]
    split <;> split
    · exact inv (by grind) (by grind)
    · have := inv (show (0 : Rat) < 1 by decide) (show 1 < 1 - x by grind)
      grind
    · grind
    · grind
  · intro a b ha h
    have := inv ha h
    simpa [standIn, Rat.div_def, Rat.one_mul, Rat.zpow_neg] using this

/-! ## Whole-pool inputs and the published configuration -/

/-- The centered values of the posts that have the head add up to zero. -/
theorem centered_sum_zero (cs : List (Cand Rat)) (mean : Rat) (h : futureMean cs = some mean) :
    ((cs.filterMap futureSecs).map (· - mean)).foldl (· + ·) 0 = 0 := by
  have fold (xs : List Rat) (a : Rat) (n : Nat) :
      xs.foldl (fun (a : Rat × Nat) x => (a.1 + x, a.2 + 1)) (a, n) = (xs.foldl (· + ·) a, n + xs.length) := by
    induction xs generalizing a n with
    | nil => simp
    | cons y ys ih => simp [ih]; omega
  have lin (xs : List Rat) (a b : Rat) (n : Int) :
      (xs.map (· - mean)).foldl (· + ·) (a - (n : Rat) * mean) =
        xs.foldl (· + ·) a - ((n + xs.length : Int) : Rat) * mean := by
    induction xs generalizing a n with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      have e : a - (n : Rat) * mean + (y - mean) = a + y - ((n + 1 : Int) : Rat) * mean := by
        rw [Rat.intCast_add]; grind
      rw [e, ih]
      have : n + 1 + (ys.length : Int) = n + ((ys.length + 1 : Nat) : Int) := by omega
      rw [this]
  simp only [futureMean, rat_add, rat_zero, fold, Nat.zero_add] at h
  split at h
  · rename_i hp
    simp only [rat_div, rat_int, Option.some.injEq] at h
    have hn : (((cs.filterMap futureSecs).length : Int) : Rat) ≠ 0 := by
      have : ((cs.filterMap futureSecs).length : Int) ≠ 0 := by omega
      simpa [Rat.intCast_eq_zero_iff] using this
    have l := lin (cs.filterMap futureSecs) 0 0 0
    have z : (0 : Rat) - ((0 : Int) : Rat) * mean = 0 := by
      rw [show ((0 : Int) : Rat) = 0 from rfl]; grind
    rw [z, Int.zero_add] at l
    rw [l]
    have := div_mul_self (a := (cs.filterMap futureSecs).foldl (· + ·) 0) hn
    rw [h] at this
    grind
  · cases h

/-- The viewer's continuation time is an average: with nonnegative open
probabilities it lies between any bounds on the candidates' seconds. -/
theorem user_secs_range (cs : List (Cand Rat)) (lo hi r : Rat) (h : userSecs cs = some r)
    (ho : ∀ c ∈ cs, ∀ o, c.phoenix_scores.video_open_score = some o → 0 ≤ o)
    (hs : ∀ c ∈ cs, ∀ k, c.phoenix_scores.home_video_continuation_secs = some k → lo ≤ k ∧ k ≤ hi) :
    lo ≤ r ∧ r ≤ hi := by
  have fold (ps : List (Rat × Rat)) (hp : ∀ p ∈ ps, 0 ≤ p.1 ∧ lo ≤ p.2 ∧ p.2 ≤ hi) (a b : Rat)
      (hab : lo * b ≤ a ∧ a ≤ hi * b) :
      let q := ps.foldl (fun (a : Rat × Rat) p => (a.1 + p.1 * p.2, a.2 + p.1)) (a, b)
      lo * q.2 ≤ q.1 ∧ q.1 ≤ hi * q.2 := by
    induction ps generalizing a b with
    | nil => exact hab
    | cons p ps ih =>
      have ⟨h0, h1, h2⟩ := hp p (by simp)
      have := mul_le_left h1 h0
      have := mul_le_left h2 h0
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ _ (by constructor <;> grind)
  simp only [userSecs, rat_add, rat_mul, rat_zero, rat_lt, rat_div] at h
  generalize hps : cs.filterMap _ = ps at h
  have mem : ∀ p ∈ ps, 0 ≤ p.1 ∧ lo ≤ p.2 ∧ p.2 ≤ hi := by
    subst hps
    intro p hp
    obtain ⟨c, hc, hm⟩ := List.mem_filterMap.mp hp
    split at hm
    · rename_i o k h1 h2
      cases hm
      exact ⟨ho c hc o h1, hs c hc k h2⟩
    · cases hm
  have range := fold ps mem 0 0 (by rw [Rat.mul_zero, Rat.mul_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩)
  generalize ps.foldl _ _ = q at h range
  split at h
  · rename_i hp
    have hp := of_decide_eq_true hp
    cases h
    have a := div_le range.1 hp
    have b := div_le range.2 hp
    have e (x : Rat) : x * q.2 / q.2 = x := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rw [e] at a b
    exact ⟨a, b⟩
  · cases h

/-- Independence of irrelevant posts fails. Posts `a` and `b` never change, yet
a third post's predicted session time decides which of them is first. -/
theorem third_post_flips_order :
    let a : Cand Rat := {
      author_id := 1
      in_network := some true
      phoenix_scores := { retweet_score := some 0.5, home_future_time_5m_secs := some 0 } }
    let b : Cand Rat := {
      author_id := 2
      in_network := some false
      phoenix_scores := { retweet_score := some 0.66, home_future_time_5m_secs := some 0 } }
    let third (secs : Rat) : Cand Rat := {
      author_id := 3
      in_network := some true
      phoenix_scores := { home_future_time_5m_secs := some secs } }
    let final (secs : Rat) := (setFutureCentered [a, b, third secs]).map fun c =>
      (Multiplier.mk 1 (if oonApplies defaults c then 0.75 else 1)).app (offsetScore (weightedScore defaults c) defaults)
    ((final 0)[1]?.getD 0 < (final 0)[0]?.getD 0) ∧ ((final 300)[0]?.getD 0 < (final 300)[1]?.getD 0) := by
  decide +kernel

def headList (s : Scores Rat) : List Rat :=
  [s.favorite_score.getD 0, s.reply_score.getD 0, s.retweet_score.getD 0, s.photo_expand_score.getD 0,
   s.video_open_score.getD 0, s.click_score.getD 0, s.open_link_score.getD 0, s.profile_click_score.getD 0,
   s.vqv_score.getD 0, s.share_score.getD 0, s.share_via_dm_score.getD 0, s.share_via_copy_link_score.getD 0,
   s.dwell_score.getD 0, s.quote_score.getD 0, s.quoted_click_score.getD 0, s.quoted_vqv_score.getD 0,
   s.dwell_time.getD 0, s.click_dwell_time.getD 0, s.home_video_continuation_secs.getD 0,
   s.home_profile_visit_secs.getD 0, s.follow_author_score.getD 0, s.post_unexplored_score.getD 0,
   s.post_video_score.getD 0, s.grok_analyze_score.getD 0]

def negativeList (s : Scores Rat) : List Rat :=
  [s.not_interested_score.getD 0, s.block_author_score.getD 0, s.mute_author_score.getD 0,
   s.report_score.getD 0, s.not_dwelled_score.getD 0]

/-- With the published weights, predictions in range and a centered term that
is not negative, no post gets a negative score. `default_negative_reachable`
shows the last condition is needed. -/
theorem default_score_nonneg (c : Cand Rat) (hp : ∀ x ∈ headList c.phoenix_scores, 0 ≤ x)
    (hn : ∀ x ∈ negativeList c.phoenix_scores, x ≤ 1)
    (hz : 0 ≤ c.future_time_5m_centered_secs.getD 0) :
    0 ≤ offsetScore (weightedScore defaults c) defaults := by
  rw [offset_nonneg_iff defaults defaults_healthy (by rw [default_sums.1]; decide +kernel), default_sums.1]
  simp only [headList, List.forall_mem_cons] at hp
  simp only [negativeList, List.forall_mem_cons] at hn
  have hr : 5 ≤ replyWeightFor defaults c := by
    rw [reply_boost]; simp only [defaults]; split <;> decide +kernel
  have hd : dwellWeightFor defaults c = 0.05 := by
    rw [dwell_boost]; simp only [defaults]; split <;> decide +kernel
  have hu : unexploredWeight defaults c = 0.02 := rfl
  rw [weighted_closed]
  simp only [hd, hu]
  have reply := Rat.mul_nonneg hp.2.1 (show 0 ≤ replyWeightFor defaults c by grind)
  have video := Rat.mul_nonneg hp.2.2.2.2.1 (show 0 ≤ c.phoenix_scores.home_video_continuation_secs.getD 0 by grind)
  have visit := Rat.mul_nonneg (show 0 ≤ c.phoenix_scores.profile_click_score.getD 0 by grind)
    (show 0 ≤ c.phoenix_scores.home_profile_visit_secs.getD 0 by grind)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21,
    p22, p23, p24, -⟩ := hp
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := hn
  generalize c.phoenix_scores.reply_score.getD 0 * replyWeightFor defaults c = r at reply ⊢
  clear hr
  simp only [defaults, ite_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.mul_one]
  generalize c.phoenix_scores.video_open_score.getD 0 * c.phoenix_scores.home_video_continuation_secs.getD 0 = v at video ⊢
  generalize c.phoenix_scores.profile_click_score.getD 0 * c.phoenix_scores.home_profile_visit_secs.getD 0 = u at visit ⊢
  clear hd hu p2 p5 p8 p9 p16 p19 p20 p24
  have a : -61.8 + -31.2 + -58.8 + -234 + -0.02 = (-385.82 : Rat) := by decide +kernel
  grind

/-- The published class factors are all -1, which means "not configured". The
scoring context then carries only the out-of-network weight. -/
theorem default_context (viewer : Nat) (now : Int) (following : Nat) (e : Rat) :
    scoringContext { topic_oon := e, new_user_age_secs := 0, new_user_oon := e, oon := 0.75
                     oon_engagement := -1, oon_dwell := -1, in_engagement := -1, in_dwell := -1 }
      false viewer now following = { effective_oon_weight := 0.75 } := by
  have h : ¬ (0 : Rat) ≤ -1 := by decide +kernel
  unfold scoringContext
  rw [new_user_default_off _ rfl]
  simp [classFactors, h]

end ForYou.Scoring
