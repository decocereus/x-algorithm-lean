import Bridge.ValueTypes

/-! The value model, run from source. -/
namespace Bridge
open Src
variable {F : Type}

/-- `apply`: a missing prediction counts as `0.0`. -/
def term (fm : FloatModel F) (score : Option F) (weight : F) : F :=
  fm.mul (score.getD (fm.lit 0 1)) weight

def applyFn (fm : FloatModel F) := callFn { fm } "Self" applyHead
@[rust] theorem apply_eq (fm : FloatModel F) (x : Option F) (w : F) (s : Env F) :
    applyFn fm [.val (optV .flt x), .val (.flt w)] s = .ok (.flt (term fm x w)) s := by
  simp [applyFn, rust, applyHead, term]
  cases x <;> simp [rust]

def prod (fm : FloatModel F) (a b : Option F) : Option F :=
  match a, b with
  | .some a, .some b => .some (fm.mul a b)
  | _, _ => .none

def productFn (fm : FloatModel F) := callFn { fm } "Self" productHead
@[rust] theorem product_eq (fm : FloatModel F) (x y : Option F) (s : Env F) :
    productFn fm [.val (optV .flt x), .val (optV .flt y)] s =
      .ok (optV .flt (prod fm x y)) s := by
  simp [productFn, rust, productHead, prod]
  cases x <;> cases y <;> simp [rust]

/-! ### Weights and offsets -/

def boostFn (fm : FloatModel F) := callFn { fm } "Self" boostEligible
@[rust] theorem boost_eq (fm : FloatModel F) (c : Inputs F) (s : Env F) :
    boostFn fm [.val c.enc] s =
      .ok (.bool (!c.is_reply && !c.is_retweet && c.is_mutual_follow_author)) s := by
  simp [boostFn, rust, boostEligible]
  cases c.is_reply <;> cases c.is_retweet <;> simp [rust, boolV]

/-- `reply_weight_for` and `dwell_weight_for`: a boost for original posts by a
mutual follow, skipped when the boost is zero. -/
def boosted (fm : FloatModel F) (c : Inputs F) (base boost : F) : F :=
  if (!fm.eq boost (fm.lit 0 1) && (!c.is_reply && !c.is_retweet && c.is_mutual_follow_author))
  then fm.add base boost else base

def replyWeight (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  boosted fm c w.reply w.bidirectional_follow_reply_weight_boost
def dwellWeight (fm : FloatModel F) (w : Weights F) (c : Inputs F) : F :=
  boosted fm c w.dwell w.bidirectional_follow_dwell_weight_boost

def boostCtx (fm : FloatModel F) : Ctx F :=
  { fm, meths := [("bidirectional_boost_eligible", false, boostFn fm)] }
def replyWeightFn (fm : FloatModel F) := callFn (boostCtx fm) "Self" replyWeightFor
def dwellWeightFn (fm : FloatModel F) := callFn (boostCtx fm) "Self" dwellWeightFor

@[rust] theorem replyWeight_eq (fm : FloatModel F) (w : Weights F) (c : Inputs F) (s : Env F) :
    replyWeightFn fm [.val w.enc, .val c.enc] s = .ok (.flt (replyWeight fm w c)) s := by
  simp [replyWeightFn, boostCtx, rust, replyWeightFor, replyWeight, boosted]
  cases h : fm.eq w.bidirectional_follow_reply_weight_boost (fm.lit 0 1) <;>
  cases h1 : c.is_reply <;> cases h2 : c.is_retweet <;>
  cases h3 : c.is_mutual_follow_author <;> simp [rust]
@[rust] theorem dwellWeight_eq (fm : FloatModel F) (w : Weights F) (c : Inputs F) (s : Env F) :
    dwellWeightFn fm [.val w.enc, .val c.enc] s = .ok (.flt (dwellWeight fm w c)) s := by
  simp [dwellWeightFn, boostCtx, rust, dwellWeightFor, dwellWeight, boosted]
  cases h : fm.eq w.bidirectional_follow_dwell_weight_boost (fm.lit 0 1) <;>
  cases h1 : c.is_reply <;> cases h2 : c.is_retweet <;>
  cases h3 : c.is_mutual_follow_author <;> simp [rust]

/-- Left-to-right sums, as written in the source. -/
def positive (fm : FloatModel F) (w : Weights F) : F :=
  [w.reply, w.retweet, w.photo_expand, w.video_open, w.click, w.open_link,
   w.profile_click, w.vqv, w.share, w.share_via_dm, w.share_via_copy_link, w.dwell,
   w.quote, w.quoted_click, w.quoted_vqv, w.follow_author, w.post_unexplored, w.post_video, w.grok_analyze].foldl fm.add w.favorite
def multNegative (fm : FloatModel F) (w : Weights F) : F :=
  fm.neg ([w.block_author, w.mute_author, w.report].foldl fm.add w.not_interested)
def negative (fm : FloatModel F) (w : Weights F) : F :=
  fm.neg ([w.block_author, w.mute_author, w.report, w.not_dwelled].foldl fm.add
    w.not_interested)
def offNegative (fm : FloatModel F) (w : Weights F) : F :=
  if w.multiplicative then multNegative fm w else negative fm w
def offTotal (fm : FloatModel F) (w : Weights F) : F :=
  if w.multiplicative then fm.add (fm.add (positive fm w) w.engage_bias) (multNegative fm w)
  else fm.add (positive fm w) (negative fm w)

def positiveFn (fm : FloatModel F) := callFn { fm } "Self" positiveSum
def negativeFn (fm : FloatModel F) := callFn { fm } "Self" negativeSum
def multNegativeFn (fm : FloatModel F) := callFn { fm } "Self" multNegativeSum
def sumCtx (fm : FloatModel F) : Ctx F :=
  { fm, meths := [("positive_sum", false, positiveFn fm), ("negative_sum", false, negativeFn fm),
      ("multiplicative_negative_sum", false, multNegativeFn fm)] }
def totalFn (fm : FloatModel F) := callFn (sumCtx fm) "Self" totalSum
def multTotalFn (fm : FloatModel F) := callFn (sumCtx fm) "Self" multTotalSum
def offNegativeFn (fm : FloatModel F) := callFn (sumCtx fm) "Self" offsetNegativeSum
def offTotalFn (fm : FloatModel F) := callFn
  { fm, meths := [("total_sum", false, totalFn fm),
      ("multiplicative_total_sum", false, multTotalFn fm)] } "Self" offsetTotalSum

section
variable (fm : FloatModel F) (w : Weights F) (s : Env F)
@[rust] theorem positive_eq :
    positiveFn fm [.val w.enc] s = .ok (.flt (positive fm w)) s := by
  simp [positiveFn, rust, positiveSum, positive]
@[rust] theorem negative_eq :
    negativeFn fm [.val w.enc] s = .ok (.flt (negative fm w)) s := by
  simp [negativeFn, rust, negativeSum, negative]
@[rust] theorem multNegative_eq :
    multNegativeFn fm [.val w.enc] s = .ok (.flt (multNegative fm w)) s := by
  simp [multNegativeFn, rust, multNegativeSum, multNegative]
@[rust] theorem total_eq :
    totalFn fm [.val w.enc] s = .ok (.flt (fm.add (positive fm w) (negative fm w))) s := by
  simp [totalFn, sumCtx, rust, totalSum]
@[rust] theorem multTotal_eq : multTotalFn fm [.val w.enc] s =
    .ok (.flt (fm.add (fm.add (positive fm w) w.engage_bias) (multNegative fm w))) s := by
  simp [multTotalFn, sumCtx, rust, multTotalSum]
@[rust] theorem offNegative_eq :
    offNegativeFn fm [.val w.enc] s = .ok (.flt (offNegative fm w)) s := by
  simp [offNegativeFn, sumCtx, rust, offsetNegativeSum, offNegative]
@[rust] theorem offTotal_eq :
    offTotalFn fm [.val w.enc] s = .ok (.flt (offTotal fm w)) s := by
  simp [offTotalFn, rust, offsetTotalSum, offTotal]
end

/-- Evaluate a `const` item. -/
def constV (fm : FloatModel F) : Rs → Option (Val F)
  | .const _ t e => match eval { fm } e [] with
    | .ok v _ => .some (coerce t v)
    | _ => .none
  | _ => .none

def vmConsts (fm : FloatModel F) : List (String × Val F) :=
  [("NEGATIVE_SCORES_OFFSET", .flt (fm.lit 1 3)),
   ("MIN_NOT_DWELLED_POWER_OFFSET", .flt (fm.lit 1 2)),
   ("MIN_SKIP_BASE", .flt (fm.lit 1 6)),
   ("VALUE_MODEL_MULTIPLICATIVE", .str "multiplicative")]

/-- The constants above are the parsed ones. -/
theorem vmConsts_source (fm : FloatModel F) :
    [constV fm negativeScoresOffset, constV fm minNotDwelledOffset, constV fm minSkipBase,
      constV fm vmMultiplicative] = (vmConsts fm).map fun c => .some c.2 := by
  simp [constV, rust, negativeScoresOffset, minNotDwelledOffset, minSkipBase,
    vmMultiplicative, vmConsts]

/-- `offset_score`. -/
def offsetSpec (fm : FloatModel F) (w : Weights F) (x : F) : F :=
  if fm.eq (offTotal fm w) (fm.lit 0 1) then fm.max x (fm.lit 0 1)
  else if fm.lt x (fm.lit 0 1) then
    fm.mul (fm.div (fm.add x (offNegative fm w)) (offTotal fm w)) (fm.lit 1 3)
  else fm.add x (fm.lit 1 3)

/-- `unoffset_score`. -/
def unoffsetSpec (fm : FloatModel F) (w : Weights F) (x : F) : F :=
  if fm.eq (offTotal fm w) (fm.lit 0 1) then x
  else if fm.lt x (fm.lit 1 3) then
    fm.sub (fm.mul (fm.div x (fm.lit 1 3)) (offTotal fm w)) (offNegative fm w)
  else fm.sub x (fm.lit 1 3)

def offCtx (fm : FloatModel F) : Ctx F :=
  { fm, consts := vmConsts fm
    meths := [("offset_total_sum", false, offTotalFn fm),
      ("offset_negative_sum", false, offNegativeFn fm)] }
def offsetFn (fm : FloatModel F) := callFn (offCtx fm) "Self" offsetScore
def unoffsetFn (fm : FloatModel F) := callFn (offCtx fm) "Self" unoffsetScore

@[rust] theorem offset_eq (fm : FloatModel F) (w : Weights F) (x : F) (s : Env F) :
    offsetFn fm [.val (.flt x), .val w.enc] s = .ok (.flt (offsetSpec fm w x)) s := by
  simp [offsetFn, offCtx, rust, offsetScore, vmConsts, offsetSpec]
@[rust] theorem unoffset_eq (fm : FloatModel F) (w : Weights F) (x : F) (s : Env F) :
    unoffsetFn fm [.val (.flt x), .val w.enc] s = .ok (.flt (unoffsetSpec fm w x)) s := by
  simp [unoffsetFn, offCtx, rust, unoffsetScore, vmConsts, unoffsetSpec]

end Bridge
