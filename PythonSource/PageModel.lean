/-!
Scalar model of `page_serve_weighted_score` (phoenix/xrex/models/page_rl.py): the score of one post on
a page, from its predicted probabilities, the weights in force for the request, and the request's
options. PythonSource/Page.lean proves that the source computes this for every row and column.
-/
namespace PythonBridge.Page

/-- Weights in force for one request, after its overrides. -/
structure Weights where
  favorite : Rat
  reply : Rat
  retweet : Rat
  click : Rat
  profileClick : Rat
  vqv : Rat
  share : Rat
  shareDm : Rat
  shareLink : Rat
  quot : Rat
  completion : Rat
  dwell : Rat
  notInterested : Rat
  report : Rat
  notDwelled : Rat
  /-- Shortest video, in milliseconds, that earns the quality-view term. -/
  minVideo : Rat

/-- Predictions for one post: probabilities, predicted dwell time and video length. -/
structure Post where
  favorite : Rat
  reply : Rat
  retweet : Rat
  click : Rat
  profileClick : Rat
  vqv : Rat
  share : Rat
  shareDm : Rat
  shareLink : Rat
  quot : Rat
  completed : Rat
  notInterested : Rat
  report : Rat
  notDwelled : Rat
  dwell : Rat
  duration : Rat

/-- Options of one request. A missing option has the default given here. -/
structure Options where
  exponent : Rat := 0
  offset : Rat := 0
  bias : Rat := 0
  multiplicative : Rat := 0
  watch : Rat := 0
  cap : Rat := 60
  linear : Rat := 0

/-- `x ** y` for positive `x`. `rpow` covers exponents that are not natural numbers. -/
def power (rpow : Rat → Rat → Rat) (x y : Rat) : Rat :=
  if y.den = 1 ∧ 0 ≤ y.num then x ^ y.num.toNat else rpow x y

section
variable (rpow : Rat → Rat → Rat) (w : Weights) (p : Post) (o : Options)

def vqvTerm : Rat := (if w.minVideo < p.duration then w.vqv else 0) * p.vqv
def engage : Rat :=
  w.favorite * p.favorite + w.reply * p.reply + w.retweet * p.retweet + w.click * p.click
    + w.profileClick * p.profileClick + w.share * p.share + w.shareDm * p.shareDm + w.shareLink * p.shareLink
    + w.quot * p.quot + (if 30000 < p.duration then w.completion else 0) * p.completed
    + w.notInterested * p.notInterested + w.report * p.report
def rawAdd : Rat := engage w p + vqvTerm w p + w.dwell * p.dwell + w.notDwelled * p.notDwelled

def useMult : Bool := decide (1/2 < o.multiplicative)
/-- Discount for posts that are likely to be skipped. -/
def skip : Rat :=
  if useMult o && decide (0 < o.linear) then 1 - o.linear * p.notDwelled
  else if o.exponent = 0 then 1
  else power rpow (max (p.notDwelled + max o.offset (1/100)) (1/1000000)) o.exponent
def cap : Rat := if 0 < o.cap then o.cap else 60
def watchTerm : Rat :=
  if 0 < o.watch then
    (if w.minVideo < p.duration then o.watch * p.vqv * min (p.duration / 1000) (cap o) else 0)
  else vqvTerm w p
def time : Rat := 1 + max (w.dwell * p.dwell) 0 + max (watchTerm w p o) 0
def rawMul : Rat :=
  if 0 ≤ engage w p + o.bias then skip rpow p o * (engage w p + o.bias) * time w p o else engage w p + o.bias
def raw : Rat := if useMult o then rawMul rpow w p o else rawAdd w p

def addPositive : Rat :=
  w.favorite + w.reply + w.retweet + w.click + w.profileClick + w.vqv + w.share + w.shareDm + w.shareLink
    + w.quot + w.completion + max w.notDwelled 0
def negativeSum : Rat :=
  if useMult o then -(w.notInterested + w.report) else -(w.notInterested + w.report + min w.notDwelled 0)
def positiveSum : Rat :=
  if useMult o then addPositive w - max w.notDwelled 0 - w.vqv + o.bias else addPositive w

/-- The last step. Negative raw scores are squeezed below the offset, others are shifted up by it. -/
def squash (offset negative total raw : Rat) : Rat :=
  if total = 0 then max raw 0
  else if raw < 0 then (raw + negative) / total * offset else raw + offset
def score (offset : Rat) : Rat :=
  squash offset (negativeSum w o) (positiveSum w o + negativeSum w o) (raw rpow w p o)
end
end PythonBridge.Page
