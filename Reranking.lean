import Std

/-!
Reranking after the value model, xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122.

Covers vm-ranker/dpp.rs, vm-ranker/scoring/{mod,dpp_model,content_dedup,
negativity_demotion,critic,debias}.rs, the home-mixer scorers
author_cold_start, immersive_video_scorer, phoenix_scorer,
phoenix_scores_ranking_scorer, page_decode_rerank_scorer,
page_rl_exploration_scorer and vm_ranker with its request and labels, and the
cut that top_k_score_selector makes afterwards.

Each program is written once over an abstract machine arithmetic `Num`.
`Float` runs it, so checks/Reranking.py can compare it with the pinned Rust.
A theorem stated for every `Num α` uses no arithmetic law. It therefore holds
for f64 rounding, NaN and infinities too. Theorems marked "exact" use `ex F`, the
arithmetic of an ordered field, with the needed facts about exp, ln and sqrt as
hypotheses. See notes/Reranking.md for scope and limits.
-/
namespace ForYou.Rerank
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Machine arithmetic -/

class Num (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  lt : α → α → Bool          -- IEEE `<`, false on NaN
  le : α → α → Bool          -- IEEE `<=`, false on NaN
  tle : α → α → Bool         -- `total_cmp(..).is_le()`
  sqrt : α → α
  exp : α → α
  ln : α → α
  pow : α → α → α
  mul32 : α → α → α          -- f32 product, widened
  add32 : α → α → α
  sqrt32 : α → α
  nan : α → Bool
  finite : α → Bool
  negInf : α
  lit : Nat → Nat → α        -- `lit m e` is the decimal m · 10^(-e)
  ofInt : Int → α            -- `as f64`
  toNat : α → Nat            -- `as usize`: truncate, saturate below at zero

local infixl:65 " +. " => Num.add
local infixl:65 " -. " => Num.sub
local infixl:70 " *. " => Num.mul
local infixl:70 " /. " => Num.div

-- f64::total_cmp compares the bits as a sign-magnitude integer.
def totalKey (x : Float) : Int :=
  let b := x.toBits.toNat
  if b < 2^63 then b else 2^63 - 1 - (b : Int)

instance : Num Float where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  lt a b := a < b
  le a b := a ≤ b
  tle a b := totalKey a ≤ totalKey b
  sqrt := Float.sqrt
  exp := Float.exp
  ln := Float.log
  pow := Float.pow
  mul32 a b := (a.toFloat32 * b.toFloat32).toFloat
  add32 a b := (a.toFloat32 + b.toFloat32).toFloat
  sqrt32 a := a.toFloat32.sqrt.toFloat
  nan := Float.isNaN
  finite := Float.isFinite
  negInf := -1.0 / 0.0
  lit m e := Float.ofScientific m true e
  ofInt := Float.ofInt
  toNat x := x.toUInt64.toNat

section Programs
variable {α : Type} [Num α]

def zero : α := Num.lit 0 0
def one : α := Num.lit 1 0
def two : α := Num.lit 2 0
def eps : α := Num.lit 1 6

-- f64::max and f64::min return the other operand when one is NaN.
def fmax (a b : α) : α := if Num.nan a then b else if Num.lt a b then b else a
def fmin (a b : α) : α := if Num.nan a then b else if Num.lt b a then b else a
def clamp (x lo hi : α) : α := if Num.lt x lo then lo else if Num.lt hi x then hi else x
def sum (xs : List α) : α := xs.foldl Num.add zero

def cell (a : Array α) (i : Nat) : α := a[i]?.getD zero
def nth (xs : List α) (i : Nat) : α := xs[i]?.getD zero

/-! ## Greedy DPP: `greedy_dpp`, dpp.rs:269-360 -/

-- Running maximum with strict improvement, started from f64::NEG_INFINITY.
def scan (val : Nat → α) (xs : List Nat) : Option (Nat × α) :=
  xs.foldl (fun best i =>
    if (match best with | none => Num.lt Num.negInf (val i) | some b => Num.lt b.2 (val i))
    then some (i, val i) else best) none

-- Conditional variance of item i after the rows picked so far.
def resid (k : Nat → Nat → α) (rows : List (Array α)) (i : Nat) : α :=
  rows.foldl (fun c r => c -. cell r i *. cell r i) (k i i)

def newRow (k : Nat → Nat → α) (n : Nat) (rows : List (Array α)) (b : Nat) (v : α) : Array α :=
  Array.ofFn fun i : Fin n =>
    rows.foldl (fun s r => s -. cell r b *. cell r i) (k b i) /. Num.sqrt v

-- Picks in order, then the Cholesky rows. Stops when the best variance is at most eps.
def steps (k : Nat → Nat → α) (n : Nat) :
    Nat → List (Array α) → List Nat → List Nat × List (Array α)
  | 0, rows, _ => ([], rows)
  | f+1, rows, avail =>
    match scan (resid k rows) avail with
    | none => ([], rows)
    | some (b, v) =>
      if Num.le v eps then ([], rows) else
        let rest := steps k n f (rows ++ [newRow k n rows b v]) (avail.erase b)
        (b :: rest.1, rest.2)

def firstRow (k : Nat → Nat → α) (n f : Nat) (v : α) : Array α :=
  Array.ofFn fun j : Fin n =>
    if Num.lt eps (Num.sqrt v) then k f j /. Num.sqrt v else zero

def greedyRun (k : Nat → Nat → α) (n top : Nat) (pin : Option Nat) :
    List Nat × List (Array α) :=
  if n = 0 ∨ top = 0 then ([], []) else
    let pin := pin.filter fun p => Num.lt eps (k p p)
    let items := if pin.isSome then min (top+1) n else min top n
    let first := match pin with
      | some p => (p, k p p)
      | none => (scan (fun i => k i i) (List.range n)).getD (0, Num.negInf)
    let rest := steps k n (items-1) [firstRow k n first.1 first.2] ((List.range n).erase first.1)
    (first.1 :: rest.1, rest.2)

def greedy (k : Nat → Nat → α) (n top : Nat) (pin : Option Nat) : List Nat :=
  (greedyRun k n top pin).1

/-! ## Sliding window: `window_greedy`, dpp.rs:362-414 -/

structure Item (α : Type) where
  id : Nat
  score : α
  emb : Array α
  norm : α
  missing : Bool := false
  l1 : Option Int := none

structure Window (α : Type) where
  size : Nat
  half : α
  lambda : α

def dot (a b : Array α) : α :=
  (a.toList.zip b.toList).foldl (fun s p => s +. Num.mul32 p.1 p.2) zero

def cosine (a b : Item α) : α :=
  let d := a.norm *. b.norm
  if a.missing || b.missing || Num.le d eps then zero else dot a.emb b.emb /. d

def windowWeight (w : Window α) (d : Nat) : α :=
  if Num.lt zero w.half then
    fmin (Num.pow (Num.lit 5 1) (Num.ofInt d /. w.half)) one
  else one

def penalty (w : Window α) (above c : Item α) : α :=
  let same := above.l1.isSome && above.l1 == c.l1
  let cos := cosine above c
  fmin (cos *. cos +. (if same then w.lambda else zero)) one

-- `recent` is newest first. The gain multiplies nearest neighbour first.
def gain (w : Window α) (size : Nat) (pool : Array (Item α)) (quality : Nat → α)
    (recent : List (Item α)) (i : Nat) : α :=
  match pool[i]? with
  | none => quality i
  | some c => (recent.take size).zipIdx.foldl
      (fun g (above, d) => g *. (one -. windowWeight w d *. penalty w above c)) (quality i)

-- Here the first available item always becomes the incumbent, even with a NaN gain.
def best (val : Nat → α) : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl (fun b i => if Num.lt (val b) (val i) then i else b) x)

def windowLoop (w : Window α) (size : Nat) (pool : Array (Item α)) (quality : Nat → α) :
    Nat → List (Item α) → List Nat → List Nat
  | 0, _, _ => []
  | f+1, recent, avail =>
    match best (gain w size pool quality recent) avail with
    | none => []
    | some b => b :: windowLoop w size pool quality f
        ((pool[b]?).toList ++ recent) (avail.erase b)

def windowGreedy (w : Window α) (pool : Array (Item α)) (quality : Nat → α)
    (context : List (Item α)) (k : Nat) : List Nat :=
  let size := min w.size (context.length + k)
  windowLoop w size pool quality (min k pool.size) (context.take size) (List.range pool.size)

/-! ## Rescoring and served order: `rescore` and `serve`, dpp.rs:45-261 -/

structure Config (α : Type) where
  topK : Nat
  theta : α
  maxRank : Nat
  greedyOrder : Bool := false
  window : Option (Window α) := none

-- sort by partial_cmp descending, incomparable values treated as equal
def notBelow (a b : α) : Bool := !Num.lt a b

def scoreOf (inputs : Array (Item α)) (i : Nat) : α := (inputs[i]?.map Item.score).getD zero

def byScore (inputs : Array (Item α)) (xs : List Nat) : List Nat :=
  xs.mergeSort fun a b => notBelow (scoreOf inputs a) (scoreOf inputs b)

def serve (inputs : Array (Item α)) (picks : List Nat) (c : Config α) : List (Nat × α) :=
  let ranked := byScore inputs picks
  let order := if c.greedyOrder || c.window.isSome then picks else ranked
  (order.zip ranked).map fun (o, s) => ((inputs[o]?.map Item.id).getD 0, scoreOf inputs s)

def alphaOf (theta : α) : α :=
  let t := clamp theta zero (one -. eps)
  t /. (two *. (one -. t))

def kernelCell (q : Nat → α) (item : Nat → Option (Item α)) (i j : Nat) : α :=
  match item i, item j with
  | some a, some b =>
    let d := a.norm *. b.norm
    q i *. q j *. (if Num.lt eps d then dot a.emb b.emb /. d else zero)
  | _, _ => zero

-- The upper triangle is computed and mirrored.
def kernel (q : Nat → α) (item : Nat → Option (Item α)) (i j : Nat) : α :=
  if i = j then q i *. q i else
    if i < j then kernelCell q item i j else kernelCell q item j i

def rescorePicks (inputs : Array (Item α)) (seed : Option (Item α)) (history : List (Item α))
    (c : Config α) : List Nat :=
  let top := (byScore inputs (List.range inputs.size)).take c.maxRank
  let pool := (top.filterMap (inputs[·]?)).toArray
  let m := pool.size
  let maxScore := fmax (scoreOf pool 0) eps
  let alpha := alphaOf c.theta
  match c.window with
  | some w =>
    let quality := fun i => Num.exp (two *. alpha *. scoreOf pool i /. maxScore)
    let picks := windowGreedy w pool quality (seed.toList ++ history) c.topK
    picks.filterMap (top[·]?)
  | none =>
    let items := pool ++ seed.toArray
    let q := fun i => Num.exp (alpha *. (if i < m then scoreOf pool i /. maxScore else one))
    let picks := greedy (kernel q (items[·]?)) items.size c.topK (seed.map fun _ => m)
    (picks.filter (· < m)).filterMap (top[·]?)

def rescore (inputs : Array (Item α)) (seed : Option (Item α)) (history : List (Item α))
    (c : Config α) : List (Nat × α) :=
  if inputs.size = 0 then [] else serve inputs (rescorePicks inputs seed history c) c

/-! ## Request side: dpp_model.rs -/

-- RankCandidate with its CandidatePayload already decoded. Zero means absent for IDs.
structure Cand (α : Type) where
  tweet : Nat
  author : Nat := 0
  repostOf : Nat := 0
  inNetwork : Bool := false
  score : Option α := none
  sid : Option Int := none
  favs : Option Int := none
  reposts : Option Int := none
  openLink : Option α := none
  quoted : Nat := 0
  sources : List Nat := []
  media : List Nat := []
  md5s : List String := []
  critic : Option α := none

structure Served where
  tweet : Nat
  time : Int
  deriving DecidableEq, Repr

-- EmbeddingMemo resolves each ID once per request. A miss is a random unit vector,
-- so this function also stands for an arbitrary draw.
structure Store (α : Type) where
  resolve : Nat → Array α × Bool
  l1 : Nat → Option Int := fun _ => none

def l2norm (v : Array α) : α :=
  Num.sqrt32 (v.toList.foldl (fun s x => Num.add32 s (Num.mul32 x x)) zero)

def sourceId (c : Cand α) : Nat := if c.repostOf ≠ 0 then c.repostOf else c.tweet

def scored (cands : List (Cand α)) (scores : List (Option α)) : List (Nat × Cand α × α) :=
  (cands.zip scores).zipIdx.filterMap fun ((c, s), i) => s.map fun s => (i, c, s)

def buildInputs (st : Store α) (maxRank : Nat) (cands : List (Cand α))
    (scores : List (Option α)) : List (Item α) :=
  let order := (scored cands scores).mergeSort fun a b =>
    if Num.lt a.2.2 b.2.2 then false else if Num.lt b.2.2 a.2.2 then true else a.1 ≤ b.1
  (order.take maxRank).map fun (_, c, s) =>
    let e := st.resolve (sourceId c)
    { id := c.tweet, score := s, emb := e.1, norm := if e.2 then one else l2norm e.1,
      missing := e.2, l1 := c.sid }

def historyMaxAge : Int := 600000

-- chunk_by on equal serve times
def chunks : List Served → List (List Served)
  | [] => []
  | x :: xs => match chunks xs with
    | (y :: ys) :: rest => if x.time = y.time then (x :: y :: ys) :: rest else [x] :: (y :: ys) :: rest
    | other => [x] :: other

def windowHistory (now : Int) (history : List Served) (size : Nat) : List Served :=
  ((chunks (history.takeWhile fun h => now - h.time ≤ historyMaxAge)).flatMap List.reverse).take size

def historyInputs (st : Store α) (now : Int) (history : List Served) (size : Nat) : List (Item α) :=
  (windowHistory now history size).map fun h =>
    let e := st.resolve h.tweet
    { id := h.tweet, score := zero, emb := e.1, norm := l2norm e.1, missing := e.2, l1 := st.l1 h.tweet }

def seedInput (st : Store α) (seed : Nat) : Option (Item α) :=
  if seed = 0 then none else
    let e := st.resolve seed
    if e.2 then none else some { id := seed, score := zero, emb := e.1, norm := l2norm e.1 }

-- Collecting into a map keeps the last entry for a repeated ID.
def lookup {β : Type} (id : Nat) (xs : List (Nat × β)) : Option β :=
  (xs.reverse.find? (·.1 == id)).map (·.2)

structure Request (α : Type) where
  cands : List (Cand α)
  seed : Nat := 0
  history : List Served := []
  now : Int := 0

def rankDpp (st : Store α) (c : Config α) (r : Request α) (scores : List (Option α)) : List α :=
  let results := rescore (buildInputs st c.maxRank r.cands scores).toArray (seedInput st r.seed)
    (match c.window with | some w => historyInputs st r.now r.history w.size | none => []) c
  r.cands.map fun x => (lookup x.tweet results).getD zero

/-! ## Content dedup: content_dedup.rs -/

-- Posts, media IDs and hashes live in three separate sets.
inductive Key where
  | post (id : Nat)
  | media (id : Nat)
  | md5 (hash : String)
  deriving DecidableEq, Repr

def keys (useMd5 : Bool) (c : Cand α) : List Key :=
  (([sourceId c, c.quoted] ++ c.sources).filter (· ≠ 0)).map Key.post ++
  (c.media.filter (· ≠ 0)).map Key.media ++
  if useMd5 then (c.md5s.filter (· ≠ "")).map Key.md5 else []

-- Rust sorts by (score descending under total_cmp, index ascending).
def rankLe (a b : Nat × α) : Bool :=
  if Num.tle b.2 a.2 then (if Num.tle a.2 b.2 then a.1 ≤ b.1 else true) else false

def present (keep : α → Bool) (scores : List (Option α)) : List (Nat × α) :=
  scores.zipIdx.filterMap fun (s, i) => (s.filter keep).map fun s => (i, s)

def dedupKeep {β κ : Type} [BEq κ] (key : β → List κ) (seen : List κ) : List β → List β
  | [] => []
  | x :: xs => if (key x).any seen.contains then dedupKeep key seen xs
    else x :: dedupKeep key (key x ++ seen) xs

def candKeys (useMd5 : Bool) (cands : List (Cand α)) (i : Nat) : List Key :=
  (cands[i]?.map (keys useMd5)).getD []

def dedupOrder (scores : List (Option α)) : List Nat :=
  ((present Num.finite scores).mergeSort rankLe).map (·.1)

def dedup (useMd5 : Bool) (cands : List (Cand α)) (scores : List (Option α)) : List (Option α) :=
  let order := dedupOrder scores
  let kept := dedupKeep (candKeys useMd5 cands) [] order
  scores.zipIdx.map fun (s, i) => if order.contains i && !kept.contains i then none else s

/-! ## Negativity demotion: negativity_demotion.rs -/

structure Demotion (α : Type) where
  multiplier : α
  repostLike : α
  minLikes : Nat
  openLink : α
  reference : Nat
  requireBoth : Bool

def median (xs : List α) : Option α :=
  let s := xs.mergeSort Num.tle
  let mid := s.length / 2
  if s.length = 0 then none
  else if s.length % 2 = 0 then some ((nth s (mid-1) +. nth s mid) /. two)
  else some (nth s mid)

def reference (d : Demotion α) (cands : List (Cand α)) (scores : List (Option α)) : Option α :=
  let order := (present (fun _ => true) scores).mergeSort fun a b => Num.tle b.2 a.2
  (median ((order.take d.reference).filterMap fun p => (cands[p.1]?).bind Cand.openLink)).filter
    (Num.lt zero ·)

def repostHeavy (d : Demotion α) (c : Cand α) : Bool :=
  match c.favs, c.reposts with
  | some l, some r =>
    decide (max (d.minLikes : Int) 1 ≤ l) && Num.lt d.repostLike (Num.ofInt r /. Num.ofInt l)
  | _, _ => false

def linkHeavy (d : Demotion α) (med : Option α) (c : Cand α) : Bool :=
  match med, c.openLink with
  | some m, some p => Num.lt d.openLink (p /. m)
  | _, _ => false

def demoted (d : Demotion α) (med : Option α) (c : Cand α) (s : α) : Bool :=
  !c.inNetwork && !Num.le s zero &&
    (if d.requireBoth then repostHeavy d c && linkHeavy d med c
     else repostHeavy d c || linkHeavy d med c)

def demote (d : Demotion α) (cands : List (Cand α)) (scores : List (Option α)) : List (Option α) :=
  let med := reference d cands scores
  (cands.zip scores).map fun (c, s) =>
    s.map fun s => if demoted d med c s then s *. d.multiplier else s

/-! ## Critic: critic.rs -/

def mean (xs : List α) : α := sum xs /. Num.ofInt xs.length

def stdDev (xs : List α) : α :=
  if xs.length < 2 then zero else
    let m := mean xs
    Num.sqrt (sum (xs.map fun x => (x -. m) *. (x -. m)) /. Num.ofInt xs.length)

def isZero (x : α) : Bool := Num.le x zero && Num.le zero x

def criticPool (topK : Nat) (scores : List (Option α)) : List (Nat × α) :=
  ((present (fun s => Num.finite s && Num.lt zero s) scores).mergeSort rankLe).take topK

def criticJoin (cands : List (Cand α)) (pool : List (Nat × α)) : List (Nat × α × α) :=
  pool.filterMap fun (i, s) =>
    (((cands[i]?).bind Cand.critic).filter Num.finite).map fun v => (i, s, v)

def adjust (weight sd mu csd s v : α) : α := s +. weight *. sd *. (v -. mu) /. csd

def critic (weight : α) (topK : Nat) (cands : List (Cand α)) (scores : List (Option α)) :
    List (Option α) :=
  if !Num.finite weight || isZero weight || topK = 0 || scores.isEmpty then scores else
  let pool := criticPool topK scores
  if pool.length < 2 then scores else
  let sd := stdDev (pool.map (·.2))
  if isZero sd then scores else
  let joined := criticJoin cands pool
  if joined.length < 2 then scores else
  let vs := joined.map (·.2.2)
  let mu := mean vs
  let csd := stdDev vs
  if isZero csd then scores else
  scores.zipIdx.map fun (s, i) =>
    match joined.find? (·.1 == i) with
    | some (_, x, v) => some (fmax (adjust weight sd mu csd x v) eps)
    | none => s

/-! ## Request pipeline: `rank`, scoring/mod.rs -/

structure Params (α : Type) where
  dppEnabled : Bool := true
  topicDpp : Bool := false
  demotion : Option (Demotion α) := none
  dedup : Bool := true
  useMd5 : Bool := true
  criticWeight : α
  criticTopK : Nat := 200
  theta : α
  maxRank : Nat := 150
  greedyOrder : Bool := false
  window : Nat := 0
  half : α
  lambda : α

structure Overrides (α : Type) where
  theta : α
  maxRank : Nat
  topK : Nat

def resolveConfig (base : Config α) (p : Option (Params α)) (o : Option (Overrides α)) : Config α :=
  match p, o with
  | some p, _ => { base with
      theta := p.theta, maxRank := p.maxRank, greedyOrder := p.greedyOrder,
      window := if p.window = 0 then none
        else some ⟨p.window, p.half, clamp p.lambda zero one⟩ }
  | none, some o => { base with
      theta := if isZero o.theta then base.theta else o.theta
      maxRank := if o.maxRank = 0 then base.maxRank else o.maxRank
      topK := if o.topK = 0 then base.topK else o.topK }
  | none, none => base

def dppOn (topic : Bool) (p : Option (Params α)) : Bool :=
  p.all fun p => p.dppEnabled && (!topic || p.topicDpp)

def preDpp (p : Option (Params α)) (cands : List (Cand α)) (scores : List (Option α)) :
    List (Option α) :=
  match p with
  | none => scores
  | some p =>
    let a := match p.demotion with | some d => demote d cands scores | none => scores
    let b := if p.dedup then dedup p.useMd5 cands a else a
    critic p.criticWeight p.criticTopK cands b

-- `values` are the value model scores, or none when it did not run.
def rank (st : Store α) (base : Option (Config α)) (p : Option (Params α))
    (o : Option (Overrides α)) (topic : Bool) (r : Request α) (values : Option (List α)) :
    List (Nat × α) :=
  let start := match values with | some v => v.map some | none => r.cands.map Cand.score
  let scores := preDpp p r.cands start
  let final := match base with
    | some b => if dppOn topic p then rankDpp st (resolveConfig b p o) r scores
        else scores.map (·.getD zero)
    | none => scores.map (·.getD zero)
  (r.cands.map Cand.tweet).zip final

/-! ## User debiasing: debias.rs and xai-user-debias/src/lib.rs:17-21 -/

def floorP : α := Num.lit 1 7

def debiased (p user global clip : α) : α :=
  let delta := clamp (user -. global) (zero -. clip) clip
  let z := Num.ln (p /. (one -. p)) -. delta
  one /. (one +. Num.exp (zero -. z))

structure Strength (α : Type) where
  alpha : α
  clip : α

def recenter (p user global : α) (s : Strength α) : α :=
  if !(Num.le floorP p && Num.le p (one -. floorP)) then p else
  let d := debiased p user global s.clip
  if !Num.finite d then p else
  clamp ((one -. s.alpha) *. p +. s.alpha *. d) floorP (one -. floorP)

-- `head_field`: the names that select a field of xai-value-model's PhoenixScores.
def fields : List String :=
  ["fav", "reply", "quote", "retweet", "dwelled", "not_dwelled", "vqv", "photo_expand",
   "report", "not_interested", "follow_author", "block", "mute", "click", "profile_click",
   "share", "share_copylink", "share_dm", "open_link", "video_open", "post_unexplored",
   "quoted_click", "quoted_vqv"]

-- UserDebiasHeads, vm-ranker/params.rs:388. This setting decides the heads.
def publishedHeads : String := "fav,reply,retweet,quote,click,share,share_copylink,share_dm"

-- DEFAULT_HEADS, debias.rs:20. Used only when the setting lists nothing.
def defaultHeads : List String :=
  ["fav", "reply", "quote", "retweet", "dwelled", "not_dwelled", "vqv", "photo_expand",
   "click", "profile_click", "bookmark", "share", "open_link", "video_open"]

-- Rust's `char::is_whitespace`
def space (c : Char) : Bool :=
  [' ', '\t', '\n', '\x0b', '\x0c', '\r', '\u0085', '\u00a0', '\u1680', '\u2028', '\u2029',
   '\u202f', '\u205f', '\u3000'].contains c || ('\u2000' ≤ c && c ≤ '\u200a')

def trim (s : List Char) : List Char := ((s.dropWhile space).reverse.dropWhile space).reverse

def splitAll (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c = sep then [] :: splitAll sep cs else
    match splitAll sep cs with
    | [] => [[c]]
    | w :: ws => (c :: w) :: ws

-- `csv_list`
def csv (s : String) : List String :=
  (((splitAll ',' s.toList).map trim).filter (· ≠ [])).map String.ofList

structure Debias (α : Type) where
  enabled : Bool := true
  alpha : α
  clip : α
  heads : List String
  headAlpha : List (String × α) := []
  headClip : List (String × α) := []
  maxAgeSecs : α
  useAlt : Bool := false

def assoc {β : Type} (h : String) (xs : List (String × β)) : Option β :=
  (xs.reverse.find? (·.1 == h)).map (·.2)

def strength (d : Debias α) (h : String) : Strength α :=
  ⟨(assoc h d.headAlpha).getD d.alpha, (assoc h d.headClip).getD d.clip⟩

def validStrength (s : Strength α) : Bool :=
  Num.finite s.alpha && Num.finite s.clip && !Num.lt s.clip zero

def validDebias (d : Debias α) : Bool :=
  validStrength (⟨d.alpha, d.clip⟩ : Strength α) &&
  (d.headAlpha.map (·.1) ++ d.headClip.map (·.1)).all fun h => validStrength (strength d h)

-- One artifact: age in ms, head names, and its logits for this request.
structure Artifact (α : Type) where
  ageMs : Int
  names : List String
  user : List α
  global : List α

def stale (maxAge : α) (a : Artifact α) : Bool :=
  Num.lt zero maxAge && Num.lt (maxAge *. Num.lit 1000 0) (Num.ofInt a.ageMs)

def selectModel (d : Debias α) (prod alt : Option (Artifact α)) : Option (Artifact α) :=
  if !d.useAlt then prod else
    match alt with
    | some a => if stale d.maxAgeSecs a then prod else some a
    | none => prod

inductive Skip where
  | modelNotLoaded | invalidParams | staleArtifact | noSequence | sequenceError | featureMismatch
  deriving DecidableEq, Repr

-- `sequence` is the outcome of parsing, trimming and featurizing the viewer's history.
def debiasGate (d : Debias α) (model : Option (Artifact α)) (sequence : Except Skip Unit) :
    Except Skip (Artifact α) :=
  match model with
  | none => .error .modelNotLoaded
  | some a =>
    if !validDebias d then .error .invalidParams
    else if stale d.maxAgeSecs a then .error .staleArtifact
    else match sequence with
      | .error e => .error e
      | .ok _ => .ok a

abbrev Heads (α : Type) := String → Option α

def applyHead (d : Debias α) (a : Artifact α) (s : Heads α) (h : String) : Heads α :=
  match (if fields.contains h then a.names.idxOf? h else none) with
  | none => s
  | some j => fun x => if x = h then
      (s h).map fun p => recenter p (nth a.user j) (nth a.global j) (strength d h) else s x

def effectiveHeads (d : Debias α) : List String := if d.heads.isEmpty then defaultHeads else d.heads

def applyDebias (d : Debias α) (a : Artifact α) (s : Heads α) : Heads α :=
  (effectiveHeads d).foldl (applyHead d a) s

-- Reading a head from the record. `none` means the record has no such field.
-- `some none` means the field exists and Phoenix gave no prediction for it.
def readHead (s : Heads α) (h : String) : Option (Option α) :=
  if fields.contains h then some (s h) else none

def debiasHeads (d : Debias α) (prod alt : Option (Artifact α)) (sequence : Except Skip Unit)
    (s : Heads α) : Heads α :=
  if !d.enabled then s else
    match debiasGate d (selectModel d prod alt) sequence with
    | .error _ => s
    | .ok a => applyDebias d a s

-- The settings as text. `parse` is Rust's `str::parse::<f64>` after trimming.
structure DebiasText (α : Type) where
  enabled : Bool := true
  alpha : α
  clip : α
  heads : String := publishedHeads
  headAlpha : String := ""
  headClip : String := ""
  maxAgeSecs : α
  useAlt : Bool := false

-- One "head:value" entry, split at the first colon
def headEntry (parse : String → Option α) (e : String) : Option (String × α) :=
  if e.toList.contains ':' then
    (parse (String.ofList (trim ((e.toList.dropWhile (· ≠ ':')).drop 1)))).map fun v =>
      (String.ofList (trim (e.toList.takeWhile (· ≠ ':'))), v)
  else none

-- `head_values`: one bad entry rejects the whole setting
def headValues (parse : String → Option α) (spec : String) : Option (List (String × α)) :=
  (csv spec).mapM (headEntry parse)

def readDebias (parse : String → Option α) (t : DebiasText α) : Option (Debias α) :=
  match headValues parse t.headAlpha, headValues parse t.headClip with
  | some ha, some hc => some {
      enabled := t.enabled, alpha := t.alpha, clip := t.clip, heads := csv t.heads,
      headAlpha := ha, headClip := hc, maxAgeSecs := t.maxAgeSecs, useAlt := t.useAlt }
  | _, _ => none

-- `recenter`. Settings that cannot be read skip debias, like every other failed gate.
def recenterAll (parse : String → Option α) (t : DebiasText α) (prod alt : Option (Artifact α))
    (sequence : Except Skip Unit) (s : Heads α) : Heads α :=
  match readDebias parse t with
  | none => s
  | some d => debiasHeads d prod alt sequence s

def publishedDebias : DebiasText α := { alpha := one, clip := one, maxAgeSecs := Num.lit 86400 0 }

/-! ## Author cold start: author_cold_start.rs -/

inductive Arm where | holdout | control | treatment
  deriving DecidableEq, Repr
inductive Corpus where | notBucketed | control | treatment
  deriving DecidableEq, Repr

def viewerArm (isTreatment isControl : Bool) : Arm :=
  if isTreatment then .treatment else if isControl then .control else .holdout
def authorCorpus (isTreatment isControl : Bool) : Corpus :=
  if isTreatment then .treatment else if isControl then .control else .notBucketed

structure ColdPost where
  reply : Bool := false
  repost : Bool := false
  followers : Option Int := some 0
  ageMs : Option Nat := some 0
  views : Option Nat := some 0
  favs : Option Int := some 0
  language : Option String := none
  corpus : Corpus := .notBucketed

structure Cold (α : Type) where
  enabled : Bool := true
  arm : Arm := .holdout
  followerCap : Int := 50000
  threshold : Nat := 200
  maxAgeSecs : Nat := 7200
  ratio : α
  slotMin : Nat := 15
  slotMax : Nat := 16
  thompson : Bool := true
  alpha0 : α
  beta0 : α
  scale : α
  topK : Nat := 2
  languages : Option (List String) := none

def textless : List String :=
  ["art", "art-x-emoji", "qam", "qct", "qht", "qme", "qst", "und", "zxx"]
def aliases : List (String × String) :=
  [("ar-x-fm","ar"), ("en-gb","en"), ("en-ss","en"), ("en-xx","en"), ("eo","en"), ("fil","tl"),
   ("ga","en"), ("gl","sp"), ("he","iw"), ("hr","en"), ("id","in"), ("msa","ms"), ("sq","en"),
   ("xx-lc","en"), ("zh-cn","zh"), ("zh-tw","zh")]

def viewerLanguages (understood : Option (List String)) : Option (List String) :=
  understood.filter fun ls => ls.any fun l => !textless.contains l

def readable (viewer : List String) (p : ColdPost) : Bool :=
  p.language.all fun l =>
    viewer.contains (((aliases.find? (·.1 == l.toLower)).map (·.2)).getD l)

-- Position among nonzero scores, best first. `none` stands for usize::MAX.
def nonzeroOrder (scores : List α) : List Nat :=
  ((scores.zipIdx.filterMap fun (s, i) => if isZero s then none else some (i, s)).mergeSort
    rankLe).map (·.1)
def position (scores : List α) (i : Nat) : Option Nat := (nonzeroOrder scores).idxOf? i

def coldGates (c : Cold α) (scores : List α) (i : Nat) (p : ColdPost) : Bool :=
  !p.reply && !p.repost && p.followers.any (· ≤ c.followerCap) &&
  (match c.arm with
    | .holdout => true
    | .control => p.corpus == .control
    | .treatment => p.corpus == .treatment) &&
  p.ageMs.any (· ≤ c.maxAgeSecs * 1000) &&
  (position scores i).any (· < Num.toNat (c.ratio *. Num.ofInt (nonzeroOrder scores).length)) &&
  p.views.any (· < c.threshold) && c.languages.all (readable · p)

def coldEligible (c : Cold α) (posts : List ColdPost) (scores : List α) : List Nat :=
  (posts.zipIdx.filter fun (p, i) => coldGates c scores i p).map (·.2)

-- max_by returns the last maximum. The comparator breaks score ties by the larger index.
def pickLe (scores : List α) (i j : Nat) : Bool :=
  if Num.tle (nth scores i) (nth scores j) then
    (if Num.tle (nth scores j) (nth scores i) then i ≤ j else true) else false
def pickBy (scores : List α) : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl (fun b i => if pickLe scores b i then i else b) x)

structure Beta (α : Type) where
  a : α
  b : α

def posterior (c : Cold α) (p : ColdPost) : Beta α :=
  let n := c.scale *. Num.ofInt (p.views.getD 0)
  let x := fmin (Num.ofInt (max (p.favs.getD 0) 0)) n
  ⟨c.alpha0 +. x, c.beta0 +. fmax (n -. x) zero⟩

-- `draw t` is the sampled reward of the t-th eligible post. It is arbitrary here.
def pickThompson (c : Cold α) (scores : List α) (draw : Nat → α) (eligible : List Nat) :
    Option Nat :=
  if eligible.isEmpty then none
  else if c.topK = 0 || Num.le c.alpha0 zero || Num.le c.beta0 zero then pickBy scores eligible
  else pickBy scores ((((eligible.zipIdx.map fun (i, t) => (i, draw t)).mergeSort rankLe).take
    c.topK).map (·.1))

def descending (scores : List α) : List α := scores.mergeSort fun a b => Num.tle b a

-- `slot lo hi` is random_range(lo..hi).
def coldTarget (c : Cold α) (scores : List α) (slot : Nat → Nat → Nat) : Option (Nat × α) :=
  let hi := min c.slotMax scores.length
  let lo := min c.slotMin hi
  if lo ≥ hi then none else some (slot lo hi, nth (descending scores) (slot lo hi))

structure Lift where
  index : Nat
  rank : Nat
  deriving DecidableEq, Repr

def coldStart (c : Cold α) (topic : Bool) (posts : List ColdPost) (scores : List α)
    (slot : Nat → Nat → Nat) (draw : Nat → α) : List α × Option Lift :=
  if topic || !c.enabled then (scores, none) else
  match coldTarget c scores slot with
  | none => (scores, none)
  | some (rank, target) =>
    let eligible := coldEligible c posts scores
    match (if c.thompson then pickThompson c scores draw eligible else pickBy scores eligible) with
    | none => (scores, none)
    | some i => (scores.set i (fmax (nth scores i) target), some ⟨i, rank⟩)

/-! ## Page decode: `decoded_on_top` -/

def orInf (s : Option α) : α := s.getD Num.negInf

def optLe (scores : List (Option α)) (a b : Nat) : Bool :=
  let x := orInf (scores[a]?.join)
  let y := orInf (scores[b]?.join)
  if Num.lt x y then false else if Num.lt y x then true else a ≤ b

def optOrder (scores : List (Option α)) : List Nat :=
  (List.range scores.length).mergeSort (optLe scores)

-- order[r] receives the score at by_score[r]
def place {β : Type} (order : List Nat) (value : List β) (i : Nat) : Option β :=
  (order.idxOf? i).bind (value[·]?)

def slotPicks (slots : List (Option Nat)) : List Nat :=
  ((slots.zipIdx.filterMap fun (s, i) => s.map fun s => (s, i)).mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.2)

def decodeOrder (scores : List (Option α)) (slots : List (Option Nat)) : List Nat :=
  slotPicks slots ++ (optOrder scores).filter fun i => !(slotPicks slots).contains i

def decodedOnTop (scores : List (Option α)) (slots : List (Option Nat)) :
    Option (List (Option α)) :=
  if (slotPicks slots).isEmpty then none else
    let ranked := (optOrder scores).map fun i => scores[i]?.join
    some ((List.range scores.length).map fun i =>
      (place (decodeOrder scores slots) ranked i).join)

def pageDecode (enabled : Bool) (scores : List (Option α)) (slots : List (Option Nat)) :
    List (Option α) :=
  if enabled then (decodedOnTop scores slots).getD scores else scores

/-! ## The cut after scoring: `TopKScoreSelector`

Its order is `optOrder`: score descending, no score last, equal scores in input order. -/

def topPicks (k : Nat) (scores : List (Option α)) : List Nat := (optOrder scores).take k

-- j is ordered before i
def outranks (scores : List (Option α)) (j i : Nat) : Bool := optLe scores j i && j != i

/-! ## Page exploration: `explore_top_k` -/

-- Subtract weights until the draw is used up. Falls back to the last index.
def choose (last : Nat) (draw : α) : Nat → List α → Nat
  | _, [] => last
  | j, w :: ws => let d := draw -. w; if Num.le d zero then j else choose last d (j+1) ws

def slotWeights (logits : List α) (remaining : List Nat) : List α :=
  let top := (remaining.map (nth logits)).foldl fmax Num.negInf
  remaining.map fun i => Num.exp (nth logits i -. top)

-- One uniform draw per slot. Returns pool indices with the probability of each choice.
def plackettLuce (logits : List α) (draw : Nat → α) :
    Nat → Nat → List Nat → List (Nat × α)
  | 0, _, _ => []
  | f+1, t, remaining =>
    if remaining.isEmpty then [] else
    let ws := slotWeights logits remaining
    let total := sum ws
    let j := choose (remaining.length - 1) (draw t *. total) 0 ws
    (remaining[j]?.getD 0, nth ws j /. total) ::
      plackettLuce logits draw f (t+1) (remaining.eraseIdx j)

def explore (scores : List (Option α)) (topK : Nat) (temperature : α) (draw : Nat → α) :
    Option (List (Option α) × List (Option α)) :=
  let pool := (optOrder scores).take topK
  if pool.length < 2 then none else
  let tau := fmax temperature eps
  let logits := pool.map fun i => (scores[i]?.join).getD zero /. tau
  let picks := plackettLuce logits draw pool.length 0 (List.range pool.length)
  let order := picks.map fun p => pool[p.1]?.getD 0
  let ranked := pool.map fun i => scores[i]?.join
  some ((List.range scores.length).map fun i =>
      if order.contains i then (place order ranked i).join else scores[i]?.join,
    (List.range scores.length).map fun i => place order (picks.map (·.2)) i)

def pageExplore (enabled decodeEnabled : Bool) (slots : List (Option Nat))
    (scores : List (Option α)) (topK : Nat) (temperature : α) (draw : Nat → α) :
    List (Option α) × List (Option α) :=
  if !enabled then (scores, scores.map fun _ => none)
  else if decodeEnabled && slots.any Option.isSome then (scores, scores.map fun _ => none)
  else (explore scores topK temperature draw).getD (scores, scores.map fun _ => none)

/-! ## Home mixer response merge and history: vm_ranker.rs, vm_ranker_request.rs -/

structure Ranked (α : Type) where
  tweet : Nat
  score : α
  weighted : Option α := none

structure Local (α : Type) where
  weighted : α
  score : α

-- A response entry is consumed by the first candidate with its ID.
def merge (returned : List (Nat × Ranked α)) : List (Nat × Local α) → List (Local α)
  | [] => []
  | (id, l) :: rest => match lookup id returned with
    | some r => ⟨r.weighted.getD l.weighted, r.score⟩ ::
        merge (returned.filter (·.1 != id)) rest
    | none => l :: merge returned rest

-- Precedence: ranking computed with the predictions, cached critic, xDS, then DNS.
def response {ρ : Type} (inline cached : Option ρ) (useXds xdsFallback : Bool)
    (xds dns : Option ρ) : Option ρ :=
  match inline, cached with
  | some r, _ => some r
  | none, some r => some r
  | none, none =>
    if useXds then match xds with
      | some r => some r
      | none => if xdsFallback then dns else none
    else dns

def vmScore (reply : Option (List (Ranked α))) (locals : List (Nat × Local α)) : List (Local α) :=
  match reply with
  | none => locals.map (·.2)
  | some rs => merge (rs.map fun r => (r.tweet, r)) locals

/-! ## Scorer stages in Home Mixer

`Scorer::run` and `update_all`, then the branches of immersive_video_scorer,
phoenix_scorer, phoenix_scores_ranking_scorer and vm_ranker. -/

-- One result per post, or `none` for a post whose scorer returned an error.
def applyScored {π σ : Type} (update : π → σ → π) (posts : List π) (scored : List (Option σ)) :
    List π :=
  if scored.length = posts.length then
    posts.zipWith (fun p s => match s with | some s => update p s | none => p) scored
  else posts

structure Carousel (α : Type) where
  forYou : Bool
  switchOn : Bool := false
  hidden : Bool := false
  bottom : Bool := false
  eligible : Bool
  vqvWeight : α
  dwellWeight : α
  sequence : Bool

def immersiveOn (c : Carousel α) : Bool :=
  c.forYou && c.switchOn && !c.hidden && !c.bottom && c.eligible &&
    (!isZero c.vqvWeight || !isZero c.dwellWeight) && c.sequence

-- `score` stands for the ranking fields, which this scorer never writes.
structure VideoPost (α ε : Type) where
  original : Nat
  video : Option Bool := none
  media : Option Int := none
  reply : Bool := false
  videoOpen : Option α := none
  immersive : Option ε := none
  score : Option α := none

def needsImmersive {ε : Type} (p : VideoPost α ε) : Bool :=
  p.video == some true && p.media.all (· ≤ 1) && !p.reply && p.videoOpen.isSome && p.immersive.isNone

def askedImmersive {ε : Type} (posts : List (VideoPost α ε)) : List Nat :=
  (posts.filter needsImmersive).map (·.original)

-- `reply` is the answer to the request for `askedImmersive`, or none when it failed.
def immersiveStep {ε : Type} (on : Bool) (reply : Option (Nat → ε)) (posts : List (VideoPost α ε)) :
    List (VideoPost α ε) :=
  if !on then posts else
  applyScored (fun p s => { p with immersive := s }) posts <|
    if (askedImmersive posts).isEmpty then posts.map fun p => some p.immersive
    else match reply with
      | none => posts.map fun _ => none
      | some f => posts.map fun p =>
          some (if needsImmersive p then some (f p.original) else p.immersive)

inductive Cluster | exp1Fou | exp2Fou | other (name : Nat)
  deriving DecidableEq, Repr

-- `decider` holds the overrides to experiment 2 and to experiment 1, in that order.
def resolveCluster (configured newUser : Cluster) (threshold : Nat) (actions : Option Nat)
    (decider : Option (Bool × Bool)) : Cluster :=
  if 0 < threshold ∧ actions.getD 0 < threshold then newUser
  else match configured, decider with
    | .other n, _ => .other n
    | _, some (true, _) => .exp2Fou
    | _, some (false, true) => .exp1Fou
    | c, _ => c

-- A ranking that came back inside a Phoenix reply
structure VmReply (ρ : Type) where
  failed : Bool := false
  blank : Bool := false
  decoded : Option ρ

def readReply {ρ : Type} (r : VmReply ρ) : Option ρ := if r.failed || r.blank then none else r.decoded

structure Prediction (α ρ : Type) where
  heads : Nat → Option α             -- by original tweet ID; one head stands for the rest
  watch : Nat → Option α             -- the reply's own video continuation and profile visit
  visit : Nat → Option α
  action : Nat → Nat → Option α      -- by original tweet ID and column
  continuous : Nat → Nat → Option α
  picks : List (Nat × α)             -- page decode picks in slot order
  ranking : Option (VmReply ρ)

structure PhoenixFields (α ρ : Type) where
  heads : Option α := none
  completion : Option α := none
  watch : Option α := none
  visit : Option α := none
  future : Option α := none
  continuous : List (Nat × α) := []
  slot : Option (Nat × α) := none
  ranking : Option ρ := none

structure PhoenixFlags where
  hasCached : Bool
  rescore : Bool
  killed : Bool := false
  sequence : Bool
  excursion : Bool := true
  vmRank : Bool := false
  indices : List Nat := []

def reusesCached (f : PhoenixFlags) : Bool := f.hasCached && !f.rescore

-- Continuous columns: 3 is HOME_VIDEO_CONTINUATION_SECS and 0 is HOME_PROFILE_VISIT_SECS.
def phoenixFields {ρ : Type} (f : PhoenixFlags) (p : Prediction α ρ) (id : Nat) :
    PhoenixFields α ρ where
  heads := p.heads id
  completion := p.action id 58
  watch := if f.excursion then p.continuous id 3 else p.watch id
  visit := if f.excursion then p.continuous id 0 else p.visit id
  future := (p.continuous id 4).map (· *. Num.lit 300 0)
  continuous := ((f.indices.mergeSort (· ≤ ·)).eraseDups).filterMap fun i =>
    if i < 2147483648 then (p.continuous id i).map fun v => (i, Num.mul32 v one) else none
  slot := lookup id (p.picks.zipIdx.map fun (q, slot) => (q.1, (slot, q.2)))
  ranking := if f.vmRank then p.ranking.bind readReply else none

def phoenixStep {ρ : Type} (f : PhoenixFlags) (reply : Option (Prediction α ρ))
    (posts : List (Nat × PhoenixFields α ρ)) : List (Nat × PhoenixFields α ρ) :=
  if reusesCached f || f.killed then posts else
  applyScored (fun p s => (p.1, s)) posts <|
    if !f.sequence then posts.map fun _ => some {}
    else match reply with
      | none => posts.map fun _ => none
      | some r => posts.map fun p => some (phoenixFields f r p.1)

-- `local_scores` prefers a cached weighted score unless the multiplicative mode is on.
def localWeighted (multiplicative : Bool) (cached : Option α) (value : α) : α :=
  match cached with
  | some w => if multiplicative then value else w
  | none => value

-- PhoenixScoresRankingScorer, used by the phoenix_scores pipeline: weighted score and score.
def phoenixRanking (_cached : Option α) (value : α) : α × α := (value, value)

structure CriticCache where
  reuses : Bool
  vmRank : Bool := false
  critic : Bool := false
  etaPositive : Bool := false
  dispatch : Bool
  blob : Bool

def cachedCritic {ρ : Type} (c : CriticCache) (reply : Option (VmReply ρ)) : Option ρ :=
  if c.reuses && c.vmRank && c.critic && c.etaPositive && c.dispatch && c.blob then
    reply.bind readReply else none

structure RankPath (ρ : Type) where
  inline : Option ρ                  -- the first post's ranker_vm_rank
  cache : CriticCache
  cached : Option (VmReply ρ)
  xdsClient : Bool
  xdsGate : Bool
  dnsFallback : Bool := false        -- VMRankerEnableFallback
  xds : Option ρ
  dns : Option ρ

def rankReply {ρ : Type} (r : RankPath ρ) : Option ρ :=
  response r.inline (cachedCritic r.cache r.cached) (r.xdsClient && r.xdsGate) r.dnsFallback r.xds r.dns

-- The whole VMRanker step on weighted scores and scores. `lift` is the cold-start stage.
def vmStep (multiplicative : Bool) (lift : List α → List α) (r : RankPath (List (Ranked α)))
    (posts : List (Nat × Option α × α)) : List (Local α) :=
  let weighted := posts.map fun (_, cached, value) => localWeighted multiplicative cached value
  let locals := (weighted.zip (lift weighted)).map fun (w, s) => (⟨w, s⟩ : Local α)
  vmScore (rankReply r) ((posts.map (·.1)).zip locals)

structure Response where
  time : Option Int
  ids : List Int               -- eligible entries, source tweet ID preferred

def dppHistoryLoop (cap : Nat) : List Served → List (Int × Int) → List Served
  | acc, [] => acc
  | acc, (id, t) :: rest =>
    if acc.length ≥ cap then acc
    else if id < 0 then dppHistoryLoop cap acc rest
    else if acc.any (·.tweet == id.toNat) then dppHistoryLoop cap acc rest
    else dppHistoryLoop cap (acc ++ [⟨id.toNat, t⟩]) rest

def dppHistory (cap : Nat) (rs : List Response) : List Served :=
  let dated := (rs.filterMap fun r => r.time.map fun t => (t, r.ids)).mergeSort
    fun a b => b.1 ≤ a.1
  dppHistoryLoop cap [] (dated.flatMap fun (t, ids) => ids.map fun i => (i, t))

end Programs

/-! ## Laws

`Ordered` is proved for Float below, so theorems that need it still cover f64. -/

class Ordered (α : Type) [Num α] : Prop where
  total : ∀ a b : α, Num.tle a b = true ∨ Num.tle b a = true
  trans : ∀ a b c : α, Num.tle a b = true → Num.tle b c = true → Num.tle a c = true

instance : Ordered Float where
  total a b := by simp only [Num.tle, decide_eq_true_eq]; omega
  trans a b c := by simp only [Num.tle, decide_eq_true_eq]; omega

section Exact
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- What a field does not supply. Each exact theorem states what it needs of these.
structure Fns (K : Type) where
  sqrt : K → K
  exp : K → K
  ln : K → K
  pow : K → K → K
  bottom : K
  trunc : K → Nat

def ratio (m e : Nat) : K :=
  (Semiring.natCast (α := K)).natCast m / (Semiring.natCast (α := K)).natCast (10^e)

-- Exact arithmetic: no rounding, no NaN, no infinities.
@[reducible] def ex (F : Fns K) : Num K where
  add a b := a + b
  sub a b := a - b
  mul a b := a * b
  div a b := a / b
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  tle a b := decide (a ≤ b)
  sqrt := F.sqrt
  exp := F.exp
  ln := F.ln
  pow := F.pow
  mul32 a b := a * b
  add32 a b := a + b
  sqrt32 := F.sqrt
  nan _ := false
  finite _ := true
  negInf := F.bottom
  lit := ratio
  ofInt i := (Ring.intCast (α := K)).intCast i
  toNat := F.trunc

section
variable (F : Fns K) (a b : K)
private theorem ex_add : @Num.add K (ex F) a b = a + b := rfl
private theorem ex_sub : @Num.sub K (ex F) a b = a - b := rfl
private theorem ex_mul : @Num.mul K (ex F) a b = a * b := rfl
private theorem ex_div : @Num.div K (ex F) a b = a / b := rfl
private theorem ex_lt : @Num.lt K (ex F) a b = decide (a < b) := rfl
private theorem ex_le : @Num.le K (ex F) a b = decide (a ≤ b) := rfl
private theorem ex_tle : @Num.tle K (ex F) a b = decide (a ≤ b) := rfl
private theorem ex_nan : @Num.nan K (ex F) a = false := rfl
private theorem ex_finite : @Num.finite K (ex F) a = true := rfl
private theorem ex_negInf : @Num.negInf K (ex F) = F.bottom := rfl
private theorem ex_sqrt : @Num.sqrt K (ex F) a = F.sqrt a := rfl
private theorem ex_exp : @Num.exp K (ex F) a = F.exp a := rfl
private theorem ex_ln : @Num.ln K (ex F) a = F.ln a := rfl
private theorem ex_lit (m e : Nat) : @Num.lit K (ex F) m e = ratio m e := rfl
end

instance exOrdered (F : Fns K) : @Ordered K (ex F) := by
  letI := ex F
  exact ⟨by intro a b; simp only [ex_tle, decide_eq_true_eq]; grind,
    by intro a b c; simp only [ex_tle, decide_eq_true_eq]; grind⟩

private theorem zero_ex (F : Fns K) : @zero K (ex F) = 0 := by simp only [zero, ex_lit, ratio]; grind
private theorem one_ex (F : Fns K) : @one K (ex F) = 1 := by simp only [one, ex_lit, ratio]; grind
private theorem two_ex (F : Fns K) : @two K (ex F) = 2 := by simp only [two, ex_lit, ratio]; grind
private theorem eps_ex (F : Fns K) : @eps K (ex F) = 1 / 1000000 := by simp only [eps, ex_lit, ratio]; grind
private theorem eps_pos (F : Fns K) : 0 < @eps K (ex F) := by rw [eps_ex]; grind
private theorem eps_lt_one (F : Fns K) : @eps K (ex F) < 1 := by rw [eps_ex]; grind
private theorem mul_nn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases Std.le_iff_lt_or_eq.mp ha with h | h
  · rcases Std.le_iff_lt_or_eq.mp hb with g | g
    · have := OrderedRing.mul_lt_mul_of_pos_left g h
      grind
    · grind
  · grind
private theorem sq_nn (a : K) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0:K)) (b := a) with h | h
  · exact mul_nn h h
  · have := mul_nn (a := -a) (b := -a) (by grind) (by grind); grind
private theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)
private theorem mul_le_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have := mul_nn hc (b := b - a) (by grind); grind
end Exact

/-! ## DPP selection, for every arithmetic -/

section Selection
variable {α : Type} [Num α]

private theorem scan_mem (val : Nat → α) (xs : List Nat) (r : Nat × α) (h : scan val xs = some r) :
    r.1 ∈ xs ∧ r.2 = val r.1 := by
  have key : ∀ (ys : List Nat) (acc : Option (Nat × α)),
      (∀ b, acc = some b → b.1 ∈ xs ∧ b.2 = val b.1) → (∀ y ∈ ys, y ∈ xs) →
      ∀ b, ys.foldl (fun best i =>
        if (match best with | none => Num.lt Num.negInf (val i) | some b => Num.lt b.2 (val i))
        then some (i, val i) else best) acc = some b → b.1 ∈ xs ∧ b.2 = val b.1 := by
    intro ys
    induction ys with
    | nil => intro acc ha _ b hb; exact ha b hb
    | cons y ys ih =>
      intro acc ha hy b hb
      simp only [List.foldl_cons] at hb
      refine ih _ ?_ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) b hb
      intro c hc
      have hm := hy y List.mem_cons_self
      cases acc with
      | none => simp only at hc; split at hc
                · cases hc; exact ⟨hm, rfl⟩
                · cases hc
      | some a => simp only at hc; split at hc
                  · cases hc; exact ⟨hm, rfl⟩
                  · exact ha c hc
  exact key xs none (by simp) (fun _ h => h) r h

private theorem steps_valid (k : Nat → Nat → α) (n f : Nat) (rows : List (Array α))
    (avail : List Nat) (hn : avail.Nodup) :
    (∀ i ∈ (steps k n f rows avail).1, i ∈ avail) ∧ (steps k n f rows avail).1.Nodup ∧
    (steps k n f rows avail).1.length ≤ f := by
  induction f generalizing rows avail with
  | zero => simp [steps]
  | succ f ih =>
    unfold steps
    split
    · simp
    · rename_i b v hs
      split
      · simp
      · have hb := (scan_mem _ _ _ hs).1
        obtain ⟨h1, h2, h3⟩ := ih (rows ++ [newRow k n rows b v]) _ (hn.erase b)
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with h | h
          · exact h ▸ hb
          · exact List.mem_of_mem_erase (h1 i h)
        · refine List.nodup_cons.mpr ⟨fun h => ?_, h2⟩
          exact ((hn.mem_erase_iff).mp (h1 _ h)).1 rfl
        · simp only [List.length_cons]; omega

private theorem first_lt (k : Nat → Nat → α) (n : Nat) (h : n ≠ 0) :
    ((scan (fun i => k i i) (List.range n)).getD (0, Num.negInf)).1 < n := by
  cases hs : scan (fun i => k i i) (List.range n) with
  | none => simp; omega
  | some r => exact List.mem_range.mp (scan_mem _ _ _ hs).1

/-- Every pick is a real index and no index is picked twice. A valid seed does not use up
the budget, so the seeded run may return one extra index, the seed itself. -/
theorem greedy_valid (k : Nat → Nat → α) (n top : Nat) (pin : Option Nat)
    (hp : ∀ p, pin = some p → p < n) :
    (greedy k n top pin).Nodup ∧ (∀ i ∈ greedy k n top pin, i < n) ∧
    (greedy k n top pin).length ≤ top + 1 ∧ (pin = none → (greedy k n top pin).length ≤ top) := by
  unfold greedy greedyRun
  split
  · simp
  · rename_i h
    have hn : n ≠ 0 := by omega
    have ht : top ≠ 0 := by omega
    have aux : ∀ (a : Nat) (v : α) (m : Nat), a < n → m ≤ top + 1 → 0 < m →
        let r := steps k n (m-1) [firstRow k n a v] ((List.range n).erase a)
        (a :: r.1).Nodup ∧ (∀ i ∈ a :: r.1, i < n) ∧ (a :: r.1).length ≤ m := by
      intro a v m ha hm h0
      obtain ⟨h1, h2, h3⟩ := steps_valid k n (m-1) [firstRow k n a v] _
        ((List.nodup_range (n := n)).erase a)
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, h2⟩, ?_, ?_⟩
      · exact ((List.nodup_range.mem_erase_iff).mp (h1 _ h)).1 rfl
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · exact h ▸ ha
        · exact List.mem_range.mp (List.mem_of_mem_erase (h1 i h))
      · simp only [List.length_cons]; omega
    cases hq : pin.filter (fun p => Num.lt eps (k p p)) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      obtain ⟨a, b, c⟩ := aux _ ((scan (fun i => k i i) (List.range n)).getD (0, Num.negInf)).2
        (min top n) (first_lt k n hn) (by omega) (by omega)
      exact ⟨a, b, by omega, fun _ => by omega⟩
    | some p =>
      simp only [Option.isSome_some, ite_true]
      have hp' : p < n := hp p (by
        cases pin with
        | none => simp at hq
        | some q => simp [Option.filter] at hq; simp [hq.2])
      obtain ⟨a, b, c⟩ := aux p (k p p) (min (top+1) n) hp' (by omega) (by omega)
      refine ⟨a, b, by omega, fun h => ?_⟩
      simp [h] at hq

/-- At most `top` posts are selected besides the seed. -/
theorem greedy_budget (k : Nat → Nat → α) (n top : Nat) (pin : Option Nat)
    (hp : ∀ p, pin = some p → p = n - 1 ∧ 0 < n) :
    ((greedy k n top pin).filter fun i => pin ≠ some i).length ≤ top := by
  have hv := greedy_valid k n top pin (fun p h => by have := hp p h; omega)
  cases pin with
  | none => exact Nat.le_trans (List.length_filter_le _ _) (hv.2.2.2 rfl)
  | some p =>
    by_cases hm : p ∈ greedy k n top (some p)
    · have : ((greedy k n top (some p)).filter fun i => some p ≠ some i).length <
          (greedy k n top (some p)).length := by
        rw [List.length_filter_lt_length_iff_exists]
        exact ⟨p, hm, by simp⟩
      omega
    · -- without the pin in the run, the seed was rejected and the budget is `top`
      by_cases h0 : n = 0 ∨ top = 0
      · simp [greedy, greedyRun, h0]
      · have hk : Num.lt eps (k p p) = false := by
          cases hk : Num.lt eps (k p p) with
          | false => rfl
          | true => exact absurd (by simp [greedy, greedyRun, h0, Option.filter, hk]) hm
        have he : greedy k n top (some p) = greedy k n top none := by
          simp [greedy, greedyRun, Option.filter, hk]
        have hl := (greedy_valid k n top none (by simp)).2.2.2 rfl
        rw [he]
        exact Nat.le_trans (List.length_filter_le _ _) hl

private theorem best_mem (val : Nat → α) (xs : List Nat) (b : Nat) (h : best val xs = some b) :
    b ∈ xs := by
  cases xs with
  | nil => simp [best] at h
  | cons x xs =>
    simp only [best, Option.some.injEq] at h
    subst h
    have key : ∀ (ys : List Nat) (a : Nat),
        ys.foldl (fun b i => if Num.lt (val b) (val i) then i else b) a = a ∨
        ys.foldl (fun b i => if Num.lt (val b) (val i) then i else b) a ∈ ys := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        intro a
        simp only [List.foldl_cons, List.mem_cons]
        split
        · rcases ih y with h | h <;> simp [h]
        · rcases ih a with h | h <;> simp [h]
    rcases key xs x with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

private theorem windowLoop_valid (w : Window α) (size : Nat) (pool : Array (Item α)) (q : Nat → α)
    (f : Nat) (recent : List (Item α)) (avail : List Nat) (hn : avail.Nodup)
    (hf : f ≤ avail.length) :
    (∀ i ∈ windowLoop w size pool q f recent avail, i ∈ avail) ∧
    (windowLoop w size pool q f recent avail).Nodup ∧
    (windowLoop w size pool q f recent avail).length = f := by
  induction f generalizing recent avail with
  | zero => simp [windowLoop]
  | succ f ih =>
    unfold windowLoop
    cases hb : best (gain w size pool q recent) avail with
    | none =>
      cases avail with
      | nil => simp at hf
      | cons a as => simp [best] at hb
    | some b =>
      have hm := best_mem _ _ _ hb
      have hl := List.length_erase_of_mem hm
      obtain ⟨h1, h2, h3⟩ := ih ((pool[b]?).toList ++ recent) _ (hn.erase b) (by omega)
      refine ⟨?_, ?_, by simp [h3]⟩
      · intro i hi
        rcases List.mem_cons.mp hi with h | h
        · exact h ▸ hm
        · exact List.mem_of_mem_erase (h1 i h)
      · refine List.nodup_cons.mpr ⟨fun h => ?_, h2⟩
        exact ((hn.mem_erase_iff).mp (h1 _ h)).1 rfl

/-- The sliding window never stops early. It returns exactly min(k, pool) distinct posts,
whatever the similarities are and even if a gain is NaN. Greedy DPP can return fewer. -/
theorem window_fills (w : Window α) (pool : Array (Item α)) (q : Nat → α)
    (context : List (Item α)) (k : Nat) :
    (windowGreedy w pool q context k).length = min k pool.size ∧
    (windowGreedy w pool q context k).Nodup ∧
    ∀ i ∈ windowGreedy w pool q context k, i < pool.size := by
  obtain ⟨h1, h2, h3⟩ := windowLoop_valid w (min w.size (context.length + k)) pool q
    (min k pool.size) (context.take (min w.size (context.length + k))) (List.range pool.size)
    List.nodup_range (by simp; omega)
  exact ⟨h3, h2, fun i hi => List.mem_range.mp (h1 i hi)⟩

private theorem byScore_perm (inputs : Array (Item α)) (xs : List Nat) :
    (byScore inputs xs).Perm xs := List.mergeSort_perm _ _

private theorem filterMap_index_nodup (top : List Nat) (ht : top.Nodup) (xs : List Nat)
    (hx : xs.Nodup) : (xs.filterMap (top[·]?)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hx
    cases h : top[x]? with
    | none => simpa [List.filterMap_cons, h] using ih hc.2
    | some a =>
      simp only [List.filterMap_cons, h]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hc.2⟩
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp hm
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 ht).mp (h.trans he.symm)
      exact hc.1 (this ▸ hy)

private theorem filterMap_index_mem (top xs : List Nat) (i : Nat)
    (h : i ∈ xs.filterMap (top[·]?)) : i ∈ top := by
  obtain ⟨y, _, he⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? he

/-- The reranker selects at most topK distinct inputs, all from the best maxRank. -/
theorem rescore_picks (inputs : Array (Item α)) (seed : Option (Item α)) (history : List (Item α))
    (c : Config α) :
    (rescorePicks inputs seed history c).Nodup ∧
    (rescorePicks inputs seed history c).length ≤ c.topK ∧
    ∀ i ∈ rescorePicks inputs seed history c,
      i < inputs.size ∧ i ∈ (byScore inputs (List.range inputs.size)).take c.maxRank := by
  have hnd : ((byScore inputs (List.range inputs.size)).take c.maxRank).Nodup :=
    (List.take_sublist _ _).nodup ((byScore_perm _ _).nodup_iff.mpr List.nodup_range)
  have hlt : ∀ i ∈ (byScore inputs (List.range inputs.size)).take c.maxRank, i < inputs.size :=
    fun i hi => List.mem_range.mp ((byScore_perm _ _).mem_iff.mp (List.mem_of_mem_take hi))
  unfold rescorePicks
  simp only
  split
  · rename_i w hw
    generalize hp : windowGreedy (α := α) _ _ _ _ _ = picks
    have h := window_fills w
      (((byScore inputs (List.range inputs.size)).take c.maxRank).filterMap (inputs[·]?)).toArray
      (fun i => Num.exp (two *. alphaOf c.theta *. scoreOf
        (((byScore inputs (List.range inputs.size)).take c.maxRank).filterMap (inputs[·]?)).toArray i
        /. fmax (scoreOf (((byScore inputs (List.range inputs.size)).take c.maxRank).filterMap
          (inputs[·]?)).toArray 0) eps)) (seed.toList ++ history) c.topK
    rw [hp] at h
    refine ⟨filterMap_index_nodup _ hnd _ h.2.1, ?_, fun i hi => ?_⟩
    · exact Nat.le_trans (List.length_filterMap_le _ _) (by omega)
    · have := filterMap_index_mem _ _ _ hi; exact ⟨hlt i this, this⟩
  · rename_i hw
    generalize hP : (((byScore inputs (List.range inputs.size)).take c.maxRank).filterMap
      (inputs[·]?)).toArray = pool
    generalize kernel (α := α) _ _ = k
    have hpin : ∀ p, (seed.map fun _ => pool.size) = some p →
        p = (pool ++ seed.toArray).size - 1 ∧ 0 < (pool ++ seed.toArray).size := by
      intro p hp; cases seed with
      | none => simp at hp
      | some s => simp at hp; simp [hp]
    have hv := greedy_valid k (pool ++ seed.toArray).size c.topK (seed.map fun _ => pool.size)
      (fun p h => by have := hpin p h; omega)
    have hb := greedy_budget k (pool ++ seed.toArray).size c.topK (seed.map fun _ => pool.size) hpin
    refine ⟨filterMap_index_nodup _ hnd _ (List.filter_sublist.nodup hv.1), ?_, fun i hi => ?_⟩
    · refine Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans ?_ hb)
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun i _ hi => ?_
      cases seed with
      | none => simp
      | some s => simp at hi ⊢; omega
    · have := filterMap_index_mem _ _ _ hi; exact ⟨hlt i this, this⟩

end Selection

/-! ## Served order and the zero score for everything not selected -/

section Serving
variable {α : Type} [Num α]

private theorem map_fst_zip' {β γ δ : Type} (f : β → δ) (xs : List β) (ys : List γ)
    (h : xs.length = ys.length) : (xs.zip ys).map (fun p => f p.1) = xs.map f := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp at h; simp [ih ys h]

private theorem map_snd_zip' {β γ δ : Type} (f : γ → δ) (xs : List β) (ys : List γ)
    (h : xs.length = ys.length) : (xs.zip ys).map (fun p => f p.2) = ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simp
    | cons y ys => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys => simp at h; simp [ih ys h]

/-- Serving only moves scores between the selected posts. The multiset of scores is that of
the picks. In greedy or window mode, the t-th pick receives the t-th largest score. -/
theorem serve_reassigns (inputs : Array (Item α)) (picks : List Nat) (c : Config α) :
    (serve inputs picks c).map (·.2) = (byScore inputs picks).map (scoreOf inputs) ∧
    ((serve inputs picks c).map (·.2)).Perm (picks.map (scoreOf inputs)) ∧
    ((c.greedyOrder = true ∨ c.window.isSome = true) →
      (serve inputs picks c).map (·.1) = picks.map fun i => ((inputs[i]?.map Item.id).getD 0)) := by
  have hl : (byScore inputs picks).length = picks.length := (byScore_perm _ _).length_eq
  have h1 : (serve inputs picks c).map (·.2) = (byScore inputs picks).map (scoreOf inputs) := by
    simp only [serve, List.map_map, Function.comp_def]
    split
    · exact map_snd_zip' (scoreOf inputs) _ _ hl.symm
    · exact map_snd_zip' (scoreOf inputs) _ _ rfl
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact (byScore_perm _ _).map _
  · intro h
    have : (c.greedyOrder || c.window.isSome) = true := by simpa using h
    simp only [serve, List.map_map, Function.comp_def, this, ite_true]
    exact map_fst_zip' (fun i => ((inputs[i]?.map Item.id).getD 0)) _ _ hl.symm

/-- In the default mode each selected post keeps its own score. DPP only filters. -/
theorem serve_default_keeps_scores (inputs : Array (Item α)) (picks : List Nat) (c : Config α)
    (hg : c.greedyOrder = false) (hw : c.window = none) :
    serve inputs picks c = (byScore inputs picks).map fun i =>
      ((inputs[i]?.map Item.id).getD 0, scoreOf inputs i) := by
  simp only [serve, hg, hw, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  induction byScore inputs picks with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- DPP reads theta only through the clamped weight. Every theta above 1 - 1e-6 therefore gives
the same picks as every other, in both variants and for every rounding. -/
theorem theta_saturates (inputs : Array (Item α)) (seed : Option (Item α))
    (history : List (Item α)) (c : Config α) (s t : α)
    (hs : Num.lt s zero = false) (hs' : Num.lt (one -. eps) s = true)
    (ht : Num.lt t zero = false) (ht' : Num.lt (one -. eps) t = true) :
    rescore inputs seed history { c with theta := s } =
      rescore inputs seed history { c with theta := t } := by
  have h : alphaOf s = alphaOf t := by simp [alphaOf, clamp, hs, hs', ht, ht']
  unfold rescore rescorePicks
  simp only [h]
  rfl

private theorem lookup_none {β : Type} (id : Nat) (xs : List (Nat × β))
    (h : id ∉ xs.map (·.1)) : lookup id xs = none := by
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, List.mem_reverse]
  intro p hp he
  exact h (List.mem_map.mpr ⟨p, hp, by simpa using he⟩)

private theorem lookup_mem {β : Type} (id : Nat) (xs : List (Nat × β)) (b : β)
    (h : lookup id xs = some b) : (id, b) ∈ xs := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have h1 := List.mem_of_find?_eq_some hp
  have h2 := List.find?_some hp
  simp at h1 h2
  simpa [← h2] using h1

private theorem rescore_ids (inputs : Array (Item α)) (seed : Option (Item α))
    (history : List (Item α)) (c : Config α) :
    (rescore inputs seed history c).length ≤ c.topK ∧
    ∀ t ∈ (rescore inputs seed history c).map (·.1), ∃ x ∈ inputs.toList, x.id = t := by
  unfold rescore
  split
  · simp
  · obtain ⟨h1, h2, h3⟩ := rescore_picks inputs seed history c
    generalize hp : rescorePicks inputs seed history c = picks at *
    have hl : (byScore inputs picks).length = picks.length := (byScore_perm _ _).length_eq
    constructor
    · simp only [serve, List.length_map, List.length_zip]; omega
    · intro t ht
      simp only [serve, List.map_map, List.mem_map, Function.comp_def] at ht
      obtain ⟨⟨o, s⟩, hm, rfl⟩ := ht
      have ho := (List.of_mem_zip hm).1
      have hin : o ∈ picks := by
        split at ho
        · exact ho
        · exact (byScore_perm _ _).mem_iff.mp ho
      have hs := (h3 o hin).1
      exact ⟨inputs[o], Array.getElem_mem_toList hs, by simp [hs]⟩

private theorem buildInputs_ids (st : Store α) (m : Nat) (cands : List (Cand α))
    (scores : List (Option α)) (x : Item α) (h : x ∈ buildInputs st m cands scores) :
    ∃ (i : Nat) (c : Cand α) (s : α), cands[i]? = some c ∧ scores[i]? = some (some s) ∧ c.tweet = x.id := by
  simp only [buildInputs, List.mem_map] at h
  obtain ⟨⟨i, c, s⟩, hm, rfl⟩ := h
  have hm := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hm)
  simp only [scored, List.mem_filterMap] at hm
  obtain ⟨⟨⟨c', s'⟩, j⟩, hz, he⟩ := hm
  have hz := List.mem_zipIdx' hz
  cases s' with
  | none => simp at he
  | some v =>
    simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hlt, hget⟩ := hz
    refine ⟨j, c', v, ?_⟩
    simp only [List.length_zip] at hlt
    simp only [List.getElem_zip, Prod.mk.injEq] at hget
    have h1 : j < cands.length := by omega
    have h2 : j < scores.length := by omega
    simp [h1, h2, ← hget.1, ← hget.2]

/-- After DPP at most topK tweet IDs keep a score, and each belongs to a candidate that had
one. Every other candidate is returned with the score zero, not removed. -/
theorem dpp_zeroes_the_rest (st : Store α) (c : Config α) (r : Request α)
    (scores : List (Option α)) :
    (rankDpp st c r scores).length = r.cands.length ∧
    ∃ kept : List Nat, kept.length ≤ c.topK ∧
      (∀ t ∈ kept, ∃ (i : Nat) (x : Cand α) (s : α),
        r.cands[i]? = some x ∧ scores[i]? = some (some s) ∧ x.tweet = t) ∧
      ∀ (i : Nat) (x : Cand α), r.cands[i]? = some x → x.tweet ∉ kept →
        (rankDpp st c r scores)[i]? = some zero := by
  refine ⟨by simp [rankDpp], ?_⟩
  unfold rankDpp
  generalize hh : (match c.window with
    | some w => historyInputs st r.now r.history w.size | none => []) = hist
  obtain ⟨h1, h2⟩ := rescore_ids (buildInputs st c.maxRank r.cands scores).toArray
    (seedInput st r.seed) hist c
  refine ⟨(rescore (buildInputs st c.maxRank r.cands scores).toArray (seedInput st r.seed)
    hist c).map (·.1), by rw [List.length_map]; exact h1, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := h2 t ht
    exact buildInputs_ids st c.maxRank r.cands scores x (by simpa using hx)
  · intro i x hx hn
    simp [hx, lookup_none _ _ hn]

/-- With unique tweet IDs, a candidate that enters DPP without a score leaves with zero. -/
theorem unscored_gets_zero (st : Store α) (c : Config α) (r : Request α)
    (scores : List (Option α)) (hu : (r.cands.map Cand.tweet).Nodup) (i : Nat) (x : Cand α)
    (hx : r.cands[i]? = some x) (hs : scores[i]? = some none) :
    (rankDpp st c r scores)[i]? = some zero := by
  obtain ⟨_, kept, _, h2, h3⟩ := dpp_zeroes_the_rest st c r scores
  refine h3 i x hx fun hm => ?_
  obtain ⟨j, y, s, hy, hsj, ht⟩ := h2 _ hm
  have : (r.cands.map Cand.tweet)[i]? = (r.cands.map Cand.tweet)[j]? := by simp [hx, hy, ht]
  have hi : i < (r.cands.map Cand.tweet).length := by
    simpa using (List.getElem?_eq_some_iff.mp hx).1
  have := (List.Nodup.getElem?_inj hi hu).mp this
  subst this
  simp [hs] at hsj

end Serving

/-! ## DPP in exact arithmetic -/

section ExactDpp
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

def at0 (r : Array K) (i : Nat) : K := r[i]?.getD 0

-- Covariance of a and x left after the rows so far.
def rc (k : Nat → Nat → K) (rows : List (Array K)) (a x : Nat) : K :=
  rows.foldl (fun s r => s - at0 r a * at0 r x) (k a x)

private theorem cell_ex (r : Array K) (i : Nat) : @cell K (ex F) r i = at0 r i := by
  simp only [cell, at0, zero_ex]

private theorem resid_ex (k : Nat → Nat → K) (rows : List (Array K)) (i : Nat) :
    @resid K (ex F) k rows i = rc k rows i i := by
  simp only [resid, rc, cell_ex, ex_sub, ex_mul]

private theorem newRow_ex (k : Nat → Nat → K) (n : Nat) (rows : List (Array K)) (b x : Nat) (v : K)
    (hx : x < n) : at0 (@newRow K (ex F) k n rows b v) x = rc k rows b x / F.sqrt v := by
  simp only [newRow, at0, rc, cell_ex, ex_sub, ex_mul, ex_div, ex_sqrt]
  simp [hx]

private theorem firstRow_ex (k : Nat → Nat → K) (n f x : Nat) (v : K) (hx : x < n)
    (hv : @eps K (ex F) < F.sqrt v) :
    at0 (@firstRow K (ex F) k n f v) x = k f x / F.sqrt v := by
  simp only [firstRow, at0, ex_div, ex_sqrt, ex_lt, hv, decide_true, ite_true]
  simp [hx]

private theorem rc_append (k : Nat → Nat → K) (rows : List (Array K)) (r : Array K) (a x : Nat) :
    rc k (rows ++ [r]) a x = rc k rows a x - at0 r a * at0 r x := by
  simp [rc]

private theorem rc_symm (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (rows : List (Array K))
    (a x : Nat) : rc k rows a x = rc k rows x a := by
  unfold rc
  rw [hk a x]
  generalize k x a = z
  induction rows generalizing z with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [show at0 r a * at0 r x = at0 r x * at0 r a by grind]
    exact ih _

-- Item i is a scaled copy of item p under the kernel.
def Copy (k : Nat → Nat → K) (n i p : Nat) : Prop := ∃ c, ∀ x, x < n → k i x = c * k p x

private theorem rc_scale (k : Nat → Nat → K) (rows : List (Array K)) (i p x : Nat) (c : K)
    (h0 : k i x = c * k p x) (hr : ∀ r ∈ rows, at0 r i = c * at0 r p) :
    rc k rows i x = c * rc k rows p x := by
  unfold rc
  rw [h0]
  generalize k p x = z
  induction rows generalizing z with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [hr r List.mem_cons_self,
      show c * z - c * at0 r p * at0 r x = c * (z - at0 r p * at0 r x) by grind]
    exact ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) _

-- P has been explained by the rows, and every row respects scaled copies.
structure Inv (k : Nat → Nat → K) (n : Nat) (rows : List (Array K)) (P : List Nat) : Prop where
  done : ∀ p ∈ P, ∀ x, x < n → rc k rows p x = 0
  copy : ∀ i p c, i < n → p < n → (∀ x, x < n → k i x = c * k p x) →
    ∀ r ∈ rows, at0 r i = c * at0 r p

private theorem inv_step (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (n : Nat)
    (rows : List (Array K)) (P : List Nat) (b : Nat) (hb : b < n) (hP : ∀ p ∈ P, p < n)
    (inv : Inv k n rows P) (r : Array K) (s : K) (hs : s * s = rc k rows b b)
    (h0 : 0 < rc k rows b b) (hr : ∀ x, x < n → at0 r x = rc k rows b x / s) :
    Inv k n (rows ++ [r]) (b :: P) := by
  have hne : s ≠ 0 := by intro h; rw [h] at hs; grind
  constructor
  · intro p hp x hx
    rw [rc_append]
    rcases List.mem_cons.mp hp with h | h
    · subst h
      rw [hr p hb, hr x hx]
      have : rc k rows p p / s * (rc k rows p x / s) = rc k rows p x := by
        rw [← hs]; grind
      grind
    · rw [inv.done p h x hx, hr p (hP p h), rc_symm k hk rows b p, inv.done p h b hb]
      grind
  · intro i p c hi hp hc q hq
    rcases List.mem_append.mp hq with h | h
    · exact inv.copy i p c hi hp hc q h
    · rw [List.mem_singleton.mp h, hr i hi, hr p hp, rc_symm k hk rows b i, rc_symm k hk rows b p,
        rc_scale k rows i p b c (hc b hb) (inv.copy i p c hi hp hc)]
      grind

private theorem copy_blocked (k : Nat → Nat → K) (n : Nat) (rows : List (Array K)) (P : List Nat)
    (inv : Inv k n rows P) (hP : ∀ p ∈ P, p < n) (i p : Nat) (hi : i < n) (hp : p ∈ P)
    (hc : Copy k n i p) : rc k rows i i = 0 := by
  obtain ⟨c, hc⟩ := hc
  rw [rc_scale k rows i p i c (hc i hi) (inv.copy i p c hi (hP p hp) hc), inv.done p hp i hi]
  grind

private theorem steps_exact (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (n : Nat)
    (hs : ∀ v, 0 < v → F.sqrt v * F.sqrt v = v) (f : Nat) (rows : List (Array K))
    (avail P : List Nat) (ha : ∀ i ∈ avail, i < n) (hP : ∀ p ∈ P, p < n) (inv : Inv k n rows P) :
    let out := @steps K (ex F) k n f rows avail
    (∀ i ∈ out.1, ∀ p ∈ P, ¬ Copy k n i p) ∧ out.1.Pairwise (fun p i => ¬ Copy k n i p) ∧
    ∀ p ∈ P ++ out.1, ∀ x, x < n → rc k out.2 p x = 0 := by
  induction f generalizing rows avail P with
  | zero => simp only [steps]; exact ⟨by simp, by simp, by simpa using inv.done⟩
  | succ f ih =>
    simp only [steps]
    split
    · exact ⟨by simp, by simp, by simpa using inv.done⟩
    · rename_i b v hb
      obtain ⟨hm, hv⟩ := @scan_mem K (ex F) _ _ _ hb
      simp only at hm hv
      rw [resid_ex] at hv
      split
      · exact ⟨by simp, by simp, by simpa using inv.done⟩
      · rename_i hle
        rw [ex_le, decide_eq_true_eq] at hle
        have hpos : 0 < v := by have := eps_pos F; grind
        have hbn := ha b hm
        have inv' := inv_step k hk n rows P b hbn hP inv (@newRow K (ex F) k n rows b v) (F.sqrt v)
          (by rw [hs v hpos, hv]) (hv ▸ hpos) (fun x hx => newRow_ex F k n rows b x v hx)
        obtain ⟨h1, h2, h3⟩ := ih (rows ++ [@newRow K (ex F) k n rows b v]) (avail.erase b) (b :: P)
          (fun i hi => ha i (List.mem_of_mem_erase hi))
          (fun p hp => (List.mem_cons.mp hp).elim (· ▸ hbn) (hP p)) inv'
        refine ⟨?_, ?_, ?_⟩
        · intro i hi p hp hc
          rcases List.mem_cons.mp hi with h | h
          · subst h
            have := copy_blocked k n rows P inv hP i p hbn hp hc
            grind
          · exact h1 i h p (List.mem_cons_of_mem _ hp) hc
        · exact List.pairwise_cons.mpr ⟨fun i hi => h1 i hi b List.mem_cons_self, h2⟩
        · intro p hp
          refine h3 p ?_
          simp only [List.mem_append, List.mem_cons] at hp ⊢
          grind

/-- Exact. Each round takes an available item with the largest remaining variance, the
largest relative gain in determinant. -/
theorem scan_max (val : Nat → K) (xs : List Nat) (hne : xs ≠ [])
    (hbot : ∀ i ∈ xs, F.bottom < val i) :
    ∃ r, @scan K (ex F) val xs = some r ∧ r.1 ∈ xs ∧ r.2 = val r.1 ∧ ∀ i ∈ xs, val i ≤ r.2 := by
  have key : ∀ (ys : List Nat) (a : Nat × K), ∃ r,
      ys.foldl (fun best i =>
        if (match best with
          | none => @Num.lt K (ex F) (@Num.negInf K (ex F)) (val i)
          | some b => @Num.lt K (ex F) b.2 (val i))
        then some (i, val i) else best) (some a) = some r ∧ a.2 ≤ r.2 ∧ ∀ i ∈ ys, val i ≤ r.2 := by
    intro ys
    induction ys with
    | nil => intro a; exact ⟨a, rfl, by grind, by simp⟩
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons, ex_lt, decide_eq_true_eq]
      by_cases h : a.2 < val y
      · obtain ⟨r, h1, h2, h3⟩ := ih (y, val y)
        refine ⟨r, by simpa [h, ex_lt] using h1, by grind, ?_⟩
        intro i hi; rcases List.mem_cons.mp hi with g | g
        · subst g; exact h2
        · exact h3 i g
      · obtain ⟨r, h1, h2, h3⟩ := ih a
        refine ⟨r, by simpa [h, ex_lt] using h1, h2, ?_⟩
        intro i hi; rcases List.mem_cons.mp hi with g | g
        · subst g; grind
        · exact h3 i g
  cases xs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    obtain ⟨r, h1, h2, h3⟩ := key xs (x, val x)
    have hs : @scan K (ex F) val (x :: xs) = some r := by
      have hx := hbot x List.mem_cons_self
      simp only [scan, List.foldl_cons, ex_lt, ex_negInf, decide_eq_true_eq, hx, ite_true] at h1 ⊢
      exact h1
    have hm := @scan_mem K (ex F) _ _ _ hs
    refine ⟨r, hs, hm.1, hm.2, ?_⟩
    intro i hi; rcases List.mem_cons.mp hi with g | g
    · subst g; exact h2
    · exact h3 i g

private theorem greedy_exact (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (n top : Nat)
    (pin : Option Nat) (hp : ∀ p, pin = some p → p < n)
    (hs : ∀ v, 0 < v → F.sqrt v * F.sqrt v = v)
    (hd : ∀ i, i < n → 0 < k i i ∧ @eps K (ex F) < F.sqrt (k i i))
    (hbot : ∀ i, i < n → F.bottom < k i i) :
    let out := @greedyRun K (ex F) k n top pin
    out.1.Pairwise (fun p i => ¬ Copy k n i p) ∧
    ∀ p ∈ out.1, ∀ x, x < n → rc k out.2 p x = 0 := by
  simp only [greedyRun]
  split
  · simp
  · rename_i h
    have aux : ∀ (a : Nat) (m : Nat), a < n →
        let r := @steps K (ex F) k n m [@firstRow K (ex F) k n a (k a a)] ((List.range n).erase a)
        (a :: r.1).Pairwise (fun p i => ¬ Copy k n i p) ∧
        ∀ p ∈ a :: r.1, ∀ x, x < n → rc k r.2 p x = 0 := by
      intro a m ha
      have base : Inv k n [] [] := ⟨by simp, by simp⟩
      have inv := inv_step k hk n [] [] a ha (by simp) base (@firstRow K (ex F) k n a (k a a))
        (F.sqrt (k a a)) (hs _ (hd a ha).1) (hd a ha).1
        (fun x hx => firstRow_ex F k n a x _ hx (hd a ha).2)
      obtain ⟨h1, h2, h3⟩ := steps_exact F k hk n hs m [@firstRow K (ex F) k n a (k a a)]
        ((List.range n).erase a) [a]
        (fun i hi => List.mem_range.mp (List.mem_of_mem_erase hi)) (by simpa using ha) inv
      exact ⟨List.pairwise_cons.mpr ⟨fun i hi => h1 i hi a (by simp), h2⟩, by simpa using h3⟩
    cases hq : pin.filter (fun p => @Num.lt K (ex F) (@eps K (ex F)) (k p p)) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      have hsome : ∃ r, @scan K (ex F) (fun i => k i i) (List.range n) = some r := by
        obtain ⟨r, hr, _⟩ := scan_max F (fun i => k i i) (List.range n) (by simp; omega)
          (fun i hi => hbot i (List.mem_range.mp hi))
        exact ⟨r, hr⟩
      obtain ⟨⟨a, v⟩, hr⟩ := hsome
      obtain ⟨hm, hv⟩ := @scan_mem K (ex F) _ _ _ hr
      simp only at hm hv
      rw [hr]
      simp only [Option.getD_some]
      subst hv
      exact aux a _ (List.mem_range.mp hm)
    | some p =>
      simp only [Option.isSome_some, ite_true]
      refine aux p _ (hp p ?_)
      cases pin with
      | none => simp at hq
      | some q => simp [Option.filter] at hq; simp [hq.2]

private theorem rc_sum (k : Nat → Nat → K) (rows : List (Array K)) (a x : Nat) :
    k a x = rc k rows a x + rows.foldl (fun s r => s + at0 r a * at0 r x) 0 := by
  have : ∀ (rows : List (Array K)) (u v : K),
      u + v = rows.foldl (fun s r => s - at0 r a * at0 r x) u +
        rows.foldl (fun s r => s + at0 r a * at0 r x) v := by
    intro rows
    induction rows with
    | nil => intro u v; rfl
    | cons r rs ih =>
      intro u v
      simp only [List.foldl_cons]
      rw [← ih]; grind
  have h := this rows (k a x) 0
  unfold rc
  grind

/-- Exact. The incremental update is a Cholesky factorization of the selected kernel: for
every pick p and item x, the kernel entry is the inner product of their columns. -/
theorem greedy_is_cholesky (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (n top : Nat)
    (pin : Option Nat) (hp : ∀ p, pin = some p → p < n)
    (hs : ∀ v, 0 < v → F.sqrt v * F.sqrt v = v)
    (hd : ∀ i, i < n → 0 < k i i ∧ @eps K (ex F) < F.sqrt (k i i))
    (hbot : ∀ i, i < n → F.bottom < k i i) (p : Nat)
    (hm : p ∈ @greedy K (ex F) k n top pin) (x : Nat) (hx : x < n) :
    k p x = (@greedyRun K (ex F) k n top pin).2.foldl (fun s r => s + at0 r p * at0 r x) 0 := by
  have := (greedy_exact F k hk n top pin hp hs hd hbot).2 p hm x hx
  have h := rc_sum k (@greedyRun K (ex F) k n top pin).2 p x
  grind

/-- Exact. Once an item is picked, no scaled copy of it is picked later. -/
theorem copies_never_follow (k : Nat → Nat → K) (hk : ∀ a b, k a b = k b a) (n top : Nat)
    (pin : Option Nat) (hp : ∀ p, pin = some p → p < n)
    (hs : ∀ v, 0 < v → F.sqrt v * F.sqrt v = v)
    (hd : ∀ i, i < n → 0 < k i i ∧ @eps K (ex F) < F.sqrt (k i i))
    (hbot : ∀ i, i < n → F.bottom < k i i) :
    (@greedy K (ex F) k n top pin).Pairwise (fun p i => ¬ Copy k n i p) :=
  (greedy_exact F k hk n top pin hp hs hd hbot).1

/-- The kernel is symmetric for every arithmetic, because one triangle is mirrored. -/
theorem kernel_symm {α : Type} [Num α] (q : Nat → α) (item : Nat → Option (Item α)) (a b : Nat) :
    kernel q item a b = kernel q item b a := by
  unfold kernel
  by_cases h : a = b
  · subst h; rfl
  · by_cases g : a < b
    · simp [h, g, Ne.symm h, Nat.not_lt.mpr (Nat.le_of_lt g)]
    · have : b < a := by omega
      simp [h, g, Ne.symm h, this]

private theorem dot_comm (a b : Array K) : @dot K (ex F) a b = @dot K (ex F) b a := by
  unfold dot
  generalize a.toList = xs
  generalize b.toList = ys
  generalize @zero K (ex F) = z
  induction xs generalizing ys z with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [show @Num.mul32 K (ex F) x y = @Num.mul32 K (ex F) y x from by
        show x * y = y * x; grind]
      exact ih _ _

/-- Exact. Two candidates with the same embedding never both survive greedy DPP. A repost
and its source resolve to one embedding, so they are such a pair. -/
theorem twins_not_both (q : Nat → K) (item : Nat → Option (Item K)) (n top : Nat)
    (pin : Option Nat) (hp : ∀ p, pin = some p → p < n)
    (hs : ∀ v, 0 < v → F.sqrt v * F.sqrt v = v)
    (hq : ∀ i, i < n → 0 < q i ∧ @eps K (ex F) < F.sqrt (q i * q i) ∧ F.bottom < q i * q i)
    (i j : Nat) (hij : i ≠ j) (hi : i < n) (hj : j < n) (a b : Item K)
    (ha : item i = some a) (hb : item j = some b) (he : a.emb = b.emb) (hn : a.norm = b.norm)
    (hu : @dot K (ex F) a.emb a.emb = a.norm * a.norm)
    (hd : @eps K (ex F) < a.norm * a.norm) :
    ¬ (i ∈ @greedy K (ex F) (@kernel K (ex F) q item) n top pin ∧
       j ∈ @greedy K (ex F) (@kernel K (ex F) q item) n top pin) := by
  have hdiag : ∀ i, @kernel K (ex F) q item i i = q i * q i := by
    intro i; simp only [kernel, ite_true, ex_mul]
  have hcell : ∀ x y, x ≠ y → @kernel K (ex F) q item x y = @kernelCell K (ex F) q item x y := by
    intro x y hxy
    have sw : @kernelCell K (ex F) q item x y = @kernelCell K (ex F) q item y x := by
      unfold kernelCell
      cases item x <;> cases item y <;> simp only []
      simp only [ex_mul, ex_div, ex_lt]
      rw [dot_comm]
      rename_i s t
      rw [show s.norm * t.norm = t.norm * s.norm by grind, show q x * q y = q y * q x by grind]
    unfold kernel
    simp only [hxy, ite_false]
    split
    · rfl
    · exact sw.symm
  have h0 := eps_pos F
  have copy : ∀ i j (a b : Item K), i ≠ j → i < n → j < n → item i = some a → item j = some b →
      a.emb = b.emb → a.norm = b.norm → @dot K (ex F) a.emb a.emb = a.norm * a.norm →
      @eps K (ex F) < a.norm * a.norm → Copy (@kernel K (ex F) q item) n i j := by
    intro i j a b hij hi hj ha hb he hn hu hd
    refine ⟨q i / q j, fun x hx => ?_⟩
    have hqj := (hq j hj).1
    have cosone : @kernelCell K (ex F) q item i j = q i * q j := by
      simp only [kernelCell, ha, hb, ex_mul, ex_div, ex_lt, ← he, ← hn, hu, hd, decide_true, ite_true]
      grind
    by_cases hxi : x = i
    · subst hxi
      rw [hdiag, @kernel_symm K (ex F), hcell x j hij, cosone]; grind
    · by_cases hxj : x = j
      · subst hxj
        rw [hdiag, hcell i x hij, cosone]; grind
      · rw [hcell i x (Ne.symm hxi), hcell j x (Ne.symm hxj)]
        simp only [kernelCell, ha, hb]
        cases item x with
        | none => simp only [zero_ex]; grind
        | some c =>
          simp only [ex_mul, ex_div, ex_lt, he, hn]
          generalize (if decide (@eps K (ex F) < b.norm * c.norm) = true then _ else _ : K) = z
          grind
  intro ⟨h1, h2⟩
  have hpw := copies_never_follow F (@kernel K (ex F) q item) (@kernel_symm K (ex F) q item) n top pin
    hp hs (fun i hi => by rw [hdiag]; exact ⟨OrderedRing.mul_pos (hq i hi).1 (hq i hi).1, (hq i hi).2.1⟩)
    (fun i hi => by rw [hdiag]; exact (hq i hi).2.2)
  have cij := copy i j a b hij hi hj ha hb he hn hu hd
  have cji := copy j i b a (Ne.symm hij) hj hi hb ha he.symm hn.symm (by rw [← he, ← hn]; exact hu)
    (by rw [← hn]; exact hd)
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem h2
  have hpw := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_trichotomy u v with h | h | h
  · exact hpw u v hu hv h cji
  · subst h; exact hij rfl
  · exact hpw v u hv hu h cij

end ExactDpp

/-! ## First pick, window gains and served order in exact arithmetic -/

section ExactWindow
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

/-- Exact. Whatever theta is configured, its weight stays between 0 and 499999.5, a larger
theta never lowers it, and the published 0.65 gives 13/14. -/
theorem theta_bounds (s t : K) :
    0 ≤ @alphaOf K (ex F) t ∧ @alphaOf K (ex F) t ≤ 999999 / 2 ∧
    (s ≤ t → @alphaOf K (ex F) s ≤ @alphaOf K (ex F) t) ∧
    (t ≤ 0 → @alphaOf K (ex F) t = 0) ∧ (1 ≤ t → @alphaOf K (ex F) t = 999999 / 2) ∧
    @alphaOf K (ex F) (ratio 65 2) = 13 / 14 := by
  have e : ∀ x : K, @alphaOf K (ex F) x =
      (if x < 0 then 0 else if 1 - 1/1000000 < x then 1 - 1/1000000 else x) /
        (2 * (1 - (if x < 0 then 0 else if 1 - 1/1000000 < x then 1 - 1/1000000 else x))) := by
    intro x
    unfold alphaOf clamp
    simp only [ex_lt, ex_sub, ex_mul, ex_div, zero_ex, one_ex, two_ex, eps_ex, decide_eq_true_eq]
  have mono : ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 - 1/1000000 →
      x / (2 * (1 - x)) ≤ y / (2 * (1 - y)) := by
    intro x y h0 h1 h2
    have hx : 0 < 2 * (1 - x) := by grind
    have hy : 0 < 2 * (1 - y) := by grind
    have hp := OrderedRing.mul_pos hx hy
    have hd := mul_nn (a := y - x) (b := 1 / (2 * (1 - x) * (2 * (1 - y)))) (by grind)
      (by have := div_pos' (a := (1:K)) (by grind) hp; grind)
    have : y / (2 * (1 - y)) - x / (2 * (1 - x)) =
        2 * ((y - x) * (1 / (2 * (1 - x) * (2 * (1 - y))))) := by
      have a1 : (1 - x) ≠ 0 := by grind
      have a2 : (1 - y) ≠ 0 := by grind
      grind
    grind
  have top : (1 - 1/1000000 : K) / (2 * (1 - (1 - 1/1000000))) = 999999 / 2 := by grind
  have bot : (0 : K) / (2 * (1 - 0)) = 0 := by grind
  have rng : ∀ x : K, let c := (if x < 0 then 0 else if 1 - 1/1000000 < x then 1 - 1/1000000 else x)
      0 ≤ c ∧ c ≤ 1 - 1/1000000 := by intro x; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mono 0 _ (by grind) (rng t).1 (rng t).2
    rwa [bot, ← e] at this
  · rw [e, ← top]; exact mono _ _ (rng t).1 (rng t).2 (by grind)
  · intro h; rw [e, e]; exact mono _ _ (rng s).1 (by grind) (rng t).2
  · intro h
    have : (if t < 0 then 0 else if 1 - 1/1000000 < t then 1 - 1/1000000 else t) = 0 := by grind
    rw [e, this, bot]
  · intro h
    have h0 : ¬ t < 0 := by grind
    have h1 : 1 - 1/1000000 < t := by grind
    have := e t
    simp only [h0, h1, ite_true, ite_false] at this
    rw [this]; exact top
  · have hr : (ratio 65 2 : K) = 65 / 100 := by simp only [ratio]; grind
    have h0 : ¬ (65 / 100 : K) < 0 := by grind
    have h1 : ¬ (1 - 1/1000000 : K) < 65 / 100 := by grind
    have := e (65 / 100)
    simp only [h0, h1, ite_false] at this
    rw [hr, this]
    have : (65 / 100 : K) / (2 * (1 - 65 / 100)) = 13 / 14 := by grind
    exact this

/-- Exact. If item 0 has the largest diagonal entry, as when the pool is sorted by score,
an unseeded run picks it first. The kernel's diagonal follows the score when embeddings are
unit length and theta is positive. In the window variant and with a seed this says nothing. -/
theorem top_post_first (k : Nat → Nat → K) (n top : Nat) (hn : 0 < n) (ht : 0 < top)
    (hbot : ∀ i, i < n → F.bottom < k i i) (hmax : ∀ i, i < n → k i i ≤ k 0 0) :
    (@greedy K (ex F) k n top none).head? = some 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ ys : List Nat, (∀ i ∈ ys, k i i ≤ k 0 0) →
      ys.foldl (fun (best : Option (Nat × K)) i =>
        if (match best with
          | none => @Num.lt K (ex F) (@Num.negInf K (ex F)) (k i i)
          | some b => @Num.lt K (ex F) b.2 (k i i))
        then some (i, k i i) else best) (some (0, k 0 0)) = some (0, k 0 0) := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro h
      have hy := h y List.mem_cons_self
      have : ¬ k 0 0 < k y y := by grind
      simp only [List.foldl_cons, ex_lt, decide_eq_true_eq, this, ite_false]
      simpa only [ex_lt, decide_eq_true_eq] using ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
  have hs : @scan K (ex F) (fun i => k i i) (List.range (m+1)) = some (0, k 0 0) := by
    have h0 := hbot 0 (by omega)
    have := key ((List.range m).map Nat.succ) (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact hmax _ (by have := List.mem_range.mp hj; omega))
    simp only [scan, List.range_succ_eq_map, List.foldl_cons, ex_lt, ex_negInf, decide_eq_true_eq,
      h0, ite_true] at this ⊢
    exact this
  have h1 : ¬ (m + 1 = 0 ∨ top = 0) := by omega
  simp only [greedy, greedyRun, h1, ite_false, Option.filter_none, Option.isSome_none,
    Bool.false_eq_true, hs, Option.getD_some, List.head?_cons]

private theorem fmin_ex (a b : K) : @fmin K (ex F) a b = if b < a then b else a := by
  simp only [fmin, ex_nan, ex_lt, Bool.false_eq_true, ite_false, decide_eq_true_eq]

private theorem fmax_ex (a b : K) : @fmax K (ex F) a b = if a < b then b else a := by
  simp only [fmax, ex_nan, ex_lt, Bool.false_eq_true, ite_false, decide_eq_true_eq]

private theorem weight_unit (hpow : ∀ a b, 0 ≤ F.pow a b) (w : Window K) (d : Nat) :
    0 ≤ @windowWeight K (ex F) w d ∧ @windowWeight K (ex F) w d ≤ 1 := by
  unfold windowWeight
  split
  · rw [fmin_ex, one_ex]
    have h : 0 ≤ @Num.pow K (ex F) (@Num.lit K (ex F) 5 1)
      (@Num.div K (ex F) (@Num.ofInt K (ex F) d) w.half) := hpow _ _
    generalize @Num.pow K (ex F) _ _ = z at *
    split <;> grind
  · rw [one_ex]; grind

private theorem penalty_unit (w : Window K) (hl : 0 ≤ w.lambda) (a c : Item K) :
    0 ≤ @penalty K (ex F) w a c ∧ @penalty K (ex F) w a c ≤ 1 := by
  simp only [penalty, fmin_ex, one_ex, ex_add, ex_mul]
  have h := sq_nn (@cosine K (ex F) a c)
  have h2 : 0 ≤ (if (a.l1.isSome && a.l1 == c.l1) = true then w.lambda else @zero K (ex F)) := by
    split
    · exact hl
    · rw [zero_ex]; grind
  generalize (if (a.l1.isSome && a.l1 == c.l1) = true then w.lambda else @zero K (ex F)) = z at *
  generalize @cosine K (ex F) a c * @cosine K (ex F) a c = y at *
  split <;> grind

/-- Exact. Similar posts nearby can only lower a gain, and never below zero. -/
theorem window_gain_bounds (hpow : ∀ a b, 0 ≤ F.pow a b) (w : Window K) (hl : 0 ≤ w.lambda)
    (size : Nat) (pool : Array (Item K)) (q : Nat → K) (recent : List (Item K)) (i : Nat)
    (hq : 0 ≤ q i) :
    0 ≤ @gain K (ex F) w size pool q recent i ∧ @gain K (ex F) w size pool q recent i ≤ q i := by
  unfold gain
  split
  · exact ⟨hq, by grind⟩
  · rename_i c hc
    have key : ∀ (xs : List (Item K × Nat)) (g : K), 0 ≤ g → g ≤ q i →
        let out := xs.foldl (fun g (p : Item K × Nat) => @Num.mul K (ex F) g
          (@Num.sub K (ex F) (@one K (ex F)) (@Num.mul K (ex F) (@windowWeight K (ex F) w p.2)
            (@penalty K (ex F) w p.1 c)))) g
        0 ≤ out ∧ out ≤ q i := by
      intro xs
      induction xs with
      | nil => intro g h1 h2; exact ⟨h1, h2⟩
      | cons x xs ih =>
        intro g h1 h2
        simp only [List.foldl_cons]
        obtain ⟨a1, a2⟩ := weight_unit F hpow w x.2
        obtain ⟨b1, b2⟩ := penalty_unit F w hl x.1 c
        have hp := mul_nn a1 b1
        have hp1 : @windowWeight K (ex F) w x.2 * @penalty K (ex F) w x.1 c ≤ 1 := by
          have := mul_le_left b2 a1; grind
        simp only [ex_mul, ex_sub, one_ex] at ih ⊢
        generalize @windowWeight K (ex F) w x.2 * @penalty K (ex F) w x.1 c = z at *
        have h3 := mul_nn h1 (b := 1 - z) (by grind)
        have h4 := mul_nn h1 hp
        exact ih _ h3 (by grind)
    exact key _ _ hq (by grind)

/-- Exact. A post identical to the one directly above it has gain zero, so any post with a
positive gain is taken before it. -/
theorem window_twin_gain_zero (w : Window K) (h0 : ∀ a, F.pow a 0 = 1) (hl : 0 ≤ w.lambda)
    (size : Nat) (hs : 0 < size) (pool : Array (Item K)) (q : Nat → K) (above : Item K)
    (recent : List (Item K)) (i : Nat) (c : Item K) (hc : pool[i]? = some c)
    (hcos : @cosine K (ex F) above c = 1) :
    @gain K (ex F) w size pool q (above :: recent) i = 0 := by
  have hw : @windowWeight K (ex F) w 0 = 1 := by
    unfold windowWeight
    split
    · have : @Num.pow K (ex F) (@Num.lit K (ex F) 5 1)
          (@Num.div K (ex F) (@Num.ofInt K (ex F) (0:Nat)) w.half) = 1 := by
        have e : @Num.div K (ex F) (@Num.ofInt K (ex F) (0:Nat)) w.half = 0 := by
          show (Ring.intCast (α := K)).intCast ((0:Nat):Int) / w.half = 0
          have : (Ring.intCast (α := K)).intCast ((0:Nat):Int) = 0 := by grind
          rw [this]; grind
        rw [e]; exact h0 _
      rw [this, fmin_ex, one_ex]; grind
    · exact one_ex F
  have hp : @penalty K (ex F) w above c = 1 := by
    simp only [penalty, fmin_ex, one_ex, ex_add, ex_mul, hcos]
    have h2 : 0 ≤ (if (above.l1.isSome && above.l1 == c.l1) = true then w.lambda else @zero K (ex F)) := by
      split
      · exact hl
      · rw [zero_ex]; grind
    generalize (if (above.l1.isSome && above.l1 == c.l1) = true then w.lambda
      else @zero K (ex F)) = z at *
    split <;> grind
  obtain ⟨m, rfl⟩ : ∃ m, size = m + 1 := ⟨size - 1, by omega⟩
  simp only [gain, hc, List.take_succ_cons, List.zipIdx_cons, List.foldl_cons, hw, hp, ex_mul,
    ex_sub, one_ex]
  have : ∀ (xs : List (Item K × Nat)) (z : K), z = 0 →
      xs.foldl (fun g (p : Item K × Nat) => g * (1 - @windowWeight K (ex F) w p.2 *
        @penalty K (ex F) w p.1 c)) z = 0 := by
    intro xs
    induction xs with
    | nil => intro z h; exact h
    | cons x xs ih => intro z h; exact ih _ (by rw [h]; grind)
  exact this _ _ (by grind)

/-- Exact. Served scores decrease down the list. In greedy or window mode this makes a
later sort by score reproduce the diversity order. -/
theorem served_scores_descend (inputs : Array (Item K)) (picks : List Nat) (c : Config K) :
    ((@serve K (ex F) inputs picks c).map (·.2)).Pairwise (fun a b => b ≤ a) := by
  rw [(@serve_reassigns K (ex F) inputs picks c).1, List.pairwise_map]
  refine (List.pairwise_mergeSort ?_ ?_ picks).imp ?_
  · intro a b c; simp only [notBelow, ex_lt, Bool.not_eq_true', decide_eq_false_iff_not]; grind
  · intro a b; simp only [notBelow, ex_lt, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]; grind
  · intro a b; simp only [notBelow, ex_lt, Bool.not_eq_true', decide_eq_false_iff_not]; grind

/-- Exact. Rust uses unstable sorts here. Any descending arrangement of the picks yields the
same list of served scores, so tie order cannot change them. -/
theorem unstable_sort_harmless (inputs : Array (Item K)) (picks other : List Nat)
    (hp : other.Perm picks)
    (hs : other.Pairwise fun a b => @scoreOf K (ex F) inputs b ≤ @scoreOf K (ex F) inputs a) :
    other.map (@scoreOf K (ex F) inputs) =
      (@byScore K (ex F) inputs picks).map (@scoreOf K (ex F) inputs) := by
  have h := served_scores_descend F inputs picks ⟨0, 0, 0, true, none⟩
  rw [(@serve_reassigns K (ex F) inputs picks _).1] at h
  refine List.Perm.eq_of_pairwise (le := fun a b => b ≤ a) (fun a b _ _ => by grind)
    (List.pairwise_map.mpr hs) h ?_
  exact (hp.trans (@byScore_perm K (ex F) inputs picks).symm).map _

end ExactWindow

/-! ## Content dedup, demotion, critic and the request pipeline -/

section Dedup
variable {β κ : Type} [BEq κ] [LawfulBEq κ]

private theorem keep_sublist (key : β → List κ) (seen : List κ) (xs : List β) :
    (dedupKeep key seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => simp [dedupKeep]
  | cons x xs ih =>
    unfold dedupKeep
    split
    · exact (ih seen).cons x
    · exact (ih _).cons_cons x

private theorem keep_fresh (key : β → List κ) (seen : List κ) (xs : List β) :
    (∀ x ∈ dedupKeep key seen xs, ∀ k ∈ key x, k ∉ seen) ∧
    (dedupKeep key seen xs).Pairwise (fun x y => ∀ k ∈ key y, k ∉ key x) := by
  induction xs generalizing seen with
  | nil => simp [dedupKeep]
  | cons x xs ih =>
    unfold dedupKeep
    split
    · exact ih seen
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (key x ++ seen)
      constructor
      · intro y hy k hk
        rcases List.mem_cons.mp hy with e | e
        · subst e; intro hs; apply h; exact List.any_eq_true.mpr ⟨k, hk, by simpa using hs⟩
        · exact fun hs => h1 y e k hk (List.mem_append_right _ hs)
      · exact List.pairwise_cons.mpr
          ⟨fun y hy k hk hs => h1 y hy k hk (List.mem_append_left _ hs), h2⟩

private theorem keep_reason (key : β → List κ) (seen : List κ) (xs : List β) (x : β)
    (hx : x ∈ xs) (hn : x ∉ dedupKeep key seen xs) :
    (∃ k ∈ key x, k ∈ seen) ∨
    ∃ y ∈ dedupKeep key seen xs, [y, x].Sublist xs ∧ ∃ k ∈ key x, k ∈ key y := by
  induction xs generalizing seen with
  | nil => simp at hx
  | cons a xs ih =>
    unfold dedupKeep at hn ⊢
    split at hn
    · rename_i h
      simp only [h, ite_true]
      rcases List.mem_cons.mp hx with e | e
      · subst e
        obtain ⟨k, hk, hs⟩ := List.any_eq_true.mp h
        exact .inl ⟨k, hk, by simpa using hs⟩
      · rcases ih seen e hn with g | ⟨y, hy, hs, hk⟩
        · exact .inl g
        · exact .inr ⟨y, hy, hs.cons a, hk⟩
    · rename_i h
      simp only [h, ite_false, Bool.false_eq_true]
      simp only [List.mem_cons, not_or] at hn
      have e := (List.mem_cons.mp hx).resolve_left hn.1
      rcases ih (key a ++ seen) e hn.2 with ⟨k, hk, hs⟩ | ⟨y, hy, hs, hk⟩
      · rcases List.mem_append.mp hs with g | g
        · exact .inr ⟨a, List.mem_cons_self, (List.singleton_sublist.mpr e).cons_cons a, k, hk, g⟩
        · exact .inl ⟨k, hk, g⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hs.cons a, hk⟩

end Dedup

section Pipeline
variable {α : Type} [Num α]

private theorem rankLe_total [Ordered α] (a b : Nat × α) : (rankLe a b || rankLe b a) = true := by
  have h := Ordered.total a.2 b.2
  unfold rankLe
  cases h1 : Num.tle a.2 b.2 <;> cases h2 : Num.tle b.2 a.2 <;> simp_all
  omega

private theorem rankLe_trans [Ordered α] (a b c : Nat × α) (h1 : rankLe a b = true)
    (h2 : rankLe b c = true) : rankLe a c = true := by
  unfold rankLe at *
  have t1 := Ordered.trans c.2 b.2 a.2
  have t2 := Ordered.trans a.2 c.2 b.2
  have t3 := Ordered.trans b.2 a.2 c.2
  have t4 := Ordered.trans a.2 b.2 c.2
  cases e1 : Num.tle b.2 a.2 <;> cases e2 : Num.tle c.2 b.2 <;> cases e3 : Num.tle a.2 b.2 <;>
    cases e4 : Num.tle b.2 c.2 <;> cases e5 : Num.tle a.2 c.2 <;> cases e6 : Num.tle c.2 a.2 <;>
    simp_all <;> omega

private theorem mem_present (keep : α → Bool) (scores : List (Option α)) (i : Nat) (v : α) :
    (i, v) ∈ present keep scores ↔ scores[i]? = some (some v) ∧ keep v = true := by
  simp only [present, List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨s, j, h, he⟩
    cases s with
    | none => simp at he
    | some w =>
      by_cases hw : keep w = true
      · simp [Option.filter, hw] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨h, hw⟩
      · simp [Option.filter, hw] at he
  · rintro ⟨h, hv⟩; exact ⟨some v, i, h, by simp [Option.filter, hv]⟩

private theorem mem_dedupOrder (scores : List (Option α)) (i : Nat) :
    i ∈ dedupOrder scores ↔ ∃ v, scores[i]? = some (some v) ∧ Num.finite v = true := by
  simp only [dedupOrder, List.mem_map, (List.mergeSort_perm _ _).mem_iff, Prod.exists]
  constructor
  · rintro ⟨a, v, h, rfl⟩; exact ⟨v, (mem_present _ _ _ _).mp h⟩
  · rintro ⟨v, h⟩; exact ⟨i, v, (mem_present _ _ _ _).mpr h, rfl⟩

private theorem dedup_get (m : Bool) (cands : List (Cand α)) (scores : List (Option α)) (i : Nat) :
    (dedup m cands scores)[i]? = scores[i]?.map fun s =>
      if (dedupOrder scores).contains i &&
        !(dedupKeep (candKeys m cands) [] (dedupOrder scores)).contains i then none else s := by
  simp [dedup, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

/-- Dedup either leaves a score exactly as it was or removes it. -/
theorem dedup_keeps_or_drops (m : Bool) (cands : List (Cand α)) (scores : List (Option α)) (i : Nat) :
    (dedup m cands scores)[i]? = scores[i]? ∨ (dedup m cands scores)[i]? = some none := by
  rw [dedup_get]
  cases scores[i]? with
  | none => simp
  | some s => simp only [Option.map_some]; split <;> simp

/-- A post is dropped only because another post that ranks no lower shares a source post,
quoted post, media ID or hash with it, and that other post survives. Holds for f64. -/
theorem dedup_reason [Ordered α] (m : Bool) (cands : List (Cand α)) (scores : List (Option α))
    (i : Nat) (v : α) (hv : scores[i]? = some (some v))
    (hd : (dedup m cands scores)[i]? = some none) :
    ∃ (j : Nat) (u : α), (dedup m cands scores)[j]? = some (some u) ∧
      scores[j]? = some (some u) ∧ rankLe (j, u) (i, v) = true ∧
      ∃ k ∈ candKeys m cands i, k ∈ candKeys m cands j := by
  have hin : i ∈ dedupOrder scores ∧ i ∉ dedupKeep (candKeys m cands) [] (dedupOrder scores) := by
    rw [dedup_get, hv] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    split at hd
    · rename_i h; simpa using h
    · cases hd
  rcases keep_reason (candKeys m cands) [] _ i hin.1 hin.2 with ⟨_, _, h⟩ | ⟨j, hj, hs, hk⟩
  · simp at h
  · have hjo := (keep_sublist _ _ _).mem hj
    obtain ⟨u, hu, _⟩ := (mem_dedupOrder scores j).mp hjo
    refine ⟨j, u, ?_, hu, ?_, hk⟩
    · rw [dedup_get, hu]
      have hc : (dedupKeep (candKeys m cands) [] (dedupOrder scores)).contains j = true := by
        simpa using hj
      simp [hj]
    · obtain ⟨l, hl, he⟩ := List.sublist_map_iff.mp hs
      match l, he with
      | [(a, x), (b, y)], he =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
        obtain ⟨rfl, rfl⟩ := he
        have hsort := List.pairwise_mergeSort (le := rankLe (α := α)) rankLe_trans rankLe_total
          (present Num.finite scores)
        have hr := List.pairwise_iff_forall_sublist.mp hsort hl
        have ha := (mem_present Num.finite scores j x).mp
          ((List.mergeSort_perm _ _).mem_iff.mp (hl.subset (by simp)))
        have hb := (mem_present Num.finite scores i y).mp
          ((List.mergeSort_perm _ _).mem_iff.mp (hl.subset (by simp)))
        rw [hu] at ha; rw [hv] at hb
        simp at ha hb
        rw [← ha.1, ← hb.1] at hr
        exact hr

private theorem order_nodup (scores : List (Option α)) : (dedupOrder scores).Nodup := by
  have h : (present Num.finite scores).map (·.1) |>.Nodup := by
    have key : ∀ (xs : List (Option α)) (n : Nat),
        ((xs.zipIdx n).filterMap (fun (s, i) => (s.filter Num.finite).map fun s => (i, s))
          |>.map (·.1)).Sublist (List.range' n xs.length) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro n
        simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ]
        cases hx : x.filter Num.finite with
        | none => simpa [hx] using (ih (n+1)).cons n
        | some v => simpa [hx] using (ih (n+1)).cons_cons n
    exact (key scores 0).nodup List.nodup_range'
  exact (((List.mergeSort_perm _ _).map _).nodup_iff).mpr h

/-- Two different surviving posts never share a key. -/
theorem dedup_survivors_disjoint (m : Bool) (cands : List (Cand α)) (scores : List (Option α))
    (i j : Nat) (hij : i ≠ j) (u v : α) (hu : (dedup m cands scores)[i]? = some (some u))
    (hv : (dedup m cands scores)[j]? = some (some v))
    (fu : Num.finite u = true) (fv : Num.finite v = true) :
    ∀ k ∈ candKeys m cands i, k ∉ candKeys m cands j := by
  have kept : ∀ i u, (dedup m cands scores)[i]? = some (some u) → Num.finite u = true →
      i ∈ dedupKeep (candKeys m cands) [] (dedupOrder scores) := by
    intro i u h hf
    have hs : scores[i]? = some (some u) := by
      rcases dedup_keeps_or_drops m cands scores i with g | g
      · rw [← g]; exact h
      · rw [g] at h; cases h
    have ho := (mem_dedupOrder scores i).mpr ⟨u, hs, hf⟩
    rw [dedup_get, hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i hc; simpa [ho] using hc
  have hp := (keep_fresh (candKeys m cands) [] (dedupOrder scores)).2
  obtain ⟨a, ha, ea⟩ := List.getElem_of_mem (kept i u hu fu)
  obtain ⟨b, hb, eb⟩ := List.getElem_of_mem (kept j v hv fv)
  have hp := List.pairwise_iff_getElem.mp hp
  intro k hk hk'
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (ea ▸ eb ▸ hp a b ha hb h) k hk' hk
  · subst h; exact hij (ea.symm.trans eb)
  · exact (ea ▸ eb ▸ hp b a hb ha h) k hk hk'

/-- Negativity demotion multiplies the score of a flagged post and changes nothing else.
In-network posts and scores at or below zero are exempt. A flag needs a high repost to like
ratio or a high predicted link open rate, and both when `requireBoth` is set. -/
theorem demotion_spec (d : Demotion α) (cands : List (Cand α)) (scores : List (Option α)) (i : Nat)
    (c : Cand α) (s : Option α) (hc : cands[i]? = some c) (hs : scores[i]? = some s) :
    let med := reference d cands scores
    (demote d cands scores)[i]? =
      some (s.map fun s => if demoted d med c s then s *. d.multiplier else s) ∧
    ∀ x, demoted d med c x = true → c.inNetwork = false ∧ Num.le x zero = false ∧
      (repostHeavy d c = true ∨ linkHeavy d med c = true) ∧
      (d.requireBoth = true → repostHeavy d c = true ∧ linkHeavy d med c = true) := by
  refine ⟨by simp [demote, hc, hs, List.zip, List.getElem?_zipWith], ?_⟩
  intro x hx
  unfold demoted at hx
  cases hb : d.requireBoth <;> cases h1 : repostHeavy d c <;>
    cases h2 : linkHeavy d (reference d cands scores) c <;> simp_all

/-- The critic rewrites only finite positive scores, and never below 1e-6 under `fmax`. -/
theorem critic_touches (w : α) (n : Nat) (cands : List (Cand α)) (scores : List (Option α))
    (i : Nat) :
    (critic w n cands scores)[i]? = scores[i]? ∨
    ∃ x y, scores[i]? = some (some x) ∧ Num.finite x = true ∧ Num.lt zero x = true ∧
      (critic w n cands scores)[i]? = some (some (fmax y eps)) := by
  unfold critic
  simp only
  repeat' split
  all_goals try exact .inl rfl
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def,
    Nat.zero_add]
  cases hs : scores[i]? with
  | none => simp
  | some s =>
    simp only [Option.map_some]
    split
    · rename_i p x v hf
      refine .inr ⟨x, _, ?_, ?_, ?_, rfl⟩
      all_goals
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        simp only [criticJoin, List.mem_filterMap] at hm
        obtain ⟨⟨a, b⟩, hp, hq⟩ := hm
        have hx : a = p ∧ b = x := by
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hq
          obtain ⟨_, _, h1, h2, _⟩ := hq; exact ⟨h1, h2⟩
        obtain ⟨rfl, rfl⟩ := hx
        have := (mem_present _ scores _ _).mp
          ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take hp))
        simp only [Bool.and_eq_true] at this
      · rw [hs] at this; simpa using this.1
      · exact this.2.1
      · exact this.2.2
    · exact .inl rfl

/-- Later stages before DPP cannot revive a removed score. -/
theorem removed_stays_removed (p : Params α) (cands : List (Cand α)) (scores : List (Option α))
    (i : Nat)
    (h : (let a := match p.demotion with | some d => demote d cands scores | none => scores
          if p.dedup then dedup p.useMd5 cands a else a)[i]? = some none) :
    (preDpp (some p) cands scores)[i]? = some none := by
  simp only [preDpp]
  generalize (match p.demotion with | some d => demote d cands scores | none => scores) = a at *
  rcases critic_touches p.criticWeight p.criticTopK cands
    (if p.dedup then dedup p.useMd5 cands a else a) i with g | ⟨x, y, h1, _⟩
  · rw [g]; exact h
  · rw [h] at h1; cases h1

private theorem preDpp_length (p : Option (Params α)) (cands : List (Cand α))
    (scores : List (Option α)) (h : scores.length = cands.length) :
    (preDpp p cands scores).length = cands.length := by
  have hc : ∀ (w : α) n (xs : List (Option α)), (critic w n cands xs).length = xs.length := by
    intro w n xs; unfold critic; simp only; repeat' split
    all_goals simp
  cases p with
  | none => exact h
  | some p =>
    simp only [preDpp, hc]
    split <;> split <;> simp [dedup, demote, h]

private theorem input_length (r : Request α) (values : Option (List α))
    (hv : ∀ v, values = some v → v.length = r.cands.length) :
    (match values with
      | some v => v.map some | none => r.cands.map Cand.score).length = r.cands.length := by
  cases values with
  | none => simp
  | some v => simpa using hv v rfl

/-- The response lists every candidate once, in request order. Nothing is removed here. -/
theorem rank_aligned (st : Store α) (base : Option (Config α)) (p : Option (Params α))
    (o : Option (Overrides α)) (topic : Bool) (r : Request α) (values : Option (List α))
    (hv : ∀ v, values = some v → v.length = r.cands.length) :
    (rank st base p o topic r values).map (·.1) = r.cands.map Cand.tweet := by
  have hl := preDpp_length p r.cands _ (input_length r values hv)
  unfold rank
  simp only
  generalize hf : (match base with
    | some b => _ | none => _ : List α) = final
  have : final.length = r.cands.length := by
    subst hf
    split
    · split
      · simp [rankDpp]
      · simpa using hl
    · simpa using hl
  rw [List.map_fst_zip]; simp [this]

/-- Whether DPP runs or not, a candidate without a score after the earlier stages is served
with score zero, given unique tweet IDs. -/
theorem removed_ends_at_zero (st : Store α) (base : Option (Config α)) (p : Option (Params α))
    (o : Option (Overrides α)) (topic : Bool) (r : Request α) (values : Option (List α))
    (hu : (r.cands.map Cand.tweet).Nodup) (i : Nat) (x : Cand α) (hx : r.cands[i]? = some x)
    (h : (preDpp p r.cands (match values with
      | some v => v.map some | none => r.cands.map Cand.score))[i]? = some none) :
    (rank st base p o topic r values)[i]? = some (x.tweet, zero) := by
  unfold rank
  simp only
  generalize hS : preDpp p r.cands _ = S at *
  have key : (match base with
      | some b => if dppOn topic p then rankDpp st (resolveConfig b p o) r S
        else S.map (Option.getD · zero)
      | none => S.map (Option.getD · zero))[i]? = some zero := by
    split
    · split
      · exact unscored_gets_zero st _ r S hu i x hx h
      · simp [h]
    · simp [h]
  rw [List.getElem?_zip_eq_some]
  exact ⟨by simp [hx], key⟩

end Pipeline

section ExactScores
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

/-- Exact. With a multiplier in [0, 1], demotion never raises a score or makes it negative. -/
theorem demotion_only_lowers (d : Demotion K) (med : Option K) (c : Cand K) (s : K)
    (h0 : 0 ≤ d.multiplier) (h1 : d.multiplier ≤ 1) (h : @demoted K (ex F) d med c s = true) :
    0 ≤ s * d.multiplier ∧ s * d.multiplier ≤ s := by
  have hs : 0 < s := by
    unfold demoted at h
    simp only [ex_le, zero_ex, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    grind
  have a := mul_nn (a := s) (by grind) h0
  have b := mul_le_left h1 (c := s) (by grind)
  grind

/-- Exact. At the published default weight 0 the critic is the identity. -/
theorem critic_off (n : Nat) (cands : List (Cand K)) (scores : List (Option K)) :
    @critic K (ex F) 0 n cands scores = scores := by
  have : @isZero K (ex F) 0 = true := by
    simp only [isZero, ex_le, zero_ex, Bool.and_eq_true, decide_eq_true_eq]; grind
  simp only [critic, this, Bool.or_true, Bool.true_or, ite_true]

private theorem natCast_pos (n : Nat) (h : 0 < n) :
    (0:K) < (Ring.intCast (α := K)).intCast (n : Int) := by
  induction n with
  | zero => omega
  | succ m ih =>
    have e : (Ring.intCast (α := K)).intCast ((m + 1 : Nat) : Int) =
        (Ring.intCast (α := K)).intCast (m : Int) + 1 := by grind
    rw [e]
    cases m with
    | zero => have : (Ring.intCast (α := K)).intCast ((0:Nat) : Int) = 0 := by grind
              rw [this]; grind
    | succ k => have := ih (by omega); grind

/-- Exact. The adjustment formula alone moves score between posts and creates none. The
source then raises each result to at least 1e-6, so the served sum can be larger. -/
theorem critic_zero_sum (weight sd csd : K) (xs : List (K × K)) (hx : xs ≠ []) (hc : csd ≠ 0) :
    @sum K (ex F) (xs.map fun p =>
      @adjust K (ex F) weight sd (@mean K (ex F) (xs.map (·.2))) csd p.1 p.2) =
    @sum K (ex F) (xs.map (·.1)) := by
  have hn := natCast_pos (K := K) xs.length (List.length_pos_iff.mpr hx)
  have lin : ∀ (ys : List (K × K)) (m a b c : K),
      (ys.map fun p => p.1 + weight * sd * (p.2 - m) / csd).foldl (· + ·)
        (a + weight * sd * (b - c * m) / csd) =
      (ys.map (·.1)).foldl (· + ·) a + weight * sd * ((ys.map (·.2)).foldl (· + ·) b
        - (c + (Ring.intCast (α := K)).intCast (ys.length : Int)) * m) / csd := by
    intro ys
    induction ys with
    | nil => intro m a b c; simp only [List.map_nil, List.foldl_nil, List.length_nil]; grind
    | cons y ys ih =>
      intro m a b c
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      have e : a + weight * sd * (b - c * m) / csd + (y.1 + weight * sd * (y.2 - m) / csd) =
          (a + y.1) + weight * sd * ((b + y.2) - (c + 1) * m) / csd := by grind
      rw [e, ih m (a + y.1) (b + y.2) (c + 1)]
      have : (Ring.intCast (α := K)).intCast ((ys.length + 1 : Nat) : Int) =
        (Ring.intCast (α := K)).intCast (ys.length : Int) + 1 := by grind
      rw [this]; grind
  have h := lin xs (@mean K (ex F) (xs.map (·.2))) 0 0 0
  have hm : (xs.map (·.2)).foldl (· + ·) 0 - (0 + (Ring.intCast (α := K)).intCast (xs.length : Int)) *
      @mean K (ex F) (xs.map (·.2)) = 0 := by
    have : @mean K (ex F) (xs.map (·.2)) = (xs.map (·.2)).foldl (· + ·) 0 /
        (Ring.intCast (α := K)).intCast (xs.length : Int) := by
      unfold mean sum; rw [zero_ex, List.length_map]; rfl
    rw [this]; grind
  rw [hm] at h
  unfold sum adjust
  rw [zero_ex]
  simp only [ex_add, ex_sub, ex_mul, ex_div]
  have z : (0:K) + weight * sd * (0 - 0 * @mean K (ex F) (xs.map (·.2))) / csd = 0 := by grind
  rw [z] at h
  have g : weight * sd * 0 / csd = 0 := by grind
  rw [g] at h
  have : ∀ a : K, a + 0 = a := by grind
  rw [this] at h
  exact h

/-- Exact. With a positive weight, the formula puts the higher critic value first between equal
scores. If both results are below the 1e-6 floor, they are served equal. -/
theorem critic_prefers_higher (weight sd mu csd s v u : K) (hw : 0 < weight) (hs : 0 < sd)
    (hc : 0 < csd) (h : v < u) :
    @adjust K (ex F) weight sd mu csd s v < @adjust K (ex F) weight sd mu csd s u := by
  simp only [adjust, ex_add, ex_sub, ex_mul, ex_div]
  have := OrderedRing.mul_pos (div_pos' (OrderedRing.mul_pos hw hs) hc) (b := u - v) (by grind)
  grind

end ExactScores

/-! ## User debias -/

section Debiasing
variable {α : Type} [Num α]

private theorem applyHead_cases (d : Debias α) (a : Artifact α) (s : Heads α) (h x : String) :
    applyHead d a s h x = s x ∨ (x = h ∧ fields.contains x = true ∧ ∃ j, a.names.idxOf? x = some j ∧
      applyHead d a s h x =
        (s x).map fun p => recenter p (nth a.user j) (nth a.global j) (strength d x)) := by
  unfold applyHead
  cases hf : fields.contains h
  · simp
  · cases hj : a.names.idxOf? h with
    | none => simp
    | some j =>
      by_cases hx : x = h
      · subst hx; exact .inr ⟨rfl, hf, j, hj, by simp⟩
      · left; simp [hx]

private theorem fold_heads (d : Debias α) (a : Artifact α) (hs : List String) (s : Heads α)
    (x : String) :
    ((hs.foldl (applyHead d a) s) x).isSome = (s x).isSome ∧
    ((x ∉ hs ∨ fields.contains x = false ∨ a.names.idxOf? x = none) →
      (hs.foldl (applyHead d a) s) x = s x) := by
  induction hs generalizing s with
  | nil => simp
  | cons h hs ih =>
    simp only [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (applyHead d a s h)
    rcases applyHead_cases d a s h x with e | ⟨rfl, hf, j, hj, e⟩
    · constructor
      · rw [i1, e]
      · intro hx
        rw [i2 (by rcases hx with h | h | h <;> simp_all), e]
    · constructor
      · rw [i1, e]; simp
      · intro hx; simp_all

/-- Debias never adds or removes a prediction. It leaves a head alone unless that head is
listed, has a field, and has a logit in the artifact, and the run passed every gate. -/
theorem debias_scope (d : Debias α) (prod alt : Option (Artifact α)) (q : Except Skip Unit)
    (s : Heads α) (x : String) :
    (debiasHeads d prod alt q s x).isSome = (s x).isSome ∧
    (debiasHeads d prod alt q s x ≠ s x → d.enabled = true ∧ validDebias d = true ∧
      q = .ok () ∧ x ∈ effectiveHeads d ∧ x ∈ fields ∧
      ∃ a, selectModel d prod alt = some a ∧ stale d.maxAgeSecs a = false ∧ x ∈ a.names) := by
  unfold debiasHeads
  by_cases he : d.enabled = true
  · unfold debiasGate
    cases hm : selectModel d prod alt with
    | none => simp [he]
    | some a =>
      by_cases hv : validDebias d = true
      · by_cases hs : stale d.maxAgeSecs a = true
        · simp [he, hv, hs]
        · cases q with
          | error e => simp [he, hv, hs]
          | ok u =>
            simp only [he, hv, hs, Bool.not_true, Bool.false_eq_true, ite_false]
            obtain ⟨f1, f2⟩ := fold_heads d a (effectiveHeads d) s x
            refine ⟨f1, fun hne => ⟨trivial, trivial, trivial, ?_, ?_, a, rfl, by simpa using hs, ?_⟩⟩
            · exact Decidable.byContradiction fun h => hne (f2 (.inl h))
            · exact Decidable.byContradiction fun h => hne (f2 (.inr (.inl (by simpa using h))))
            · exact Decidable.byContradiction fun h =>
                hne (f2 (.inr (.inr (List.idxOf?_eq_none_iff.mpr h))))
      · simp [he, hv]
  · simp [he]

/-- The published setting lists eight heads. Each has a field, and "bookmark" is not one of
them. The setting is not empty, so the fallback list is not used. -/
theorem published_heads (parse : String → Option α) :
    csv publishedHeads =
      ["fav", "reply", "retweet", "quote", "click", "share", "share_copylink", "share_dm"] ∧
    (∀ h ∈ csv publishedHeads, h ∈ fields) ∧ "bookmark" ∉ csv publishedHeads ∧
    (readDebias parse (publishedDebias : DebiasText α)).map effectiveHeads =
      some (csv publishedHeads) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h0 : csv "" = [] := by decide +kernel
  have h1 : (csv publishedHeads).isEmpty = false := by decide +kernel
  simp [readDebias, headValues, publishedDebias, h0, effectiveHeads, h1]

/-- The built-in list is used exactly when the setting has no entries. It is a different
policy: it adds seven usable heads and drops the two specific share heads. -/
theorem fallback_heads (d : Debias α) :
    (d.heads = [] → effectiveHeads d = defaultHeads) ∧ (d.heads ≠ [] → effectiveHeads d = d.heads) ∧
    (defaultHeads.filter fun h => fields.contains h && !(csv publishedHeads).contains h) =
      ["dwelled", "not_dwelled", "vqv", "photo_expand", "profile_click", "open_link", "video_open"] ∧
    ((csv publishedHeads).filter fun h => !defaultHeads.contains h) = ["share_copylink", "share_dm"] := by
  refine ⟨fun h => by simp [effectiveHeads, h], fun h => by simp [effectiveHeads, h], ?_, ?_⟩ <;>
    decide +kernel

/-- A listed name without a field does nothing. The fallback list has one such name,
"bookmark". There is no bookmark prediction in this record to change or to leave alone. -/
theorem bookmark_has_no_field (d : Debias α) (a : Artifact α) (s : Heads α) :
    (defaultHeads.filter fun h => !fields.contains h) = ["bookmark"] ∧
    readHead s "bookmark" = none ∧ applyHead d a s "bookmark" = s ∧
    defaultHeads.foldl (applyHead d a) s =
      (defaultHeads.filter (· ≠ "bookmark")).foldl (applyHead d a) s := by
  have hb : "bookmark" ∉ fields := by decide +kernel
  have inert : ∀ s : Heads α, applyHead d a s "bookmark" = s := by
    intro s; funext x; simp [applyHead, hb]
  refine ⟨by decide +kernel, by simp [readHead, hb], inert s, ?_⟩
  rw [show defaultHeads.filter (· ≠ "bookmark") =
    ["fav", "reply", "quote", "retweet", "dwelled", "not_dwelled", "vqv", "photo_expand",
     "click", "profile_click", "share", "open_link", "video_open"] by decide +kernel]
  simp only [defaultHeads, List.foldl_cons, List.foldl_nil, inert]

/-- Under the published setting, fifteen heads that do have a field are never recentered. If
Phoenix gave a prediction for one of them, it is scored as it came. -/
theorem published_unlisted_heads (parse : String → Option α) (prod alt : Option (Artifact α))
    (q : Except Skip Unit) (s : Heads α) :
    (fields.filter fun h => !(csv publishedHeads).contains h) =
      ["dwelled", "not_dwelled", "vqv", "photo_expand", "report", "not_interested",
       "follow_author", "block", "mute", "profile_click", "open_link", "video_open",
       "post_unexplored", "quoted_click", "quoted_vqv"] ∧
    ∀ h ∈ fields, h ∉ csv publishedHeads →
      readHead (recenterAll parse publishedDebias prod alt q s) h = some (s h) := by
  refine ⟨by decide +kernel, fun h hf hn => ?_⟩
  have hc : fields.contains h = true := by simpa using hf
  simp only [readHead, hc, ite_true, Option.some.injEq]
  have hp := (published_heads (α := α) parse).2.2.2
  unfold recenterAll
  cases hr : readDebias parse (publishedDebias : DebiasText α) with
  | none => rfl
  | some d =>
    rw [hr] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    refine Classical.byContradiction fun hne => hn ?_
    rw [← hp]
    exact ((debias_scope d prod alt q s h).2 hne).2.2.2.1

private theorem fold_once (d : Debias α) (a : Artifact α) (hs : List String) (s : Heads α)
    (x : String) (j : Nat) (hn : hs.Nodup) (hx : x ∈ hs) (hf : x ∈ fields)
    (hj : a.names.idxOf? x = some j) :
    (hs.foldl (applyHead d a) s) x =
      (s x).map fun p => recenter p (nth a.user j) (nth a.global j) (strength d x) := by
  have hc : fields.contains x = true := by simpa using hf
  induction hs generalizing s with
  | nil => cases hx
  | cons h hs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons]
    by_cases e : x = h
    · subst e
      rw [(fold_heads d a hs _ x).2 (.inl h1)]
      simp [applyHead, hf, hj]
    · rw [ih _ h2 ((List.mem_cons.mp hx).resolve_left e)]
      rcases applyHead_cases d a s h x with g | ⟨g, _⟩
      · rw [g]
      · exact absurd g e

/-- When every gate passes, each published head that the artifact knows is recentered once,
with strength 1 and clip 1. -/
theorem published_head_recentered (parse : String → Option α) (d : Debias α)
    (hd : readDebias parse publishedDebias = some d) (prod alt : Option (Artifact α))
    (a : Artifact α) (q : Except Skip Unit) (hg : debiasGate d (selectModel d prod alt) q = .ok a)
    (s : Heads α) (h : String) (j : Nat) (hh : h ∈ csv publishedHeads)
    (hj : a.names.idxOf? h = some j) :
    recenterAll parse publishedDebias prod alt q s h =
      (s h).map fun p => recenter p (nth a.user j) (nth a.global j) ⟨one, one⟩ := by
  have hp := published_heads (α := α) parse
  have he : effectiveHeads d = csv publishedHeads := by simpa [hd] using hp.2.2.2
  have h0 : csv "" = [] := by decide +kernel
  have hs : strength d h = ⟨one, one⟩ ∧ d.enabled = true := by
    simp only [readDebias, headValues, publishedDebias, h0, List.mapM_nil] at hd
    cases hd
    simp [strength, assoc]
  simp only [recenterAll, hd, debiasHeads, hs.2, hg, Bool.not_true, Bool.false_eq_true, ite_false,
    applyDebias, he]
  rw [fold_once d a _ s h j (by decide +kernel) hh (hp.2.1 h hh) hj, hs.1]

private theorem mapM_bad {β γ : Type} (f : β → Option γ) (xs : List β) (x : β) (hx : x ∈ xs)
    (h : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst e; rw [h]; rfl
    · rw [ih e]; cases f y <;> rfl

/-- One unreadable entry in either per-head setting turns debias off for every head, even if
the entry names a head that is not listed or does not exist. -/
theorem malformed_entry_disables (parse : String → Option α) (t : DebiasText α) (e : String)
    (he : e ∈ csv t.headAlpha ∨ e ∈ csv t.headClip) (hb : headEntry parse e = none)
    (prod alt : Option (Artifact α)) (q : Except Skip Unit) (s : Heads α) :
    recenterAll parse t prod alt q s = s := by
  have : readDebias parse t = none := by
    unfold readDebias headValues
    rcases he with h | h
    · rw [mapM_bad _ _ e h hb]
    · rw [mapM_bad _ _ e h hb]; cases (csv t.headAlpha).mapM (headEntry parse) <;> rfl
  simp [recenterAll, this]

/-- A readable but invalid number does the same: a strength that is not finite, or a clip that
is not finite or is negative, on any named head. -/
theorem invalid_strength_disables (d : Debias α) (h : String)
    (hh : h ∈ d.headAlpha.map (·.1) ∨ h ∈ d.headClip.map (·.1))
    (hb : validStrength (strength d h) = false) (prod alt : Option (Artifact α))
    (q : Except Skip Unit) (s : Heads α) : debiasHeads d prod alt q s = s := by
  funext x
  refine Classical.byContradiction fun hne => ?_
  have hv := ((debias_scope d prod alt q s x).2 hne).2.1
  simp only [validDebias, Bool.and_eq_true, List.all_eq_true, List.mem_append] at hv
  rw [hv.2 h hh] at hb
  cases hb

/-- Predictions outside [1e-7, 1 - 1e-7], including NaN, pass through. -/
theorem recenter_passes_extremes (p u g : α) (s : Strength α)
    (h : (Num.le floorP p && Num.le p (one -. floorP)) = false) : recenter p u g s = p := by
  simp [recenter, h]

end Debiasing

section ExactDebias
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

/-- The facts about exp and ln used below. The real functions satisfy them. -/
structure ExpLaws (F : Fns K) : Prop where
  pos : ∀ a, 0 < F.exp a
  add : ∀ a b, F.exp (a + b) = F.exp a * F.exp b
  mono : ∀ a b, a ≤ b → F.exp a ≤ F.exp b
  ln : ∀ a, 0 < a → F.exp (F.ln a) = a

private theorem exp_zero {F : Fns K} (h : ExpLaws F) : F.exp 0 = 1 := by
  have a := h.add 0 0
  have p := h.pos 0
  have : (0:K) + 0 = 0 := by grind
  rw [this] at a; grind

private theorem div_le' {a b x : K} (hb : 0 < b) (h : a ≤ x * b) : a / b ≤ x := by
  refine Decidable.byContradiction fun hn => ?_
  have := OrderedRing.mul_lt_mul_of_pos_right (a := x) (b := a / b) (c := b) (by grind) hb
  have e : a / b * b = a := by grind
  grind

private theorem le_div' {a b x : K} (hb : 0 < b) (h : x * b ≤ a) : x ≤ a / b := by
  refine Decidable.byContradiction fun hn => ?_
  have := OrderedRing.mul_lt_mul_of_pos_right (a := a / b) (b := x) (c := b) (by grind) hb
  have e : a / b * b = a := by grind
  grind

private theorem floorP_ex : @floorP K (ex F) = 1 / 10000000 := by
  simp only [floorP, ex_lit, ratio]; grind

private theorem floorP_small : 0 < @floorP K (ex F) ∧ @floorP K (ex F) + @floorP K (ex F) < 1 := by
  rw [floorP_ex]; constructor <;> grind

private theorem clamp_ex (x lo hi : K) :
    @clamp K (ex F) x lo hi = if x < lo then lo else if hi < x then hi else x := by
  simp only [clamp, ex_lt, decide_eq_true_eq]

/-- The logit shift: how far the user's log-odds sit above the global ones, clipped. -/
def shift (clip user global : K) : K := @clamp K (ex F) (user - global) (0 - clip) clip

/-- Exact. Recentering divides the odds by exp(shift). -/
theorem debias_closed_form (h : ExpLaws F) (p user global clip : K) (h0 : 0 < p) (h1 : p < 1) :
    @debiased K (ex F) p user global clip =
      p / (p + (1 - p) * F.exp (shift F clip user global)) := by
  unfold debiased shift
  simp only [ex_add, ex_sub, ex_div, ex_exp, ex_ln, zero_ex, one_ex]
  generalize @clamp K (ex F) (user - global) (0 - clip) clip = δ
  have ho := div_pos' h0 (b := 1 - p) (by grind)
  have e : (0:K) - (F.ln (p / (1 - p)) - δ) = δ + (0 - F.ln (p / (1 - p))) := by grind
  have i : F.exp (0 - F.ln (p / (1 - p))) * (p / (1 - p)) = 1 := by
    have a := h.add (0 - F.ln (p / (1 - p))) (F.ln (p / (1 - p)))
    have : (0:K) - F.ln (p / (1 - p)) + F.ln (p / (1 - p)) = 0 := by grind
    rw [this, exp_zero h, h.ln _ ho] at a; exact a.symm
  rw [e, h.add]
  generalize F.exp (0 - F.ln (p / (1 - p))) = y at *
  have hy : y = (1 - p) / p := by grind
  rw [hy]
  have hE := h.pos δ
  have hd := OrderedRing.mul_pos (a := 1 - p) (b := F.exp δ) (by grind) hE
  grind

private theorem debiased_unit (h : ExpLaws F) (p u g c : K) (h0 : 0 < p) (h1 : p < 1) :
    0 < @debiased K (ex F) p u g c ∧ @debiased K (ex F) p u g c < 1 := by
  rw [debias_closed_form F h p u g c h0 h1]
  have hd := OrderedRing.mul_pos (a := 1 - p) (by grind) (h.pos (shift F c u g))
  refine ⟨div_pos' h0 (by grind), ?_⟩
  generalize (1 - p) * F.exp (shift F c u g) = y at *
  have hy : 0 < p + y := by grind
  have a := div_pos' hd hy
  have e : p / (p + y) = 1 - y / (p + y) := by grind
  grind

private theorem debiased_mono (h : ExpLaws F) (p q u g c : K) (h0 : 0 < p) (h1 : q < 1)
    (hpq : p ≤ q) : @debiased K (ex F) p u g c ≤ @debiased K (ex F) q u g c := by
  rw [debias_closed_form F h p u g c h0 (by grind), debias_closed_form F h q u g c (by grind) h1]
  have hE := h.pos (shift F c u g)
  generalize F.exp (shift F c u g) = E at *
  have hp := OrderedRing.mul_pos (a := 1 - p) (b := E) (by grind) hE
  have hq := OrderedRing.mul_pos (a := 1 - q) (b := E) (by grind) hE
  have bp : 0 < p + (1 - p) * E := by grind
  have bq : 0 < q + (1 - q) * E := by grind
  apply div_le' bp
  have : q / (q + (1 - q) * E) * (p + (1 - p) * E) = (q * (p + (1 - p) * E)) / (q + (1 - q) * E) := by
    grind
  rw [this]
  apply le_div' bq
  have := mul_nn (a := E) (b := q - p) (by grind) (by grind)
  grind

private theorem inside {t p : K} (f : 0 < t ∧ t + t < 1) (h : t ≤ p ∧ p ≤ 1 - t) : 0 < p ∧ p < 1 := by
  grind

private theorem recenter_ex (p u g : K) (s : Strength K)
    (h0 : @floorP K (ex F) ≤ p) (h1 : p ≤ 1 - @floorP K (ex F)) :
    @recenter K (ex F) p u g s = @clamp K (ex F)
      ((1 - s.alpha) * p + s.alpha * @debiased K (ex F) p u g s.clip)
      (@floorP K (ex F)) (1 - @floorP K (ex F)) := by
  simp [recenter, ex_le, ex_finite, one_ex, h0, h1, ex_sub, ex_add, ex_mul]

/-- Exact. A prediction strictly between 0 and 1 stays there. -/
theorem recenter_stays_probability (p u g : K) (s : Strength K) (h0 : 0 < p) (h1 : p < 1) :
    0 < @recenter K (ex F) p u g s ∧ @recenter K (ex F) p u g s < 1 := by
  have f := floorP_small F
  by_cases h : @floorP K (ex F) ≤ p ∧ p ≤ 1 - @floorP K (ex F)
  · rw [recenter_ex F p u g s h.1 h.2, clamp_ex]
    generalize @floorP K (ex F) = t at *
    grind
  · rw [@recenter_passes_extremes K (ex F) p u g s (by
      simp only [ex_le, ex_sub, one_ex, Bool.and_eq_false_iff, decide_eq_false_iff_not]; grind)]
    exact ⟨h0, h1⟩

/-- Exact. A user whose predicted rate is above the global one has the prediction lowered or
left alone, and a user below it has the prediction raised or left alone. -/
theorem recenter_direction (h : ExpLaws F) (p u g : K) (s : Strength K) (ha : 0 ≤ s.alpha)
    (hc : 0 ≤ s.clip) :
    (g ≤ u → @recenter K (ex F) p u g s ≤ p) ∧ (u ≤ g → p ≤ @recenter K (ex F) p u g s) := by
  by_cases hb : @floorP K (ex F) ≤ p ∧ p ≤ 1 - @floorP K (ex F)
  · rw [recenter_ex F p u g s hb.1 hb.2]
    have f := floorP_small F
    obtain ⟨hp0, hp1⟩ := inside f hb
    rw [debias_closed_form F h p u g s.clip hp0 hp1]
    have hE := h.pos (shift F s.clip u g)
    have hd := OrderedRing.mul_pos (a := 1 - p) (by grind) hE
    constructor
    · intro hug
      have hs : 0 ≤ shift F s.clip u g := by unfold shift; rw [clamp_ex]; grind
      have e1 := h.mono _ _ hs
      rw [exp_zero h] at e1
      generalize F.exp (shift F s.clip u g) = E at *
      have : p / (p + (1 - p) * E) ≤ p := by
        apply div_le' (by grind)
        have a := mul_nn (mul_nn (a := p) (b := 1 - p) (by grind) (by grind)) (b := E - 1) (by grind)
        grind
      have a := mul_nn ha (b := p - p / (p + (1 - p) * E)) (by grind)
      rw [clamp_ex]; grind
    · intro hug
      have hs : shift F s.clip u g ≤ 0 := by unfold shift; rw [clamp_ex]; grind
      have e1 := h.mono _ _ hs
      rw [exp_zero h] at e1
      generalize F.exp (shift F s.clip u g) = E at *
      have : p ≤ p / (p + (1 - p) * E) := by
        apply le_div' (by grind)
        have a := mul_nn (mul_nn (a := p) (b := 1 - p) (by grind) (by grind)) (b := 1 - E) (by grind)
        grind
      have a := mul_nn ha (b := p / (p + (1 - p) * E) - p) (by grind)
      rw [clamp_ex]; grind
  · rw [@recenter_passes_extremes K (ex F) p u g s (by
      simp only [ex_le, ex_sub, one_ex, Bool.and_eq_false_iff, decide_eq_false_iff_not]; grind)]
    grind

/-- Exact. For one viewer and one head, debias keeps the order of any two predictions. -/
theorem recenter_keeps_order (h : ExpLaws F) (p q u g : K) (s : Strength K) (h0 : 0 ≤ s.alpha)
    (h1 : s.alpha ≤ 1) (hpq : p ≤ q) :
    @recenter K (ex F) p u g s ≤ @recenter K (ex F) q u g s := by
  have f := floorP_small F
  have out : ∀ x, ¬ (@floorP K (ex F) ≤ x ∧ x ≤ 1 - @floorP K (ex F)) →
      @recenter K (ex F) x u g s = x := by
    intro x hx
    apply @recenter_passes_extremes K (ex F)
    simp only [ex_le, ex_sub, one_ex, Bool.and_eq_false_iff, decide_eq_false_iff_not]; grind
  by_cases hp : @floorP K (ex F) ≤ p ∧ p ≤ 1 - @floorP K (ex F) <;>
    by_cases hq : @floorP K (ex F) ≤ q ∧ q ≤ 1 - @floorP K (ex F)
  · rw [recenter_ex F p u g s hp.1 hp.2, recenter_ex F q u g s hq.1 hq.2]
    have a := mul_le_left (debiased_mono F h p q u g s.clip (inside f hp).1 (inside f hq).2 hpq) h0
    have b := mul_le_left hpq (c := 1 - s.alpha) (by grind)
    rw [clamp_ex, clamp_ex]; grind
  · rw [out q hq, recenter_ex F p u g s hp.1 hp.2, clamp_ex]; grind
  · rw [out p hp, recenter_ex F q u g s hq.1 hq.2, clamp_ex]; grind
  · rw [out p hp, out q hq]; exact hpq

/-- Exact. Strength 0, clip 0, or equal user and global logits change nothing. -/
theorem recenter_identity (h : ExpLaws F) (p u g : K) (s : Strength K)
    (hz : s.alpha = 0 ∨ s.clip = 0 ∨ (u = g ∧ 0 ≤ s.clip)) : @recenter K (ex F) p u g s = p := by
  by_cases hb : @floorP K (ex F) ≤ p ∧ p ≤ 1 - @floorP K (ex F)
  · rw [recenter_ex F p u g s hb.1 hb.2]
    have f := floorP_small F
    have : (1 - s.alpha) * p + s.alpha * @debiased K (ex F) p u g s.clip = p := by
      rcases hz with e | e
      · rw [e]; grind
      · rw [debias_closed_form F h p u g s.clip (inside f hb).1 (inside f hb).2]
        have : shift F s.clip u g = 0 := by unfold shift; rw [clamp_ex]; grind
        rw [this, exp_zero h]; grind
    rw [this, clamp_ex]; grind
  · apply @recenter_passes_extremes K (ex F)
    simp only [ex_le, ex_sub, one_ex, Bool.and_eq_false_iff, decide_eq_false_iff_not]; grind

/-- Exact. The odds move by at most a factor exp(clip) either way. -/
theorem shift_clipped (clip u g : K) (hc : 0 ≤ clip) :
    0 - clip ≤ shift F clip u g ∧ shift F clip u g ≤ clip := by
  unfold shift; rw [clamp_ex]; grind

end ExactDebias

/-! ## Author cold start

`slot` and `draw` are arbitrary functions here, so each result holds for every random seed. -/

section ColdStart
variable {α : Type} [Num α]

private theorem mem_eligible (c : Cold α) (posts : List ColdPost) (scores : List α) (i : Nat) :
    i ∈ coldEligible c posts scores ↔ ∃ p, posts[i]? = some p ∧ coldGates c scores i p = true := by
  simp only [coldEligible, List.mem_map, List.mem_filter, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨p, j, ⟨h, g⟩, rfl⟩; exact ⟨p, h, g⟩
  · rintro ⟨p, h, g⟩; exact ⟨p, i, ⟨h, g⟩, rfl⟩

private theorem eligible_nodup (c : Cold α) (posts : List ColdPost) (scores : List α) :
    (coldEligible c posts scores).Nodup := by
  have h : ((posts.zipIdx.filter fun (p, i) => coldGates c scores i p).map (·.2)).Sublist
      (posts.zipIdx.map (·.2)) := List.filter_sublist.map _
  refine h.nodup ?_
  have : posts.zipIdx.map (·.2) = List.range' 0 posts.length := by
    simp [List.zipIdx_eq_zip_range', List.map_snd_zip]
  rw [this]; exact List.nodup_range'

private theorem pickBy_mem (scores : List α) (xs : List Nat) (i : Nat)
    (h : pickBy scores xs = some i) : i ∈ xs := by
  cases xs with
  | nil => simp [pickBy] at h
  | cons x xs =>
    simp only [pickBy, Option.some.injEq] at h
    have : ∀ (ys : List Nat) (b : Nat),
        ys.foldl (fun b i => if pickLe scores b i then i else b) b ∈ b :: ys := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        intro b
        simp only [List.foldl_cons]
        cases pickLe scores b y with
        | true => exact List.mem_cons_of_mem _ (ih y)
        | false =>
          rcases List.mem_cons.mp (ih b) with e | e
          · exact List.mem_cons.mpr (.inl e)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    rw [← h]; exact this xs x

private theorem thompson_pool (c : Cold α) (scores : List α) (draw : Nat → α) (e : List Nat) :
    pickThompson c scores draw e = none ∨ pickThompson c scores draw e = pickBy scores e ∨
    (0 < c.topK ∧ pickThompson c scores draw e =
      pickBy scores ((((e.zipIdx.map fun (i, t) => (i, draw t)).mergeSort rankLe).take c.topK).map
        (·.1))) := by
  unfold pickThompson
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · rename_i h
      refine .inr (.inr ⟨?_, rfl⟩)
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at h; omega

private theorem thompson_mem (c : Cold α) (scores : List α) (draw : Nat → α) (e : List Nat) (i : Nat)
    (h : pickThompson c scores draw e = some i) : i ∈ e := by
  rcases thompson_pool c scores draw e with g | g | ⟨_, g⟩
  · rw [g] at h; cases h
  · rw [g] at h; exact pickBy_mem _ _ _ h
  · rw [g] at h
    have := pickBy_mem _ _ _ h
    simp only [List.mem_map] at this
    obtain ⟨a, ha, rfl⟩ := this
    have := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_of_mem_take ha)
    simp only [List.mem_map, Prod.exists] at this
    obtain ⟨j, t, ht, rfl⟩ := this
    exact List.fst_mem_of_mem_zipIdx ht

/-- For every slot choice and every draw, cold start either changes nothing or replaces one
score, and only the score of an eligible post, by the larger of itself and the target. -/
theorem cold_start_outcome (c : Cold α) (topic : Bool) (posts : List ColdPost) (scores : List α)
    (slot : Nat → Nat → Nat) (draw : Nat → α) :
    coldStart c topic posts scores slot draw = (scores, none) ∨
    ∃ i rank target, topic = false ∧ c.enabled = true ∧ i ∈ coldEligible c posts scores ∧
      coldTarget c scores slot = some (rank, target) ∧
      coldStart c topic posts scores slot draw =
        (scores.set i (fmax (nth scores i) target), some ⟨i, rank⟩) := by
  unfold coldStart
  split
  · exact .inl rfl
  · rename_i h
    split
    · exact .inl rfl
    · rename_i rank target ht
      simp only
      split
      · exact .inl rfl
      · rename_i i hi
        refine .inr ⟨i, rank, target, by simp_all, by simp_all, ?_, ht, rfl⟩
        split at hi
        · exact thompson_mem _ _ _ _ _ hi
        · exact pickBy_mem _ _ _ hi

private theorem pos_of_position (scores : List α) (i : Nat) (h : (position scores i).isSome) :
    ∃ s, scores[i]? = some s ∧ isZero s = false := by
  unfold position at h
  have : i ∈ nonzeroOrder scores := by
    refine Decidable.byContradiction fun hn => ?_
    rw [List.idxOf?_eq_none_iff.mpr hn] at h; cases h
  simp only [nonzeroOrder, List.mem_map, (List.mergeSort_perm _ _).mem_iff, List.mem_filterMap,
    Prod.exists, List.mem_zipIdx_iff_getElem?] at this
  obtain ⟨a, v, ⟨s, j, hj, hs⟩, rfl⟩ := this
  split at hs
  · cases hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨s, hj, by simp_all⟩

/-- What eligibility requires: an original post with a nonzero score, a known author within
the follower cap, a known age within the limit, known views below the threshold, and the
author group that matches the viewer's arm. Missing data makes a post ineligible. -/
theorem cold_start_gates (c : Cold α) (posts : List ColdPost) (scores : List α) (i : Nat)
    (h : i ∈ coldEligible c posts scores) :
    ∃ p f a v s, posts[i]? = some p ∧ p.reply = false ∧ p.repost = false ∧
      p.followers = some f ∧ f ≤ c.followerCap ∧ p.ageMs = some a ∧ a ≤ c.maxAgeSecs * 1000 ∧
      p.views = some v ∧ v < c.threshold ∧ scores[i]? = some s ∧ isZero s = false ∧
      (c.arm = .treatment → p.corpus = .treatment) ∧ (c.arm = .control → p.corpus = .control) := by
  obtain ⟨p, hp, g⟩ := (mem_eligible c posts scores i).mp h
  simp only [coldGates, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true,
    decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, f, g3, g3'⟩, g4⟩, a, g5, g5'⟩, r, g6, _⟩, v, g7, g7'⟩, _⟩ := g
  obtain ⟨s, hs, hz⟩ := pos_of_position scores i (by rw [g6]; rfl)
  refine ⟨p, f, a, v, s, hp, g1, g2, g3, g3', g5, g5', g7, g7', hs, hz, ?_, ?_⟩ <;>
    intro e <;> rw [e] at g4 <;> simpa using g4

/-- A pool no larger than the first slot gets no lift. With the published 15, a request needs
at least 16 candidates. -/
theorem small_pool_no_lift (c : Cold α) (topic : Bool) (posts : List ColdPost) (scores : List α)
    (slot : Nat → Nat → Nat) (draw : Nat → α) (h : scores.length ≤ c.slotMin) :
    coldStart c topic posts scores slot draw = (scores, none) := by
  have : coldTarget c scores slot = none := by unfold coldTarget; simp only; rw [ite_eq_left]; omega
  unfold coldStart
  split
  · rfl
  · simp [this]

/-- With the published slots 15 and 16 there is no slot choice left: every lift uses the
16th best score. `lift_tie` below shows when that is not enough for the 16th place. -/
theorem default_slot_fixed (c : Cold α) (topic : Bool) (posts : List ColdPost) (scores : List α)
    (slot : Nat → Nat → Nat) (draw : Nat → α) (hs : ∀ lo hi, lo < hi → lo ≤ slot lo hi ∧ slot lo hi < hi)
    (h1 : c.slotMin = 15) (h2 : c.slotMax = 16) (l : Lift)
    (hl : (coldStart c topic posts scores slot draw).2 = some l) : l.rank = 15 := by
  rcases cold_start_outcome c topic posts scores slot draw with e | ⟨i, r, t, _, _, _, ht, e⟩
  · rw [e] at hl; cases hl
  · rw [e] at hl
    simp only [Option.some.injEq] at hl
    subst hl
    unfold coldTarget at ht
    simp only [h1, h2] at ht
    split at ht
    · cases ht
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      have := hs (min 15 (min 16 scores.length)) (min 16 scores.length) (by omega)
      simp only; omega

section Picks
variable [Ordered α] (scores : List α)

private theorem pickLe_total (i j : Nat) : pickLe scores i j = true ∨ pickLe scores j i = true := by
  have := Ordered.total (nth scores i) (nth scores j)
  unfold pickLe
  cases h1 : Num.tle (nth scores i) (nth scores j) <;>
    cases h2 : Num.tle (nth scores j) (nth scores i) <;> simp_all
  omega

private theorem pickLe_antisymm (i j : Nat) (h1 : pickLe scores i j = true)
    (h2 : pickLe scores j i = true) : i = j := by
  unfold pickLe at *
  cases e1 : Num.tle (nth scores i) (nth scores j) <;>
    cases e2 : Num.tle (nth scores j) (nth scores i) <;> simp_all
  omega

private theorem pickLe_trans (i j k : Nat) (h1 : pickLe scores i j = true)
    (h2 : pickLe scores j k = true) : pickLe scores i k = true := by
  unfold pickLe at *
  have t1 := Ordered.trans (nth scores i) (nth scores j) (nth scores k)
  have t2 := Ordered.trans (nth scores k) (nth scores i) (nth scores j)
  have t3 := Ordered.trans (nth scores j) (nth scores k) (nth scores i)
  cases e1 : Num.tle (nth scores i) (nth scores j) <;>
    cases e2 : Num.tle (nth scores j) (nth scores i) <;>
    cases e3 : Num.tle (nth scores j) (nth scores k) <;>
    cases e4 : Num.tle (nth scores k) (nth scores j) <;>
    cases e5 : Num.tle (nth scores i) (nth scores k) <;>
    cases e6 : Num.tle (nth scores k) (nth scores i) <;> simp_all <;> omega

private theorem pickBy_max (xs : List Nat) (i : Nat) (h : pickBy scores xs = some i) :
    ∀ j ∈ xs, pickLe scores j i = true := by
  have self : ∀ x, pickLe scores x x = true := fun x => (pickLe_total scores x x).elim id id
  have : ∀ (ys : List Nat) (b : Nat), ∀ j ∈ b :: ys,
      pickLe scores j (ys.foldl (fun b i => if pickLe scores b i then i else b) b) = true := by
    intro ys
    induction ys with
    | nil => intro b j hj; simp at hj; subst hj; exact self _
    | cons y ys ih =>
      intro b j hj
      simp only [List.foldl_cons]
      cases hb : pickLe scores b y with
      | true =>
        simp only [ite_true]
        have hy := ih y y List.mem_cons_self
        rcases List.mem_cons.mp hj with e | e
        · subst e; exact pickLe_trans scores _ _ _ hb hy
        · exact ih y j e
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hy : pickLe scores y b = true := (pickLe_total scores b y).resolve_left (by simp [hb])
        rcases List.mem_cons.mp hj with e | e
        · subst e; exact ih _ _ List.mem_cons_self
        · rcases List.mem_cons.mp e with e | e
          · subst e; exact pickLe_trans scores _ _ _ hy (ih b b List.mem_cons_self)
          · exact ih b j (List.mem_cons_of_mem _ e)
  cases xs with
  | nil => simp [pickBy] at h
  | cons x xs => simp only [pickBy, Option.some.injEq] at h; rw [← h]; exact this xs x

private theorem pickBy_perm (xs ys : List Nat) (h : xs.Perm ys) :
    pickBy scores xs = pickBy scores ys := by
  cases hx : pickBy scores xs with
  | none =>
    cases xs with
    | nil => rw [List.nil_perm.mp h]; rfl
    | cons => simp [pickBy] at hx
  | some i =>
    cases hy : pickBy scores ys with
    | none =>
      cases ys with
      | nil => rw [List.perm_nil.mp h] at hx; simp [pickBy] at hx
      | cons => simp [pickBy] at hy
    | some j =>
      have a := pickBy_max scores xs i hx j (h.mem_iff.mpr (pickBy_mem scores ys j hy))
      have b := pickBy_max scores ys j hy i (h.mem_iff.mp (pickBy_mem scores xs i hx))
      rw [pickLe_antisymm scores i j b a]

private theorem drawn_fst (e : List Nat) (draw : Nat → α) :
    (e.zipIdx.map fun (i, t) => (i, draw t)).map (·.1) = e := by
  rw [List.map_map]
  refine (show _ = e.zipIdx.map Prod.fst from rfl).trans ?_
  simp [List.zipIdx_eq_zip_range', List.map_fst_zip]

/-- If the sampler keeps at least as many posts as are eligible, the draws have no effect and
the best scored eligible post wins. -/
theorem thompson_without_room (c : Cold α) (draw : Nat → α) (e : List Nat)
    (h : e.length ≤ c.topK) : pickThompson c scores draw e = pickBy scores e := by
  rcases thompson_pool c scores draw e with g | g | ⟨_, g⟩
  · rw [g]
    unfold pickThompson at g
    split at g
    · rename_i he; rw [List.isEmpty_iff.mp he]; rfl
    · split at g
      · rw [← g]
      · cases hx : ((((e.zipIdx.map fun (i, t) => (i, draw t)).mergeSort rankLe).take c.topK).map
          (·.1)) with
        | nil =>
          have := congrArg List.length hx
          simp only [List.length_map, List.length_take, List.length_mergeSort, List.length_zipIdx,
            List.length_nil] at this
          cases e with
          | nil => rfl
          | cons => simp at h this; omega
        | cons => rw [hx] at g; simp [pickBy] at g
  · exact g
  · rw [g, List.take_of_length_le (by simpa using h)]
    apply pickBy_perm
    exact ((List.mergeSort_perm _ _).map _).trans (by rw [drawn_fst])

/-- With active sampling, fewer than `topK` eligible posts drew strictly more than the pick. -/
theorem thompson_pick_drew_well (c : Cold α) (draw : Nat → α) (e : List Nat) (i : Nat)
    (hk : 0 < c.topK) (ha : Num.le c.alpha0 zero = false) (hb : Num.le c.beta0 zero = false)
    (h : pickThompson c scores draw e = some i) :
    ∃ t, e[t]? = some i ∧
      ((e.zipIdx.map fun (i, t) => (i, draw t)).countP fun p => !Num.tle p.2 (draw t)) < c.topK := by
  have h : pickBy scores ((((e.zipIdx.map fun (i, t) => (i, draw t)).mergeSort rankLe).take
      c.topK).map (·.1)) = some i := by
    unfold pickThompson at h
    split at h
    · cases h
    · simpa [ha, hb, Nat.pos_iff_ne_zero.mp hk] using h
  have hm := pickBy_mem _ _ _ h
  generalize hd : (e.zipIdx.map fun (i, t) => (i, draw t)) = drawn at *
  have hsort := List.pairwise_mergeSort (le := rankLe (α := α)) rankLe_trans rankLe_total drawn
  have hperm := List.mergeSort_perm drawn rankLe
  generalize drawn.mergeSort rankLe = L at *
  obtain ⟨⟨i', v⟩, hin, rfl⟩ := List.mem_map.mp hm
  obtain ⟨a, hal, hae⟩ := List.getElem_of_mem hin
  simp only [List.length_take] at hal
  rw [List.getElem_take] at hae
  have hmem : (i', v) ∈ drawn := hperm.mem_iff.mp (hae ▸ List.getElem_mem _)
  rw [← hd] at hmem
  simp only [List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq] at hmem
  obtain ⟨_, t, ht, rfl, rfl⟩ := hmem
  refine ⟨t, ht, ?_⟩
  rw [← hperm.countP_eq, ← List.take_append_drop a L, List.countP_append]
  have h0 : (L.drop a).countP (fun p => !Num.tle p.2 (draw t)) = 0 := by
    rw [List.countP_eq_zero]
    intro p hp
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_drop]
    simp only [List.length_drop] at hb
    have self := (Ordered.total (draw t) (draw t)).elim id id
    rcases Nat.eq_zero_or_pos b with e0 | e0
    · subst e0; simp only [Nat.add_zero, hae, self]; simp
    · have := List.pairwise_iff_getElem.mp hsort a (a + b) (by omega) (by omega) (by omega)
      rw [hae] at this
      unfold rankLe at this
      cases h1 : Num.tle (L[a+b]).2 (draw t) <;> simp_all
  have h1 := List.countP_le_length (l := L.take a) (p := fun p => !Num.tle p.2 (draw t))
  simp only [List.length_take] at h1
  omega

/-- The published sampler keeps two posts and then lifts the better scored one. So with two or
more eligible posts, the one that `pickLe` orders last is never lifted, whatever the draws.
That order breaks a score tie by input position, so a post can be last without having a
lower score than the others. -/
theorem thompson_skips_the_last (c : Cold α) (draw : Nat → α) (e : List Nat) (hn : e.Nodup)
    (h2 : 2 ≤ e.length) (hk : 2 ≤ c.topK) (i : Nat)
    (h : pickThompson c scores draw e = some i) : ∃ j ∈ e, j ≠ i ∧ pickLe scores j i = true := by
  have two : ∀ xs : List Nat, xs.Nodup → 2 ≤ xs.length → (∀ x ∈ xs, x ∈ e) →
      pickBy scores xs = some i → ∃ j ∈ e, j ≠ i ∧ pickLe scores j i = true := by
    intro xs nd len sub hp
    match xs, len with
    | x :: y :: r, _ =>
      have hxy : x ≠ y := by simp at nd; exact fun e => nd.1.1 e
      have mx := pickBy_max scores _ i hp
      by_cases hx : x = i
      · exact ⟨y, sub y (by simp), by omega, mx y (by simp)⟩
      · exact ⟨x, sub x (by simp), hx, mx x (by simp)⟩
  rcases thompson_pool c scores draw e with g | g | ⟨_, g⟩
  · rw [g] at h; cases h
  · exact two e hn h2 (fun _ h => h) (g ▸ h)
  · rw [g] at h
    have pm := (List.mergeSort_perm (e.zipIdx.map fun (i, t) => (i, draw t)) rankLe).map (·.1)
    rw [drawn_fst] at pm
    refine two _ ?_ ?_ ?_ h
    · rw [List.map_take]; exact (List.take_sublist _ _).nodup (pm.nodup_iff.mpr hn)
    · simp; omega
    · intro x hx; rw [List.map_take] at hx; exact pm.mem_iff.mp (List.mem_of_mem_take hx)

/-- Two eligible posts with the same score: the later one is lifted for every draw. -/
theorem thompson_tie_prefers_later (c : Cold α) (draw : Nat → α) (i j : Nat) (hij : i < j)
    (hk : 2 ≤ c.topK) (h : Num.tle (nth scores i) (nth scores j) = true) :
    pickThompson c scores draw [i, j] = some j ∧ pickBy scores [i, j] = some j := by
  have hb : pickBy scores [i, j] = some j := by
    have : pickLe scores i j = true := by unfold pickLe; simp [h]; omega
    simp [pickBy, this]
  exact ⟨by rw [thompson_without_room scores c draw [i, j] (by simpa using hk), hb], hb⟩

end Picks
end ColdStart

section ExactCold
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

/-- Exact. For every seed, a lift never lowers a score, leaves every other post alone, and
leaves at most `rank` posts above the lifted one. -/
theorem lift_reaches_slot (c : Cold K) (topic : Bool) (posts : List ColdPost) (scores : List K)
    (slot : Nat → Nat → Nat) (draw : Nat → K)
    (hs : ∀ lo hi, lo < hi → lo ≤ slot lo hi ∧ slot lo hi < hi) (l : Lift) (out : List K)
    (h : @coldStart K (ex F) c topic posts scores slot draw = (out, some l)) :
    out.length = scores.length ∧ (∀ j, j ≠ l.index → out[j]? = scores[j]?) ∧
    ∃ old new, scores[l.index]? = some old ∧ out[l.index]? = some new ∧ old ≤ new ∧
      (out.countP fun x => decide (new < x)) ≤ l.rank := by
  letI := ex F
  rcases cold_start_outcome c topic posts scores slot draw with e | ⟨i, r, t, _, _, hi, ht, e⟩
  · rw [e] at h; cases h
  rw [e] at h
  simp only [Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨_, _, _, _, old, _, _, _, _, _, _, _, _, _, hold, _⟩ := cold_start_gates c posts scores i hi
  have hlt : i < scores.length := (List.getElem?_eq_some_iff.mp hold).1
  have hn : nth scores i = old := by simp [nth, hold]
  rw [hn, fmax_ex]
  refine ⟨by simp, fun j hj => by simp [Ne.symm hj], old,
    if old < t then t else old, hold, by simp [hlt], by split <;> grind, ?_⟩
  -- The target is entry `r` of the descending scores.
  unfold coldTarget at ht
  simp only at ht
  split at ht
  · cases ht
  rename_i hne
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨hr, ht⟩ := ht
  have hb := hs (min c.slotMin (min c.slotMax scores.length)) (min c.slotMax scores.length) (by omega)
  rw [hr] at ht hb
  have hlen : (descending scores).length = scores.length := by simp [descending]
  have hrl : r < (descending scores).length := by omega
  have htd : (descending scores)[r] = t := by simpa [nth, hrl] using ht
  have hsort : (descending scores).Pairwise fun a b => b ≤ a := by
    have := List.pairwise_mergeSort (le := fun a b : K => Num.tle b a)
      (fun a b c h1 h2 => by simp only [ex_tle, decide_eq_true_eq] at *; grind)
      (fun a b => by simp only [ex_tle, Bool.or_eq_true, decide_eq_true_eq]; grind) scores
    exact this.imp (by intro a b h; simpa only [ex_tle, decide_eq_true_eq] using h)
  have top : (scores.countP fun x => decide (t < x)) ≤ r := by
    have hp : (descending scores).Perm scores := List.mergeSort_perm _ _
    rw [← hp.countP_eq, ← List.take_append_drop r (descending scores), List.countP_append]
    have h0 : ((descending scores).drop r).countP (fun x => decide (t < x)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨b, hb', rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      simp only [List.length_drop] at hb'
      rcases Nat.eq_zero_or_pos b with e0 | e0
      · subst e0; simp only [Nat.add_zero, htd, decide_eq_true_eq]; grind
      · have := List.pairwise_iff_getElem.mp hsort r (r + b) (by omega) (by omega) (by omega)
        rw [htd] at this; simp only [decide_eq_true_eq]; grind
    have h1 := List.countP_le_length (l := (descending scores).take r) (p := fun x => decide (t < x))
    simp only [List.length_take] at h1
    omega
  simp only
  generalize hnew : (if old < t then t else old) = new
  have hge : t ≤ new := by grind
  have mono : ∀ (xs : List K) (i : Nat),
      (xs.set i new).countP (fun x => decide (new < x)) ≤ xs.countP fun x => decide (t < x) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro i
      have tail : xs.countP (fun x => decide (new < x)) ≤ xs.countP fun x => decide (t < x) :=
        List.countP_mono_left (fun x _ h => by simp only [decide_eq_true_eq] at *; grind)
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.countP_cons]
        have : ¬ new < new := by grind
        simp only [this, decide_false, Bool.false_eq_true, ite_false]; omega
      | succ i =>
        simp only [List.set_cons_succ, List.countP_cons]
        have := ih i
        by_cases a : new < x
        · have : t < x := by grind
          simp only [a, this, decide_true, ite_true]; omega
        · simp only [a, decide_false, Bool.false_eq_true, ite_false]; omega
  exact Nat.le_trans (mono scores i) top

private theorem natCast_nn (n : Nat) : (0:K) ≤ (Ring.intCast (α := K)).intCast (n : Int) := by
  cases n with
  | zero => have : (Ring.intCast (α := K)).intCast ((0:Nat) : Int) = 0 := by grind
            rw [this]; grind
  | succ m => have := natCast_pos (K := K) (m + 1) (by omega); grind

/-- Exact. The posterior is a Beta whose parameters are never below the prior, and together
they gain exactly the discounted view count. Favorites beyond that count are ignored. -/
theorem posterior_counts (c : Cold K) (p : ColdPost) (h : 0 ≤ c.scale) :
    let n := c.scale * (Ring.intCast (α := K)).intCast ((p.views.getD 0 : Nat) : Int)
    c.alpha0 ≤ (@posterior K (ex F) c p).a ∧ c.beta0 ≤ (@posterior K (ex F) c p).b ∧
    (@posterior K (ex F) c p).a + (@posterior K (ex F) c p).b = c.alpha0 + c.beta0 + n := by
  intro n
  have hn : 0 ≤ n := mul_nn h (natCast_nn _)
  have hx : (0:K) ≤ (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) := by
    have := natCast_nn (K := K) (max (p.favs.getD 0) 0).toNat
    rwa [Int.toNat_of_nonneg (by omega)] at this
  unfold posterior
  simp only [fmin_ex, fmax_ex, ex_add, ex_sub, zero_ex]
  show _ ≤ c.alpha0 + (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0)) ∧ _ ≤ c.beta0 + (if n - (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0)) < 0 then 0 else n - (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0))) ∧ c.alpha0 + (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0)) + (c.beta0 + (if n - (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0)) < 0 then 0 else n - (if n < (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) then n else
    (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0)))) = _
  generalize (Ring.intCast (α := K)).intCast (max (p.favs.getD 0) 0) = x at *
  grind

end ExactCold

/-! ## Page decode and page exploration -/

section Rearrange
variable {β : Type}

private theorem range_map_get (xs : List (Option β)) :
    (List.range xs.length).map (fun i => xs[i]?.join) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp at h1; simp [h1]

private theorem place_get (order : List Nat) (ranked : List β) (hn : order.Nodup) (j i : Nat)
    (h : order[j]? = some i) : place order ranked i = ranked[j]? := by
  have : order.idxOf? i = some j := by
    obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp h
    have hi : i ∈ order := e ▸ List.getElem_mem hj
    cases hx : order.idxOf? i with
    | none => exact absurd (List.idxOf?_eq_none_iff.mp hx) (by simpa using hi)
    | some k =>
      have hk : order[k]? = some i := by
        have := List.findIdx?_eq_some_iff_getElem.mp hx
        obtain ⟨hk, e', _⟩ := this
        rw [List.getElem?_eq_getElem hk]; simpa using e'
      have := (List.Nodup.getElem?_inj hj hn).mp (h.trans hk.symm)
      rw [this]
  simp [place, this]

private theorem place_all (order : List Nat) (ranked : List (Option β)) (hn : order.Nodup)
    (hl : order.length = ranked.length) :
    order.map (fun i => (place order ranked i).join) = ranked := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  simp only [List.length_map] at h1
  simp [place_get order ranked hn j order[j] (List.getElem?_eq_getElem h1), h2]

private theorem split_range (n : Nat) (order : List Nat) (hn : order.Nodup)
    (hs : ∀ i ∈ order, i < n) :
    (order ++ (List.range n).filter fun i => !order.contains i).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr
  · intro i
    simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
    have := hs i
    by_cases h : i ∈ order <;> simp_all
  · refine List.nodup_append.mpr ⟨hn, List.nodup_range.filter _, ?_⟩
    intro a ha b hb e
    subst e; simp at hb; exact hb.2 ha

private theorem rearrange (n : Nat) (order pool : List Nat) (s : Nat → Option β)
    (hn : pool.Nodup) (hs : ∀ i ∈ pool, i < n) (hp : order.Perm pool) :
    ((List.range n).map fun i =>
      if order.contains i then (place order (pool.map s) i).join else s i).Perm
    ((List.range n).map s) := by
  have ho := hp.nodup_iff.mpr hn
  refine ((split_range n order ho fun i h => hs i (hp.mem_iff.mp h)).symm.map _).trans ?_
  refine List.Perm.trans ?_ ((split_range n pool hn hs).map s)
  rw [List.map_append, List.map_append]
  apply List.Perm.append
  · have : order.map (fun i => if order.contains i then (place order (pool.map s) i).join else s i) =
        order.map fun i => (place order (pool.map s) i).join :=
      List.map_congr_left fun i h => by simp [h]
    rw [this, place_all order (pool.map s) ho (by simp [hp.length_eq])]
  · have : (List.range n).filter (fun i => !order.contains i) =
        (List.range n).filter fun i => !pool.contains i := by
      apply List.filter_congr; intro i _; simp [hp.mem_iff]
    rw [this]
    refine List.Perm.of_eq (List.map_congr_left fun i h => ?_)
    have : i ∉ order := by simp at h; exact fun g => h.2 (hp.mem_iff.mp g)
    simp [this]

end Rearrange

section Page
variable {α : Type} [Num α]

private theorem optOrder_perm (scores : List (Option α)) :
    (optOrder scores).Perm (List.range scores.length) := List.mergeSort_perm _ _

private theorem picks_nodup (slots : List (Option Nat)) :
    (slotPicks slots).Nodup ∧ ∀ i ∈ slotPicks slots, i < slots.length := by
  have sub : ∀ (xs : List (Option Nat)) (n : Nat),
      (((xs.zipIdx n).filterMap fun (s, i) => s.map fun s => (s, i)).map (·.2)).Sublist
        (List.range' n xs.length) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro n
      simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ]
      cases x with
      | none => exact (ih (n+1)).cons n
      | some v => exact (ih (n+1)).cons_cons n
  have p : (slotPicks slots).Perm ((slots.zipIdx.filterMap fun (s, i) => s.map fun s => (s, i)).map
    (·.2)) := (List.mergeSort_perm _ _).map _
  refine ⟨p.nodup_iff.mpr ((sub slots 0).nodup List.nodup_range'), fun i hi => ?_⟩
  have := (sub slots 0).mem (p.mem_iff.mp hi)
  simpa using this

private theorem decodeOrder_perm (scores : List (Option α)) (slots : List (Option Nat))
    (h : slots.length = scores.length) :
    (decodeOrder scores slots).Perm (List.range scores.length) := by
  obtain ⟨h1, h2⟩ := picks_nodup slots
  refine List.Perm.trans ?_ (split_range scores.length (slotPicks slots) h1 (h ▸ h2))
  exact List.Perm.append_left _ ((optOrder_perm scores).filter _)

/-- Page decode only moves scores between posts. No score is created, lost or changed. -/
theorem page_decode_permutes (enabled : Bool) (scores : List (Option α)) (slots : List (Option Nat))
    (h : slots.length = scores.length) : (pageDecode enabled scores slots).Perm scores := by
  unfold pageDecode
  split
  · unfold decodedOnTop
    split
    · exact .refl _
    · simp only [Option.getD_some]
      have hp := (decodeOrder_perm scores slots h).trans (optOrder_perm scores).symm
      have r := rearrange scores.length (decodeOrder scores slots) (optOrder scores)
        (fun i => scores[i]?.join) ((optOrder_perm scores).nodup_iff.mpr List.nodup_range)
        (fun i hi => by simpa using (optOrder_perm scores).mem_iff.mp hi) hp
      rw [range_map_get] at r
      refine List.Perm.trans (List.Perm.of_eq (List.map_congr_left fun i hi => ?_)) r
      have : i ∈ decodeOrder scores slots := (decodeOrder_perm scores slots h).mem_iff.mpr hi
      simp [this]
  · exact .refl _

/-- The j-th post of the decoded order receives the j-th best score. The decoded order is the
model's slots in order, then every other post by score. -/
theorem page_decode_assigns (scores : List (Option α)) (slots : List (Option Nat))
    (h : slots.length = scores.length) (hs : slotPicks slots ≠ []) (j i : Nat)
    (hj : (decodeOrder scores slots)[j]? = some i) :
    (pageDecode true scores slots)[i]? =
      (optOrder scores)[j]?.map (fun k => scores[k]?.join) := by
  have hp := decodeOrder_perm scores slots h
  have hi : i < scores.length := by
    simpa using hp.mem_iff.mp (List.mem_of_getElem? hj)
  have hjl : j < (optOrder scores).length := by
    rw [(optOrder_perm scores).length_eq, ← hp.length_eq]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have := place_get (decodeOrder scores slots) ((optOrder scores).map fun i => scores[i]?.join)
    (hp.nodup_iff.mpr List.nodup_range) j i hj
  simp [pageDecode, decodedOnTop, hs, hi, this, hjl]

private theorem choose_lt (last : Nat) (ws : List α) (d : α) (j : Nat) :
    choose last d j ws = last ∨ (j ≤ choose last d j ws ∧ choose last d j ws < j + ws.length) := by
  induction ws generalizing d j with
  | nil => exact .inl rfl
  | cons w ws ih =>
    simp only [choose, List.length_cons]
    split
    · right; omega
    · rcases ih (Num.sub d w) (j+1) with h | h
      · exact .inl h
      · right; omega

private theorem cons_eraseIdx_perm (xs : List Nat) (j : Nat) (h : j < xs.length) :
    (xs[j] :: xs.eraseIdx j).Perm xs := by
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => exact .refl _
    | succ j =>
      exact (List.Perm.swap x _ _).trans ((ih j (by simpa using h)).cons x)

private theorem plackett_perm (logits : List α) (draw : Nat → α) (f t : Nat) (rem : List Nat)
    (h : rem.length = f) : ((plackettLuce logits draw f t rem).map (·.1)).Perm rem := by
  induction f generalizing t rem with
  | zero => rw [List.length_eq_zero_iff.mp h]; simp [plackettLuce]
  | succ f ih =>
    unfold plackettLuce
    have hne : rem.isEmpty = false := by cases rem <;> simp_all
    simp only [hne, Bool.false_eq_true, ite_false, List.map_cons]
    generalize hj : choose (α := α) (rem.length - 1) _ 0 _ = j
    have hlt : j < rem.length := by
      have := choose_lt (rem.length - 1) (slotWeights logits rem)
        (Num.mul (draw t) (sum (slotWeights logits rem))) 0
      rw [hj] at this
      simp only [slotWeights, List.length_map] at this; omega
    have := ih (t+1) (rem.eraseIdx j) (by rw [List.length_eraseIdx_of_lt hlt]; omega)
    simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact (this.cons _).trans (cons_eraseIdx_perm rem j hlt)

private theorem explore_order (scores : List (Option α)) (topK : Nat) (logits : List α)
    (draw : Nat → α) :
    let pool := (optOrder scores).take topK
    ((plackettLuce logits draw pool.length 0 (List.range pool.length)).map
      fun (p : Nat × α) => pool[p.1]?.getD 0).Perm pool := by
  intro pool
  have := (plackett_perm logits draw pool.length 0 (List.range pool.length) (by simp)).map
    (fun k => pool[k]?.getD 0)
  rw [List.map_map] at this
  refine this.trans (List.Perm.of_eq ?_)
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp [h2]

/-- For every sequence of draws, exploration only moves scores between posts. -/
theorem explore_permutes (enabled decode : Bool) (slots : List (Option Nat))
    (scores : List (Option α)) (topK : Nat) (temperature : α) (draw : Nat → α) :
    (pageExplore enabled decode slots scores topK temperature draw).1.Perm scores := by
  unfold pageExplore
  split
  · exact .refl _
  · split
    · exact .refl _
    · unfold explore
      simp only
      split
      · exact .refl _
      · simp only [Option.getD_some]
        have r := fun logits => rearrange scores.length _ ((optOrder scores).take topK)
          (fun i => scores[i]?.join)
          ((List.take_sublist _ _).nodup ((optOrder_perm scores).nodup_iff.mpr List.nodup_range))
          (fun i hi => by simpa using (optOrder_perm scores).mem_iff.mp (List.mem_of_mem_take hi))
          (explore_order scores topK logits draw)
        rw [range_map_get] at r
        exact r _

/-- Posts outside the best `topK` keep their score whatever the draws, and get no propensity. -/
theorem explore_leaves_the_rest (enabled decode : Bool) (slots : List (Option Nat))
    (scores : List (Option α)) (topK : Nat) (temperature : α) (draw : Nat → α) (i : Nat)
    (hi : i < scores.length) (h : i ∉ (optOrder scores).take topK) :
    (pageExplore enabled decode slots scores topK temperature draw).1[i]? = scores[i]? ∧
    (pageExplore enabled decode slots scores topK temperature draw).2[i]? = some none := by
  unfold pageExplore
  split
  · simp [hi]
  · split
    · simp [hi]
    · unfold explore
      simp only
      split
      · simp [hi]
      · have ho : ∀ logits : List α, i ∉ ((plackettLuce logits draw ((optOrder scores).take topK).length 0
            (List.range ((optOrder scores).take topK).length)).map
            fun p => ((optOrder scores).take topK)[p.1]?.getD 0) :=
          fun logits hc => h ((explore_order scores topK logits draw).mem_iff.mp hc)
        simp only [Option.getD_some, List.getElem?_map, List.getElem?_range hi, Option.map_some]
        constructor
        · rw [ite_eq_right (by simpa using ho _)]
          simp [List.getElem?_eq_getElem hi]
        · rw [place, List.idxOf?_eq_none_iff.mpr (ho _)]; rfl

/-- Exploration is off when disabled or when page decode placed any post. -/
theorem explore_skipped (enabled decode : Bool) (slots : List (Option Nat))
    (scores : List (Option α)) (topK : Nat) (temperature : α) (draw : Nat → α)
    (h : enabled = false ∨ (decode = true ∧ slots.any Option.isSome = true)) :
    pageExplore enabled decode slots scores topK temperature draw =
      (scores, scores.map fun _ => none) := by
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · cases enabled <;> simp [pageExplore, h]

end Page

section ExactPage
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

private theorem optLe_ex (scores : List (Option K)) (a b : Nat) : @optLe K (ex F) scores a b = true →
    @orInf K (ex F) (scores[b]?.join) ≤ @orInf K (ex F) (scores[a]?.join) := by
  unfold optLe
  simp only [ex_lt, decide_eq_true_eq]
  generalize @orInf K (ex F) (scores[a]?.join) = x
  generalize @orInf K (ex F) (scores[b]?.join) = y
  intro h
  split at h
  · cases h
  · grind

private theorem optOrder_sorted (scores : List (Option K)) :
    (@optOrder K (ex F) scores).Pairwise fun a b =>
      @orInf K (ex F) (scores[b]?.join) ≤ @orInf K (ex F) (scores[a]?.join) := by
  refine (List.pairwise_mergeSort ?_ ?_ _).imp fun h => optLe_ex F scores _ _ h
  · intro a b c
    unfold optLe
    simp only [ex_lt, decide_eq_true_eq]
    generalize @orInf K (ex F) (scores[a]?.join) = x
    generalize @orInf K (ex F) (scores[b]?.join) = y
    generalize @orInf K (ex F) (scores[c]?.join) = z
    grind
  · intro a b
    unfold optLe
    simp only [ex_lt, decide_eq_true_eq, Bool.or_eq_true]
    generalize @orInf K (ex F) (scores[a]?.join) = x
    generalize @orInf K (ex F) (scores[b]?.join) = y
    have := Nat.le_total a b
    grind

/-- Exact. Scores never increase along the decoded order. Equal scores can appear
in a different order when the selector breaks ties. -/
theorem page_decode_serves_order (scores : List (Option K)) (slots : List (Option Nat))
    (h : slots.length = scores.length) (hs : slotPicks slots ≠ []) :
    (@decodeOrder K (ex F) scores slots).Pairwise fun a b =>
      @orInf K (ex F) ((@pageDecode K (ex F) true scores slots)[b]?.join) ≤
      @orInf K (ex F) ((@pageDecode K (ex F) true scores slots)[a]?.join) := by
  letI := ex F
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have hl : (decodeOrder scores slots).length = (optOrder scores).length := by
    rw [(decodeOrder_perm scores slots h).length_eq, (optOrder_perm scores).length_eq]
  rw [page_decode_assigns scores slots h hs a _ (List.getElem?_eq_getElem ha),
    page_decode_assigns scores slots h hs b _ (List.getElem?_eq_getElem hb)]
  have := List.pairwise_iff_getElem.mp (optOrder_sorted F scores) a b (by omega) (by omega) hab
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  exact this

private theorem sum_cons (w : K) (ws : List K) : @sum K (ex F) (w :: ws) = w + @sum K (ex F) ws := by
  have : ∀ (ys : List K) (a b : K), ys.foldl (· + ·) (a + b) = a + ys.foldl (· + ·) b := by
    intro ys
    induction ys with
    | nil => intro a b; rfl
    | cons y ys ih =>
      intro a b; simp only [List.foldl_cons]
      have : a + b + y = a + (b + y) := by grind
      rw [this, ih]
  show (w :: ws).foldl (· + ·) (@zero K (ex F)) = w + ws.foldl (· + ·) (@zero K (ex F))
  rw [zero_ex, List.foldl_cons, ← this]
  have : (0:K) + w = w + 0 := by grind
  rw [this]

private theorem sum_nil : @sum K (ex F) [] = 0 := zero_ex F

private theorem sum_nn (ws : List K) (h : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ @sum K (ex F) ws := by
  induction ws with
  | nil => rw [sum_nil]; grind
  | cons w ws ih =>
    rw [sum_cons]
    have := h w (by simp); have := ih fun x hx => h x (by simp [hx]); grind

private theorem sum_take_mono (ws : List K) (h : ∀ w ∈ ws, 0 ≤ w) (a b : Nat) (hab : a ≤ b) :
    @sum K (ex F) (ws.take a) ≤ @sum K (ex F) (ws.take b) := by
  induction ws generalizing a b with
  | nil => simp only [List.take_nil]; grind
  | cons w ws ih =>
    cases a with
    | zero => rw [List.take_zero, sum_nil]; exact sum_nn F _ fun x hx => h x (List.mem_of_mem_take hx)
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [List.take_succ_cons, List.take_succ_cons, sum_cons, sum_cons]
        have := ih (fun x hx => h x (by simp [hx])) a b (by omega); grind

private theorem choose_spec (last : Nat) (ws : List K) (d : K) (j : Nat) (h0 : 0 < d)
    (h1 : d ≤ @sum K (ex F) ws) :
    ∃ m, m < ws.length ∧ @choose K (ex F) last d j ws = j + m ∧
      @sum K (ex F) (ws.take m) < d ∧ d ≤ @sum K (ex F) (ws.take (m+1)) := by
  induction ws generalizing d j with
  | nil => rw [sum_nil] at h1; grind
  | cons w ws ih =>
    rw [sum_cons] at h1
    simp only [choose, ex_sub, ex_le, zero_ex, decide_eq_true_eq]
    by_cases hd : d - w ≤ 0
    · refine ⟨0, by simp, by simp [hd], ?_, ?_⟩
      · rw [List.take_zero, sum_nil]; exact h0
      · rw [List.take_succ_cons, List.take_zero, sum_cons, sum_nil]; grind
    · obtain ⟨m, m1, m2, m3, m4⟩ := ih (d - w) (j+1) (by grind) (by grind)
      refine ⟨m+1, by simp; omega, by simp only [hd, ite_false]; rw [m2]; omega, ?_, ?_⟩
      · rw [List.take_succ_cons, sum_cons]; grind
      · rw [List.take_succ_cons, sum_cons]; grind

/-- Exact. A draw u in (0, 1] picks entry j exactly when u lies in the j-th interval of the
cumulative weights. That interval has length w_j / total, the propensity the code reports. So
a uniform draw picks each post with its reported propensity. -/
theorem choose_is_inverse_cdf (ws : List K) (hw : ∀ w ∈ ws, 0 < w) (u : K) (h0 : 0 < u)
    (h1 : u ≤ 1) (j : Nat) (hj : j < ws.length) :
    let total := @sum K (ex F) ws
    (@choose K (ex F) (ws.length - 1) (u * total) 0 ws = j ↔
      @sum K (ex F) (ws.take j) / total < u ∧ u ≤ @sum K (ex F) (ws.take (j+1)) / total) ∧
    @sum K (ex F) (ws.take (j+1)) / total - @sum K (ex F) (ws.take j) / total =
      @nth K (ex F) ws j / total := by
  intro total
  have nn : ∀ w ∈ ws, 0 ≤ w := fun w h => by have := hw w h; grind
  have step : ∀ (xs : List K) (j : Nat) (hj : j < xs.length),
      @sum K (ex F) (xs.take (j+1)) = @sum K (ex F) (xs.take j) + xs[j] := by
    intro xs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj
      cases j with
      | zero => simp only [List.take_succ_cons, List.take_zero, sum_cons, sum_nil,
          List.getElem_cons_zero]; grind
      | succ j =>
        rw [List.take_succ_cons, List.take_succ_cons, sum_cons, sum_cons, ih j (by simpa using hj)]
        simp only [List.getElem_cons_succ]; grind
  have ht : 0 < total := by
    have a := sum_take_mono F ws nn (j+1) ws.length (by omega)
    rw [List.take_length, step ws j hj] at a
    have b := sum_nn F (ws.take j) fun x hx => nn x (List.mem_of_mem_take hx)
    have c := hw ws[j] (List.getElem_mem hj)
    show 0 < @sum K (ex F) ws
    grind
  have hne : total ≠ 0 := by grind
  have lt_iff : ∀ a, a / total < u ↔ a < u * total := by
    intro a
    constructor
    · intro h
      have := OrderedRing.mul_lt_mul_of_pos_right h ht
      have e : a / total * total = a := by grind
      grind
    · intro h
      refine Decidable.byContradiction fun hn => ?_
      have := mul_nn (a := a / total - u) (b := total) (by grind) (by grind)
      have e : a / total * total = a := by grind
      grind
  have le_iff : ∀ a, u ≤ a / total ↔ u * total ≤ a := by
    intro a
    have := lt_iff a
    grind
  constructor
  · rw [lt_iff, le_iff]
    obtain ⟨m, m1, m2, m3, m4⟩ := choose_spec F (ws.length - 1) ws (u * total) 0
      (OrderedRing.mul_pos h0 ht) (by
        have := mul_nn (a := 1 - u) (b := total) (by grind) (by grind)
        show u * total ≤ total
        grind)
    rw [m2]
    constructor
    · intro e; have : m = j := by omega
      subst this; exact ⟨m3, m4⟩
    · rintro ⟨a, b⟩
      rcases Nat.lt_trichotomy m j with h | h | h
      · have := sum_take_mono F ws nn (m+1) j h; grind
      · omega
      · have := sum_take_mono F ws nn (j+1) m h; grind
  · have : @nth K (ex F) ws j = ws[j] := by simp [nth, hj]
    rw [step ws j hj, this]; grind

/-- Exact. In every slot the propensities are positive and add up to 1. -/
theorem slot_propensities (h : ExpLaws F) (logits : List K) (remaining : List Nat)
    (hr : remaining ≠ []) :
    let ws := @slotWeights K (ex F) logits remaining
    (∀ w ∈ ws, 0 < w ∧ 0 < w / @sum K (ex F) ws) ∧
    @sum K (ex F) (ws.map (· / @sum K (ex F) ws)) = 1 := by
  intro ws
  have pos : ∀ w ∈ ws, 0 < w := by
    intro w hw
    simp only [ws, slotWeights, List.mem_map, ex_exp] at hw
    obtain ⟨_, _, rfl⟩ := hw; exact h.pos _
  have ht : 0 < @sum K (ex F) ws := by
    have hne : ws ≠ [] := by simp [ws, slotWeights, hr]
    match ws, hne, pos with
    | w :: r, _, pos =>
      rw [sum_cons]
      have := pos w (by simp)
      have := sum_nn F r fun x hx => by have := pos x (by simp [hx]); grind
      grind
  refine ⟨fun w hw => ⟨pos w hw, div_pos' (pos w hw) ht⟩, ?_⟩
  have : ∀ (xs : List K) (t : K), @sum K (ex F) (xs.map (· / t)) = @sum K (ex F) xs / t := by
    intro xs t
    induction xs with
    | nil => rw [List.map_nil, sum_nil]; grind
    | cons x xs ih => rw [List.map_cons, sum_cons, sum_cons, ih]; grind
  rw [this]; grind

/-- Exact. Subtracting the best logit cancels: the odds of two posts are exp of their logit
difference, and the higher logit never gets the smaller weight. -/
theorem slot_odds (h : ExpLaws F) (logits : List K) (remaining : List Nat) (a b i k : Nat)
    (ha : remaining[a]? = some i) (hb : remaining[b]? = some k) :
    let w := @slotWeights K (ex F) logits remaining
    let l := @nth K (ex F) logits
    @nth K (ex F) w a = @nth K (ex F) w b * F.exp (l i - l k) ∧
    (l k ≤ l i → @nth K (ex F) w b ≤ @nth K (ex F) w a) := by
  intro w l
  have get : ∀ a i, remaining[a]? = some i → @nth K (ex F) w a =
      F.exp (l i - (remaining.map l).foldl (@fmax K (ex F)) F.bottom) := by
    intro a i h
    simp only [w, slotWeights, nth, List.getElem?_map, h, Option.map_some, Option.getD_some, ex_exp,
      ex_sub, ex_negInf]
    rfl
  rw [get a i ha, get b k hb]
  generalize (remaining.map l).foldl (@fmax K (ex F)) F.bottom = t
  constructor
  · rw [← h.add]; congr 1; grind
  · intro hl; exact h.mono _ _ (by grind)

end ExactPage

/-! ## Response merge, histories and list lengths -/

section Merge
variable {α : Type} [Num α]

private theorem lookup_filter {β : Type} (a b : Nat) (xs : List (Nat × β)) (h : a ≠ b) :
    lookup a (xs.filter (·.1 != b)) = lookup a xs := by
  unfold lookup
  rw [← List.filter_reverse, List.find?_filter]
  congr 2
  funext x
  by_cases e : x.1 = a <;> simp_all

/-- What Home Mixer keeps for the k-th candidate after the ranker replies. The first candidate
with a returned ID takes the returned score. A repeated ID, or one the reply left out, keeps
its local score. -/
theorem merge_spec (returned : List (Nat × Ranked α)) (locals : List (Nat × Local α)) (k id : Nat)
    (l : Local α) (h : locals[k]? = some (id, l)) :
    (merge returned locals)[k]? = some (
      if id ∈ (locals.take k).map (·.1) then l else
        match lookup id returned with
        | some r => ⟨r.weighted.getD l.weighted, r.score⟩
        | none => l) := by
  induction locals generalizing returned k with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold merge
      cases lookup a returned <;> simp
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      unfold merge
      cases ha : lookup a returned with
      | none =>
        simp only [List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, List.mem_cons]
        rw [ih returned k h]
        by_cases e : id = a
        · subst e; simp [ha]
        · simp [e]
      | some r =>
        simp only [List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, List.mem_cons]
        rw [ih _ k h]
        by_cases e : id = a
        · subst e
          have : lookup id (returned.filter (·.1 != id)) = none :=
            lookup_none _ _ (by simp)
          simp [this]
        · simp [e, lookup_filter id a returned e]

/-- A failed ranker call leaves every local score in place, and a reply never changes the
number or order of candidates. -/
theorem ranker_failure_keeps_local (reply : Option (List (Ranked α)))
    (locals : List (Nat × Local α)) :
    vmScore none locals = locals.map (·.2) ∧ (vmScore reply locals).length = locals.length := by
  refine ⟨rfl, ?_⟩
  have : ∀ returned : List (Nat × Ranked α), (merge returned locals).length = locals.length := by
    induction locals with
    | nil => intro r; rfl
    | cons x xs ih => intro r; obtain ⟨a, b⟩ := x; unfold merge; split <;> simp [ih]
  cases reply with
  | none => simp [vmScore]
  | some rs => exact this _

/-- The history sent for DPP has no repeated post, no more than `cap` posts, and only posts
from dated responses. -/
theorem dpp_history_spec (cap : Nat) (rs : List Response) :
    ((dppHistory cap rs).map Served.tweet).Nodup ∧ (dppHistory cap rs).length ≤ cap ∧
    ∀ s ∈ dppHistory cap rs, ∃ r ∈ rs, r.time = some s.time ∧ (s.tweet : Int) ∈ r.ids := by
  have loop : ∀ (P : Served → Prop) (xs : List (Int × Int)) (acc : List Served),
      (∀ x ∈ xs, 0 ≤ x.1 → P ⟨x.1.toNat, x.2⟩) →
      (acc.map Served.tweet).Nodup → acc.length ≤ cap → (∀ s ∈ acc, P s) →
      ((dppHistoryLoop cap acc xs).map Served.tweet).Nodup ∧
      (dppHistoryLoop cap acc xs).length ≤ cap ∧ ∀ s ∈ dppHistoryLoop cap acc xs, P s := by
    intro P xs
    induction xs with
    | nil => intro acc _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons x xs ih =>
      intro acc hP h1 h2 h3
      obtain ⟨id, t⟩ := x
      have hP' := fun x hx => hP x (List.mem_cons_of_mem _ hx)
      unfold dppHistoryLoop
      split
      · exact ⟨h1, h2, h3⟩
      · split
        · exact ih acc hP' h1 h2 h3
        · split
          · exact ih acc hP' h1 h2 h3
          · rename_i hc hneg hdup
            refine ih _ hP' ?_ (by simp; omega) ?_
            · rw [List.map_append, List.nodup_append]
              refine ⟨h1, by simp, ?_⟩
              intro a ha b hb e
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              subst hb; subst e
              obtain ⟨s, hs, he⟩ := List.mem_map.mp ha
              exact hdup (List.any_eq_true.mpr ⟨s, hs, by simp [he]⟩)
            · intro s hs
              rcases List.mem_append.mp hs with h | h
              · exact h3 s h
              · rw [List.mem_singleton.mp h]
                exact hP (id, t) List.mem_cons_self (by omega)
  unfold dppHistory
  apply loop _ _ [] ?_ (by simp) (by simp) (by simp)
  rintro ⟨id, t⟩ hx h0
  simp only [List.mem_flatMap, List.mem_map, Prod.exists, (List.mergeSort_perm _ _).mem_iff,
    List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hx
  obtain ⟨t', ids, ⟨r, hr, t'', ht, rfl, rfl⟩, i, hi, rfl, rfl⟩ := hx
  refine ⟨r, hr, ht, ?_⟩
  simp only at h0 ⊢
  rwa [Int.toNat_of_nonneg h0]

/-- The served posts that seed the DPP window are at most ten minutes old and fit its size. -/
theorem window_history_recent (now : Int) (history : List Served) (size : Nat) :
    (windowHistory now history size).length ≤ size ∧
    ∀ s ∈ windowHistory now history size, s ∈ history ∧ now - s.time ≤ 600000 := by
  refine ⟨by simp [windowHistory]; omega, fun s hs => ?_⟩
  have hc : ∀ xs : List Served, (chunks xs).flatten = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold chunks
      split
      · rename_i h; rw [h] at ih; split <;> simp_all
      · simp [ih]
  have := List.mem_of_mem_take hs
  simp only [List.mem_flatMap, List.mem_reverse] at this
  obtain ⟨c, h1, h2⟩ := this
  have hm : s ∈ history.takeWhile fun h => now - h.time ≤ historyMaxAge := by
    rw [← hc (history.takeWhile fun h => now - h.time ≤ historyMaxAge)]
    exact List.mem_flatten.mpr ⟨c, h1, h2⟩
  refine ⟨(List.takeWhile_sublist _).mem hm, ?_⟩
  have := List.all_eq_true.mp (List.all_takeWhile (p := fun h : Served =>
    decide (now - h.time ≤ historyMaxAge)) (l := history)) s hm
  exact of_decide_eq_true this

/-- With distinct candidate IDs, every post that the ranker returned takes the returned score,
and every post it left out keeps its local score. Home Mixer drops duplicate IDs earlier, so
this is the case that its pipeline reaches. -/
theorem distinct_ids_take_reply (rs : List (Ranked α)) (locals : List (Nat × Local α))
    (hn : (locals.map (·.1)).Nodup) (k id : Nat) (l : Local α) (h : locals[k]? = some (id, l)) :
    (vmScore (some rs) locals)[k]? = some (
      match lookup id (rs.map fun r => (r.tweet, r)) with
      | some r => ⟨r.weighted.getD l.weighted, r.score⟩
      | none => l) := by
  rw [vmScore, merge_spec _ _ _ _ _ h]
  have hk : k < (locals.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.mp h).1
  have hid : (locals.map (·.1))[k]? = some id := by simp [h]
  have : id ∉ (locals.take k).map (·.1) := by
    intro hm
    rw [List.map_take] at hm
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    simp only [List.length_take] at hj
    rw [List.getElem_take] at e
    have : (locals.map (·.1))[j]? = (locals.map (·.1))[k]? := by
      rw [hid, List.getElem?_eq_getElem (by omega), e]
    have := (List.Nodup.getElem?_inj (by omega) hn).mp this
    omega
  rw [ite_eq_right this]

end Merge

/-! ## Scorer branches -/

section Stages
variable {α : Type} [Num α]

private theorem applyScored_get {π σ : Type} (u : π → σ → π) (posts : List π)
    (f : π → Option σ) (i : Nat) :
    (applyScored u posts (posts.map f))[i]? =
      posts[i]?.map fun p => match f p with | some s => u p s | none => p := by
  simp only [applyScored, List.length_map, ite_true, List.getElem?_zipWith, List.getElem?_map]
  cases posts[i]? <;> rfl

/-- A scorer that returns the wrong number of results, or an error for every post, changes no
post. An error for one post leaves the other posts' results in place. -/
theorem scorer_errors_change_nothing {π σ : Type} (update : π → σ → π) (posts : List π)
    (scored : List (Option σ)) :
    (scored.length ≠ posts.length → applyScored update posts scored = posts) ∧
    ((∀ s ∈ scored, s = none) → applyScored update posts scored = posts) ∧
    (applyScored update posts scored).length = posts.length ∧
    ∀ i : Nat, scored[i]? = some none → (applyScored update posts scored)[i]? = posts[i]? := by
  have get : ∀ i : Nat, (scored[i]? = some none ∨ scored.length ≠ posts.length) →
      (applyScored update posts scored)[i]? = posts[i]? := by
    intro i h
    unfold applyScored
    split
    · rename_i hl
      rcases h with h | h
      · rw [List.getElem?_zipWith, h]; cases posts[i]? <;> rfl
      · exact absurd hl h
    · rfl
  refine ⟨fun h => by simp [applyScored, h], fun h => ?_, ?_, fun i h => get i (.inl h)⟩
  · by_cases hl : scored.length = posts.length
    · apply List.ext_getElem?
      intro i
      by_cases hi : i < scored.length
      · exact get i (.inl (by rw [List.getElem?_eq_getElem hi, h _ (List.getElem_mem hi)]))
      · simp only [applyScored, hl, ite_true]
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · simp [applyScored, hl]
  · unfold applyScored
    split
    · rename_i h; simp [h]
    · rfl

/-- What the immersive scorer does to each post. It writes a value only when it is on, the
request succeeded and the post is a carousel video without one. No other field changes. -/
theorem immersive_step_spec {ε : Type} (on : Bool) (reply : Option (Nat → ε))
    (posts : List (VideoPost α ε)) (i : Nat) :
    (immersiveStep on reply posts)[i]? = posts[i]?.map fun p =>
      match reply with
      | some f => if on && needsImmersive p then { p with immersive := some (f p.original) } else p
      | none => p := by
  unfold immersiveStep
  cases on with
  | false => cases reply <;> simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
    split
    · rename_i he
      rw [applyScored_get]
      cases hp : posts[i]? with
      | none => rfl
      | some p =>
        have : needsImmersive p = false := by
          simp only [askedImmersive, List.isEmpty_iff, List.map_eq_nil_iff,
            List.filter_eq_nil_iff] at he
          simpa using he p (List.mem_of_getElem? hp)
        cases reply <;> simp [this]
    · cases reply with
      | none => rw [applyScored_get]
      | some f =>
        simp only
        rw [applyScored_get]
        cases posts[i]? with
        | none => rfl
        | some p => cases h : needsImmersive p <;> simp [h]

/-- The immersive scorer never changes a ranking score, and after a successful run there is
nothing left to ask for. So a second run changes nothing, whatever the second reply says. -/
theorem immersive_runs_once {ε : Type} (f : Nat → ε) (again : Option (Nat → ε))
    (reply : Option (Nat → ε)) (on : Bool) (posts : List (VideoPost α ε)) :
    (immersiveStep on reply posts).map (·.score) = posts.map (·.score) ∧
    askedImmersive (immersiveStep true (some f) posts) = [] ∧
    immersiveStep true again (immersiveStep true (some f) posts) =
      immersiveStep true (some f) posts := by
  have none_left : ∀ p ∈ immersiveStep true (some f) posts, needsImmersive p = false := by
    intro p hp
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    have := immersive_step_spec true (some f) posts i
    rw [List.getElem?_eq_getElem hi, e] at this
    cases hq : posts[i]? with
    | none => rw [hq] at this; cases this
    | some q =>
      rw [hq] at this
      simp only [Option.map_some, Option.some.injEq, Bool.true_and] at this
      cases hn : needsImmersive q <;> simp only [hn, ite_true, Bool.false_eq_true, ite_false] at this
      · rw [this]; exact hn
      · rw [this]; simp [needsImmersive]
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, immersive_step_spec]
    cases posts[i]? with
    | none => rfl
    | some p => cases reply <;> simp <;> split <;> rfl
  · simp only [askedImmersive, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro p hp; simp [none_left p hp]
  · apply List.ext_getElem?
    intro i
    rw [immersive_step_spec]
    cases hp : (immersiveStep true (some f) posts)[i]? with
    | none => rfl
    | some p => cases again <;> simp [none_left p (List.mem_of_getElem? hp)]

/-- The published weights are both zero, and the carousel switch is off. Either is enough to
keep the immersive scorer from running. -/
theorem immersive_off (c : Carousel α)
    (h : (isZero c.vqvWeight = true ∧ isZero c.dwellWeight = true) ∨ c.switchOn = false) :
    immersiveOn c = false := by
  unfold immersiveOn; rcases h with ⟨h1, h2⟩ | h <;> simp [*]

/-- Which Phoenix cluster is called. A short history sends a new user to their own cluster and
skips the overrides. The override to experiment 2 beats the one to experiment 1, and neither
moves a cluster outside those two. With the published threshold 0 nobody counts as new. -/
theorem cluster_choice (c n : Cluster) (t : Nat) (a : Option Nat) (d : Option (Bool × Bool)) (b : Bool) :
    (a.getD 0 < t → resolveCluster c n t a d = n) ∧
    (∀ m, t ≤ a.getD 0 → resolveCluster (.other m) n t a d = .other m) ∧
    (t ≤ a.getD 0 → c = .exp1Fou ∨ c = .exp2Fou →
      resolveCluster c n t a (some (true, b)) = .exp2Fou ∧
      resolveCluster c n t a (some (false, true)) = .exp1Fou ∧
      resolveCluster c n t a (some (false, false)) = c ∧ resolveCluster c n t a none = c) ∧
    resolveCluster c n 0 a d = resolveCluster c c 0 a d := by
  refine ⟨fun h => ?_, fun m h => ?_, fun h hc => ?_, by simp [resolveCluster]⟩
  · unfold resolveCluster; rw [ite_eq_left ⟨by omega, h⟩]
  · unfold resolveCluster; rw [ite_eq_right (by omega)]
  · unfold resolveCluster
    simp only [show ¬ (0 < t ∧ a.getD 0 < t) by omega, ite_false]
    rcases hc with rfl | rfl <;> simp

/-- A failed Phoenix call and a missing history are treated differently. The failure keeps the
fields a post already has. A missing history clears them, and reports success. Cached requests
and the kill switch keep them. -/
theorem phoenix_failure_or_no_history {ρ : Type} (f : PhoenixFlags)
    (reply : Option (Prediction α ρ)) (posts : List (Nat × PhoenixFields α ρ)) :
    phoenixStep f none posts = (if (reusesCached f || f.killed) || f.sequence then posts
      else posts.map fun p => (p.1, {})) ∧
    (reusesCached f = true ∨ f.killed = true → phoenixStep f reply posts = posts) ∧
    (reusesCached f = false → f.killed = false → f.sequence = false →
      phoenixStep f reply posts = posts.map fun p => (p.1, {})) := by
  have clear : applyScored (fun (p : Nat × PhoenixFields α ρ) (s : PhoenixFields α ρ) => (p.1, s)) posts
      (posts.map fun _ => some {}) = posts.map fun p => (p.1, {}) := by
    apply List.ext_getElem?
    intro i; rw [applyScored_get, List.getElem?_map]
  have keep : applyScored (fun (p : Nat × PhoenixFields α ρ) (s : PhoenixFields α ρ) => (p.1, s)) posts
      (posts.map fun _ => none) = posts := by
    apply List.ext_getElem?
    intro i; rw [applyScored_get]; cases posts[i]? <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold phoenixStep
    cases reusesCached f || f.killed <;> cases f.sequence <;> simp [clear, keep]
  · intro h; unfold phoenixStep; rcases h with h | h <;> simp [h]
  · intro h1 h2 h3; unfold phoenixStep; simp [h1, h2, h3, clear]

/-- After a Phoenix success every post carries the same ranking or none does. This is why
VMRanker may read it from the first post. It is absent when the flag is off or the attached
reply failed, was empty or did not decode. -/
theorem inline_ranking_shared {ρ : Type} (f : PhoenixFlags) (r : Prediction α ρ)
    (posts : List (Nat × PhoenixFields α ρ)) (hon : (reusesCached f || f.killed) = false)
    (hs : f.sequence = true) :
    (∀ p ∈ phoenixStep f (some r) posts,
      p.2.ranking = if f.vmRank then r.ranking.bind readReply else none) ∧
    (f.vmRank = false ∨ r.ranking.bind readReply = none →
      ∀ p ∈ phoenixStep f (some r) posts, p.2.ranking = none) := by
  have key : ∀ p ∈ phoenixStep f (some r) posts,
      p.2.ranking = if f.vmRank then r.ranking.bind readReply else none := by
    intro p hp
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    have h := List.getElem?_eq_getElem hi
    rw [e] at h
    simp only [phoenixStep, hon, hs, Bool.false_eq_true, ite_false, Bool.not_true] at h
    rw [applyScored_get] at h
    cases hq : posts[i]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← h]; rfl
  refine ⟨key, fun h p hp => ?_⟩
  rw [key p hp]
  rcases h with h | h <;> simp [h]

/-- The order in which VMRanker looks for a ranking. One attached to the Phoenix reply wins.
A cached critic is tried next, and any failure there falls through. After that an xDS failure
is final unless the DNS fallback is on, and the published setting has it off. -/
theorem rank_path_order {ρ : Type} (r : RankPath ρ) :
    (∀ x, r.inline = some x → rankReply r = some x) ∧
    (r.inline = none → cachedCritic r.cache r.cached = none →
      rankReply r = if r.xdsClient && r.xdsGate then
          r.xds <|> (if r.dnsFallback then r.dns else none) else r.dns) ∧
    (r.inline = none → cachedCritic r.cache r.cached = none → r.xdsClient = true →
      r.xdsGate = true → r.dnsFallback = false → r.xds = none → rankReply r = none) ∧
    (r.cache.vmRank = false ∨ r.cache.critic = false ∨ r.cache.etaPositive = false →
      cachedCritic r.cache r.cached = none) := by
  refine ⟨fun x h => by simp [rankReply, response, h], fun h1 h2 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_,
    fun h => ?_⟩
  · simp only [rankReply, response, h1, h2]
    cases r.xdsClient && r.xdsGate <;> cases r.xds <;> cases r.dnsFallback <;> simp
  · simp [rankReply, response, h1, h2, h3, h4, h5, h6]
  · unfold cachedCritic; rcases h with h | h | h <;> simp [h]

/-- With no usable reply VMRanker still returns every post with a score. The weighted scores
are the local ones, and the scores equal them except for at most one cold-start lift. -/
theorem total_failure_serves_local (m : Bool) (r : RankPath (List (Ranked α)))
    (h : rankReply r = none) (c : Cold α) (topic : Bool) (posts : List ColdPost)
    (slot : Nat → Nat → Nat) (draw : Nat → α) (cands : List (Nat × Option α × α)) :
    let weighted := cands.map fun (_, cached, value) => localWeighted m cached value
    let out := vmStep m (fun w => (coldStart c topic posts w slot draw).1) r cands
    out.map (·.weighted) = weighted ∧
    (out.map (·.score) = weighted ∨
      ∃ i rank target, coldTarget c weighted slot = some (rank, target) ∧
        out.map (·.score) = weighted.set i (fmax (nth weighted i) target)) := by
  intro weighted out
  have hl : (coldStart c topic posts weighted slot draw).1.length = weighted.length := by
    rcases cold_start_outcome c topic posts weighted slot draw with e | ⟨i, _, t, _, _, _, _, e⟩ <;>
      rw [e] <;> simp
  have ho : out = (weighted.zip (coldStart c topic posts weighted slot draw).1).map
      fun (w, s) => (⟨w, s⟩ : Local α) := by
    simp only [out, vmStep, h, vmScore]
    rw [List.map_snd_zip]
    simp [hl, weighted]
  have hw : out.map (·.weighted) = weighted := by
    rw [ho, List.map_map]
    exact (show _ = (weighted.zip _).map Prod.fst from rfl).trans (List.map_fst_zip (by omega))
  have hs : out.map (·.score) = (coldStart c topic posts weighted slot draw).1 := by
    rw [ho, List.map_map]
    exact (show _ = (weighted.zip _).map Prod.snd from rfl).trans (List.map_snd_zip (by omega))
  refine ⟨hw, ?_⟩
  rw [hs]
  rcases cold_start_outcome c topic posts weighted slot draw with e | ⟨i, rank, t, _, _, _, ht, e⟩
  · rw [e]; exact .inl rfl
  · rw [e]; exact .inr ⟨i, rank, t, ht, rfl⟩

/-- When every post has a cached weighted score, fresh predictions cannot change what Home
Mixer computes itself. In the multiplicative mode the cached scores are ignored instead. The
phoenix_scores pipeline has its own scorer, `phoenixRanking`, which never reads the cache. -/
theorem cached_scores_shadow_values (lift : List α → List α) (r : RankPath (List (Ranked α)))
    (posts : List (Nat × Option α × α)) (fresh : Nat → α) :
    ((∀ p ∈ posts, p.2.1 ≠ none) →
      vmStep false lift r posts = vmStep false lift r (posts.map fun p => (p.1, p.2.1, fresh p.1))) ∧
    vmStep true lift r posts = vmStep true lift r (posts.map fun p => (p.1, none, p.2.2)) := by
  constructor
  · intro h
    have : posts.map (fun (_, cached, value) => localWeighted false cached value) =
        (posts.map fun p => (p.1, p.2.1, fresh p.1)).map
          fun (_, cached, value) => localWeighted false cached value := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨t, c, v⟩ := p
      cases c with
      | none => exact absurd rfl (h _ hp)
      | some c => rfl
    unfold vmStep
    rw [← this]; simp [Function.comp_def]
  · have : posts.map (fun (_, cached, value) => localWeighted true cached value) =
        (posts.map fun p => (p.1, (none : Option α), p.2.2)).map
          fun (_, cached, value) => localWeighted true cached value := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨t, c, v⟩ := p
      cases c <;> rfl
    unfold vmStep
    rw [← this]; simp [Function.comp_def]

end Stages

/-! ## Selection after scoring -/

section ExactSelection
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [DecidableLE K] [DecidableLT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (F : Fns K)

private theorem same_index {β : Type} (xs : List β) (hn : xs.Nodup) {a b : Nat} (ha : a < xs.length)
    (hb : b < xs.length) (e : xs[a] = xs[b]) : a = b :=
  (List.Nodup.getElem?_inj ha hn).mp (by
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, e])

private theorem outranks_ex (scores : List (Option K)) (j i : Nat) :
    @outranks K (ex F) scores j i = true ↔
      (@orInf K (ex F) (scores[i]?.join) < @orInf K (ex F) (scores[j]?.join) ∨
        (@orInf K (ex F) (scores[i]?.join) ≤ @orInf K (ex F) (scores[j]?.join) ∧ j < i)) := by
  by_cases e : j = i
  · subst e
    simp only [outranks, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, false_iff]
    rintro (h | h)
    · grind
    · omega
  unfold outranks optLe
  simp only [ex_lt, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
  generalize @orInf K (ex F) (scores[j]?.join) = x
  generalize @orInf K (ex F) (scores[i]?.join) = y
  constructor
  · rintro ⟨h, hne⟩
    split at h
    · cases h
    · split at h
      · left; assumption
      · right; simp only [decide_eq_true_eq] at h; constructor
        · grind
        · omega
  · intro h
    have hn : ¬ x < y := by grind
    refine ⟨?_, e⟩
    rw [ite_eq_right hn]
    split
    · rfl
    · simp only [decide_eq_true_eq]
      rcases h with h | h
      · contradiction
      · omega

/-- Exact. A post passes the cut exactly when fewer than `k` posts are ordered before it: those
with a larger score, and those with an equal score that came earlier. -/
theorem selected_iff (k : Nat) (scores : List (Option K)) (i : Nat) (hi : i < scores.length) :
    i ∈ @topPicks K (ex F) k scores ↔
      ((List.range scores.length).countP fun j => @outranks K (ex F) scores j i) < k := by
  letI := ex F
  have hp := optOrder_perm scores
  have hn : (optOrder scores).Nodup := hp.nodup_iff.mpr List.nodup_range
  have hs : (optOrder scores).Pairwise fun a b => optLe scores a b = true := by
    refine List.pairwise_mergeSort ?_ ?_ _
    · intro a b c
      unfold optLe
      simp only [ex_lt, decide_eq_true_eq]
      generalize @orInf K (ex F) (scores[a]?.join) = x
      generalize @orInf K (ex F) (scores[b]?.join) = y
      generalize @orInf K (ex F) (scores[c]?.join) = z
      grind
    · intro a b
      unfold optLe
      simp only [ex_lt, decide_eq_true_eq, Bool.or_eq_true]
      generalize @orInf K (ex F) (scores[a]?.join) = x
      generalize @orInf K (ex F) (scores[b]?.join) = y
      have := Nat.le_total a b
      grind
  obtain ⟨p, hpl, hpe⟩ := List.getElem_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hi))
  have anti : ∀ a b, optLe scores a b = true → optLe scores b a = true → a = b := by
    intro a b
    unfold optLe
    simp only [ex_lt, decide_eq_true_eq]
    generalize @orInf K (ex F) (scores[a]?.join) = x
    generalize @orInf K (ex F) (scores[b]?.join) = y
    grind
  have cnt : ((List.range scores.length).countP fun j => outranks scores j i) = p := by
    rw [← hp.countP_eq, ← List.take_append_drop p (optOrder scores), List.countP_append]
    have h1 : ((optOrder scores).take p).countP (fun j => outranks scores j i) = p := by
      have : ((optOrder scores).take p).countP (fun j => outranks scores j i) =
          ((optOrder scores).take p).length := by
        rw [List.countP_eq_length]
        intro j hj
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hj
        simp only [List.length_take] at ha
        rw [List.getElem_take]
        have hle := List.pairwise_iff_getElem.mp hs a p (by omega) hpl (by omega)
        have hne : (optOrder scores)[a] ≠ (optOrder scores)[p] := by
          intro e; have := same_index _ hn (by omega) hpl e; omega
        rw [hpe] at hle hne
        simp [outranks, hle, hne]
      rw [this, List.length_take]; omega
    have h2 : ((optOrder scores).drop p).countP (fun j => outranks scores j i) = 0 := by
      rw [List.countP_eq_zero]
      intro j hj
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hj
      rw [List.getElem_drop]
      simp only [List.length_drop] at ha
      rcases Nat.eq_zero_or_pos a with e0 | e0
      · subst e0; simp [outranks, hpe]
      · have hle := List.pairwise_iff_getElem.mp hs p (p + a) hpl (by omega) (by omega)
        rw [hpe] at hle
        intro hh
        simp only [outranks, Bool.and_eq_true, bne_iff_ne] at hh
        exact hh.2 (anti _ _ hh.1 hle)
    omega
  rw [cnt]
  constructor
  · intro hm
    obtain ⟨a, ha, e⟩ := List.getElem_of_mem hm
    simp only [topPicks, List.length_take] at ha
    simp only [topPicks, List.getElem_take] at e
    have := same_index _ hn (by omega) hpl (e.trans hpe.symm)
    omega
  · intro hlt
    refine List.mem_of_getElem? (i := p) ?_
    rw [topPicks, List.getElem?_take, ite_eq_left hlt, List.getElem?_eq_getElem hpl, hpe]

-- Posts with a positive score, plus earlier posts with score zero
def beforeZero (scores : List (Option K)) (i : Nat) : Nat :=
  ((List.range scores.length).countP fun j => (scores[j]?.join).any fun s => decide (0 < s)) +
  ((List.range i).countP fun j => (scores[j]?.join).any fun s => decide (0 ≤ s) && decide (s ≤ 0))

/-- Exact. A post served with score zero passes the cut exactly when the positive scores and the
earlier zeros number fewer than `k`. Negative scores and missing scores never displace it. -/
theorem zero_score_selected_iff (hb : F.bottom < 0) (k : Nat) (scores : List (Option K)) (i : Nat)
    (h : scores[i]? = some (some 0)) :
    i ∈ @topPicks K (ex F) k scores ↔ beforeZero scores i < k := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [selected_iff F k scores i hi]
  suffices ((List.range scores.length).countP fun j => @outranks K (ex F) scores j i) =
      beforeZero scores i by rw [this]
  have hz : @orInf K (ex F) (scores[i]?.join) = 0 := by simp [h, orInf]
  have split : ∀ xs : List Nat, xs.countP (fun j => @outranks K (ex F) scores j i) =
      xs.countP (fun j => (scores[j]?.join).any fun s => decide (0 < s)) +
      xs.countP (fun j => decide (j < i) &&
        (scores[j]?.join).any fun s => decide (0 ≤ s) && decide (s ≤ 0)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.countP_cons, ih]
      have ho := outranks_ex F scores j i
      rw [hz] at ho
      cases hj : scores[j]?.join with
      | none =>
        rw [hj] at ho
        have : @outranks K (ex F) scores j i = false := by
          rw [Bool.eq_false_iff]; intro e
          have := ho.mp e
          simp only [orInf, Option.getD_none, ex_negInf] at this
          grind
        simp [this]
      | some s =>
        rw [hj] at ho
        simp only [orInf, Option.getD_some] at ho
        simp only [Option.any_some]
        by_cases h1 : 0 < s
        · have h2 : ¬ s ≤ 0 := by grind
          have : @outranks K (ex F) scores j i = true := ho.mpr (.inl h1)
          simp [this, h1, h2]; omega
        · by_cases h2 : 0 ≤ s ∧ j < i
          · have h3 : s ≤ 0 := by grind
            have : @outranks K (ex F) scores j i = true := ho.mpr (.inr h2)
            simp [this, h1, h2.1, h2.2, h3]; omega
          · have : @outranks K (ex F) scores j i = false := by
              rw [Bool.eq_false_iff]; intro e
              rcases ho.mp e with g | g
              · exact h1 g
              · exact h2 g
            by_cases h3 : 0 ≤ s
            · have : ¬ j < i := fun g => h2 ⟨h3, g⟩
              simp [*]
            · simp [*]
  rw [split, beforeZero]
  congr 1
  have : List.range scores.length = List.range i ++ (List.range (scores.length - i)).map (i + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [this, List.countP_append]
  have a : (List.range i).countP (fun j => decide (j < i) &&
      (scores[j]?.join).any fun s => decide (0 ≤ s) && decide (s ≤ 0)) =
      (List.range i).countP fun j => (scores[j]?.join).any fun s => decide (0 ≤ s) && decide (s ≤ 0) := by
    apply List.countP_congr
    intro j hj; simp [List.mem_range.mp hj]
  have b : ((List.range (scores.length - i)).map (i + ·)).countP (fun j => decide (j < i) &&
      (scores[j]?.join).any fun s => decide (0 ≤ s) && decide (s ≤ 0)) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hj
    have : ¬ i + m < i := by omega
    simp [this]
  omega

/-- Exact. A post that dedup, demotion or the critic left without a score is served zero, and
Home Mixer's cut then keeps it exactly when positive scores and earlier zeros leave room. This
assumes distinct IDs, a complete reply and no page stage. The value model is not used:
`values` can be anything of the right length. -/
theorem removed_post_selected_iff (hb : F.bottom < 0) (st : Store K) (base : Option (Config K))
    (p : Option (Params K)) (o : Option (Overrides K)) (topic : Bool) (r : Request K)
    (values : Option (List K))
    (hu : (r.cands.map Cand.tweet).Nodup) (i : Nat) (x : Cand K) (hx : r.cands[i]? = some x)
    (h : (@preDpp K (ex F) p r.cands (match values with
      | some v => v.map some | none => r.cands.map Cand.score))[i]? = some none)
    (hv : ∀ v, values = some v → v.length = r.cands.length)
    (locals : List (Local K)) (hl : locals.length = r.cands.length) (k : Nat) :
    let reply := (@rank K (ex F) st base p o topic r values).map fun (t, s) => (⟨t, s, none⟩ : Ranked K)
    let final := (vmScore (some reply) ((r.cands.map Cand.tweet).zip locals)).map
      fun l => some l.score
    final[i]? = some (some 0) ∧ (i ∈ @topPicks K (ex F) k final ↔ beforeZero final i < k) := by
  letI := ex F
  intro reply final
  have hi : i < r.cands.length := (List.getElem?_eq_some_iff.mp hx).1
  have hz : (rank st base p o topic r values)[i]? = some (x.tweet, 0) := by
    have := removed_ends_at_zero st base p o topic r values hu i x hx h
    rwa [zero_ex] at this
  have hids := rank_aligned st base p o topic r values hv
  have hn : (((r.cands.map Cand.tweet).zip locals).map (·.1)).Nodup := by
    rw [List.map_fst_zip (by simp [hl])]; exact hu
  have hloc : ((r.cands.map Cand.tweet).zip locals)[i]? = some (x.tweet, locals[i]'(by omega)) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simp [hx], List.getElem?_eq_getElem (by omega)⟩
  have hlook : lookup x.tweet (reply.map fun r => (r.tweet, r)) = some ⟨x.tweet, 0, none⟩ := by
    cases hq : lookup x.tweet (reply.map fun r => (r.tweet, r)) with
    | none =>
      have hm : (⟨x.tweet, 0, none⟩ : Ranked K) ∈ reply :=
        List.mem_map.mpr ⟨(x.tweet, 0), List.mem_of_getElem? hz, rfl⟩
      simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, List.mem_reverse] at hq
      exact absurd (by simp) (hq _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
    | some q =>
      have hm := lookup_mem _ _ _ hq
      simp only [List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨q', hq', e1, e2⟩ := hm
      subst e2
      obtain ⟨⟨t, s⟩, hts, e3⟩ := List.mem_map.mp hq'
      subst e3
      simp only at e1
      obtain ⟨j, hj, e4⟩ := List.getElem_of_mem hts
      have : ((rank st base p o topic r values).map (·.1))[j]? =
          ((rank st base p o topic r values).map (·.1))[i]? := by
        rw [List.getElem?_map, List.getElem?_map, hz, List.getElem?_eq_getElem hj, e4]; simp [e1]
      rw [hids] at this
      have hji := (List.Nodup.getElem?_inj (by
        have := congrArg List.length hids; simp at this ⊢; omega) hu).mp this
      subst hji
      rw [List.getElem?_eq_getElem hj, e4] at hz
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      rw [hz.1, hz.2]
  have hf : final[i]? = some (some 0) := by
    simp only [final, List.getElem?_map]
    rw [distinct_ids_take_reply reply _ hn i x.tweet _ hloc, hlook]
    rfl
  exact ⟨hf, zero_score_selected_iff F hb k final i hf⟩

/-- Exact. Two consequences for a post with score zero. In a pool no larger than the cut it is
always kept. With `k` positive scores it is never kept. -/
theorem zero_score_extremes (hb : F.bottom < 0) (k : Nat) (scores : List (Option K)) (i : Nat)
    (h : scores[i]? = some (some 0)) :
    (scores.length ≤ k → i ∈ @topPicks K (ex F) k scores) ∧
    (k ≤ scores.countP (fun s => s.any fun s => decide (0 < s)) → i ∉ @topPicks K (ex F) k scores) := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have cnt : ((List.range scores.length).countP fun j =>
      (scores[j]?.join).any fun s => decide (0 < s)) =
      scores.countP fun s => s.any fun s => decide (0 < s) := by
    have := congrArg (List.countP fun s : Option K => s.any fun s => decide (0 < s))
      (range_map_get scores)
    rw [List.countP_map] at this
    exact this
  constructor
  · intro hk
    letI := ex F
    have : (optOrder scores).length ≤ k := by simpa [optOrder] using hk
    rw [topPicks, List.take_of_length_le this]
    exact (optOrder_perm scores).mem_iff.mpr (List.mem_range.mpr hi)
  · intro hk hm
    have := (zero_score_selected_iff F hb k scores i h).mp hm
    unfold beforeZero at this
    omega

/-- Exact. A lifted post ties with the post that held its target slot, and the cut breaks the
tie by input order. If every post at the target score comes earlier, the lifted post ends below
the target slot. If every one comes later, it reaches the slot. -/
theorem lift_tie (c : Cold K) (topic : Bool) (posts : List ColdPost) (scores : List K)
    (slot : Nat → Nat → Nat) (draw : Nat → K)
    (hs : ∀ lo hi, lo < hi → lo ≤ slot lo hi ∧ slot lo hi < hi) (l : Lift) (out : List K)
    (h : @coldStart K (ex F) c topic posts scores slot draw = (out, some l)) (old target : K)
    (ho : scores[l.index]? = some old) (ht : out[l.index]? = some target) (hlt : old < target) :
    ((∀ j : Nat, scores[j]? = some target → j < l.index) →
      l.index ∉ @topPicks K (ex F) (l.rank + 1) (out.map some)) ∧
    ((∀ j : Nat, scores[j]? = some target → l.index < j) →
      l.index ∈ @topPicks K (ex F) (l.rank + 1) (out.map some)) := by
  letI := ex F
  have hrank := lift_reaches_slot F c topic posts scores slot draw hs l out h
  obtain ⟨hlen, hsame, old', new, ho', hn', _, hcount⟩ := hrank
  rw [ht] at hn'
  simp only [Option.some.injEq] at hn'
  subst hn'
  have hi : l.index < scores.length := (List.getElem?_eq_some_iff.mp ho).1
  have hget : ∀ j, j < scores.length → ∃ v, out[j]? = some v ∧ (j ≠ l.index → scores[j]? = some v) := by
    intro j hj
    refine ⟨out[j]'(by omega), List.getElem?_eq_getElem (by omega), fun hne => ?_⟩
    rw [← hsame j hne]; exact List.getElem?_eq_getElem (by omega)
  have rk : ∀ j, j < scores.length → ∀ v, out[j]? = some v →
      (outranks (out.map some) j l.index = true ↔ target < v ∨ (target ≤ v ∧ j < l.index)) := by
    intro j hj v hv
    have := outranks_ex F (out.map some) j l.index
    simpa [hv, ht, orInf] using this
  have conv : ∀ (xs : List K) (f : K → Bool),
      (List.range xs.length).countP (fun j => (xs[j]?).any f) = xs.countP f := by
    intro xs f
    have : (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp at h1; simp [h1]
    have := congrArg (List.countP fun s : Option K => s.any f) this
    rw [List.countP_map, List.countP_map] at this
    exact this
  rw [selected_iff F _ _ _ (by simpa using by omega)]
  simp only [List.length_map, hlen]
  constructor
  · intro hbefore
    -- the target is entry `rank` of the descending scores
    have hge : l.rank + 1 ≤ scores.countP fun x => decide (target ≤ x) := by
      rcases cold_start_outcome c topic posts scores slot draw with e | ⟨i, r, t, _, _, _, hct, e⟩
      · rw [e] at h; cases h
      rw [e] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨hout, rfl⟩ := h
      simp only at ho ht hlt hi ⊢
      have hnt : target = t := by
        rw [← hout] at ht
        simp only [List.getElem?_set_self hi, Option.some.injEq] at ht
        rw [show nth scores i = old by simp [nth, ho], fmax_ex] at ht
        grind
      subst hnt
      unfold coldTarget at hct
      simp only at hct
      split at hct
      · cases hct
      rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hct
      obtain ⟨hr, hct⟩ := hct
      have hb := hs (min c.slotMin (min c.slotMax scores.length)) (min c.slotMax scores.length) (by omega)
      rw [hr] at hct hb
      have hdl : (descending scores).length = scores.length := by simp [descending]
      have hrl : r < (descending scores).length := by omega
      have htd : (descending scores)[r] = target := by simpa [nth, hrl] using hct
      have hsort : (descending scores).Pairwise fun a b => b ≤ a := by
        have := List.pairwise_mergeSort (le := fun a b : K => Num.tle b a)
          (fun a b c h1 h2 => by simp only [ex_tle, decide_eq_true_eq] at *; grind)
          (fun a b => by simp only [ex_tle, Bool.or_eq_true, decide_eq_true_eq]; grind) scores
        exact this.imp (by intro a b h; simpa only [ex_tle, decide_eq_true_eq] using h)
      have hp : (descending scores).Perm scores := List.mergeSort_perm _ _
      rw [← hp.countP_eq, ← List.take_append_drop (r+1) (descending scores), List.countP_append]
      have : ((descending scores).take (r+1)).countP (fun x => decide (target ≤ x)) =
          ((descending scores).take (r+1)).length := by
        rw [List.countP_eq_length]
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at ha
        rw [List.getElem_take]
        rcases Nat.lt_or_ge a r with g | g
        · have := List.pairwise_iff_getElem.mp hsort a r (by omega) hrl g
          rw [htd] at this; simpa using this
        · have : a = r := by omega
          subst this; simp only [htd, decide_eq_true_eq]; grind
      rw [this, List.length_take]; omega
    have : scores.countP (fun x => decide (target ≤ x)) ≤
        (List.range scores.length).countP fun j => outranks (out.map some) j l.index := by
      rw [← conv scores]
      refine List.countP_mono_left fun j hj hb => ?_
      have hj := List.mem_range.mp hj
      obtain ⟨v, hv, hsv⟩ := hget j hj
      by_cases e : j = l.index
      · subst e; rw [ho] at hb; simp only [Option.any_some, decide_eq_true_eq] at hb; grind
      · have hsv := hsv e
        rw [hsv] at hb
        simp only [Option.any_some, decide_eq_true_eq] at hb
        refine (rk j hj v hv).mpr ?_
        by_cases g : target < v
        · exact .inl g
        · have : v = target := by grind
          subst this
          exact .inr ⟨hb, hbefore j hsv⟩
    omega
  · intro hafter
    have : (List.range scores.length).countP (fun j => outranks (out.map some) j l.index) ≤
        out.countP fun x => decide (target < x) := by
      rw [← conv out, hlen]
      refine List.countP_mono_left fun j hj hb => ?_
      have hj := List.mem_range.mp hj
      obtain ⟨v, hv, hsv⟩ := hget j hj
      rcases (rk j hj v hv).mp hb with g | ⟨g, g'⟩
      · simp [hv, g]
      · by_cases g2 : target < v
        · simp [hv, g2]
        · have : v = target := by grind
          subst this
          have := hafter j (hsv (by omega))
          omega
    omega

end ExactSelection

end ForYou.Rerank
