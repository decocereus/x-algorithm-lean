import PageProof.Source
import PageProof.Model
import TopKProof.Model
import Bridge.Value

/-!
What the two scorers run against: the names in their texts that `Bridge.Semantics` does not define.

**What comes from outside** is in `World` and is arbitrary: the exponential, every random draw, the two library sorts and
`select_nth_unstable_by` within their documented contracts, and the statistics receiver, which may be missing or may panic.
A theorem for every `World` therefore holds for every outcome of the random generator and for any rounding.
-/
namespace PageProof
open Bridge SelectorProof
variable {F : Type}

/-- `slice::select_nth_unstable_by(k, c)` for `k < len`. `none` is a panic. -/
abbrev NthFn (F : Type) := Cmp F → Nat → List (Val F) → Option (List (Val F))

/-- The documented contract of `select_nth_unstable_by`. For a total order, nothing before place `k` is greater than what is at `k`
or after it. If the comparator is not a total order it may panic, and otherwise the slice holds the same elements. -/
structure Nth (S : NthFn F) : Prop where
  splits : ∀ c k l, totalOn c l = true → k < l.length →
    ∃ l', S c k l = .some l' ∧ ∀ a ∈ l'.take k, ∀ b ∈ l'.drop k, (c a b != .some .gt) = true
  keeps : ∀ c k l l', S c k l = .some l' → l'.Perm l

structure World (F : Type) where
  fm : FloatModel F
  /-- `f64::exp` -/
  exp : F → F
  /-- `rng.random::<f64>()`: the number that draw `n` of this call gives. -/
  draw : Nat → F
  unstable : SortFn F
  nth : NthFn F
  /-- How often a `while` may go round. -/
  fuel : Nat
  /-- `PostCandidate::default()` -/
  blank : List (String × Val F)
  /-- `global_stats_receiver()`. The outer `none` is a panic. -/
  receiver : Option (Option (List (String × Val F)))
  /-- `receiver.incr(metric, labels, value)`. `none` is a panic. -/
  incr : Val F → Val F → Val F → Option Unit

/-! ## Methods -/

/-- A method that turns the list at its receiver into `f` of it. `none` is a panic. -/
def onList (fm : FloatModel F) (w : String) (p : Val F) (f : List (Val F) → Option (List (Val F) × Val F)) (s : Env F) : Res F (Val F) :=
  match p with
  | .ref l p => match readPl fm (l, p) s with
    | .some (.list vs) => match f vs with
      | .some (us, r) => match writePl fm (l, p) (.list us) s with
        | .some s' => .ok r s'
        | .none => .stuck w
      | .none => .panic
    | _ => .stuck w
  | _ => .stuck w

/-- `Ord` of a tuple `(integer, integer)`. -/
def pairCmp : Cmp F
  | .tup [.int t a, .int u b], .tup [.int t' c, .int u' d] =>
    if t = t' ∧ u = u' then .some ((compare a c).then (compare b d)) else .none
  | _, _ => .none

/-- `slice::sort_unstable` on such tuples. -/
def sortPairs (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val p], s => onList W.fm "sort_unstable" p (fun vs => (W.unstable pairCmp vs).map (·, .unit)) s
  | _, _ => .stuck "sort_unstable"

/-- `slice::select_nth_unstable_by`. The comparator runs in the environment of the call and has to return an ordering for every two
elements. It panics if `k` is not a place in the slice. What it returns is not modelled. -/
def nthMeth (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val p, .val (.int .usize k), .fn true f], s => onList W.fm "select_nth" p (fun vs =>
      if k.toNat < vs.length ∧ (vs.all fun a => vs.all fun b => (cmpOf f s a b).isSome) then
        (W.nth (cmpOf f s) k.toNat vs).map (·, .ctor "parts" []) else .none) s
  | _, _ => .stuck "select_nth"

/-- `Vec::truncate` -/
def truncateMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val p, .val (.int .usize k)], s => onList fm "truncate" p (fun vs => .some (vs.take k.toNat, .unit)) s
  | _, _ => .stuck "truncate"

/-- `Vec::remove`. It panics if there is no such element. -/
def removeMeth (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val p, .val (.int .usize i)], s => onList fm "remove" p (fun vs => vs[i.toNat]?.map (vs.eraseIdx i.toNat, ·)) s
  | _, _ => .stuck "remove"

/-- The state of a random generator: how many numbers were drawn. -/
def rngV (n : Nat) : Val F := .ctor "Rng" [usz n]

/-- `rng.random::<f64>()` -/
def randomMeth (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.ref l p)], s => match readPl W.fm (l, p) s with
    | .some (.ctor "Rng" [.int .usize n]) => match writePl W.fm (l, p) (rngV (n.toNat + 1)) s with
      | .some s' => .ok (.flt (W.draw n.toNat)) s'
      | .none => .stuck "random"
    | _ => .stuck "random"
  | _, _ => .stuck "random"

def expMeth (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.flt x)], s => .ok (.flt (W.exp x)) s
  | _, _ => .stuck "exp"

/-- `Iterator::flatten` over `Option`s. -/
def flattenMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => need ((catOptions vs).map .list) s "flatten"
  | _, _ => .stuck "flatten"

def countMeth : List (Arg F) → Env F → Res F (Val F)
  | [.val (.list vs)], s => .ok (usz vs.length) s
  | _, _ => .stuck "count"

/-! ## Functions -/

def okFn : List (Arg F) → Env F → Res F (Val F)
  | [.val v], s => .ok (.ctor "Ok" [v]) s
  | _, _ => .stuck "Ok"

/-- `f64::max` as a function. -/
def maxFn (fm : FloatModel F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.flt x), .val (.flt y)], s => .ok (.flt (fm.max x y)) s
  | _, _ => .stuck "f64::max"

def rngFn : List (Arg F) → Env F → Res F (Val F)
  | [], s => .ok (rngV 0) s
  | _, _ => .stuck "rand::rng"

/-- `f(.., &mut e)` where `e` is a temporary: it lives above the caller's variables until the call is over. -/
def lending (f : List (Arg F) → Env F → Res F (Val F)) : List (Arg F) → Env F → Res F (Val F) := fun as s =>
  match as.getLast? with
  | .some (.val v) => (f (as.dropLast ++ [.val (.ref s.length [])]) (("&mut temporary", v) :: s)).pop s.length
  | _ => .stuck "temporary"

/-! ## Statistics -/

def receiverFn (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [], s => orPanic (W.receiver.map (optV (.struct "StatsReceiver"))) s
  | _, _ => .stuck "global_stats_receiver"

def incrMeth (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [.val (.struct "StatsReceiver" _), .val m, .val l, .val n], s => orPanic ((W.incr m l n).map fun _ => .unit) s
  | _, _ => .stuck "incr"

/-! ## Linking -/

def infinities (fm : FloatModel F) : List (String × Val F) := [("f64::NEG_INFINITY", .flt fm.negInf)]

/-- A constant, from its text. -/
def const (fm : FloatModel F) (n : String) (text : Rs) : List (String × Val F) :=
  match constV fm text with
  | .some v => [(n, v)]
  | .none => []

def World.stats (W : World F) : Ctx F where
  fm := W.fm
  fns := [("global_stats_receiver", receiverFn W)]
  meths := [("incr", false, incrMeth W)]

/-- The parsed `record_rerank`. -/
def World.recordRerank (W : World F) := callFn W.stats "Self" (norm Src.recordRerank)
/-- The parsed `record_request`. -/
def World.recordRequest (W : World F) :=
  callFn { W.stats with consts := const W.fm "REQUESTS_METRIC" Src.requestsMetric } "Self" (norm Src.recordRequest)

/-- The parsed `by_score_desc`. -/
def World.byScore (W : World F) := callFn { fm := W.fm, consts := infinities W.fm } "Self" (norm Src.byScoreDesc)

/-- The parsed `decoded_on_top`, run for any text in its place. -/
def World.decodedWith (W : World F) (text : Rs) := callFn
  { fm := W.fm, fns := [("by_score_desc", W.byScore)]
    meths := [("sort_unstable", true, sortPairs W), ("sort_unstable_by", true, sortMeth W.fm W.unstable)] } "Self" (norm text)
/-- **The parsed `decoded_on_top`.** -/
def World.decoded (W : World F) := W.decodedWith Src.decodedOnTop

/-- `..Default::default()` -/
def World.defaults (W : World F) : List (Arg F) → Env F → Res F (Val F)
  | [], s => .ok (.struct "PostCandidate" W.blank) s
  | _, _ => .stuck "default"

/-- The parsed `score` of `PageDecodeRerankScorer`, run for any text in its place and in that of `decoded_on_top`. -/
def World.decodeScoreWith (W : World F) (text top : Rs) := callFn
  { fm := W.fm
    consts := const W.fm "PICKS_APPLIED_METRIC" Src.picksApplied ++ const W.fm "FAIL_OPEN_METRIC" Src.failOpen
    fns := [("decoded_on_top", W.decodedWith top), ("record_rerank", W.recordRerank), ("Ok", okFn), ("Default::default", W.defaults)]
    meths := [("flatten", false, flattenMeth), ("count", false, countMeth)] } "Self" (norm text)
/-- **The parsed `score` of `PageDecodeRerankScorer`.** -/
def World.decodeScore (W : World F) := W.decodeScoreWith Src.decodeScore Src.decodedOnTop

/-- The parsed `sample_plackett_luce`, run for any text in its place. -/
def World.sampleWith (W : World F) (text : Rs) := callFn
  { fm := W.fm, consts := infinities W.fm
    fns := [("while", whileFn W.fuel), ("f64::max", maxFn W.fm)]
    meths := [("exp", false, expMeth W), ("random_f64", true, randomMeth W), ("remove", true, removeMeth W.fm)] } "Self" (norm text)
/-- **The parsed `sample_plackett_luce`.** -/
def World.sample (W : World F) := W.sampleWith Src.samplePlackettLuce

/-- **The parsed `top_k_by_score`.** -/
def World.topK (W : World F) := callFn
  { fm := W.fm, consts := infinities W.fm
    meths := [("select_nth_unstable_by", true, nthMeth W), ("truncate", true, truncateMeth W.fm),
              ("sort_unstable_by", true, sortMeth W.fm W.unstable)] } "Self" (norm Src.topKByScore)

/-- The parsed `explore_top_k`, run for any text in its place. -/
def World.exploreWith (W : World F) (text : Rs) := callFn
  { fm := W.fm, consts := const W.fm "MIN_TEMPERATURE" Src.minTemperature
    fns := [("top_k_by_score", W.topK), ("sample_plackett_luce", W.sample)] } "Self" (norm text)
/-- **The parsed `explore_top_k`.** -/
def World.explore (W : World F) := W.exploreWith Src.exploreTopK

/-- The parsed `score` of `PageRlExplorationScorer`, run for any text in its place. -/
def World.exploreScoreWith (W : World F) (text : Rs) := callFn
  { fm := W.fm
    fns := [("explore_top_k", lending W.explore), ("rand::rng", rngFn), ("record_request", W.recordRequest), ("Ok", okFn),
            ("Default::default", W.defaults)] } "Self" (norm text)
/-- **The parsed `score` of `PageRlExplorationScorer`.** -/
def World.exploreScore (W : World F) := W.exploreScoreWith Src.exploreScore

/-! ## Values -/

def oflt (x : Option F) : Val F := optV .flt x
def u32 (n : Nat) : Val F := .int .u32 n
def scoresV (xs : List (Option F)) : Val F := .list (xs.map oflt)
def slotsV (xs : List (Option Nat)) : Val F := .list (xs.map (optV u32))

@[simp] theorem isRef_oflt (x : Option F) : isRef (oflt x) = false := by cases x <;> rfl
@[rust] theorem rd_oflt (fm : FloatModel F) (s : Env F) (x : Option F) : rd fm s (oflt x) = .some (oflt x) := by cases x <;> rfl

theorem scoresV_at {xs : List (Option F)} {i : Nat} (h : i < xs.length) : (xs.map oflt)[i]? = .some (oflt (scoreAt xs i)) := by
  simp [scoreAt, h]

end PageProof
