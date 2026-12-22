import ScoringInputProof.Whole
import ScoreComposition

/-!
`compute` at the published parameters.

The weights and the value scores are the parsed `weights_from_params` and
`compute_value_scores`, run by `Bridge.run` as in `MachineBridge.lean`. The parameter
table is `Bridge.featureTable` of the parsed declarations.
-/
namespace ScoringInputs
open Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand RankCand Payload Factors CtxParams)
open Bridge.Machine (Reads toC toS toW)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
open Bridge.Machine (floatLibm ratLibm f64 ctxS basesS HalfPow Plain)
open ForYou (ScoreBounds.Cert)

/-- A function run by `Bridge.run`, with `n` parameters and no `&mut` parameter. -/
def linked (n : Nat) (f : List (Val α) → Option (Val α)) : Fn α := fun vs =>
  match f vs with
  | some v => .ok (v, List.replicate n none)
  | none => .stuck "Bridge.run"

abbrev publishedTable (fm : FloatModel α) : List (String × Val α) := Bridge.featureTable fm Bridge.Src.vmParams

/-- The parameters of `scoring_context` at their declared defaults. -/
def publishedCtx (fm : FloatModel α) : CtxParams α where
  topic_oon := fm.lit 5 1
  new_user_age_secs := 0
  new_user_oon := fm.lit 1 5
  oon := fm.lit 75 2
  oon_engagement := fm.neg (fm.lit 10 1)
  oon_dwell := fm.neg (fm.lit 10 1)
  in_engagement := fm.neg (fm.lit 10 1)
  in_dwell := fm.neg (fm.lit 10 1)

/-- The declared defaults are what `scoring_context` and `candidate_inputs` read. -/
theorem published_table (fm : FloatModel α) : Table (publishedTable fm) (publishedCtx fm) true := by
  constructor <;> rfl

/-- With the declared defaults the context has no class factors and no new-user weight. -/
theorem published_ctx (fm : FloatModel α) (off : Arith.le (ForYou.Scoring.zero : α) (fm.neg (fm.lit 10 1)) = false)
    (topic : Bool) (viewer : Nat) (now : Int) (following : Nat) :
    ForYou.Scoring.scoringContext (publishedCtx fm) topic viewer now following =
      ctxS (if topic then fm.lit 5 1 else fm.lit 75 2) := by
  have n : ForYou.Scoring.newUser (publishedCtx fm) viewer now following = false := by
    unfold ForYou.Scoring.newUser publishedCtx
    cases ((ForYou.Scoring.snowflakeMs viewer).map (now - ·)).filter (· ≥ 0) <;> simp
  unfold ForYou.Scoring.scoringContext
  rw [n]
  cases topic <;> simp [publishedCtx, ctxS, ForYou.Scoring.classFactors, off]

/-- Everything outside the parsed functions, at the published parameters. `mult` is the multiplicative
mode of `Bridge`, which the published parameters do not use. -/
def machine (pow : Float → Float → Float) (mult : List (Bridge.Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float))
    (clock : Nat) (coin : Bool) (rules : Nat → Float) (debias : Option (List (Cand Float))) (heads : Fn Float) : Host Float where
  clock := clock
  coin := coin
  rules := rules
  debias := debias
  weights := linked 2 (Bridge.run (Bridge.paramCtx (f64 pow)) Bridge.Src.weightsFromParams)
  scores := linked 3 (Bridge.run (Bridge.scoresFnCtx (f64 pow) mult) Bridge.Src.computeValueScores)
  heads := heads

/-- What the parsed `compute_value_scores` needs from a pool: no NaN among the scores it sorts,
lift ranks that are `u32`, and fewer than 128 posts by one author. -/
structure Scorable (pow : Float → Float → Float) (cs : List (Cand Float)) : Prop where
  ranked : ∀ y ∈ ForYou.Scoring.coldStart cs (basesS (floatLibm pow) (Bridge.defaults (f64 pow)) (cs.map ofC)), y.isNaN = false
  lift : ∀ c ∈ cs, ∀ k, c.cold_start_lift_to_rank = some k → k < 2 ^ 32
  authors : ∀ a, (cs.map (·.author_id)).count a < 128

theorem cands_ofC (cs : List (Cand α)) : candsV cs = .list ((cs.map ofC).map Bridge.Inputs.enc) := by
  simp only [candsV, List.map_map]; rfl

theorem toC_map (cs : List (Cand α)) : (cs.map ofC).map toC = cs := by
  rw [List.map_map]; exact (List.map_congr_left fun c _ => toC_ofC c).trans (List.map_id cs)

theorem machine_scores (pow : Float → Float → Float) (mult : List (Bridge.Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float))
    (o : Float) (cs : List (Cand Float)) (g : Scorable pow cs) :
    linked 3 (Bridge.run (Bridge.scoresFnCtx (f64 pow) mult) Bridge.Src.computeValueScores)
      [(Bridge.defaults (f64 pow)).enc, ctxV (ctxS o), candsV cs] =
    .ok (scoreV (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published (ctxS o) cs), [none, none, none]) := by
  have e := Bridge.Machine.f64_reads_source pow mult o (cs.map ofC) (by rw [toC_map]; exact g.ranked)
    (by intro c hc k hk; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact g.lift d hd k hk)
    (by intro a; have := g.authors a; rw [List.map_map]; exact this)
  rw [toC_map] at e
  unfold linked
  rw [cands_ofC, show ctxV (ctxS o) = Bridge.plainCtx o from rfl, e]
  rfl

/-- The network weight that the published parameters give. -/
def publishedOon (topic : Bool) : Float := if topic then 0.5 else 0.75

/-- The parsed `compute`, linked with the parsed weights and scorer, on `f64`. -/
theorem machine_compute (pow : Float → Float → Float) (mult : List (Bridge.Arg Float) → Bridge.Env Float → Bridge.Res Float (Val Float))
    (clock : Nat) (coin : Bool) (rules : Nat → Float) (debias : Option (List (Cand Float))) (heads : Fn Float)
    (r : Req Float) (D : Val Float) (on : Bool) (hv : List (String × Float × Float) → Val Float) (head : Cand Float → List (String × Float × Float))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now clock ∧ r.now clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32)
    (hh : ∀ c, heads [(Bridge.defaults (f64 pow)).enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hs : ∀ l, l = prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r ∨
      (some l = debias ∧ cached (Bridge.defaults (f64 pow)) (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) = false) →
      Scorable pow l) :
    computeFn (f64 pow) (machine pow mult clock coin rules debias heads)
        [reqV r, .some (paramsV (publishedTable (f64 pow))), rulesV on, .bool true, D] =
      .ok (.some (outputV hv (finish (Bridge.defaults (f64 pow)) r
        (ForYou.Scoring.valueScores (floatLibm pow) ForYou.ScoreBounds.published (ctxS (publishedOon r.topic))) head
        (prepared (Bridge.defaults (f64 pow)) true (if on then some rules else none) r) debias)), [none, none, none, none, none]) := by
  have ctx := published_ctx (f64 pow) (show Arith.le (ForYou.Scoring.zero : Float) (-(Float.ofScientific 10 true 1)) = false from by decide +kernel) r.topic r.viewer_id (r.now clock) r.following
  apply compute_on
  refine try_eq (Bridge.Machine.f64_reads pow) (machine pow mult clock coin rules debias heads) (published_table (f64 pow)) r
    (Bridge.defaults (f64 pow)) D on hv ?_ hid hnow hl _ head ?_ hh
  · show linked 2 _ _ = _
    unfold linked
    rw [show paramsV (publishedTable (f64 pow)) = .struct "Params" (Bridge.featureTable (f64 pow) Bridge.Src.vmParams) from rfl,
      Bridge.Machine.defaults_float pow r.viewer_id]
    rfl
  · intro l q
    show linked 3 _ [_, ctxV (ForYou.Scoring.scoringContext (publishedCtx (f64 pow)) r.topic r.viewer_id (r.now clock) r.following), _] = _
    rw [ctx, show (if r.topic then (f64 pow).lit 5 1 else (f64 pow).lit 75 2) = publishedOon r.topic from rfl]
    exact machine_scores pow mult _ l (hs l q)

/-! ### `Scoring.vmCompute` -/

/-- The request in the terms of `Scoring.lean`. -/
def Req.model (r : Req α) (clock : Nat) (compute : Bool) : ForYou.Scoring.Request α where
  viewer_id := r.viewer_id
  now_ms := r.now clock
  following := r.following
  topic := r.topic
  candidates := r.candidates.map (·.2)
  include_top_heads := r.include_top_heads
  include_all_heads := r.include_all_heads
  compute := compute

/-- `finish` is `Scoring.vmCompute`, once debias is the `recenter` of that file. -/
theorem finish_vm (m : Libm α) (p : ForYou.Scoring.VmParams α) (sign : String → α) (W : Bridge.Weights α)
    (hW : ForYou.Scoring.weightsFrom m p sign = toW W) (rules : Option (Nat → α))
    (bias : Option (List (ForYou.Scoring.HeadBias α))) (r : Req α) (clock : Nat) (b : Bool) :
    finish W r (ForYou.Scoring.valueScores m (toW W) (ForYou.Scoring.scoringContext p.ctx r.topic r.viewer_id (r.now clock) r.following))
      (ForYou.Scoring.topHeads (toW W) · r.include_all_heads) (prepared W p.exclude_ineligible rules r)
      (bias.map fun h => (prepared W p.exclude_ineligible rules r).map (ForYou.Scoring.recenter m h)) =
    ForYou.Scoring.vmCompute m p sign rules bias (r.model clock b) := by
  unfold ForYou.Scoring.vmCompute
  rw [hW]
  cases bias <;> rfl

end ScoringInputs
