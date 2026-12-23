import ReplyPathProof.Semantics
import ScoringInputProof.Whole
import OutcomeProof.Model

/-!
The request, the server and the reply as Lean records, how they look as Rust values, and what the parsed functions are linked against.

`RankRequest` is generated from a schema that is not in the release. Its fields here are those that the parsed texts read.
-/
namespace ReplyPathProof
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open ScoringInputs (Ans Fn Req Sent sentV reqV outputV paramsV)
open OutcomeProof (Row)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
variable {α : Type} [Arith α]

/-! ## The request -/

/-- `DppParams`: overrides that a request can carry. -/
structure Overrides (α : Type) where
  theta : α
  max_rank : Nat
  top_k : Nat

/-- A whole request: what the value model reads, and what `rank` reads itself. -/
structure Call (α : Type) where
  core : Req α
  model_id : String
  compute : Bool
  dpp : Option (Overrides α)

def Overrides.enc (o : Overrides α) : Val α := .struct "DppParams" [("theta", .flt o.theta), ("max_selected_rank", u32V o.max_rank), ("top_k", u32V o.top_k)]

/-- The fields of `ScoringInputs.reqV`. -/
def coreFields (r : Req α) : List (String × Val α) := match reqV r with | .struct _ fs => fs | _ => []
/-- `RankRequest`: the fields of `ScoringInputs.reqV` and three more. -/
def Call.enc (q : Call α) : Val α := .struct "RankRequest" (coreFields q.core ++
  [("value_model_id", .str q.model_id), ("compute_value_model", .bool q.compute), ("dpp_params", optV Overrides.enc q.dpp)])

/-- The same request without those three. `ScoringInputs.computeFn` is stuck on a field that is not there, so a result of it shows that
the parsed `compute` reads none of them. What it is linked against, such as debias, may. -/
def narrow : Val α → Val α
  | .struct n fs => .struct n (fs.take 7)
  | v => v
omit [Arith α] in
theorem narrow_enc (q : Call α) : narrow q.enc = reqV q.core := rfl

/-! ## The server -/

/-- `SlidingWindow` -/
structure Window (α : Type) where
  size : Nat
  half : α
  lambda : α
/-- `DppConfig` -/
structure DppCfg (α : Type) where
  top_k : Nat
  theta : α
  max_rank : Nat
  debug : Nat
  greedy : Bool
  window : Option (Window α)

def Window.enc (w : Window α) : Val α := .struct "SlidingWindow" [("size", .int .usize w.size), ("half_distance", .flt w.half), ("sid_lambda", .flt w.lambda)]
def DppCfg.enc (c : DppCfg α) : Val α := .struct "DppConfig" [("top_k", .int .usize c.top_k), ("theta", .flt c.theta), ("max_selected_rank", .int .usize c.max_rank),
  ("debug_viewer_id", u64 c.debug), ("greedy_order", .bool c.greedy), ("window", optV Window.enc c.window)]

/-- What the server has: DPP, a client for semantic ids, and a ranking config. -/
structure Server (α : Type) where
  /-- The settings of `--dpp-enabled`. `none` without it, as in the release. -/
  dpp : Option (DppCfg α)
  sid : Bool
  /-- `--config-sync-enabled`. -/
  config : Bool

def dppV (c : DppCfg α) (sid : Bool) : Val α := .struct "DppContext" [("store", .ctor "EmbeddingStore" []), ("config", c.enc),
  ("sid", if sid then .some (.ctor "SidClient" []) else .none)]
def configV : Val α := .struct "RankingConfig" [("author_rules", .ctor "AuthorRules" [])]
/-- `RankContext`. `debias` is any value. -/
def Server.enc (v : Server α) (debias : Val α) : Val α := .struct "RankContext" [("dpp", optV (dppV · v.sid) v.dpp), ("debias", debias),
  ("config", if v.config then .some configV else .none)]

/-! ## What is outside -/

/-- The parts that these texts call and that are not run here, for one request. Each may be anything. -/
structure Outside (α : Type) where
  /-- `value_model::compute`. -/
  compute : Fn α
  /-- `RankingConfig::resolve`: the parameters of a viewer. -/
  resolve : Val α → List (String × Val α)
  /-- `RankingConfig::resolve_anonymous`. -/
  anonymous : List (String × Val α)
  /-- `negativity_demotion::demote`, and the rest of `content_dedup::apply` and `critic::apply` after their switches. -/
  demote : List (Option α) → Ans (List (Option α))
  dedup : List (Option α) → Ans (List (Option α))
  critic : List (Option α) → Ans (List (Option α))
  /-- `dpp_model::rank_with_memo`: the scores of all posts, from the settings, the first codes and the scores before DPP. -/
  diversify : DppCfg α → List (Val α × Val α) → List (Option α) → Ans (List α)
  /-- `dpp_model::window_history` and `SidClient::l1_codes`. -/
  history : Nat → List Nat
  codes : List Nat → List (Val α × Val α)
  /-- The runtime gives up the blocking task. -/
  dropped : Bool

/-- A slice of `Option<f64>`. -/
def slotsV (l : List (Option α)) : Val α := .list (l.map (optV .flt))
def slotOf : Val α → Option α
  | .some (.flt x) => some x
  | _ => none
def slotsOf : Val α → List (Option α)
  | .list vs => vs.map slotOf
  | _ => []
omit [Arith α] in
@[simp] theorem slots_of (l : List (Option α)) : slotsOf (slotsV l) = l := by
  simp only [slotsV, slotsOf, List.map_map]
  exact (List.map_congr_left fun x _ => by cases x <;> rfl).trans (List.map_id'' (fun _ => rfl) l)

/-- A function that changes its last argument, the scores. -/
def onScores (n : Nat) (f : List (Option α) → Ans (List (Option α))) : Fn α := fun vs =>
  match f (slotsOf (vs.getLast?.getD .none)) with
  | .ok l => .ok (unit, List.replicate n none ++ [some (slotsV l)])
  | .panic => .panic
  | .stuck w => .stuck w

/-- The parameters and metrics that the texts name. -/
def names : List (String × Val α) :=
  (["ComputeValueModel", "DppEnabled", "TopicDppEnabled", "DppTheta", "DppMaxSelectedRank", "DppGreedyOrder", "DppWindow", "DppWindowHalfDistance",
    "DppWindowSidLambda", "NegativityDemotionEnabled", "NegativityDemotionMultiplier", "NegativityDemotionRepostLikeRatio", "NegativityDemotionMinLikes",
    "NegativityDemotionOpenLinkRatio", "NegativityDemotionReferenceSize", "NegativityDemotionRequireBoth", "ContentDedupEnabled", "ContentDedupUseMd5",
    "CriticWeight", "CriticPoolTopK"].map fun n => (n, .ctor n [])) ++
  (["PARAMS_RESOLVED", "SCORE_REQUESTS", "IN_FLIGHT_REQUESTS", "REJECTED_REQUESTS", "SCORE_DURATION", "SCORE_CANDIDATES_IN", "SCORE_ERRORS"].map
    fun n => (n, .ctor "metric" [])) ++ [("InFlightGuard", .ctor "InFlightGuard" [])]

/-! ## The parsed functions -/

section
variable (fm : FloatModel α) (O : Outside α)

def enabledFn : Fn α := callFn { fm, consts := names } "Self" Src.dppEnabled
def overridesFn : Fn α := callFn { fm } "Self" Src.dppOverrides
def rulesFn : Fn α := callFn { fm } "Self" Src.authorRules
def resolveCtx : Ctx α := { fm, consts := names, meths := [
  ("resolve", fun vs => match vs with | [_, v] => .ok (paramsV (O.resolve v)) | _ => .stuck "resolve"),
  ("resolve_anonymous", fun vs => match vs with | [_] => .ok (paramsV O.anonymous) | _ => .stuck "resolve_anonymous")] }
def resolveFn : Fn α := callFn (resolveCtx fm O) "Self" Src.resolveParams
/-- `top_heads` is a `Vec`, so its default is the empty one. -/
def rowsFn : Fn α := callFn { fm, dflt := some (.list []) } "Self" Src.rankedCandidates
def settingsCtx : Ctx α := { fm, consts := names, fns := [("i64::from", fun vs => match vs with
  | [.int .u32 n] => .ok (.int .i64 n, [none]) | _ => .stuck "i64::from")] }
def demotionParamsFn : Fn α := callFn (settingsCtx fm) "Config" Src.demotionParams
def demotionFn : Fn α := callFn { fm, consts := names, fns := [("Config::from_params", demotionParamsFn fm), ("demote", onScores 2 O.demote)] } "Self" Src.demotionApply
/-- The switches of content dedup are run. What follows them is `O.dedup`. -/
def dedupFn : Fn α := callFn { fm, consts := names, fns := [("rest", onScores 2 O.dedup)] } "Self" (cutAt 3 "rest" Src.dedupApply)
/-- The same for the critic, up to its first `return`. -/
def criticFn : Fn α := callFn { fm, consts := names, fns := [("rest", onScores 2 O.critic)] } "Self" (cutAt 4 "rest" Src.criticApply)

def natOf : Val α → Nat
  | .int _ n => n.toNat
  | _ => 0
def cfgOf : Val α → Option (DppCfg α)
  | .struct "DppContext" [_, (_, .struct "DppConfig" [(_, k), (_, .flt t), (_, m), (_, d), (_, .bool g), (_, w)]), _] =>
    match w with
    | .none => some ⟨natOf k, t, natOf m, natOf d, g, none⟩
    | .some (.struct "SlidingWindow" [(_, s), (_, .flt h), (_, .flt l)]) => some ⟨natOf k, t, natOf m, natOf d, g, some ⟨natOf s, h, l⟩⟩
    | _ => none
  | _ => none
omit [Arith α] in
theorem cfg_enc (c : DppCfg α) (sid : Bool) : cfgOf (dppV c sid) = some c := by
  obtain ⟨k, t, m, d, g, w⟩ := c
  cases w <;> rfl

def diversifyFn : Fn α := fun vs => match vs with
  | [_, scores, dpp, .map codes, memo] => match cfgOf dpp with
    | some c => match O.diversify c codes (slotsOf scores) with
      | .ok l => .ok (.list (l.map .flt), [none, none, none, none, some memo])
      | .panic => .panic
      | .stuck w => .stuck w
    | none => .stuck "DppContext"
  | _ => .stuck "rank_with_memo"

/-- What `rank` calls. `served_pre_dpp_scores` is the parsed one of `ScoringInputProof`. -/
def rankCtx : Ctx α where
  fm
  consts := names
  dropped := O.dropped
  fns := [("resolve_params", resolveFn fm O), ("dpp_enabled", enabledFn fm), ("apply_dpp_overrides", overridesFn fm), ("RankingConfig::author_rules", rulesFn fm),
    ("value_model::compute", O.compute), ("served_pre_dpp_scores", ScoringInputs.servedFn fm), ("negativity_demotion::apply", demotionFn fm O),
    ("content_dedup::apply", dedupFn fm O), ("critic::apply", criticFn fm O), ("dpp_model::rank_with_memo", diversifyFn O), ("ranked_candidates", rowsFn fm),
    ("EmbeddingMemo::default", fun _ => .ok (.ctor "EmbeddingMemo" [], [])),
    ("dpp_model::window_history", fun vs => match vs with
      | [_, .int .usize n] => .ok (.list ((O.history n.toNat).map fun id => .struct "DppHistoryItem" [("tweet_id", u64 id)]), [none, none])
      | _ => .stuck "window_history")]
  meths := [("l1_codes", fun vs => match vs with | [_, .list ids] => .ok (.map (O.codes (ids.map natOf))) | _ => .stuck "l1_codes")]
/-- **The parsed `rank`.** -/
def rankFn : Fn α := callFn (rankCtx fm O) "Self" Src.rank
end

/-! ## What they compute -/

/-- What `unwrap_or(0.0)` makes of the scores after the last stage. -/
def filled (fm : FloatModel α) (l : List (Option α)) : List α := l.map fun s => s.getD (fm.lit 0 1)

/-- A reported head as `RankerOutcome.lean` has it. -/
def headV (x : String × α × α) : Val α × Val α × Val α := (.str x.1, .flt x.2.1, .flt x.2.2)
/-- The reported heads of one post: a `Vec<HeadContribution>`. -/
def headsV (l : List (String × α × α)) : Val α := .list (l.map fun x => .struct "HeadContribution" [("head", .str x.1), ("contribution", .flt x.2.1), ("share", .flt x.2.2)])

/-- The row of post `i`. -/
def rowAt' (vm : Option (VmOut α)) (i : Nat) (c : Sent α) (score : α) : Row α where
  id := c.2.tweet_id
  score := score
  weighted := vm.bind (·.weighted[i]?)
  heads := (((vm.bind (·.top_heads)).bind (·[i]?)).getD []).map headV

def rowsFrom (vm : Option (VmOut α)) : Nat → List (Sent α) → List α → List (Row α)
  | i, c :: cs, s :: ss => rowAt' vm i c s :: rowsFrom vm (i + 1) cs ss
  | _, _, _ => []
/-- The rows of a reply: one for each post that has a score, in the order of the request. -/
def rowsOf (vm : Option (VmOut α)) (cs : List (Sent α)) (scores : List α) : List (Row α) := rowsFrom vm 0 cs scores

/-- The value model has a number for each of the first `n` posts, and reported heads if any are. If not, indexing panics. -/
def Covers (vm : Option (VmOut α)) (n : Nat) : Prop := ∀ v, vm = some v → n ≤ v.weighted.length ∧ ∀ h, v.top_heads = some h → n ≤ h.length

end ReplyPathProof
