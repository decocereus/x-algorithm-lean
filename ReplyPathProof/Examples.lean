import ReplyPathProof.Edited
import ReplyPathProof.Handler
import ReplyPathProof.Home

/-!
Small requests, run from the texts in exact arithmetic. They show that the cases of the theorems occur, and that the edited texts do something else.

The value model, DPP and the later stages are given here by their results, which are made up.
-/
namespace ReplyPathProof.Examples
open Bridge (Rs Val FloatModel assoc u64 u32V i64V usz optV boolV)
open Bridge (rat)
open ScoringInputs (Ans Fn Req Sent)
open ForYou.Scoring (Arith VmOut)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## 1. One call -/

/-- A row: id, score, weighted score, and the names of the heads. -/
abbrev Seen := Nat × Rat × Option Rat × List String
/-- What came out. -/
inductive Shown
  | rows (l : List Seen)
  | error (kind : String)
  | panic
  | stuck (why : String)
deriving DecidableEq

def seen : Val Rat → Option Seen
  | .struct "RankedCandidate" [(_, .int _ n), (_, .flt s), (_, w), (_, .list hs)] =>
    some (n.toNat, s, slotOf w, hs.filterMap fun h => match h with | .struct _ ((_, .str n) :: _) => some n | _ => none)
  | _ => none
def rowsShown (vs : List (Val Rat)) : Shown := match vs.mapM seen with | some l => .rows l | none => .stuck "row"
def shown : Ans (Val Rat × List (Option (Val Rat))) → Shown
  | .ok (.ctor "Ok" [.list vs], _) => rowsShown vs
  | .ok (.ctor "Ok" [.ctor "Response" [.struct "RankResponse" [("candidates", .list vs)]]], _) => rowsShown vs
  | .ok (.ctor "Err" [.ctor k _], _) => .error k
  | .ok _ => .stuck "value"
  | .panic => .panic
  | .stuck w => .stuck w

/-- The published table with some values replaced. -/
def params (l : List (String × Val Rat) := []) : List (String × Val Rat) := l ++ ScoringInputs.publishedTable rat

/-- One call of `rank`. -/
structure Case where
  /-- The posts of the request: ids and scores. -/
  posts : List (Nat × Option Rat) := [(1, some 4), (2, none), (3, some 5)]
  viewer : Option Int := some 0
  topic : Bool := false
  compute : Bool := false
  overrides : Option (Overrides Rat) := none
  server : Server Rat := ⟨none, false, true⟩
  table : List (String × Val Rat) := params
  anonymous : List (String × Val Rat) := params
  /-- What the value model gives if there are parameters and it is asked for. -/
  model : Ans (VmOut Rat) := .ok ⟨⟨[7, 8, 9], [6, 8, 3]⟩, false, some [[("like", 1, 1)], [], [("reply", 2, 1), ("like", 1, 1)]]⟩
  demote : List (Option Rat) → Ans (List (Option Rat)) := .ok
  dedup : List (Option Rat) → Ans (List (Option Rat)) := .ok
  critic : List (Option Rat) → Ans (List (Option Rat)) := .ok
  diversify : DppCfg Rat → List (Val Rat × Val Rat) → List (Option Rat) → Ans (List Rat) := fun _ _ _ => .stuck "DPP"
  dropped : Bool := false

namespace Case
def outside (c : Case) : Outside Rat where
  compute vs := match vs with
    | [_, .some _, _, .bool true, _] => match c.model with
      | .ok v => .ok (modelV (some v), [none, none, none, none, none])
      | .panic => .panic
      | .stuck w => .stuck w
    | [_, _, _, _, _] => .ok (.none, [none, none, none, none, none])
    | _ => .stuck "compute"
  resolve _ := c.table
  anonymous := c.anonymous
  demote := c.demote
  dedup := c.dedup
  critic := c.critic
  diversify := c.diversify
  history _ := []
  codes _ := []
  dropped := c.dropped
def call (c : Case) : Call Rat where
  core := { viewer_id := 7, viewer := c.viewer, following := 0, topic := c.topic, include_top_heads := true, include_all_heads := false,
            candidates := c.posts.map fun p => (true, { tweet_id := p.1, author_id := p.1 + 10, score := p.2 }) }
  model_id := "dpp"
  compute := c.compute
  dpp := c.overrides
def args (c : Case) : List (Val Rat) := [c.call.enc, c.server.enc .none]
/-- `rank`, with another text or other functions if given. -/
def run (c : Case) (text : Rs := Src.rank) (fns : List (String × Fn Rat) := []) : Shown :=
  let G := rankCtx rat c.outside
  shown (callFn { G with fns := fns ++ G.fns } "Self" text c.args)
/-- With no edits it is the parsed `rank`. -/
theorem run_is (c : Case) : c.run = shown (rankFn rat c.outside c.args) := rfl
end Case

/-! ## 2. Without a config -/

/-- The release default: no config, no DPP. -/
def released : Case := { server := ⟨none, false, false⟩ }
/-- The sent scores come back in the order of the request, which is not the order of the scores. The missing one is 0. -/
theorem released_copies : released.run = .rows [(1, 4, none, []), (2, 0, none, []), (3, 5, none, [])] := by decide +kernel
/-- It does not help to ask for the value model. -/
theorem released_asked : { released with compute := true }.run = released.run := by decide +kernel

/-! ## 3. With a config -/

/-- Each row has the three numbers of its own post. -/
theorem configured : ({} : Case).run = .rows [(1, 6, some 7, ["like"]), (2, 8, some 8, []), (3, 3, some 9, ["reply", "like"])] := by decide +kernel
/-- **An anonymous request has parameters too**, those of `resolve_anonymous`. -/
theorem anonymous_has : { ({} : Case) with viewer := none }.run = ({} : Case).run := by decide +kernel
/-- They are other ones: here only they turn the value model off, and the reply is a copy. -/
theorem anonymous_other : { ({} : Case) with viewer := none, anonymous := params [("ComputeValueModel", .bool false)] }.run = released.run ∧
    { ({} : Case) with anonymous := params [("ComputeValueModel", .bool false)] }.run = ({} : Case).run := by decide +kernel
/-- The request can turn it on again. -/
theorem asked_again : { ({} : Case) with table := params [("ComputeValueModel", .bool false)], compute := true }.run = ({} : Case).run := by decide +kernel

/-- **A repeated post is served with 0**, and keeps its weighted score. Content dedup is on in the published table. -/
theorem repeated : { ({} : Case) with dedup := fun l => .ok (l.set 1 none) }.run = .rows [(1, 6, some 7, ["like"]), (2, 0, some 8, []), (3, 3, some 9, ["reply", "like"])] := by
  decide +kernel
/-- Demotion and the critic are off in it, so they are not called. -/
theorem not_called : { ({} : Case) with demote := fun _ => .panic, critic := fun _ => .panic }.run = ({} : Case).run := by decide +kernel
/-- With their switches on they are. -/
theorem are_called : { ({} : Case) with table := params [("NegativityDemotionEnabled", .bool true)], demote := fun l => .ok (l.set 0 (some 1)) }.run =
      .rows [(1, 1, some 7, ["like"]), (2, 8, some 8, []), (3, 3, some 9, ["reply", "like"])] ∧
    { ({} : Case) with table := params [("CriticWeight", .flt 1)], critic := fun l => .ok (l.set 0 (some 2)) }.run =
      .rows [(1, 2, some 7, ["like"]), (2, 8, some 8, []), (3, 3, some 9, ["reply", "like"])] := by decide +kernel

/-- A value model with too few numbers or too few lists of heads would lose the whole call. `ScoringInputs` shows that the parsed one has enough. -/
theorem too_few : { ({} : Case) with model := .ok ⟨⟨[7, 8], [6, 8, 3]⟩, false, none⟩ }.run = .panic ∧
    { ({} : Case) with model := .ok ⟨⟨[7, 8, 9], [6, 8, 3]⟩, false, some [[], []]⟩ }.run = .panic := by decide +kernel
/-- With too few final scores the reply is short, and nobody is told. -/
theorem too_short : { ({} : Case) with model := .ok ⟨⟨[7, 8, 9], [6, 8]⟩, false, none⟩ }.run = .rows [(1, 6, some 7, []), (2, 8, some 8, [])] := by decide +kernel

/-! ## 4. With DPP -/

def settings : DppCfg Rat := ⟨100, 1 / 2, 40, 0, false, none⟩
/-- A server started with `--dpp-enabled`. The stand-in for DPP returns three of its settings as the scores, so they can be seen. -/
def diverse : Case := { server := ⟨some settings, false, false⟩, diversify := fun c _ _ => .ok [c.theta, c.max_rank, c.top_k] }
/-- **Without a config DPP runs**, also for a request about a topic. -/
theorem dpp_runs : diverse.run = .rows [(1, 1 / 2, none, []), (2, 40, none, []), (3, 100, none, [])] ∧ { diverse with topic := true }.run = diverse.run := by decide +kernel
/-- **With the published parameters it does not run for a topic.** And it has the settings of the parameters. -/
theorem dpp_topics : { diverse with server := ⟨some settings, false, true⟩ }.run = .rows [(1, 65 / 100, some 7, ["like"]), (2, 150, some 8, []), (3, 100, some 9, ["reply", "like"])] ∧
    { diverse with server := ⟨some settings, false, true⟩, topic := true }.run = ({} : Case).run := by decide +kernel
/-- The request can change the settings of the server, but a zero does not. -/
theorem dpp_overrides : { diverse with overrides := some ⟨0, 9, 0⟩ }.run = .rows [(1, 1 / 2, none, []), (2, 9, none, []), (3, 100, none, [])] ∧
    { diverse with overrides := some ⟨3 / 4, 9, 5⟩ }.run = .rows [(1, 3 / 4, none, []), (2, 9, none, []), (3, 5, none, [])] := by decide +kernel
/-- With parameters the overrides are not read. -/
theorem dpp_ignores : { diverse with server := ⟨some settings, false, true⟩, overrides := some ⟨3 / 4, 9, 5⟩ }.run = { diverse with server := ⟨some settings, false, true⟩ }.run := by
  decide +kernel

/-- **A DPP list that is too short shortens the reply.** The posts at the end are missing, and the call still succeeds. -/
theorem dpp_short : { diverse with diversify := fun _ _ _ => .ok [9] }.run = .rows [(1, 9, none, [])] := by decide +kernel
/-- A longer one does nothing. -/
theorem dpp_long : { diverse with diversify := fun _ _ _ => .ok [9, 8, 7, 6] }.run = .rows [(1, 9, none, []), (2, 8, none, []), (3, 7, none, [])] := by decide +kernel

/-- **The same panic is an error with DPP and no answer without it.** -/
theorem panics : { ({} : Case) with model := .panic }.run = .panic ∧
    { diverse with server := ⟨some settings, false, true⟩, model := .panic }.run = .error "String" ∧
    { diverse with diversify := fun _ _ _ => .panic }.run = .error "String" ∧ { diverse with dropped := true }.run = .error "String" := by decide +kernel

/-! ## 5. The service -/

def around : Around Rat := { permit := true, coin := false, user := none, user_alt := none, changed_at := 0, sorts := fun _ => .ok }
/-- The method around the parsed `rank`, for a request of the case. -/
def service (c : Case) (A : Around Rat) (text : Rs := Src.handler) : Shown :=
  shown (callFn (handlerCtx rat A (rankFn rat c.outside)) "VMRankerServiceImpl" text [serviceV c.server A, .ctor "Request" [c.call.enc]])

/-- The answer goes through, and an error of `rank` is an internal error. -/
theorem service_sends : service released around = released.run ∧ service {} around = ({} : Case).run ∧
    service { diverse with dropped := true } around = .error "Status::internal" := by decide +kernel
/-- **Without a permit the call is refused.** -/
theorem service_refuses : service released { around with permit := false } = .error "Status::resource_exhausted" := by decide +kernel
/-- **If the sort for the log lines panicked, a finished reply would be lost.** The panic is put in by hand here. -/
theorem service_log : service released { around with sorts := fun _ _ => .panic } = .panic := by decide +kernel

/-- The closure of that sort as the parser reads it: `|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal)`. -/
theorem order_text : order = .clos (.cons (.var "a") (.cons (.var "b") .nil))
    (.blk (.cons (.mcall (.mcall (.field (.var "b") "score") "partial_cmp" .nil (.cons (.addr (.field (.var "a") "score")) .nil)) "unwrap_or" .nil
      (.cons (.path "Ordering::Equal") .nil)) .nil)) := rfl
/-- What that closure means for two scores. This is written by hand: the evaluator has no `partial_cmp`. -/
def cmp (a b : Float) : Ordering := if b < a then .lt else if a < b then .gt else .eq
/-- **With a NaN it is no order**: 1 and 2 are both equal to it, and not to each other. Rust allows `sort_by` to panic then. -/
theorem nan_no_order : cmp 1 (0 / 0) = .eq ∧ cmp (0 / 0) 2 = .eq ∧ cmp 1 2 = .gt := by decide +kernel

/-! ## 6. Edited texts -/

/-- DPP would not run without a config. -/
theorem needs_config : diverse.run (fns := [("dpp_enabled", callFn { fm := rat, consts := names } "Self" Edited.dppNeedsConfig)]) = released.run := by decide +kernel
/-- An anonymous request would only get a copy. -/
theorem known_viewers : { ({} : Case) with viewer := none }.run (fns := [("resolve_params", callFn { fm := rat, consts := names, meths := [
    ("resolve", fun _ => .ok (ScoringInputs.paramsV params))] } "Self" Edited.knownViewers)]) = released.run := by decide +kernel
/-- The weighted score of the row would be the final one. -/
theorem final_as_weighted : ({} : Case).run (fns := [("ranked_candidates", callFn { fm := rat, dflt := some (.list []) } "Self" Edited.finalAsWeighted)]) =
    .rows [(1, 6, some 6, ["like"]), (2, 8, some 8, []), (3, 3, some 3, ["reply", "like"])] := by decide +kernel
/-- The zero would be used. -/
theorem zero_counts : { diverse with overrides := some ⟨0, 9, 0⟩ }.run (fns := [("apply_dpp_overrides", callFn { fm := rat } "Self" Edited.zeroCounts)]) =
    .rows [(1, 0, none, []), (2, 9, none, []), (3, 100, none, [])] := by decide +kernel
/-- Content dedup would run although it is off. -/
theorem always_dedup : let c := { ({} : Case) with table := params [("ContentDedupEnabled", .bool false)], dedup := fun _ => .panic }
    c.run = ({} : Case).run ∧ c.run (fns := [("content_dedup::apply", callFn { fm := rat, consts := names, fns := [("rest", onScores 2 c.dedup)] } "Self"
      (cutAt 2 "rest" Edited.alwaysDedup))]) = .panic := by decide +kernel
/-- The critic would run at its published weight of zero. -/
theorem any_weight : let c := { ({} : Case) with critic := fun _ => .panic }
    c.run (fns := [("critic::apply", callFn { fm := rat, consts := names, fns := [("rest", onScores 2 c.critic)] } "Self" (cutAt 4 "rest" Edited.anyWeight))]) = .panic := by decide +kernel
/-- The weighted scores and the heads would be lost. -/
theorem forget_weighted : ({} : Case).run Edited.forgetWeighted = .rows [(1, 6, none, []), (2, 8, none, []), (3, 3, none, [])] := by decide +kernel
/-- The rows would come in the order of the sort. Here it turns the list around. -/
theorem sorted_reply : service released { around with sorts := fun _ vs => .ok vs.reverse } Edited.sortedReply = .rows [(3, 5, none, []), (2, 0, none, []), (1, 4, none, [])] ∧
    service released { around with sorts := fun _ vs => .ok vs.reverse } = released.run := by decide +kernel

end ReplyPathProof.Examples
