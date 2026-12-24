import LateSelectionProof.Holds
import PhoenixSelectionProof.Request

/-!
A made-up request for the whole pipeline in which Phoenix and `VMRanker` score.

The requests of `PhoenixSelectionProof/Cases.lean` have all five scorers off, and their posts come with scores. Here no post has a score when it arrives. `PhoenixScorer` and `VMRanker` are on,
because their parsed `enable` says so for this request, and the scores are what their parsed texts make of the answers of two services.

**Supplied from outside, and written down here:** the posts, what Phoenix predicts, the rows of the ranker, the value model, the verdict of the visibility service, and the answers of the 19 early
filters that `PartitionFilterProof` reads. Nothing says that a real service answers so.
-/
namespace ActivePhoenixProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History)
open WiringProof (Built phoenix)
open EarlySelectionProof (Wrap Kind)
open LateSelectionProof (lateFilter)
open LateSelectionProof.Examples (V idOf blank meters plainV)
open PhoenixSelectionProof (earlyNames stack)

/-! ## The posts -/

/-- A post as the hydrators leave it, and what the visibility service will say about it. **It has no score.** -/
structure Row where
  id : Nat
  repost : Option Nat := none
  reply : Option Nat := none
  ancestors : List Nat := []
  author : Nat := 1
  /-- `in_network` -/
  network : Option Bool := none
  /-- The visibility service answers `Action::Drop`. -/
  hide : Bool := false

/-- The fields that the early filters read, and those that the late hydrators write to, empty. -/
def Row.rest (r : Row) : List (String × V) :=
  ("conversation_id", optV u64 r.reply) :: ("in_network", optV boolV r.network) :: ("served_type", .none) :: ("ancestors", .list (r.ancestors.map u64)) :: blank
def Row.whole (r : Row) : Whole Float where
  post := { post := { tweet_id := r.id, author_id := r.author, retweeted_tweet_id := r.repost, in_reply_to_tweet_id := r.reply, rest := r.rest }
            marks := { scores := {} } }
  rest_ok := by simp [Row.rest, blank]
def Row.kind (r : Row) : Kind := { conversation_id := r.reply, in_network := r.network, ancestors := r.ancestors }
/-- What `LateSelectionProof.Examples` keeps of it: the visibility hydrator of that file goes by the id. -/
def Row.late (r : Row) : LateSelectionProof.Examples.Row :=
  { id := r.id, repost := r.repost, ancestors := r.ancestors, action := if r.hide then some "Action::Drop" else none }

/-! ## The request -/

structure Case where
  rows : List Row
  /-- **Supplied:** the `video_open_score` that Phoenix predicts, by the id of the original post. -/
  predicted : List (Nat × Float)
  /-- **Supplied:** the rows that the ranker sends back, by the id of the post itself. -/
  ranked : List (Nat × Float)
  /-- The call to the ranker fails. -/
  down : Bool := false
  /-- The decider does not switch Phoenix off. -/
  phoenixOn : Bool := true
  /-- `EnableRanking`. The published value is `true`. -/
  rankerOn : Bool := true

/-- **Supplied: a stand-in for `value_model::weighted_score`.** It gives a post its `video_open_score`, and 0 if it has none. Upstream's is a weighted sum of all predictions. This one reads the
post that `VMRanker` hands over, so it sees what `PhoenixScorer` wrote. -/
def opened (post : V) : Float := match (OutcomeProof.fieldOf "phoenix_scores" post).bind (OutcomeProof.fieldOf "video_open_score") with
  | some (.some (.flt x)) => x
  | _ => 0

/-- The answers of Phoenix and of the ranker, in the form of `FiveProof.Examples`. -/
def Case.five (c : Case) : FiveProof.Examples.Case where
  first := { posts := [], killed := !c.phoenixOn, home := c.predicted, dns := c.ranked.map fun r => ⟨r.1, r.2, none, []⟩ }
  ranking := c.rankerOn
def Case.outer (c : Case) : Outer Float :=
  let X := c.five.outer
  { X with
    A := { X.A with core := { X.A.core with
      value := fun _ post => opened post
      dns := fun vs h => if c.down then OutcomeProof.Examples.down else X.A.core.dns vs h } }
    stable := plainV
    fuel := 999 }

/-- The late part of the request, with the published values of its switches. -/
def Case.late (c : Case) : LateSelectionProof.Examples.Case := { rows := c.rows.map Row.late, extras := 30 }
/-- The query. The switches that come first are the ones that count. `EnableRanking` is that of the case. The two of `OONRetweetReplyFilter` have their published `false`. -/
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.late.query
  { q with req := { q.req with base := { q.req.base with
    params := ("EnableRanking", .bool c.rankerOn) :: ("EnablePhoenixOonReplies", .bool false) :: ("PhoenixOonRepliesRootOnly", .bool false) :: q.req.base.params } } }

section
variable (c : Case)

/-- **Supplied: the answers for the 19 filters that are read as partitions.** No statement panics, each condition is false, and each question about a post is answered with yes. So these 19 remove
nothing here. The three filters that do remove something before the scorers run their parsed texts. -/
def world : PartitionFilterProof.Worlds Float := fun _ _ _ _ _ => ⟨false, fun _ _ => true, none⟩

/-- What is on besides the scorers and the late filters. -/
def running : List String := earlyNames ++ ["ThunderSource", "TopKScoreSelector", "VFCandidateHydrator"]
/-- **The five scorers and the five late filters ask their parsed `enable`.** Of the others those in `running` are on, and no other. For the 19 filters this is an answer that is written down. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => match lateFilter c.outer.fm c.late.picker k.type with
    | some f => (match f.on [.val me, .val q.enc] [] with | .ok (.bool b) _ => b | _ => false)
    | none => running.contains k.type

/-- All other components. A scorer, a selector or a filter that got here would be `stuck`, and the run would not finish. -/
def others : Components Float where
  hydrateQuery q := pure q
  hydrateDependentQuery q := pure q
  fetchCandidates _ := pure []
  hydrate _ cs := pure cs
  hydratePost _ cs := pure cs
  retain _ := pure false
  resultSize _ := pure 0
  finalize _ cs := pure cs
  filters := pure []
  postFilters := pure []
  scorers := pure []
  selector := pure phoenix.selector
  effects := pure []
  filterOn k q := pure (on c k q)
  filterRun _ _ _ _ := StageProof.stuck
  scorerOn k q := pure (on c k q)
  scorerRun _ _ _ := StageProof.stuck
  scorerApply _ _ _ := StageProof.stuck
  selectorOn k q := pure (on c k q)
  selectorRun _ _ _ := StageProof.stuck
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

/-- `Filter::run` around an early filter hands the result on. -/
def passing (_ : Built) (_ : History Float) : Wrap := .passes
/-- **The components of the theorem**: the five scorers, the selector and all 27 filters are their texts. -/
def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (stack c.outer.fm passing passing world c.late.picker (fun _ => meters) (others c))
def fetches : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map fun _ => some ((c.rows.map Row.whole).map Whole.enc))
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => if k.type = "VFCandidateHydrator" then c.late.verdict v else v }
abbrev crew := phoenix.crew (query c) (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

/-- **The run.** The parsed `execute_stages` on the request of the case. Everything that is shown below comes from this value. -/
def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
end

/-! ## What is shown of a run -/

/-- A post at one moment: the id, and as bits the `video_open_score` that Phoenix predicted and the `score`. `request` is `prediction_request_id`. -/
structure Seen where
  id : Nat
  predicted : Option UInt64 := none
  request : Option Nat := none
  score : Option UInt64 := none
  deriving DecidableEq
def see (v : V) : Seen :=
  { id := idOf v
    predicted := AttachProof.Examples.float ((OutcomeProof.fieldOf "phoenix_scores" v).bind (OutcomeProof.fieldOf "video_open_score"))
    request := AttachProof.Examples.nat (OutcomeProof.fieldOf "prediction_request_id" v)
    score := AttachProof.Examples.float (OutcomeProof.fieldOf "score" v) }

/-- A call of the runner to a scorer or to the selector: the type, the method, the posts that it got, and for `update_all` which results of `score` were `Ok`. -/
structure Turn where
  who : String
  method : String
  posts : List Seen
  oks : List Bool := []
  deriving DecidableEq
/-- **The calls to `run` and `update_all` in the history of the run**, in their order. A scorer that is off has none. -/
def turns (t : History Float) : List Turn := t.filterMap fun e => match e with
  | ⟨.comp .scorer k, "run", [_, .cands cs, _]⟩ => some ⟨k.type, "run", cs.map see, []⟩
  | ⟨.comp .scorer k, "update_all", [.cands cs, .results rs]⟩ => some ⟨k.type, "update_all", cs.map see, rs.map Option.isSome⟩
  | ⟨.comp .selector k, "run", [_, .cands cs, _]⟩ => some ⟨k.type, "run", cs.map see, []⟩
  | _ => none

/-- What one run shows: its calls, the posts of the response, and the ids of the posts that the filters removed. -/
structure Report where
  calls : List Turn
  response : List Seen
  removed : List Nat
  deriving DecidableEq
def report (c : Case) : Option Report := match ran_ c with
  | .ok (.struct _ fs, _) t => match assoc "selected_candidates" fs, assoc "filtered_candidates" fs with
    | some (.cands a), some (.cands b) => some ⟨turns t, a.map see, b.map idOf⟩
    | _, _ => none
  | _ => none
/-- The ids of the response, and the removed ones. -/
def Report.ids (r : Report) : List Nat × List Nat := (r.response.map Seen.id, r.removed)
def through (c : Case) : Option (List Nat × List Nat) := (report c).map Report.ids

/-! ## The request -/

/-- **Seven posts.** 2 and 30 repost 900, and 1 is there twice. 5 is a repost from outside the network. 3 is a reply to 1 by somebody whom the viewer follows. 4 is from outside, and the visibility
service drops it. Phoenix has predictions for 1, 3, 4 and for the original 900. The ranker has rows for 3, 4 and 2. **It has none for 1**, so 1 gets its local score. -/
def active : Case where
  rows := [{ id := 2, repost := some 900, author := 12, network := some true }, { id := 1, author := 11, network := some true }, { id := 30, repost := some 900, author := 13, network := some true },
    { id := 1, author := 11, network := some true }, { id := 5, repost := some 800, author := 15, network := some false }, { id := 3, reply := some 1, ancestors := [1], author := 16, network := some true },
    { id := 4, author := 14, network := some false, hide := true }]
  predicted := [(1, 0.25), (900, 0.125), (3, 0.0625), (4, 0.5)]
  ranked := [(3, 0.875), (4, 0.75), (2, 0.5)]

/-! Controls. Each of the first four changes one input of `active`. -/

/-- Phoenix predicts more for 1. -/
def predictedMore : Case := { active with predicted := [(1, 0.9375), (900, 0.125), (3, 0.0625), (4, 0.5)] }
/-- The ranker gives 3 less. -/
def rankedLess : Case := { active with ranked := [(3, 0.125), (4, 0.75), (2, 0.5)] }
/-- The ranker does not answer. -/
def rankerDown : Case := { active with down := true }
/-- `EnableRanking` is off. -/
def rankingOff : Case := { active with rankerOn := false }
/-- Neither of the two is on, as in `PhoenixSelectionProof/Cases.lean`. -/
def bothOff : Case := { active with phoenixOn := false, rankerOn := false }

/-! ## What the runs should show

These say in short what a list of calls looks like. The theorems compare them with what a run gives, and no run uses them. -/

/-- The posts as they arrive. -/
def bare (ids : List Nat) : List Seen := ids.map fun i => { id := i }
/-- With the predictions of request 77. -/
def predictions (ps : List (Nat × Float)) : List Seen := ps.map fun p => { id := p.1, predicted := AttachProof.Examples.bits p.2, request := some 77 }
/-- With the scores too. -/
def scores (ps : List (Nat × Float × Float)) : List Seen :=
  ps.map fun p => { id := p.1, predicted := AttachProof.Examples.bits p.2.1, request := some 77, score := AttachProof.Examples.bits p.2.2 }
/-- The two calls to a scorer that gave a result for each of the posts `got`. -/
def turn (who : String) (got : List Seen) : List Turn := [{ who, method := "run", posts := got }, { who, method := "update_all", posts := got, oks := got.map fun _ => true }]
/-- The call to the selector. -/
def choice (got : List Seen) : List Turn := [{ who := "TopKScoreSelector", method := "run", posts := got }]
end ActivePhoenixProof.Examples
