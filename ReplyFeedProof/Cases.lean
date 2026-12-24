import ActivePhoenixProof.Cases
import RoundTripProof.Harness

/-!
A synthetic request uses one query for both video filters. The parsed ranker computes the rows.

The requests of `ActivePhoenixProof/Cases.lean` have two things that upstream cannot give. All 22 early filters are on, so `VideoFilter` is on while `AncestorVideoFilter` is off, although both read
`query.exclude_videos`. And the rows of the ranker are written down, with none for post 1. Here:

* The model evaluates the published enable conditions against one query. The helper functions below supply defaults and answers for missing inputs. Side effects do not run.
* **The rows are what the parsed `rank` answers to the request that the parsed `VMRanker` sent**, on a server without a config or a DPP client. It has a row for each post.
* The local score is that of the parsed value model, with the published weights.

**Supplied from outside, and written down here:** the posts, which source gives which, one prediction for each post, the verdict of the visibility service, and the answers of the 19 early filters
that `PartitionFilterProof` reads, for those of them that are on. Nothing says that a real service answers so.
-/
namespace ReplyFeedProof
open Bridge SelectorProof
open Bridge.Machine (f64)
open FiveProof (Whole Outer Components History queryFields)
open WiringProof (Built phoenix condition)
open LateSelectionProof (lateFilter)
open LateSelectionProof.Examples (V idOf blank meters plainV)
open PhoenixSelectionProof (stack)
open ActivePhoenixProof.Examples (Row passing world)
open LocalValueProof.Witness (pow)

/-- The numbers of the run: binary64, with the `powf` of `LocalValueProof/Witness.lean`. -/
abbrev fm : FloatModel Float := f64 pow

/-! ## The posts -/

/-- The scores that the scorers name in `AttachProof`. The others are in `rest`. -/
def namedHeads : List String := ["video_open_score", "completion_score", "home_video_continuation_secs", "home_profile_visit_secs", "home_future_time_5m_secs"]
/-- `PhoenixScores` with one prediction, a like, or with none. All 31 fields are there. -/
def heads (like : Option Float) : AttachProof.Scores Float where
  rest := (ScoringInputs.ofS ({ favorite_score := like } : ForYou.Scoring.Scores Float)).fields.filter fun f => !namedHeads.contains f.1

/-- A post as the hydrators leave it. **It has no score and no prediction.** The fields beside those of `Row` are the ones that the request to the ranker reads, all empty. -/
def seat (r : Row) : Whole Float where
  post := { post := { tweet_id := r.id, author_id := r.author, retweeted_tweet_id := r.repost, in_reply_to_tweet_id := r.reply
                      rest := ("is_mutual_follow_author", .none) :: ("min_video_duration_ms", .none) :: ("quoted_video_duration_ms", .none) :: ("semantic_ids", .none) ::
                        ("repost_count", .none) :: ("quoted_tweet_id", .none) :: ("content_media", .none) :: ("quoted_content_media", .none) :: ("has_media", .none) ::
                        ("view_count", .none) :: r.rest }
            quality := RequestPathProof.Quality.enc {}
            marks := { scores := heads none } }
  rest_ok := by simp [ActivePhoenixProof.Examples.Row.rest, blank]

/-! ## The request -/

structure Case where
  /-- What `ThunderSource` gives: posts of followed authors. -/
  followed : List Row
  /-- What `PhoenixSource` gives. -/
  retrieved : List Row
  /-- **Supplied:** the `favorite_score` that Phoenix predicts, by the id of the original post. It is the only prediction. -/
  likes : List (Nat × Float)
  /-- `exclude_videos` of the query. -/
  noVideos : Bool := false

def Case.rows (c : Case) : List Row := c.followed ++ c.retrieved

/-- **The ranker**: the parsed method around the parsed `rank`, without a config and without a DPP client, as `RoundTripProof` has it. No row is written down. -/
def site : RoundTripProof.Site Float := RoundTripProof.Examples.server

def Case.five (_ : Case) : FiveProof.Examples.Case := { first := { posts := [] }, ranking := true }
/-- What the methods of Phoenix's answer give for an id: the like of the case, and nothing else. -/
def Case.answer (c : Case) : AttachProof.Answer Float where
  picks := []
  vm := none
  scores i := heads ((c.likes.find? (·.1 = i)).map (·.2))
  prob _ _ := none
  value _ _ := none
  backbone _ := none
  slate _ := none
/-- The outside of the scorers. `core` is `RoundTripProof.World`: the parsed value model, the parsed request and the parsed service. -/
def Case.outer (c : Case) : Outer Float :=
  let X := c.five.outer
  { X with
    A := { X.A with
      core := RoundTripProof.World fm (fun _ _ => site) LocalValueProof.Witness.outside RequestPathProof.named (fun _ _ _ => {})
      emptyScores := heads none
      emptyQuality := RequestPathProof.Quality.enc {}
      read := fun _ => c.answer }
    stable := plainV
    fuel := 999 }

/-- The late part of the request, with the published values of its switches. -/
def Case.late (c : Case) : LateSelectionProof.Examples.Case := { rows := c.rows.map Row.late, extras := 30, noVideos := c.noVideos }
/-- **The query.** The switches that come first are the ones that count. All that the request reads have their published value but `EnableViewerColdStart`, which is off, because its sort does not run
in the kernel. The viewer has 120 followers, no topics and no recent views. -/
def Case.query (c : Case) : AttachProof.Query Float :=
  let q := c.late.query
  { q with
    time := 1000
    req := { q.req with base := { q.req.base with
      params := ([("EnableViewerColdStart", .bool false), ("EnableRanking", .bool true), ("EnablePhoenixOonReplies", .bool false), ("PhoenixOonRepliesRootOnly", .bool false),
          ("VideoCarouselImmersiveVqvWeight", .flt 0)] : List (String × V)) ++ ({} : RequestPathProof.Flags).table ++ RankerOutcome.declared LocalValueProof.Witness.outside ++
        LocalValueProof.Witness.table fm "weighted" ++ q.req.base.params
      rest := q.req.base.rest ++ ([("user_features", .struct "UserFeatures" [("follower_count", optV i64V (some 120))]), ("user_id", u64 9),
        ("is_under_the_hood_request", .bool false), ("under_the_hood_setting_enabled", .bool false), ("history_topics", .none), ("recent_views", .list []),
        ("fs_recipient_inputs", .none), ("excluded_topic_ids", .list [])] : List (String × V)) } } }

/-! ## What is on -/

/-- A field of the query in the terms of `Activation`, whose texts read Booleans and whether a list is empty. Any other value is answered with `false`. -/
def told : V → Activation.V
  | .bool b => .ofBool b
  | .list [] => .empty
  | .list (_ :: _) => .lit (.arr (.cons (.bool true) .nil))
  | _ => .ofBool false
/-- The name of a switch without `params::`. -/
def plain (p : String) : String := if p.toList.take 8 = "params::".toList then String.ofList (p.toList.drop 8) else p
/-- **The query as every `enable` sees it.** A field is that of the query, and `false` if this query has no such field. A Boolean switch is that of the query, and any other has its published default. -/
def store (q : AttachProof.Query Float) : RouteProof.Store where
  field f := match assoc f (queryFields q) with
    | some v => told v
    | none => .ofBool false
  switch p := match assoc (plain p) q.req.base.params with
    | some (.bool b) => .ofBool b
    | _ => (Activation.published p).getD (.ofBool false)
/-- **What the published `enable` of a component says to this query.** All that is neither a field nor a switch, such as `is_none()` of a sequence, a decider or the age of an account, is answered with
`false`. A component without an `enable` of its own has the default of its trait. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := ((condition k).bind ((store q).enabled fun _ => .ofBool false)).getD false

section
variable (c : Case)

/-- All other components. A scorer, a selector or a filter that got here would be `stuck`, and the run would not finish. No side effect runs. -/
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
  filterOn k q := pure (on k q)
  filterRun _ _ _ _ := StageProof.stuck
  scorerOn k q := pure (on k q)
  scorerRun _ _ _ := StageProof.stuck
  scorerApply _ _ _ := StageProof.stuck
  selectorOn k q := pure (on k q)
  selectorRun _ _ _ := StageProof.stuck
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

/-- **The components of the run**: the five scorers, the selector and all 27 filters are their texts. -/
def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (stack c.outer.fm passing passing world c.late.picker (fun _ => meters) others)
/-- The posts that a source gives. The ones that are not named give nothing. -/
def given (type : String) : List Row := if type = "ThunderSource" then c.followed else if type = "PhoenixSource" then c.retrieved else []
/-- `join_all` answers each call of a source with the posts of that source. -/
def fetches : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on k q)
  join vs := pure (vs.map fun v => match v with
    | .fut (.comp .source k) _ _ => some (((given c k.type).map seat).map Whole.enc)
    | _ => none)
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on k, hydrate := fun q => some (.ok q), update := fun q _ => q }
/-- Of the hydrators only the visibility one writes something. The posts are as the others would leave them. -/
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => if k.type = "VFCandidateHydrator" then c.late.verdict v else v }
abbrev crew := phoenix.crew query (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false
theorem sorts : (crew c).Sorts := fun _ => RunnerComposition.sortKeys_sorts

/-- **The run.** The parsed `execute_stages` on the request of the case. Everything that is shown below comes from this value. -/
def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
end

/-! ## What is shown of a run -/

/-- A post at one moment: the id, and as bits the predicted like and the score. -/
structure Seen where
  id : Nat
  like : Option UInt64 := none
  score : Option UInt64 := none
  deriving DecidableEq
def see (v : V) : Seen :=
  { id := idOf v
    like := AttachProof.Examples.float ((OutcomeProof.fieldOf "phoenix_scores" v).bind (OutcomeProof.fieldOf "favorite_score"))
    score := AttachProof.Examples.float (OutcomeProof.fieldOf "score" v) }

/-- A call of the runner to `run` of a scorer or of the selector: the type, and the posts that it got. -/
structure Turn where
  who : String
  posts : List Seen
  deriving DecidableEq
/-- **The calls to `run` in the history of the run**, in their order. A scorer that is off has none. -/
def turns (t : History Float) : List Turn := t.filterMap fun e => match e with
  | ⟨.comp .scorer k, "run", [_, .cands cs, _]⟩ => some ⟨k.type, cs.map see⟩
  | ⟨.comp .selector k, "run", [_, .cands cs, _]⟩ => some ⟨k.type, cs.map see⟩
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
/-- The ids that each call got, the ids of the response, and the removed ones. -/
def Report.ids (r : Report) : List (String × List Nat) × List Nat × List Nat := (r.calls.map fun x => (x.who, x.posts.map Seen.id), r.response.map Seen.id, r.removed)
def through (c : Case) : Option (List (String × List Nat) × List Nat × List Nat) := (report c).map Report.ids

/-- What the report shows of a response. -/
theorem report_is (c : Case) {v outs t} (done : ran_ c = .ok (v, outs) t) {r : Delivery.Result (AttachProof.Query Float) V} (e : v = StageProof.ResponseV r) :
    report c = some ⟨turns t, r.selected.map see, r.filtered.map idOf⟩ := by
  unfold report
  rw [done]
  subst e
  rfl

/-! ## The requests -/

/-- **A post, a reply to it, and five others.** 3 is a reply to 1 by somebody whom the viewer follows. 2 and 30 repost 900. The second source gives 1 again, then 5, a repost from outside the network,
and 4, also from outside, which the visibility service drops. The supplied like probability for 1 is higher than for its reply 3. -/
def parentAhead : Case where
  followed := [{ id := 2, repost := some 900, author := 12, network := some true }, { id := 1, author := 11, network := some true },
    { id := 30, repost := some 900, author := 13, network := some true }, { id := 3, reply := some 1, ancestors := [1], author := 16, network := some true }]
  retrieved := [{ id := 1, author := 11, network := some true }, { id := 5, repost := some 800, author := 15, network := some false }, { id := 4, author := 14, network := some false, hide := true }]
  likes := [(1, 0.25), (900, 0.125), (3, 0.0625), (4, 0.5)]

/-! Controls. Each changes one input of `parentAhead`. -/

/-- **Only the prediction for the reply 3 is another**, 0.375 and not 0.0625. -/
def replyMore : Case := { parentAhead with likes := [(1, 0.25), (900, 0.125), (3, 0.375), (4, 0.5)] }
/-- **Only the prediction for the post 1 is another**, 0.03125 and not 0.25. -/
def parentLess : Case := { parentAhead with likes := [(1, 0.03125), (900, 0.125), (3, 0.0625), (4, 0.5)] }
/-- The query excludes videos. No post has one. -/
def withoutVideos : Case := { parentAhead with noVideos := true }
end ReplyFeedProof
