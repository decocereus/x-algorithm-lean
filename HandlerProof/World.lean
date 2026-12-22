import ServerProof.Request
import HandlerProof.Source

/-!
What the eight other handlers call, and how their text is run.

The evaluator is `ServerProof.eval`, unchanged. `QueryBuilder::build` runs in the world for which `ServerProof` proves
`build_source`, so its result is used and not assumed. This file adds the four servers, the four pipelines behind them
and the functions that these servers call. Whatever has no text here is a parameter in `Servers`.
-/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

/-! ## The pipelines -/

/-- The five pipelines that a gRPC method hands its query to. `scores` is `PhoenixScoresPipeline`. -/
inductive Pipe
  | forYou | rankedFollowing | following | phoenix | scores
  deriving DecidableEq, Repr

def Pipe.name : Pipe → String
  | .forYou => "ForYouCandidatePipeline"
  | .rankedFollowing => "RankedFollowingCandidatePipeline"
  | .following => "FollowingCandidatePipeline"
  | .phoenix => "PhoenixCandidatePipeline"
  | .scores => "PhoenixScoresPipeline"

/-- The four that are new here. -/
def pipeNamed (n : String) : Option Pipe :=
  if n = "RankedFollowingCandidatePipeline" then some .rankedFollowing
  else if n = "FollowingCandidatePipeline" then some .following
  else if n = "PhoenixCandidatePipeline" then some .phoenix
  else if n = "PhoenixScoresPipeline" then some .scores else none

/-- A list of candidates or items, which the text only passes on. -/
abbrev extsV (xs : List X) : V X := .list (xs.map .ext)

def asExts : V X → Option (List X)
  | .list vs => vs.mapM fun | .ext x => some x | _ => none
  | _ => none

@[simp] theorem asExts_enc (xs : List X) : asExts (extsV xs) = some xs := by
  show (xs.map V.ext).mapM _ = some xs
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- The content of a `OnceLock`. An empty one is `[]`, as in `ServerProof`. -/
def cellV : Option (V X) → V X
  | some v => .list [v]
  | none => .list []

/-- `PipelineResult` of one of the four pipelines. The two cells of the returned query are listed on their own. -/
structure Found (X : Type) where
  retrieved : List X := []
  filtered : List X := []
  selected : List X := []
  query : Query X
  carousel : Option (List X) := none
  page : Option X := none

/-- The query in the result. -/
def Found.whole (r : Found X) : Query X :=
  { r.query with hidden := { r.query.hidden with
      videoCarousel := cellV (r.carousel.map extsV), followingPaginationMeta := cellV (r.page.map .ext) } }

def foundV (r : Found X) : V X := .struct "PipelineResult"
  [("retrieved_candidates", extsV r.retrieved), ("filtered_candidates", extsV r.filtered),
   ("selected_candidates", extsV r.selected), ("query", queryV r.whole)]

/-- **The call site.** Here the pipeline `p` receives the query `q`. -/
abbrev stagesCall (p : Pipe) (q : Query X) : Call X := ⟨.obj p.name, "execute_stages", [queryV q]⟩

/-! ## What has no text -/

/-- The servers of Home Mixer. `base` holds what `ServerProof` already leaves open: the profile services, clocks, IDs,
switches, `ViewerData::default()`, the cursor decoder, the encoder and the For You pipeline. -/
structure Servers (X K : Type) where
  base : Services X K
  /-- `execute_stages` of the four other pipelines. -/
  stages : Pipe → Query X → M (Event X K) Empty (Found X)
  /-- `ScoredPostsQuery::default()`, which only the debug text of a test user holds. -/
  blank : Query X
  /-- The switch `EnablePageLogging`. -/
  pageLogging : X → Bool
  /-- `FollowingPaginationMeta::default()`. -/
  noPage : X
  /-- `candidates_to_scored_posts`. -/
  posts : Query X → List X → List X
  /-- `candidates_to_phoenix_scores`. -/
  scores : List X → List X
  /-- `build_debug_json`. -/
  debugJson : V X → String
  /-- `make_urt_timeline` of the Following feed. -/
  chronological : List (V X) → History X K → X

namespace Servers
variable (T : Servers X K)

/-- Record that a pipeline receives a query, then run it. -/
def received {α : Type} (p : Pipe) (q : Query X) (m : M (Event X K) Empty α) : M (Event X K) Empty α :=
  record (.call (stagesCall p q)) m

/-- The services of `ServerProof`, with this record for the For You pipeline too. -/
abbrev S : Services X K := { T.base with stages := fun q => received .forYou q (T.base.stages q) }

/-! ## Calls -/

/-- Calling these only makes a future. The evaluator knows `build` and `scope` already. -/
def future (who : V X) (m : String) : Bool :=
  match who with
  | .struct n _ =>
    if n = "ScoredPostsServer" ∨ n = "PhoenixScoresServer" then m == "run_pipeline"
    else if n = "RankedFollowingFeedServer" then m == "get_ranked_following_feed" || m == "get_ranked_following_feed_urt"
    else n == "FollowingFeedServer" && (m == "get_following_feed" || m == "get_following_feed_urt")
  | .obj n => (pipeNamed n).isSome && (m == "execute" || m == "execute_traced" || m == "execute_instrumented" || m == "execute_stages")
  | _ => false

/-- Functions without effects on the request. -/
def pureCall (who : V X) (m : String) (as : List (V X)) : Option (V X) :=
  -- `OnceLock::set` on a cell of the query that the pipeline returned.
  if m = "set" then some (.handle m)
  else if future who m then some (.fut who m as [])
  else if m = "get" then match who, as with
    | .list [], [] => some .none
    | .list [v], [] => some (.some v)
    | .ext x, [.tag t] => if t = "params::EnablePageLogging" then some (.bool (T.pageLogging x)) else T.S.pureCall who m as
    | _, _ => T.S.pureCall who m as
  else if m = "cloned" then match who with
    | .some v => some (.some v)
    | .none => some .none
    | _ => none
  else match who, as with
  | .tup (v :: _), [] => if m = "0" then some v else none
  | .unit, [] => if m = "PipelineResult::empty" then some (foundV { query := T.blank })
    else if m = "FollowingPaginationMeta::default" then some (.ext T.noPage)
    else T.S.pureCall who m as
  | .unit, [v] => if m = "log_request_info" ∨ m = "log_response_stats" then some .unit
    else if m = "build_debug_json" then some (.str (T.debugJson v))
    else if m = "candidates_to_phoenix_scores" then (asExts v).map (extsV ∘ T.scores)
    else T.S.pureCall who m as
  | .unit, [q, cs] => if m = "candidates_to_scored_posts" then
      (match asQuery q, asExts cs with | some q, some cs => some (extsV (T.posts q cs)) | _, _ => none)
    else if m = "served_post_score_infos" then some (.handle m)
    else T.S.pureCall who m as
  | .obj n, [] => if (pipeNamed n).isSome ∧ m = "name" then some (.handle m) else T.S.pureCall who m as
  | _, _ => T.S.pureCall who m as

/-- `unwrap_or_default()`, by where it stands. A missing `query` has another type in each message, so it is given. -/
def default (query : V X) (n : String) : Option (V X) :=
  if n = "query" then some query else if n = "cloned" then some (.ext T.noPage) else Services.default n

/-- The function whose text a call reaches. -/
def text (who : V X) (m : String) : Option Rs :=
  match who with
  | .struct n _ =>
    if n = "ScoredPostsServer" ∧ m = "run_pipeline" then some Src.runScoredPosts
    else if n = "PhoenixScoresServer" ∧ m = "run_pipeline" then some Src.runPhoenixScores
    else if n = "RankedFollowingFeedServer" ∧ m = "get_ranked_following_feed" then some Src.getRankedFeed
    else if n = "RankedFollowingFeedServer" ∧ m = "get_ranked_following_feed_urt" then some Src.getRankedFeedUrt
    else if n = "FollowingFeedServer" ∧ m = "get_following_feed" then some Src.getFollowingFeed
    else if n = "FollowingFeedServer" ∧ m = "get_following_feed_urt" then some Src.getFollowingFeedUrt else none
  | .obj n => if (pipeNamed n).isSome then
      if m = "execute" then some Src.execute
      else if m = "execute_traced" then some ServerProof.Src.executeTraced
      else if m = "execute_instrumented" then some ServerProof.Src.executeInstrumented else none
    else none
  | .unit => if m = "pipeline_summary::scope" then some ServerProof.Src.scope
    else if m = "build_query_builder_input" then some Src.builderInput else none
  | _ => none

/-- The two calls outside the text that `ServerProof` does not have. -/
def outside (c : Call X) : Option (M (Event X K) Empty (V X × List (V X))) :=
  match c.who, c.args with
  | .obj n, [q] => (pipeNamed n).bind fun p => if c.name = "execute_stages" then
      (asQuery q).map fun q => gives foundV (received p q (T.stages p q)) else none
  | .unit, vs => if c.name = "make_urt_timeline" then some (gives .ext (observed c id (T.chronological vs))) else none
  | _, _ => none

/-- The world whose calls `f` answers. -/
def worldOf (query : V X) (f : Call X → M (Event X K) Empty (V X × List (V X))) : World X (Event X K) :=
  ⟨f, T.S.remote, T.pureCall, T.S.mutating, T.default query, Services.const⟩

/-- Answer a call by the function that it reaches, by one of the two calls above, or as in `ServerProof`. -/
def reach : Nat → Call X → M (Event X K) Empty (V X × List (V X))
  | 0, _ => stuck
  | n+1, c => match text c.who c.name with
    | some f => run (T.worldOf (protoV {}) (reach n)) f (Services.withSelf c.who c.args)
    | none => match T.outside c with
      | some m => m
      | none => T.S.reach (n+1) c

/-- The world of a method whose message has the default `query` for a missing field `query`. -/
abbrev world (query : V X) (n : Nat) : World X (Event X K) := T.worldOf query (T.reach n)

theorem reach_text (n : Nat) (who : V X) (m : String) (as : List (V X)) (f : Rs) (p : text who m = some f) :
    T.reach (n + 1) ⟨who, m, as⟩ = run (T.world (protoV {}) n) f (Services.withSelf who as) := by
  simp only [reach, p]

theorem reach_outside (n : Nat) (c : Call X) (m : M (Event X K) Empty (V X × List (V X))) (p : text c.who c.name = none)
    (o : T.outside c = some m) : T.reach (n + 1) c = m := by
  simp only [reach, p, o]

theorem reach_base (n : Nat) (c : Call X) (p : text c.who c.name = none) (o : T.outside c = none) :
    T.reach (n + 1) c = T.S.reach (n + 1) c := by
  simp only [reach, p, o]

/-- **`build` here is the `build` of `ServerProof`.** -/
theorem reach_build (n : Nat) (b3 : X) (p : Entry.ProtoQuery) (os : List (String × String)) (name : String) (rt : Entry.RequestType) :
    T.reach (n + 4) ⟨T.S.builder, "build", [.ext b3, protoV p, enc os, .str name, enc rt]⟩ = gives (Services.builtV b3) (T.S.built p os rt) :=
  (T.reach_base (n + 3) _ rfl rfl).trans
    ((T.S.reach_text (n + 3) T.S.builder "build" _ ServerProof.Src.build rfl).trans (T.S.build_source n b3 p os name rt))

/-! ## The servers -/

def scoredServer : V X := .struct "ScoredPostsServer" [("phoenix_candidate_pipeline", .obj "PhoenixCandidatePipeline"), ("query_builder", T.S.builder)]
def rankedServer : V X := .struct "RankedFollowingFeedServer" [("query_builder", T.S.builder), ("pipeline", .obj "RankedFollowingCandidatePipeline")]
def followingServer : V X := .struct "FollowingFeedServer" [("query_builder", T.S.builder), ("pipeline", .obj "FollowingCandidatePipeline")]
def phoenixServer : V X := .struct "PhoenixScoresServer" [("phoenix_scores_pipeline", .obj "PhoenixScoresPipeline"), ("query_builder", T.S.builder)]

end Servers
end HandlerProof
