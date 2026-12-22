import HandlerProof.Handlers
import HandlerProof.UrtHandlers

/-!
All twelve gRPC methods in one statement. `Servers.handle` runs the text of each one. The four For You methods are those
of `ServerProof`, in its world.
-/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
open Entry (Endpoint)
variable {X K : Type}

/-- What the message of a request can hold. Each method reads the parts that its message has. -/
structure Ask where
  /-- The field `query`. For `get_scored_posts` the message is itself the query, and `none` is an empty message. -/
  query : Option Entry.ProtoQuery := none
  overrides : List (String × String) := []
  candidateIds : List Nat := []
  /-- `DebugPhoenixScoresQuery.query` is there. If not, the two fields above it are missing with it. -/
  scoresQuery : Bool := true
  deriving Repr, DecidableEq

/-- The query that a method gives to `build`. `none` means that it refuses the request itself. -/
def asked (e : Endpoint) (a : Ask) : Option Entry.ProtoQuery :=
  if e = .debugPhoenixScores ∧ a.scoresQuery = false then some {}
  else if e.defaultsQuery then some (a.query.getD {}) else a.query

/-- The posts to score. -/
def seedsOf (e : Endpoint) (a : Ask) : List Nat :=
  if e = .debugPhoenixScores ∧ a.scoresQuery = false then []
  else if e.requestType = .phoenixScores then a.candidateIds else []

/-- The overrides that a method gives to `build`. The others give an empty map. -/
def overridesOf (e : Endpoint) (a : Ask) : List (String × String) := if e.debug then a.overrides else []

/-- The pipeline behind a method. -/
def pipeOf : Endpoint → Pipe
  | .scoredPosts | .debugScoredPosts => .phoenix
  | .forYou | .forYouUrt | .debugForYou | .debugForYouUrt => .forYou
  | .rankedFollowingUrt | .debugRankedFollowing => .rankedFollowing
  | .followingUrt | .debugFollowing => .following
  | .phoenixScores | .debugPhoenixScores => .scores

namespace Servers
variable (T : Servers X K)

/-- The text of the method `e`, run on a request with the metadata `m` and the message `a`. -/
def handle (n : Nat) (e : Endpoint) (m : X) (a : Ask) : M (Event X K) Empty (V X × List (V X)) :=
  match e with
  | .scoredPosts => run (T.world (protoV {}) (n + 7)) Src.scoredPostsHandler [T.scoredServer, requestOf m (protoV (a.query.getD {}))]
  | .debugScoredPosts => run (T.world (protoV {}) (n + 7)) Src.debugScoredPostsHandler
      [T.scoredServer, requestOf m (feedMessageOf "DebugScoredPostsQuery" a.query (some a.overrides))]
  | .forYou => run (T.S.world (n + 5)) ServerProof.Src.forYouHandler [T.S.server, requestV m a.query none]
  | .forYouUrt => run (T.S.world (n + 6)) ServerProof.Src.forYouUrtHandler [T.S.server, requestV m a.query none]
  | .debugForYou => run (T.S.world (n + 5)) ServerProof.Src.debugForYouHandler [T.S.server, requestV m a.query (some a.overrides)]
  | .debugForYouUrt => run (T.S.world (n + 6)) ServerProof.Src.debugForYouUrtHandler [T.S.server, requestV m a.query (some a.overrides)]
  | .rankedFollowingUrt => run (T.world (protoV {}) (n + 7)) Src.rankedUrtHandler
      [T.rankedServer, requestOf m (feedMessageOf "RankedFollowingFeedQuery" a.query none)]
  | .debugRankedFollowing => run (T.world (protoV {}) (n + 7)) Src.debugRankedHandler
      [T.rankedServer, requestOf m (feedMessageOf "DebugRankedFollowingFeedQuery" a.query (some a.overrides))]
  | .followingUrt => run (T.world (protoV {}) (n + 7)) Src.followingUrtHandler
      [T.followingServer, requestOf m (feedMessageOf "FollowingFeedQuery" a.query none)]
  | .debugFollowing => run (T.world (protoV {}) (n + 7)) Src.debugFollowingHandler
      [T.followingServer, requestOf m (feedMessageOf "DebugFollowingFeedQuery" a.query (some a.overrides))]
  | .phoenixScores => run (T.world (protoV {}) (n + 7)) Src.phoenixScoresHandler [T.phoenixServer, requestOf m (phoenixMessage a.query a.candidateIds)]
  | .debugPhoenixScores => run (T.world (phoenixMessage none []) (n + 7)) Src.debugPhoenixScoresHandler
      [T.phoenixServer, requestOf m (debugPhoenixMessage (if a.scoresQuery then some (a.query, a.candidateIds) else none) a.overrides)]

/-- **What each method changes in the query of `build`** before a pipeline gets it. `s` is the context from the metadata. -/
def adapt (e : Endpoint) (s : Entry.StratoContext) (p : Entry.ProtoQuery) (seeds : List Nat) (q : Query X) : Query X :=
  match e with
  | .scoredPosts | .forYou => q
  | .debugScoredPosts => debugScored q
  | .debugForYou => { q with returnBackboneScores := true }
  | .forYouUrt => T.S.adjustUrt s p q
  | .debugForYouUrt => T.S.adjustUrt s p { q with returnBackboneScores := true }
  | .rankedFollowingUrt | .followingUrt => T.followingChange s p q
  | .debugRankedFollowing | .debugFollowing => debugFollowing q
  | .phoenixScores | .debugPhoenixScores => seeded seeds q

/-! ## After the call of the pipeline -/

/-- `get_for_you_feed` after `execute_stages`. -/
def afterStages (r : Answer X) : M (Event X K) Empty (Feed X) :=
  observed Services.summaryCall _root_.id T.base.summary >>= fun s => T.S.finished (r, s.map T.base.finishTrace)

/-- `execute` of the other pipelines after `execute_stages`. The trace is collected and dropped. -/
def afterFound (r : Found X) : M (Event X K) Empty (Found X × Option X) :=
  observed Services.summaryCall _root_.id T.base.summary >>= fun s => pure (r, s.map T.base.finishTrace)

/-- A timeline for a feed, as bytes in a message. -/
def timelineOf (name : String) (c : Call X) (g : History X K → X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  observed c _root_.id g >>= fun t => pure ((T.bytesOf t).map (urtMessageOf name))

def forYouTimeline (q : Query X) (f : Feed X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  T.timelineOf "ForYouFeedUrtResponse" (Services.timelineCall (T.S.timelineArgs q f)) (T.base.timeline (T.S.timelineArgs q f))
def rankedTimeline (q : Query X) (items : List X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  T.timelineOf "RankedFollowingFeedUrtResponse" (Services.timelineCall (rankedArgs q items)) (T.base.timeline (rankedArgs q items))
def followingTimeline (q : Query X) (r : List X × X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  T.timelineOf "FollowingFeedUrtResponse" (chronologicalCall (followingArgs q r)) (T.chronological (followingArgs q r))

/-- The message for a test user. No pipeline is asked. The URT methods still make a timeline, of nothing. -/
def empty (e : Endpoint) (q : Query X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  match e with
  | .scoredPosts => pure (.ok (postsMessage ⟨[], none, { query := T.blank }, none, true⟩))
  | .debugScoredPosts => pure (.ok (T.debugPostsMessage ⟨[], none, { query := T.blank }, none, true⟩))
  | .forYou | .debugForYou => pure (.ok (feedMessage ⟨[], none⟩))
  | .forYouUrt | .debugForYouUrt => T.forYouTimeline q ⟨[], none⟩
  | .rankedFollowingUrt => T.rankedTimeline q []
  | .debugRankedFollowing => pure (.ok (rankedMessage []))
  | .followingUrt => T.followingTimeline q ([], T.noPage)
  | .debugFollowing => pure (.ok (followingMessage ([], T.noPage)))
  | .phoenixScores => pure (.ok (scoresMessage ⟨[], { query := T.blank }⟩))
  | .debugPhoenixScores => pure (.ok (T.debugScoresMessage ⟨[], { query := T.blank }⟩))

/-- `PipelineOutput` of an answer. -/
def postsFrom (r : Found X × Option X) : Scored X :=
  { posts := T.posts r.1.whole r.1.selected
    carousel := (r.1.carousel.filter (!·.isEmpty)).map (T.posts r.1.whole)
    result := r.1
    trace := (r.2.filter fun _ => r.1.query.isUnderTheHoodRequest).map T.base.wireTrace }

/-- What happens once the pipeline has the query: the pipeline itself, then the rest of the method. -/
def answered (e : Endpoint) (q : Query X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  match e with
  | .scoredPosts => T.stages .phoenix q >>= T.afterFound >>= fun r => pure (.ok (postsMessage (T.postsFrom r)))
  | .debugScoredPosts => T.stages .phoenix q >>= T.afterFound >>= fun r => pure (.ok (T.debugPostsMessage (T.postsFrom r)))
  | .forYou | .debugForYou => T.base.stages q >>= T.afterStages >>= fun f => pure (.ok (feedMessage f))
  | .forYouUrt | .debugForYouUrt => T.base.stages q >>= T.afterStages >>= T.forYouTimeline q
  | .rankedFollowingUrt => T.stages .rankedFollowing q >>= T.afterFound >>= fun r => T.rankedTimeline q r.1.selected
  | .debugRankedFollowing => T.stages .rankedFollowing q >>= T.afterFound >>= fun r => pure (.ok (rankedMessage r.1.selected))
  | .followingUrt => T.stages .following q >>= T.afterFound >>= fun r => T.followingTimeline q (r.1.selected, r.1.page.getD T.noPage)
  | .debugFollowing => T.stages .following q >>= T.afterFound >>= fun r => pure (.ok (followingMessage (r.1.selected, r.1.page.getD T.noPage)))
  | .phoenixScores => T.stages .scores q >>= T.afterFound >>= fun r => pure (.ok (scoresMessage ⟨T.scores r.1.selected, r.1⟩))
  | .debugPhoenixScores => T.stages .scores q >>= T.afterFound >>= fun r => pure (.ok (T.debugScoresMessage ⟨T.scores r.1.selected, r.1⟩))

/-- What a method does with its final query. -/
def deliver (e : Endpoint) (q : Query X) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  if q.userId ∈ Entry.testUsers then T.empty e q else received (pipeOf e) q (T.answered e q)

/-- The response of a method: a message with the trace header, or a status. -/
def respond (e : Endpoint) (m : X) (r : Except Entry.Status (V X)) : V X := replyOf (T.base.traceHeader (T.ids m e.debug)) _root_.id r

/-- A method, from the request to the response. -/
def serve (e : Endpoint) (m : X) (a : Ask) : M (Event X K) Empty (Except Entry.Status (V X)) :=
  match asked e a with
  | none => pure (.error (.invalidArgument "query must be specified"))
  | some p => onward (T.S.built p (overridesOf e a) e.requestType) fun q => T.deliver e (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q)

/-! ## The text does that -/

theorem gives_message {α : Type} (h : X) (f : α → V X) (m : M (Event X K) Empty (Except Entry.Status α)) :
    gives (replyOf h f) m = gives (replyOf h _root_.id) (m >>= fun r => pure (r.map f)) := by
  simp only [gives, bind_assoc, pure_bind]
  exact step_congr rfl fun r => by cases r <;> rfl

theorem onward_message {α β : Type} (f : α → β) (b : M (Event X K) Empty (Except Entry.Status (Query X)))
    (next : Query X → M (Event X K) Empty (Except Entry.Status α)) :
    onward b next >>= (fun r => pure (r.map f)) = onward b fun q => next q >>= fun r => pure (r.map f) := by
  simp only [onward, bind_assoc]
  exact step_congr rfl fun r => by cases r <;> simp only [pure_bind, Except.map]

/-- One method: its text gives `next` on the query of `build`, and `next` is `deliver`. -/
theorem from_source {α : Type} {e : Endpoint} {m : X} {a : Ask} {p : Entry.ProtoQuery} {f : α → V X} {run_ : M (Event X K) Empty (V X × List (V X))}
    {next : Query X → M (Event X K) Empty (Except Entry.Status α)} (asks : asked e a = some p)
    (source : run_ = gives (replyOf (T.base.traceHeader (T.ids m e.debug)) f) (onward (T.S.built p (overridesOf e a) e.requestType) next))
    (does : ∀ q, next q >>= (fun r => pure (r.map f)) = T.deliver e (T.adapt e (T.base.stratoOf m) p (seedsOf e a) q)) :
    run_ = gives (T.respond e m) (T.serve e m a) := by
  rw [source, gives_message, onward_message]
  simp only [serve, asks, does]
  rfl

theorem traced_eq (p : Pipe) (q : Query X) : T.traced p q = received p q (T.stages p q >>= T.afterFound) := by
  rw [received_bind]; rfl

theorem feed_eq (q : Query X) : T.S.feed q = if q.userId ∈ Entry.testUsers then pure ⟨[], none⟩ else received .forYou q (T.base.stages q >>= T.afterStages) := by
  rw [received_bind]
  by_cases u : q.userId ∈ Entry.testUsers
  · simp only [Services.feed, u, ite_true]
  · simp only [Services.feed, u, ite_false, Services.traced, bind_assoc, pure_bind]
    rfl

/-- Close `next = deliver`: for a test user, and for any other. -/
macro "delivers" q:term "with" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (unfold deliver
   by_cases u : Query.userId $q ∈ Entry.testUsers
   · simp only [u, ite_true, fine, empty, bind_assoc, pure_bind, Except.map, $ls,*]; try rfl
   · simp only [u, ite_false, fine, answered, pipeOf, executed, received_bind, traced_eq, feed_eq, bind_assoc, pure_bind, Except.map, $ls,*]; try rfl))

theorem map_bytes (name : String) (c : Call X) (g : History X K → X) :
    (observed c _root_.id g >>= fun t => pure (T.bytesOf t)) >>= (fun r => pure (r.map (urtMessageOf name))) = T.timelineOf name c g := by
  simp only [bind_assoc, pure_bind]; rfl

section
variable (q : Query X)

theorem posts_deliver : fine (T.postsOf q) >>= (fun r => pure (r.map postsMessage)) = T.deliver .scoredPosts q := by delivers q with [postsOf]
theorem debug_posts_deliver : fine (T.postsOf q) >>= (fun r => pure (r.map T.debugPostsMessage)) = T.deliver .debugScoredPosts q := by
  delivers q with [postsOf]
theorem scores_deliver : fine (T.scored q) >>= (fun r => pure (r.map scoresMessage)) = T.deliver .phoenixScores q := by delivers q with [scored]
theorem debug_scores_deliver : fine (T.scored q) >>= (fun r => pure (r.map T.debugScoresMessage)) = T.deliver .debugPhoenixScores q := by
  delivers q with [scored]
theorem ranked_deliver : fine (T.ranked q) >>= (fun r => pure (r.map rankedMessage)) = T.deliver .debugRankedFollowing q := by delivers q with [ranked]
theorem following_deliver : fine (T.following q) >>= (fun r => pure (r.map followingMessage)) = T.deliver .debugFollowing q := by
  delivers q with [following]

theorem ranked_urt_deliver : T.rankedUrt q >>= (fun r => pure (r.map (urtMessageOf "RankedFollowingFeedUrtResponse"))) = T.deliver .rankedFollowingUrt q := by
  delivers q with [rankedUrt, ranked, rankedTimeline, timelineOf]
theorem following_urt_deliver : T.followingUrt q >>= (fun r => pure (r.map (urtMessageOf "FollowingFeedUrtResponse"))) = T.deliver .followingUrt q := by
  delivers q with [followingUrt, following, followingTimeline, timelineOf]

theorem feed_deliver : fine (T.S.feed q) >>= (fun r => pure (r.map feedMessage)) = T.deliver .forYou q := by delivers q with [feed_eq]
theorem feed_urt_deliver : T.S.feedUrt q >>= (fun r => pure (r.map urtMessage)) = T.deliver .forYouUrt q := by
  delivers q with [Services.feedUrt, feed_eq, forYouTimeline, timelineOf]
end

/-! The four methods of `ServerProof` in this form. -/

section
variable (S : Services X K) (m : X) (p : Entry.ProtoQuery) (os : List (String × String))

theorem serve_onward : S.serve (some p) = onward (S.built p [] .forYou) fun q => fine (S.feed q) :=
  step_congr rfl fun r => by cases r <;> rfl
theorem serve_debug_onward : S.serveDebug (some p) os = onward (S.built p os .forYou) fun q => fine (S.feed { q with returnBackboneScores := true }) :=
  step_congr rfl fun r => by cases r <;> rfl
theorem serve_urt_onward : S.serveUrt m (some p) = onward (S.built p [] .forYou) fun q => S.feedUrt (S.adjustUrt (S.stratoOf m) p q) :=
  step_congr rfl fun r => by cases r <;> rfl
theorem serve_urt_debug_onward : S.serveUrtDebug m (some p) os =
    onward (S.built p os .forYou) fun q => S.feedUrt (S.adjustUrt (S.stratoOf m) p { q with returnBackboneScores := true }) :=
  step_congr rfl fun r => by cases r <;> rfl
end

/-- **The text of every method.** It is `serve`. -/
theorem handle_source (n : Nat) (e : Endpoint) (m : X) (a : Ask) : T.handle n e m a = gives (T.respond e m) (T.serve e m a) := by
  have refused {b : Ask} {r : M (Event X K) Empty (V X × List (V X))} (no : asked e b = none)
      (h : r = pure (.err (statusV (.invalidArgument "query must be specified")), [])) : r = gives (T.respond e m) (T.serve e m b) := by
    rw [h]; simp only [serve, no]; rfl
  obtain ⟨query, os, ids, given⟩ := a
  cases e with
  | scoredPosts => exact T.from_source rfl (T.scored_posts_source _ n m _) fun q => T.posts_deliver q
  | debugScoredPosts => exact T.from_source rfl (T.debug_scored_posts_source n m query os) fun q => T.debug_posts_deliver (debugScored q)
  | phoenixScores => exact T.from_source rfl (T.phoenix_scores_source _ n m query ids) fun q => T.scores_deliver (seeded ids q)
  | debugPhoenixScores =>
    cases given with
    | true => exact T.from_source rfl (T.debug_phoenix_scores_source n m (some (query, ids)) os) fun q => T.debug_scores_deliver (seeded ids q)
    | false => exact T.from_source rfl (T.debug_phoenix_scores_source n m none os) fun q => T.debug_scores_deliver (seeded [] q)
  | rankedFollowingUrt =>
    cases query with
    | none => exact refused rfl (T.ranked_urt_handler_missing _ n m)
    | some p => exact T.from_source rfl (T.ranked_urt_handler_source _ n m p) fun q => T.ranked_urt_deliver _
  | followingUrt =>
    cases query with
    | none => exact refused rfl (T.following_urt_handler_missing _ n m)
    | some p => exact T.from_source rfl (T.following_urt_handler_source _ n m p) fun q => T.following_urt_deliver _
  | debugRankedFollowing =>
    cases query with
    | none => exact refused rfl (T.debug_ranked_missing _ n m os)
    | some p => exact T.from_source rfl (T.debug_ranked_source _ n m p os) fun q => T.ranked_deliver _
  | debugFollowing =>
    cases query with
    | none => exact refused rfl (T.debug_following_missing _ n m os)
    | some p => exact T.from_source rfl (T.debug_following_source _ n m p os) fun q => T.following_deliver _
  | forYou =>
    cases query with
    | none => exact refused rfl (T.S.serve_source n m none)
    | some p => exact T.from_source rfl ((T.S.serve_source n m (some p)).trans (congrArg (gives _) (serve_onward T.S p))) fun q => T.feed_deliver q
  | debugForYou =>
    cases query with
    | none => exact refused rfl (T.S.serve_debug_source n m none os)
    | some p =>
      exact T.from_source rfl ((T.S.serve_debug_source n m (some p) os).trans (congrArg (gives _) (serve_debug_onward T.S p os)))
        fun q => T.feed_deliver _
  | forYouUrt =>
    cases query with
    | none => exact refused rfl (T.S.serve_urt_source n m none)
    | some p => exact T.from_source rfl ((T.S.serve_urt_source n m (some p)).trans (congrArg (gives _) (serve_urt_onward T.S m p))) fun q => T.feed_urt_deliver _
  | debugForYouUrt =>
    cases query with
    | none => exact refused rfl (T.S.serve_urt_debug_source n m none os)
    | some p =>
      exact T.from_source rfl
        ((T.S.serve_urt_debug_source n m (some p) os).trans (congrArg (gives _) (serve_urt_debug_onward T.S m p os))) fun q => T.feed_urt_deliver _

end Servers
end HandlerProof
