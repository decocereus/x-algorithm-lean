import HandlerProof.Facts
import HandlerProof.Edited
import ServerPath

/-!
One set of servers that the kernel can run. Behind the For You methods is the parsed runner of `ServerPath.lean`, and behind
the others a pipeline that answers, hangs or panics.
-/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
open Entry (Endpoint)

section
variable {X K : Type}

/-! ## The assumption about the pipelines can be met -/

/-- An event of the runner is never the reception of a query by a pipeline of a server. -/
theorem receptions_stage (t : List (StageProof.Event (Query X) (FeedItem X) K)) : receptions (X := X) (t.map .stage) = [] := by
  induction t with
  | nil => rfl
  | cons a t ih => simpa only [receptions, List.map_cons, List.filterMap_cons, reception] using ih

/-- **The parsed runner records no reception**, whatever its components do. -/
theorem runner_quiet (L : History X K → StageProof.Leaves (Query X) (FeedItem X) K) (F : History X K → StageProof.Fetches (Query X) (FeedItem X) K)
    (H : History X K → RunnerProof.Crew (Query X) (FeedItem X) K) (q : Query X) : Quiet (onRunner L F H q) := by
  intro h
  unfold onRunner
  split <;> first | exact receptions_stage _ | rfl

/-- **`Servers.Inner` holds for the parsed runner with any `Delivery` pipelines** behind For You, and for others that are quiet and total. -/
theorem around_inner (S : Services X (Part' X)) (pipe : History X (Part' X) → ServerProof.Pipe X)
    {unstable : List (Nat × HydrationProof.Val (Query X) (FeedItem X)) → List (Nat × HydrationProof.Val (Query X) (FeedItem X))}
    (sorts : HydrationProof.SortsByKey unstable) (T : Servers X (Part' X)) (base : T.base.stages = (around S pipe unstable).stages)
    (other : ∀ p q, Quiet (T.stages p q) ∧ Services.Total (T.stages p q)) : T.Inner where
  forYou q := by
    rw [base]
    refine ⟨runner_quiet _ _ _ q, fun h => ?_⟩
    obtain ⟨t, e⟩ := around_runs S pipe sorts q h
    rw [e]
    intro c; cases c
  other := other

/-! ## A method as a text on arguments -/

/-- The text of each method. -/
def textOf : Endpoint → Rs
  | .scoredPosts => Src.scoredPostsHandler
  | .debugScoredPosts => Src.debugScoredPostsHandler
  | .forYou => ServerProof.Src.forYouHandler
  | .forYouUrt => ServerProof.Src.forYouUrtHandler
  | .debugForYou => ServerProof.Src.debugForYouHandler
  | .debugForYouUrt => ServerProof.Src.debugForYouUrtHandler
  | .rankedFollowingUrt => Src.rankedUrtHandler
  | .debugRankedFollowing => Src.debugRankedHandler
  | .followingUrt => Src.followingUrtHandler
  | .debugFollowing => Src.debugFollowingHandler
  | .phoenixScores => Src.phoenixScoresHandler
  | .debugPhoenixScores => Src.debugPhoenixScoresHandler

/-- The server and the request that it gets. -/
def Servers.argsOf (T : Servers X K) (e : Endpoint) (m : X) (a : Ask) : List (V X) :=
  match e with
  | .scoredPosts => [T.scoredServer, requestOf m (protoV (a.query.getD {}))]
  | .debugScoredPosts => [T.scoredServer, requestOf m (feedMessageOf "DebugScoredPostsQuery" a.query (some a.overrides))]
  | .forYou | .forYouUrt => [T.S.server, requestV m a.query none]
  | .debugForYou | .debugForYouUrt => [T.S.server, requestV m a.query (some a.overrides)]
  | .rankedFollowingUrt => [T.rankedServer, requestOf m (feedMessageOf "RankedFollowingFeedQuery" a.query none)]
  | .debugRankedFollowing => [T.rankedServer, requestOf m (feedMessageOf "DebugRankedFollowingFeedQuery" a.query (some a.overrides))]
  | .followingUrt => [T.followingServer, requestOf m (feedMessageOf "FollowingFeedQuery" a.query none)]
  | .debugFollowing => [T.followingServer, requestOf m (feedMessageOf "DebugFollowingFeedQuery" a.query (some a.overrides))]
  | .phoenixScores => [T.phoenixServer, requestOf m (phoenixMessage a.query a.candidateIds)]
  | .debugPhoenixScores => [T.phoenixServer, requestOf m (debugPhoenixMessage (if a.scoresQuery then some (a.query, a.candidateIds) else none) a.overrides)]

/-- The world of each method. -/
def Servers.worldFor (T : Servers X K) (e : Endpoint) : World X (Event X K) :=
  match e with
  | .forYou | .debugForYou => T.S.world 5
  | .forYouUrt | .debugForYouUrt => T.S.world 6
  | .debugPhoenixScores => T.world (phoenixMessage none []) 7
  | _ => T.world (protoV {}) 7

theorem Servers.handle_text (T : Servers X K) (e : Endpoint) (m : X) (a : Ask) :
    T.handle 0 e m a = run (T.worldFor e) (textOf e) (T.argsOf e m a) := by cases e <;> rfl

end

namespace Example
open ServerProof.Example (K services)

/-- What a pipeline does with a query. -/
inductive Does
  | answers | hangs | panics
  deriving DecidableEq, Repr

structure Setting where
  /-- What the profile service does. -/
  viewer : Remote (Option Entry.ViewerData) := .returns 10 false (some {})
  /-- `ViewerData::default()`. It is not published, so the theorems below run with two of them. -/
  fallback : Entry.ViewerData := {}
  does : Does := .answers

def servers (s : Setting := {}) : Servers Nat K where
  base := { services { viewer := s.viewer } with
    viewerDefault := s.fallback
    stages := match s.does with | .answers => (services {}).stages | .hangs => fun _ => never | .panics => fun _ => panic }
  stages _ q := match s.does with | .answers => pure { selected := [1, 2, 3], query := q } | .hangs => never | .panics => panic
  blank := (services {}).queryAt {} [] .scoredPosts {} none []
  pageLogging _ := true
  noPage := 0
  posts _ xs := xs.map (· + 10)
  scores xs := xs.map (· + 20)
  debugJson _ := "json"
  chronological _ _ := 6

theorem runner_stages : (services {}).stages = (around (services {}) (fun _ => ServerProof.Example.pipeline) RunnerComposition.sortKeys).stages := rfl

theorem never_inner {X K α : Type} : Quiet (never : M (Event X K) Empty α) ∧ Services.Total (never : M (Event X K) Empty α) :=
  ⟨.never, fun _ e => Out.noConfusion rfl rfl rfl (heq_of_eq e)⟩
theorem panic_inner {X K α : Type} : Quiet (panic : M (Event X K) Empty α) ∧ Services.Total (panic : M (Event X K) Empty α) :=
  ⟨.panic, fun _ e => Out.noConfusion rfl rfl rfl (heq_of_eq e)⟩

/-- The assumption of `received_query` holds in every setting. -/
theorem servers_inner (s : Setting) : (servers s).Inner := by
  obtain ⟨v, f, d⟩ := s
  cases d with
  | answers =>
    have base : (servers ⟨v, f, .answers⟩).base.stages = (services {}).stages := by simp only [servers]
    exact around_inner _ _ RunnerComposition.sortKeys_sorts _ (base.trans runner_stages) fun _ _ => ⟨.pure _, fun _ e => by cases e⟩
  | hangs => exact ⟨fun _ => never_inner, fun _ _ => never_inner⟩
  | panics => exact ⟨fun _ => panic_inner, fun _ _ => panic_inner⟩

/-! ## Reading an outcome -/

inductive End
  | answered | refused | panicked | silent | stuck
  deriving DecidableEq, Repr

/-- What a pipeline received: which one, and the fields that the methods treat differently. `overrides` counts the overrides that
reached the switches, because each adds 1 in `services`. -/
structure Got where
  pipe : Pipe
  inNetwork : Bool := false
  scores : Bool := false
  debug : Bool := false
  seeds : List Nat := []
  overrides : Nat := 0
  user : Nat := 5
  deriving DecidableEq, Repr

def gotOf : Pipe × Query Nat → Got := fun (p, q) =>
  ⟨p, q.inNetworkOnly, q.returnBackboneScores, q.isDebugRequest, q.seedCandidatePostIds, q.params.x, q.userId⟩

def got (o : Out (Event Nat K) Empty (V Nat × List (V Nat))) : End × List Got :=
  (match o with | .ok (.ok _, _) _ => .answered | .ok _ _ => .refused | .panic _ => .panicked | .never _ => .silent | .stuck => .stuck,
   (receptions (eventsOf o)).map gotOf)

/-- A request to a method, as it is or with another text. -/
def request (s : Setting) (e : Endpoint) (a : Ask) (f : Rs := textOf e) : End × List Got :=
  got (run ((servers s).worldFor e) f ((servers s).argsOf e 1 a) [])

/-- The kernel need not run the text of a method: `request_eq` says what it does. -/
theorem request_path (s : Setting) (e : Endpoint) (a : Ask) : request s e a = got ((servers s).path e 1 a []) := by
  rw [request, ← Servers.handle_text, Servers.request_eq]

/-- What the pipelines receive, from `Servers.sent`. -/
theorem request_sent (s : Setting) (e : Endpoint) (a : Ask) :
    (request s e a).2 = (((servers s).sent e 1 a []).map fun q => gotOf (pipeOf e, q)).toList := by
  show (receptions (eventsOf (run ((servers s).worldFor e) (textOf e) ((servers s).argsOf e 1 a) []))).map gotOf = _
  rw [← Servers.handle_text, Servers.received_query _ (servers_inner s)]
  cases (servers s).sent e 1 a [] <;> rfl

def endpoints : List Endpoint := [.scoredPosts, .debugScoredPosts, .forYou, .forYouUrt, .debugForYou, .debugForYouUrt, .rankedFollowingUrt,
  .debugRankedFollowing, .followingUrt, .debugFollowing, .phoenixScores, .debugPhoenixScores]

theorem endpoints_all (e : Endpoint) : e ∈ endpoints := by cases e <;> decide

/-- Viewer 5 with two posts to score and one override. -/
def five : Ask := { query := some { viewerId := 5 }, candidateIds := [7, 8], overrides := [("a", "b")] }

/-! ## A pipeline inside a pipeline -/

/-- Behind For You is a pipeline that changes its query and gives it to the parsed `ScoredPostsServer::run_pipeline`, as `ScoredPostsSource` does
in the release. The change is made up: it adds post 9. -/
def nesting : Servers Nat K := { servers with base := { (servers {}).base with
  stages := fun q => run ((servers {}).world (protoV {}) 4) Src.runScoredPosts [(servers {}).scoredServer, queryV { q with seedCandidatePostIds := [9] }] >>=
    fun _ => (servers {}).base.stages q } }

theorem received_ends {X K α : Type} (p : HandlerProof.Pipe) (q : Query X) {m : M (Event X K) Empty α} (ends : Services.Total m) :
    Services.Total (Servers.received p q m) := by
  intro h c
  have := ends (h ++ [.call (stagesCall p q)])
  simp only [Servers.received, record] at c
  cases k : m (h ++ [.call (stagesCall p q)]) <;> rw [k] at c <;> first | exact this k | cases c

theorem posts_ends {X K : Type} (T : Servers X K) (ends : ∀ q, Services.Total (T.stages .phoenix q)) (q : Query X) : Services.Total (T.postsOf q) := by
  unfold Servers.postsOf
  split
  · exact .pure _
  · exact .bind (.bind (received_ends _ _ (ends q)) fun _ => .bind (.observed _ _ _) fun _ => .pure _) fun _ => .pure _

theorem nesting_ends : nesting.Ends where
  forYou q := by
    have inner := posts_ends (servers {}) (fun q => ((servers_inner {}).other .phoenix q).2) { q with seedCandidatePostIds := [9] }
    have rest := ((servers_inner {}).forYou q).2
    simp only [nesting]
    rw [Servers.posts_source (servers {}) (protoV {}) 0]
    generalize (servers {}).base.stages q = m at rest ⊢
    generalize (servers {}).postsOf { q with seedCandidatePostIds := [9] } = k at inner ⊢
    exact .bind (.bind inner fun _ => .pure _) fun _ => rest
  other p q := ((servers_inner {}).other p q).2

end Example
end HandlerProof
