import HandlerProof.Shape

/-! The six handlers of `server.rs` that answer with a feed or with scores, run from their text. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

namespace Servers
variable (T : Servers X K)

/-- `ScoredPostsResponse`. -/
def postsMessage (r : Scored X) : V X := .struct "ScoredPostsResponse" [("scored_posts", extsV r.posts)]
/-- `DebugScoredPostsResponse`. -/
def debugPostsMessage (r : Scored X) : V X := .struct "DebugScoredPostsResponse"
  [("scored_posts", extsV r.posts), ("debug_json", .str (T.debugJson (foundV r.result))), ("pipeline_trace", traceV r.trace)]
/-- `RankedFollowingFeedResponse`. -/
def rankedMessage (items : List X) : V X := .struct "RankedFollowingFeedResponse" [("items", extsV items)]
/-- `FollowingFeedResponse`. -/
def followingMessage (r : List X × X) : V X := .struct "FollowingFeedResponse" [("items", extsV r.1)]
/-- `PhoenixScoresResponse`. -/
def scoresMessage (r : Scores X) : V X := .struct "PhoenixScoresResponse" [("scores", extsV r.scores)]
/-- `DebugPhoenixScoresResponse`. -/
def debugScoresMessage (r : Scores X) : V X := .struct "DebugPhoenixScoresResponse"
  [("scores", extsV r.scores), ("debug_json", .str (T.debugJson (foundV r.result)))]

/-- The method of a server that never gives an error. -/
def fine {α : Type} (m : M (Event X K) Empty α) : M (Event X K) Empty (Except Entry.Status α) := m >>= fun r => pure (.ok r)

variable (d : V X) (n : Nat) (m : X)

theorem posts_called (q : Query X) : T.reach (n + 7) ⟨T.scoredServer, "run_pipeline", [queryV q]⟩ = gives (resultV scoredV) (fine (T.postsOf q)) :=
  ((T.reach_text (n + 6) T.scoredServer "run_pipeline" [queryV q] Src.runScoredPosts rfl).trans (T.posts_source (protoV {}) (n + 2) q)).trans
    (gives_ok _ _ _ fun _ => rfl)

theorem scores_called (q : Query X) : T.reach (n + 7) ⟨T.phoenixServer, "run_pipeline", [queryV q]⟩ = gives (resultV scoresV) (fine (T.scored q)) :=
  ((T.reach_text (n + 6) T.phoenixServer "run_pipeline" [queryV q] Src.runPhoenixScores rfl).trans (T.scores_source (protoV {}) (n + 1) q)).trans
    (gives_ok _ _ _ fun _ => rfl)

theorem ranked_called (q : Query X) : T.reach (n + 7) ⟨T.rankedServer, "get_ranked_following_feed", [queryV q]⟩ =
    gives (resultV rankedV) (fine (T.ranked q)) :=
  ((T.reach_text (n + 6) T.rankedServer "get_ranked_following_feed" [queryV q] Src.getRankedFeed rfl).trans (T.ranked_source (protoV {}) (n + 1) q)).trans
    (gives_ok _ _ _ fun _ => rfl)

theorem following_called (q : Query X) : T.reach (n + 7) ⟨T.followingServer, "get_following_feed", [queryV q]⟩ =
    gives (resultV followingV) (fine (T.following q)) :=
  ((T.reach_text (n + 6) T.followingServer "get_following_feed" [queryV q] Src.getFollowingFeed rfl).trans
    (T.following_source (protoV {}) (n + 1) q)).trans (gives_ok _ _ _ fun _ => rfl)

/-! ## Scored posts -/

/-- **`get_scored_posts`**, from its text. The message is the query itself. -/
theorem scored_posts_source (p : Entry.ProtoQuery) :
    run (T.world d (n + 7)) Src.scoredPostsHandler [T.scoredServer, requestOf m (protoV p)] =
      gives (replyOf (T.base.traceHeader (T.ids m false)) postsMessage) (onward (T.S.built p [] .scoredPosts) fun q => fine (T.postsOf q)) := by
  let env0 : Env X := [("self", T.scoredServer), ("request", requestOf m (protoV p))]
  let env : Env X := ("b3_info", .ext (T.ids m false)) :: env0
  let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV (id q)) :: ("b3_info", .ext (T.ids m false)) ::
    ("ctx", contextV (T.ids m false) q) :: env
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  exact handler_shape (T.world d (n + 7)) _ (bodyOf Src.scoredPostsHandler) 1 1 env0 env env' "output" (T.ids m false) _ T.scoredServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m false), protoV p, enc ([] : List (String × String)), .str "scored_posts", enc Entry.RequestType.scoredPosts]) (next := fun q => fine (T.postsOf q)) (change := id) (fun _ => []) (by decide) (by decide)
    (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m false) p [] _ .scoredPosts) (fun q => by computes) (by computes)
    (fun q => by computes) (by decide) (fun q => by computes) (T.posts_called n) (fun q v => by computes)

/-- **`get_debug_scored_posts`**, from its text. A missing query becomes the default one, which `build` refuses. -/
theorem debug_scored_posts_source (p : Option Entry.ProtoQuery) (os : List (String × String)) :
    run (T.world (protoV {}) (n + 7)) Src.debugScoredPostsHandler [T.scoredServer, requestOf m (feedMessageOf "DebugScoredPostsQuery" p (some os))] =
      gives (replyOf (T.base.traceHeader (T.ids m true)) T.debugPostsMessage)
        (onward (T.S.built (p.getD {}) os .scoredPosts) fun q => fine (T.postsOf (debugScored q))) := by
  cases p with
  | none =>
    let env0 : Env X := [("self", T.scoredServer), ("request", requestOf m (feedMessageOf "DebugScoredPostsQuery" (none) (some os)))]
    let env : Env X := ("proto_query", protoV {}) :: ("fs_overrides", enc os) :: ("debug_query", feedMessageOf "DebugScoredPostsQuery" (none) (some os)) ::
        ("b3_info", .ext (T.ids m true)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV (debugScored q)) :: ("b3_info", .ext (T.ids m true)) ::
      ("ctx", contextV (T.ids m true) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world (protoV {}) (n + 7)) _ (bodyOf Src.debugScoredPostsHandler) 5 3 env0 env env' "output" (T.ids m true) _ T.scoredServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV {}, enc os, .str "debug_scored_posts", enc Entry.RequestType.scoredPosts]) (next := fun q => fine (T.postsOf q)) (change := debugScored) (fun v => [("debug_json", .str (T.debugJson (foundV v.result)))]) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) {} os _ .scoredPosts) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.posts_called n) (fun q v => by
      obtain ⟨_, _, _, _, _ | _⟩ := v <;> computes)
  | some p =>
    let env0 : Env X := [("self", T.scoredServer), ("request", requestOf m (feedMessageOf "DebugScoredPostsQuery" (some p) (some os)))]
    let env : Env X := ("proto_query", protoV p) :: ("fs_overrides", enc os) :: ("debug_query", feedMessageOf "DebugScoredPostsQuery" (some p) (some os)) ::
        ("b3_info", .ext (T.ids m true)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV (debugScored q)) :: ("b3_info", .ext (T.ids m true)) ::
      ("ctx", contextV (T.ids m true) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world (protoV {}) (n + 7)) _ (bodyOf Src.debugScoredPostsHandler) 5 3 env0 env env' "output" (T.ids m true) _ T.scoredServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV p, enc os, .str "debug_scored_posts", enc Entry.RequestType.scoredPosts]) (next := fun q => fine (T.postsOf q)) (change := debugScored) (fun v => [("debug_json", .str (T.debugJson (foundV v.result)))]) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) p os _ .scoredPosts) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.posts_called n) (fun q v => by
      obtain ⟨_, _, _, _, _ | _⟩ := v <;> computes)

/-! ## The debug methods of the two following feeds -/

/-- **`get_debug_ranked_following_feed`**, from its text. -/
theorem debug_ranked_source (p : Entry.ProtoQuery) (os : List (String × String)) :
    run (T.world d (n + 7)) Src.debugRankedHandler [T.rankedServer, requestOf m (feedMessageOf "DebugRankedFollowingFeedQuery" (some p) (some os))] =
      gives (replyOf (T.base.traceHeader (T.ids m true)) rankedMessage) (onward (T.S.built p os .rankedFollowing) fun q => fine (T.ranked (debugFollowing q))) := by
  let env0 : Env X := [("self", T.rankedServer), ("request", requestOf m (feedMessageOf "DebugRankedFollowingFeedQuery" (some p) (some os)))]
  let env : Env X := ("proto_query", protoV p) :: ("fs_overrides", enc os) :: ("debug_query", feedMessageOf "DebugRankedFollowingFeedQuery" (some p) (some os)) ::
      ("b3_info", .ext (T.ids m true)) :: env0
  let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV (debugFollowing q)) :: ("b3_info", .ext (T.ids m true)) ::
    ("ctx", contextV (T.ids m true) q) :: env
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  exact handler_shape (T.world d (n + 7)) _ (bodyOf Src.debugRankedHandler) 5 3 env0 env env' "output" (T.ids m true) _ T.rankedServer "get_ranked_following_feed" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV p, enc os, .str "debug_ranked_following_feed", enc Entry.RequestType.rankedFollowing]) (next := fun q => fine (T.ranked q)) (change := debugFollowing) (fun _ => []) (by decide) (by decide)
    (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) p os _ .rankedFollowing) (fun q => by computes) (by computes)
    (fun q => by computes) (by decide) (fun q => by computes) (T.ranked_called n) (fun q v => by computes)

/-- **`get_debug_following_feed`**, from its text. -/
theorem debug_following_source (p : Entry.ProtoQuery) (os : List (String × String)) :
    run (T.world d (n + 7)) Src.debugFollowingHandler [T.followingServer, requestOf m (feedMessageOf "DebugFollowingFeedQuery" (some p) (some os))] =
      gives (replyOf (T.base.traceHeader (T.ids m true)) followingMessage) (onward (T.S.built p os .following) fun q => fine (T.following (debugFollowing q))) := by
  let env0 : Env X := [("self", T.followingServer), ("request", requestOf m (feedMessageOf "DebugFollowingFeedQuery" (some p) (some os)))]
  let env : Env X := ("proto_query", protoV p) :: ("fs_overrides", enc os) :: ("debug_query", feedMessageOf "DebugFollowingFeedQuery" (some p) (some os)) ::
      ("b3_info", .ext (T.ids m true)) :: env0
  let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV (debugFollowing q)) :: ("b3_info", .ext (T.ids m true)) ::
    ("ctx", contextV (T.ids m true) q) :: env
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  exact handler_shape (T.world d (n + 7)) _ (bodyOf Src.debugFollowingHandler) 5 3 env0 env env' "output" (T.ids m true) _ T.followingServer "get_following_feed" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV p, enc os, .str "debug_following_feed", enc Entry.RequestType.following]) (next := fun q => fine (T.following q)) (change := debugFollowing) (fun _ => []) (by decide) (by decide)
    (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) p os _ .following) (fun q => by computes) (by computes)
    (fun q => by computes) (by decide) (fun q => by computes) (T.following_called n) (fun q v => by computes)

/-- Without a query both are refused before any call. -/
theorem debug_ranked_missing (os : List (String × String)) :
    run (T.world d (n + 7)) Src.debugRankedHandler [T.rankedServer, requestOf m (feedMessageOf "DebugRankedFollowingFeedQuery" none (some os))] =
      pure (.err (statusV (.invalidArgument "query must be specified")), []) := by
  runs [Src.debugRankedHandler, requestOf, feedMessageOf, givenV, worldOf, pureCall, future, Services.pureCall, Services.mutating, statusV]

theorem debug_following_missing (os : List (String × String)) :
    run (T.world d (n + 7)) Src.debugFollowingHandler [T.followingServer, requestOf m (feedMessageOf "DebugFollowingFeedQuery" none (some os))] =
      pure (.err (statusV (.invalidArgument "query must be specified")), []) := by
  runs [Src.debugFollowingHandler, requestOf, feedMessageOf, givenV, worldOf, pureCall, future, Services.pureCall, Services.mutating, statusV]

/-! ## Phoenix scores -/

/-- **`get_phoenix_scores`**, from its text. A missing query becomes the default one. -/
theorem phoenix_scores_source (p : Option Entry.ProtoQuery) (ids : List Nat) :
    run (T.world d (n + 7)) Src.phoenixScoresHandler [T.phoenixServer, requestOf m (phoenixMessage p ids)] =
      gives (replyOf (T.base.traceHeader (T.ids m false)) scoresMessage)
        (onward (T.S.built (p.getD {}) [] .phoenixScores) fun q => fine (T.scored (seeded ids q))) := by
  cases p with
  | none =>
    let env0 : Env X := [("self", T.phoenixServer), ("request", requestOf m (phoenixMessage (none) ids))]
    let env : Env X := ("proto_query", protoV {}) :: ("candidate_tweet_ids", enc ids) :: ("phoenix_scores_query", phoenixMessage (none) ids) ::
        ("b3_info", .ext (T.ids m false)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV ((seeded ids) q)) :: ("b3_info", .ext (T.ids m false)) ::
      ("ctx", contextV (T.ids m false) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world d (n + 7)) _ (bodyOf Src.phoenixScoresHandler) 4 2 env0 env env' "output" (T.ids m false) _ T.phoenixServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m false), protoV {}, enc ([] : List (String × String)), .str "phoenix_scores", enc Entry.RequestType.phoenixScores]) (next := fun q => fine (T.scored q)) (change := (seeded ids)) (fun _ => []) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m false) {} [] _ .phoenixScores) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.scores_called n) (fun q v => by computes)
  | some p =>
    let env0 : Env X := [("self", T.phoenixServer), ("request", requestOf m (phoenixMessage (some p) ids))]
    let env : Env X := ("proto_query", protoV p) :: ("candidate_tweet_ids", enc ids) :: ("phoenix_scores_query", phoenixMessage (some p) ids) ::
        ("b3_info", .ext (T.ids m false)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV ((seeded ids) q)) :: ("b3_info", .ext (T.ids m false)) ::
      ("ctx", contextV (T.ids m false) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world d (n + 7)) _ (bodyOf Src.phoenixScoresHandler) 4 2 env0 env env' "output" (T.ids m false) _ T.phoenixServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m false), protoV p, enc ([] : List (String × String)), .str "phoenix_scores", enc Entry.RequestType.phoenixScores]) (next := fun q => fine (T.scored q)) (change := (seeded ids)) (fun _ => []) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m false) p [] _ .phoenixScores) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.scores_called n) (fun q v => by computes)

/-- What `unwrap_or_default` makes of a missing `PhoenixScoresQuery`. -/
def innerOf (inner : Option (Option Entry.ProtoQuery × List Nat)) : Option Entry.ProtoQuery × List Nat := inner.getD (none, [])

/-- **`get_debug_phoenix_scores`**, from its text. Unlike the other debug methods it sets no debug flag in the query. -/
theorem debug_phoenix_scores_source (inner : Option (Option Entry.ProtoQuery × List Nat)) (os : List (String × String)) :
    run (T.world (phoenixMessage none []) (n + 7)) Src.debugPhoenixScoresHandler [T.phoenixServer, requestOf m (debugPhoenixMessage inner os)] =
      gives (replyOf (T.base.traceHeader (T.ids m true)) T.debugScoresMessage)
        (onward (T.S.built ((innerOf inner).1.getD {}) os .phoenixScores) fun q => fine (T.scored (seeded (innerOf inner).2 q))) := by
  rcases inner with _ | ⟨_ | p, ids⟩
  · let env0 : Env X := [("self", T.phoenixServer), ("request", requestOf m (debugPhoenixMessage (none) os))]
    let env : Env X := ("proto_query", protoV {}) :: ("candidate_tweet_ids", enc ([] : List Nat)) :: ("phoenix_scores_query", phoenixMessage (none) []) ::
        ("fs_overrides", enc os) :: ("debug_query", debugPhoenixMessage (none) os) :: ("b3_info", .ext (T.ids m true)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV ((seeded []) q)) :: ("b3_info", .ext (T.ids m true)) ::
      ("ctx", contextV (T.ids m true) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world (phoenixMessage none []) (n + 7)) _ (bodyOf Src.debugPhoenixScoresHandler) 7 2 env0 env env' "output" (T.ids m true) _ T.phoenixServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV {}, enc os, .str "debug_phoenix_scores", enc Entry.RequestType.phoenixScores]) (next := fun q => fine (T.scored q)) (change := (seeded [])) (fun v => [("debug_json", .str (T.debugJson (foundV v.result)))]) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) {} os _ .phoenixScores) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.scores_called n) (fun q v => by computes)
  · let env0 : Env X := [("self", T.phoenixServer), ("request", requestOf m (debugPhoenixMessage (some (none, ids)) os))]
    let env : Env X := ("proto_query", protoV {}) :: ("candidate_tweet_ids", enc (ids : List Nat)) :: ("phoenix_scores_query", phoenixMessage (none) ids) ::
        ("fs_overrides", enc os) :: ("debug_query", debugPhoenixMessage (some (none, ids)) os) :: ("b3_info", .ext (T.ids m true)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV ((seeded ids) q)) :: ("b3_info", .ext (T.ids m true)) ::
      ("ctx", contextV (T.ids m true) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world (phoenixMessage none []) (n + 7)) _ (bodyOf Src.debugPhoenixScoresHandler) 7 2 env0 env env' "output" (T.ids m true) _ T.phoenixServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV {}, enc os, .str "debug_phoenix_scores", enc Entry.RequestType.phoenixScores]) (next := fun q => fine (T.scored q)) (change := (seeded ids)) (fun v => [("debug_json", .str (T.debugJson (foundV v.result)))]) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) {} os _ .phoenixScores) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.scores_called n) (fun q v => by computes)
  · let env0 : Env X := [("self", T.phoenixServer), ("request", requestOf m (debugPhoenixMessage (some (some p, ids)) os))]
    let env : Env X := ("proto_query", protoV p) :: ("candidate_tweet_ids", enc (ids : List Nat)) :: ("phoenix_scores_query", phoenixMessage (some p) ids) ::
        ("fs_overrides", enc os) :: ("debug_query", debugPhoenixMessage (some (some p, ids)) os) :: ("b3_info", .ext (T.ids m true)) :: env0
    let env' (q : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV ((seeded ids) q)) :: ("b3_info", .ext (T.ids m true)) ::
      ("ctx", contextV (T.ids m true) q) :: env
    rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
    exact handler_shape (T.world (phoenixMessage none []) (n + 7)) _ (bodyOf Src.debugPhoenixScoresHandler) 7 2 env0 env env' "output" (T.ids m true) _ T.phoenixServer "run_pipeline" (builder := T.S.builder)
      (as := [.ext (T.ids m true), protoV p, enc os, .str "debug_phoenix_scores", enc Entry.RequestType.phoenixScores]) (next := fun q => fine (T.scored q)) (change := (seeded ids)) (fun v => [("debug_json", .str (T.debugJson (foundV v.result)))]) (by decide) (by decide)
      (by decide) (by computes) (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m true) p os _ .phoenixScores) (fun q => by computes) (by computes)
      (fun q => by computes) (by decide) (fun q => by computes) (T.scores_called n) (fun q v => by computes)

end Servers
end HandlerProof
