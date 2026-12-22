import HandlerProof.Frames

/-! The methods of the other servers that hand the query to a pipeline, run from their text. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

/-- The query as a struct whose fields are only looked up. -/
structure Read (q : Query X) (fs : List (String × V X)) : Prop where
  eq : queryV q = .struct "ScoredPostsQuery" fs
  user : lookup "user_id" fs = .some (.nat q.userId)
  params : lookup "params" fs = .some (.ext q.params.x)
  hood : lookup "is_under_the_hood_request" fs = .some (.bool q.isUnderTheHoodRequest)
  request : lookup "request_id" fs = .some (.nat q.requestId)
  carousel : lookup "video_carousel" fs = .some q.hidden.videoCarousel
  page : lookup "following_pagination_meta" fs = .some q.hidden.followingPaginationMeta
  infos : lookup "served_post_score_infos" fs = .some q.hidden.servedPostScoreInfos

theorem read (q : Query X) : ∃ fs, Read q fs :=
  ⟨q.fields, by computes, by computes, by computes, by computes, by computes, by computes, by computes, by computes⟩

theorem test_any (id : Nat) : [V.nat 123, V.nat 234].any (isNat (X := X) id) = Decidable.decide (id ∈ Entry.testUsers) := by
  simp only [Entry.testUsers, List.any_cons, List.any_nil, isNat, Bool.or_false, List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or]
  congr 1 <;> exact (Bool.beq_comm ..)

/-- `RankedFollowingFeedOutput`. -/
def rankedV (items : List X) : V X := .struct "RankedFollowingFeedOutput" [("items", extsV items)]
/-- `FollowingFeedOutput`. -/
def followingV (r : List X × X) : V X := .struct "FollowingFeedOutput" [("items", extsV r.1), ("pagination_meta", .ext r.2)]

/-- `PhoenixScoresOutput`. -/
structure Scores (X : Type) where
  scores : List X
  result : Found X
def scoresV (r : Scores X) : V X := .struct "PhoenixScoresOutput" [("scores", extsV r.scores), ("pipeline_result", foundV r.result)]

/-- `PipelineOutput` of the scored posts. -/
structure Scored (X : Type) where
  posts : List X
  carousel : Option (List X)
  result : Found X
  trace : Option X
  /-- The text writes the last two fields in another order for a test user. The order has no meaning. -/
  test : Bool := false

def carouselV : Option (List X) → V X
  | some vs => .some (.struct "VideoCarouselModule" [("videos", extsV vs)])
  | none => .none

def scoredV (r : Scored X) : V X := .struct "PipelineOutput" (("scored_posts", extsV r.posts) :: ("video_carousel", carouselV r.carousel) ::
  if r.test then [("pipeline_result", foundV r.result), ("pipeline_trace", traceV r.trace)]
  else [("pipeline_trace", traceV r.trace), ("pipeline_result", foundV r.result)])

namespace Servers
variable (T : Servers X K)

/-- `get_ranked_following_feed`. -/
def ranked (q : Query X) : M (Event X K) Empty (List X) :=
  if q.userId ∈ Entry.testUsers then pure [] else T.executed .rankedFollowing q >>= fun r => pure r.selected

/-- `get_following_feed`. -/
def following (q : Query X) : M (Event X K) Empty (List X × X) :=
  if q.userId ∈ Entry.testUsers then pure ([], T.noPage) else T.executed .following q >>= fun r => pure (r.selected, r.page.getD T.noPage)

/-- `PhoenixScoresServer::run_pipeline`. -/
def scored (q : Query X) : M (Event X K) Empty (Scores X) :=
  if q.userId ∈ Entry.testUsers then pure ⟨[], { query := T.blank }⟩
  else T.executed .scores q >>= fun r => pure ⟨T.scores r.selected, r⟩

/-- `ScoredPostsServer::run_pipeline`. -/
def postsOf (q : Query X) : M (Event X K) Empty (Scored X) :=
  if q.userId ∈ Entry.testUsers then pure ⟨[], none, { query := T.blank }, none, true⟩
  else T.traced .phoenix q >>= fun r => pure
    { posts := T.posts r.1.whole r.1.selected
      carousel := (r.1.carousel.filter (!·.isEmpty)).map (T.posts r.1.whole)
      result := r.1
      trace := (r.2.filter fun _ => r.1.query.isUnderTheHoodRequest).map T.base.wireTrace }

variable (d : V X)

/-- **`get_ranked_following_feed`**, from its text. -/
theorem ranked_source (n : Nat) (q : Query X) :
    run (T.world d (n + 5)) Src.getRankedFeed [T.rankedServer, queryV q] = gives (fun r => .ok (rankedV r)) (T.ranked q) := by
  have call := T.execute_reach (p := .rankedFollowing) rfl n q
  obtain ⟨fs, h⟩ := read q
  rw [h.eq] at call ⊢
  simp only [Pipe.name] at call
  by_cases e : q.userId ∈ Entry.testUsers
  · runs [Src.getRankedFeed, h.user, test_users, test_any, worldOf, pureCall, future, e, gives, ranked]; rfl
  runs [Src.getRankedFeed, rankedServer, h.user, test_users, test_any, worldOf, pureCall, future, pipeNamed, Services.pureCall, Services.remote, e,
    show T.reach (n + 5) _ = _ from call, gives, ranked, foundV, rankedV]

/-- **`get_following_feed`**, from its text. -/
theorem following_source (n : Nat) (q : Query X) :
    run (T.world d (n + 5)) Src.getFollowingFeed [T.followingServer, queryV q] = gives (fun r => .ok (followingV r)) (T.following q) := by
  have call := T.execute_reach (p := .following) rfl n q
  obtain ⟨fs, h⟩ := read q
  rw [h.eq] at call ⊢
  simp only [Pipe.name] at call
  by_cases e : q.userId ∈ Entry.testUsers
  · runs [Src.getFollowingFeed, h.user, test_users, test_any, worldOf, pureCall, future, e, gives, following]; rfl
  runs [Src.getFollowingFeed, followingServer, h.user, test_users, test_any, worldOf, pureCall, future, pipeNamed, Services.pureCall, Services.remote, e,
    show T.reach (n + 5) _ = _ from call, gives, following, foundV, followingV]
  refine step_congr rfl fun r => ?_
  obtain ⟨gs, g⟩ := read r.whole
  have page := g.page
  rcases r with ⟨_, _, _, _, _, _ | p⟩ <;>
    (simp only [Found.whole, Option.map_none, Option.map_some, cellV] at page
     runs [g.eq, page, worldOf, pureCall, future, Services.pureCall, default, Option.getD_none, Option.getD_some])

/-- **`PhoenixScoresServer::run_pipeline`**, from its text. -/
theorem scores_source (n : Nat) (q : Query X) :
    run (T.world d (n + 5)) Src.runPhoenixScores [T.phoenixServer, queryV q] = gives (fun r => .ok (scoresV r)) (T.scored q) := by
  have call := T.execute_reach (p := .scores) rfl n q
  obtain ⟨fs, h⟩ := read q
  rw [h.eq] at call ⊢
  simp only [Pipe.name] at call
  by_cases e : q.userId ∈ Entry.testUsers
  · runs [Src.runPhoenixScores, h.user, test_users, test_any, worldOf, pureCall, future, e, gives, scored]; rfl
  runs [Src.runPhoenixScores, phoenixServer, h.user, test_users, test_any, worldOf, pureCall, future, pipeNamed, Services.pureCall, Services.remote, e,
    show T.reach (n + 5) _ = _ from call, gives, scored]
  refine step_congr rfl fun r => ?_
  runs [foundV, worldOf, pureCall, future, asExts_enc, Function.comp_apply, scoresV]

end Servers
end HandlerProof
