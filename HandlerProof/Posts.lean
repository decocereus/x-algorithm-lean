import HandlerProof.Methods
import HandlerProof.Body

/-! `ScoredPostsServer::run_pipeline`, run from its text. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

/-- `OnceLock::set` is no future. -/
theorem set_now (v : V X) : isAsync v "set" = false := by
  cases v <;> simp (decide := true) [isAsync]

namespace Servers
variable (T : Servers X K)

def postsBody : Rs := bodyOf Src.runScoredPosts

section
variable (d : V X) (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X) (r : Found X) (t : Option X)

def postsCall : Env X := [("self", T.scoredServer), ("query", queryV q)]
def postsEnv : Env X := ("pipeline_trace", traceV t) :: ("pipeline_result", foundV r) :: ("start", .instant) :: T.postsCall q
def madeEnv : Env X := ("scored_posts", extsV (T.posts r.whole r.selected)) :: T.postsEnv q r t
def carouselOf : Option (List X) := (r.carousel.filter (!·.isEmpty)).map (T.posts r.whole)

theorem posts_guard : seq (T.world d n) deep (front 1 postsBody) (T.postsCall q) =
    if q.userId ∈ Entry.testUsers then exit (.ok (scoredV ⟨[], none, { query := T.blank }, none, true⟩), T.postsCall q) else pure (.unit, T.postsCall q) := by
  obtain ⟨fs, h⟩ := read q
  by_cases e : q.userId ∈ Entry.testUsers
  · runs [front, postsBody, bodyOf, Src.runScoredPosts, postsCall, h.eq, h.user, test_users, test_any, worldOf, pureCall, future, Services.pureCall, e]; rfl
  · runs [front, postsBody, bodyOf, Src.runScoredPosts, postsCall, h.eq, h.user, test_users, test_any, worldOf, pureCall, future, Services.pureCall, e]

theorem posts_ask : seq (T.world d (n + 4)) deep (front 3 (back 1 postsBody)) (T.postsCall q) =
    lift (T.traced .phoenix q) >>= fun r => pure (.unit, T.postsEnv q r.1 r.2) := by
  have call := T.traced_reach (p := .phoenix) rfl n q
  obtain ⟨fs, h⟩ := read q
  rw [h.eq] at call
  simp only [Pipe.name] at call
  runs [front, back, postsBody, bodyOf, Src.runScoredPosts, postsCall, h.eq, scoredServer, worldOf, pureCall, future, pipeNamed, Services.remote,
    show T.reach (n + 4) _ = _ from call, gives, tracedV, postsEnv]

theorem posts_make : seq (T.world d n) deep (front 3 (back 4 postsBody)) (T.postsEnv q r t) = pure (.unit, T.madeEnv q r t) := by
  runs [front, back, postsBody, bodyOf, Src.runScoredPosts, postsEnv, postsCall, madeEnv, foundV, worldOf, pureCall, future, asQuery_enc, asExts_enc]

/-- The switch only decides whether statistics go into a cell of the query that came back. -/
theorem posts_infos : seq (T.world d n) deep (front 1 (back 7 postsBody)) (T.madeEnv q r t) = pure (.unit, T.madeEnv q r t) := by
  obtain ⟨fs, h⟩ := read r.whole
  have sync := set_now r.whole.hidden.servedPostScoreInfos
  rw [isAsync.eq_def] at sync
  cases e : T.pageLogging r.whole.params.x <;>
    runs [front, back, postsBody, bodyOf, Src.runScoredPosts, madeEnv, postsEnv, postsCall, foundV, h.eq, h.params, h.infos, worldOf, pureCall, future, e]
  simp only [sync, Bool.false_eq_true, ite_false, pure_bind]
  rfl

theorem posts_carousel : seq (T.world d n) deep (front 1 (back 8 postsBody)) (T.madeEnv q r t) =
    pure (.unit, ("video_carousel", carouselV (T.carouselOf r)) :: T.madeEnv q r t) := by
  obtain ⟨fs, h⟩ := read r.whole
  have whole := asQuery_enc r.whole
  have cell := h.carousel
  rw [h.eq] at whole
  rcases c : r.carousel with _ | vs
  · simp only [Found.whole, c, Option.map_none, cellV] at cell
    runs [front, back, postsBody, bodyOf, Src.runScoredPosts, madeEnv, postsEnv, postsCall, foundV, h.eq, cell, worldOf, pureCall, future, carouselOf, c,
      Option.filter_none, carouselV]
  · simp only [Found.whole, c, Option.map_some, cellV] at cell
    have given := asExts_enc vs
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [extsV, List.map_nil, List.map_cons] at cell given <;>
      runs [front, back, postsBody, bodyOf, Src.runScoredPosts, madeEnv, postsEnv, postsCall, foundV, h.eq, cell, worldOf, pureCall, future,
        Services.pureCall, carouselOf, c, Option.filter_some, carouselV, List.isEmpty_nil, List.isEmpty_cons, whole, given]

theorem posts_finish : seq (T.world d n) deep (back 9 postsBody) (("video_carousel", carouselV (T.carouselOf r)) :: T.madeEnv q r t) =
    pure (.ok (scoredV ⟨T.posts r.whole r.selected, T.carouselOf r, r, (t.filter fun _ => r.query.isUnderTheHoodRequest).map T.base.wireTrace, false⟩),
      ("video_carousel", carouselV (T.carouselOf r)) :: T.madeEnv q r t) := by
  obtain ⟨fs, h⟩ := read r.whole
  have hood : lookup "is_under_the_hood_request" fs = .some (.bool r.query.isUnderTheHoodRequest) := h.hood
  cases t <;> cases e : r.query.isUnderTheHoodRequest <;>
    runs [front, back, postsBody, bodyOf, Src.runScoredPosts, madeEnv, postsEnv, postsCall, foundV, h.eq, hood, e, worldOf, pureCall, future, traceV, scoredV,
      Services.pureCall, Option.filter_some, Option.filter_none]
end

/-- **`ScoredPostsServer::run_pipeline`**, from its text. -/
theorem posts_source (d : V X) (n : Nat) (q : Query X) :
    run (T.world d (n + 4)) Src.runScoredPosts [T.scoredServer, queryV q] = gives (fun r => .ok (scoredV r)) (T.postsOf q) := by
  rw [run_body _ _ _ (T.postsCall q) ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 4)) 1 = deep
  change catching (seq _ deep postsBody _) >>= _ = _
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), posts_guard]
  by_cases e : q.userId ∈ Entry.testUsers
  · simp only [e, ite_true, exit_bind, catching_exit, pure_bind, gives, postsOf]
  simp only [e, ite_false, pure_bind, postsOf, gives, bind_assoc]
  rw [seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), posts_ask]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self]
  refine step_congr rfl fun ⟨r, t⟩ => ?_
  simp only
  rw [show back 3 (back 1 postsBody) = back 4 postsBody by decide, seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), posts_make, pure_bind,
    show back 3 (back 4 postsBody) = back 7 postsBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), posts_infos, pure_bind,
    show back 1 (back 7 postsBody) = back 8 postsBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), posts_carousel, pure_bind,
    show back 1 (back 8 postsBody) = back 9 postsBody by decide, posts_finish]
  rfl

end Servers
end HandlerProof
