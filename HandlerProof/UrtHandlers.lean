import HandlerProof.Shape

/-! The two URT handlers of the following feeds, run from their text. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

namespace Servers
variable (T : Servers X K)

/-- `RankedFollowingFeedUrtResponse` and `FollowingFeedUrtResponse`. -/
def urtMessageOf (name : String) (b : X) : V X := .struct name [("urt", bytesV b)]

variable (d : V X) (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X))

/-- The statement that reads the cursor. It is the text of the For You handler, here in the world of the other servers. -/
theorem cursor_step (text : String) (q : Query X) (span : V X) (rest : Env X)
    (h : lookup "cursor_str" rest = .some (.str text)) (f1 : lookup "cursor_utils::decode_ordered_cursor" rest = .none)
    (f2 : lookup "tracing::warn!" rest = .none) :
    seq (T.world d n) deep (front 1 (back 13 Services.serveUrtBody)) (("root_span", span) :: ("query", queryV q) :: rest) =
      pure (.unit, ("root_span", span) :: ("query", queryV (T.S.withCursor text q)) :: rest) := by
  by_cases e : text = ""
  · runs [front, back, Services.serveUrtBody, ServerProof.Src.forYouUrtHandler, h, e, worldOf, pureCall, future, Services.pureCall, Services.withCursor,
      beq_self_eq_true]
  have e' : (text == "") = false := by simpa using e
  rcases c : T.base.cursor text with _ | _ | ⟨i, id_, t, g⟩
  · runs [front, back, Services.serveUrtBody, ServerProof.Src.forYouUrtHandler, h, f1, f2, e, e', c, worldOf, pureCall, future, Services.pureCall,
      Services.withCursor, replyV]
  · runs [front, back, Services.serveUrtBody, ServerProof.Src.forYouUrtHandler, h, f1, f2, e, e', c, worldOf, pureCall, future, Services.pureCall,
      Services.withCursor, replyV]
  · obtain ⟨fs, a1, a2, a3, h0, h1, h2, h3, h4⟩ := Services.cursor_fields q ⟨i, id_, t, g⟩ (t == some .bottom) (t == some .top)
    have cv : (enc (⟨i, id_, t, g⟩ : Entry.Cursor) : V X) = .struct "UrtOrderedCursor" [("initial_sort_index", .int i), ("id", enc id_),
      ("cursor_type", enc t), ("gap_boundary_id", enc g)] := rfl
    rw [show T.S.withCursor text q = { q with isBottomRequest := t == some .bottom, isTopRequest := t == some .top, cursor := some ⟨i, id_, t, g⟩ } by
      simp only [Services.withCursor, e, ite_false, c], h4, h0]
    rw [cv] at h3
    have bottom : eqV (enc t : V X) (.some (.tag "CursorType::BOTTOM")) = .some (t == some .bottom) := by
      rcases t with _ | _ | _ | _ | _ <;> rfl
    have top : eqV (enc t : V X) (.some (.tag "CursorType::TOP")) = .some (t == some .top) := by
      rcases t with _ | _ | _ | _ | _ <;> rfl
    runs [front, back, Services.serveUrtBody, ServerProof.Src.forYouUrtHandler, h, f1, f2, e', c, worldOf, pureCall, future, Services.pureCall, replyV, cv,
      bottom, top, h1, h2, h3]

/-- `strato_context::parse(..).unwrap_or_default()`, the first statement of both. -/
theorem strato_step (m : X) (server message : V X) :
    seq (T.world d n) deep (front 1 (bodyOf Src.rankedUrtHandler)) [("self", server), ("request", requestOf m message)] =
      pure (.unit, [("strato_ctx", stratoV (T.base.stratoOf m)), ("self", server), ("request", requestOf m message)]) := by
  cases e : T.base.strato m <;>
    runs [front, bodyOf, Src.rankedUrtHandler, requestOf, e, worldOf, pureCall, future, Services.pureCall, Services.stratoOf, default, Services.default,
      Option.getD_some, Option.getD_none]

theorem ranked_urt_called (q : Query X) : T.reach (n + 7) ⟨T.rankedServer, "get_ranked_following_feed_urt", [queryV q]⟩ =
    gives (resultV bytesV) (T.rankedUrt q) :=
  ((T.reach_text (n + 6) T.rankedServer "get_ranked_following_feed_urt" [queryV q] Src.getRankedFeedUrt rfl).trans (T.ranked_urt_source (protoV {}) n q)).trans
    (congrArg (gives · _) (funext fun r => by cases r <;> rfl))

theorem following_urt_called (q : Query X) : T.reach (n + 7) ⟨T.followingServer, "get_following_feed_urt", [queryV q]⟩ =
    gives (resultV bytesV) (T.followingUrt q) :=
  ((T.reach_text (n + 6) T.followingServer "get_following_feed_urt" [queryV q] Src.getFollowingFeedUrt rfl).trans
    (T.following_urt_source (protoV {}) n q)).trans (congrArg (gives · _) (funext fun r => by cases r <;> rfl))

/-- **`get_ranked_following_feed_urt`** of the gRPC service, from its text. -/
theorem ranked_urt_handler_source (m : X) (p : Entry.ProtoQuery) :
    run (T.world d (n + 7)) Src.rankedUrtHandler [T.rankedServer, requestOf m (feedMessageOf "RankedFollowingFeedQuery" (some p) none)] =
      gives (replyOf (T.base.traceHeader (T.ids m false)) (urtMessageOf "RankedFollowingFeedUrtResponse"))
        (onward (T.S.built p [] .rankedFollowing) fun q => T.rankedUrt (T.followingChange (T.base.stratoOf m) p q)) := by
  let message : V X := feedMessageOf "RankedFollowingFeedQuery" (some p) none
  let env0 : Env X := [("self", T.rankedServer), ("request", requestOf m message)]
  let env1 (s : Entry.StratoContext) : Env X := ("strato_ctx", stratoV s) :: env0
  let env (s : Entry.StratoContext) : Env X := ("is_polling", .bool (s.isPolling || p.isPolling)) :: ("request_context", .str p.requestContext) ::
    ("cursor_str", .str p.cursor) :: ("proto_query", protoV p) :: ("feed_query", message) :: ("b3_info", .ext (T.ids m false)) :: env1 s
  let env' (s : Entry.StratoContext) (change : Query X → Query X) (q : Query X) : Env X := ("root_span", .handle "root_span") ::
    ("query", queryV (change q)) :: ("b3_info", .ext (T.ids m false)) :: ("ctx", contextV (T.ids m false) q) :: env s
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 7)) 1 = deep
  have strato : seq (T.world d (n + 7)) deep (front 1 (bodyOf Src.rankedUrtHandler)) env0 = pure (.unit, env1 (T.base.stratoOf m)) := by
    exact T.strato_step d (n + 7) deep m _ _
  generalize T.base.stratoOf m = s at strato ⊢
  have rest : seq (T.world d (n + 7)) deep (front 6 (back 1 (bodyOf Src.rankedUrtHandler))) (env1 s) = pure (.unit, env s) := by
    obtain ⟨_, i, _⟩ := s
    cases i <;> computes
  let fields (q : Query X) : Query X := Services.urtFields s p { q with inNetworkOnly := true }
  have opens (q : Query X) : seq (T.world d (n + 7)) deep (front 6 (back 8 (bodyOf Src.rankedUrtHandler))) (("ctx", contextV (T.ids m false) q) :: env s) =
      pure (.unit, env' s fields q) := by computes
  have cursor (q : Query X) : seq (T.world d (n + 7)) deep (front 1 (back 14 (bodyOf Src.rankedUrtHandler))) (env' s fields q) =
      pure (.unit, env' s (T.followingChange s p) q) := by
    rw [show front 1 (back 14 (bodyOf Src.rankedUrtHandler)) = front 1 (back 13 Services.serveUrtBody) by decide]
    exact T.cursor_step d (n + 7) deep p.cursor _ _ _ (by computes) (by computes) (by computes)
  exact handler_shape (T.world d (n + 7)) deep (bodyOf Src.rankedUrtHandler) 7 7 env0 (env s) (env' s (T.followingChange s p)) "urt" (T.ids m false) _
    T.rankedServer "get_ranked_following_feed_urt" (builder := T.S.builder)
    (as := [.ext (T.ids m false), protoV p, enc ([] : List (String × String)), .str "ranked_following_feed_urt", enc Entry.RequestType.rankedFollowing])
    (next := T.rankedUrt) (change := T.followingChange s p) (fun _ => []) (by decide) (by decide) (by decide)
    (by
      have split := seq_split (T.world d (n + 7)) deep 1 (front 7 (bodyOf Src.rankedUrtHandler)) env0 (by decide) (by decide) (by decide)
      rw [show front 1 (front 7 (bodyOf Src.rankedUrtHandler)) = front 1 (bodyOf Src.rankedUrtHandler) by decide, strato, pure_bind,
        show back 1 (front 7 (bodyOf Src.rankedUrtHandler)) = front 6 (back 1 (bodyOf Src.rankedUrtHandler)) by decide] at split
      exact split.trans rest)
    (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m false) p [] _ .rankedFollowing)
    (fun q => by
      have split := seq_split (T.world d (n + 7)) deep 6 (front 7 (back 8 (bodyOf Src.rankedUrtHandler))) (("ctx", contextV (T.ids m false) q) :: env s)
        (by decide) (by decide) (by decide)
      rw [show front 6 (front 7 (back 8 (bodyOf Src.rankedUrtHandler))) = front 6 (back 8 (bodyOf Src.rankedUrtHandler)) by decide, opens, pure_bind,
        show back 6 (front 7 (back 8 (bodyOf Src.rankedUrtHandler))) = front 1 (back 14 (bodyOf Src.rankedUrtHandler)) by decide] at split
      exact split.trans (cursor q))
    (by computes) (fun q => by computes) (by decide) (fun q => by computes) (T.ranked_urt_called n) (fun q v => by computes)

/-- Without a query it is refused before any call. -/
theorem ranked_urt_handler_missing (m : X) :
    run (T.world d (n + 7)) Src.rankedUrtHandler [T.rankedServer, requestOf m (feedMessageOf "RankedFollowingFeedQuery" none none)] =
      pure (.err (statusV (.invalidArgument "query must be specified")), []) := by
  let env0 : Env X := [("self", T.rankedServer), ("request", requestOf m (feedMessageOf "RankedFollowingFeedQuery" none none))]
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 7)) 1 = deep
  have start (s : Entry.StratoContext) : seq (T.world d (n + 7)) deep (front 3 (back 1 (bodyOf Src.rankedUrtHandler))) (("strato_ctx", stratoV s) :: env0) =
      exit (.err (statusV (.invalidArgument "query must be specified")), ("feed_query", feedMessageOf "RankedFollowingFeedQuery" none none) ::
        ("b3_info", .ext (T.ids m false)) :: ("strato_ctx", stratoV s) :: env0) := by computes
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), T.strato_step d (n + 7) deep m _ _,
    pure_bind, seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), start, exit_bind, catching_exit, pure_bind]

/-- **`get_following_feed_urt`** of the gRPC service, from its text. -/
theorem following_urt_handler_source (m : X) (p : Entry.ProtoQuery) :
    run (T.world d (n + 7)) Src.followingUrtHandler [T.followingServer, requestOf m (feedMessageOf "FollowingFeedQuery" (some p) none)] =
      gives (replyOf (T.base.traceHeader (T.ids m false)) (urtMessageOf "FollowingFeedUrtResponse"))
        (onward (T.S.built p [] .following) fun q => T.followingUrt (T.followingChange (T.base.stratoOf m) p q)) := by
  let message : V X := feedMessageOf "FollowingFeedQuery" (some p) none
  let env0 : Env X := [("self", T.followingServer), ("request", requestOf m message)]
  let env1 (s : Entry.StratoContext) : Env X := ("strato_ctx", stratoV s) :: env0
  let env (s : Entry.StratoContext) : Env X := ("is_polling", .bool (s.isPolling || p.isPolling)) :: ("request_context", .str p.requestContext) ::
    ("cursor_str", .str p.cursor) :: ("proto_query", protoV p) :: ("feed_query", message) :: ("b3_info", .ext (T.ids m false)) :: env1 s
  let env' (s : Entry.StratoContext) (change : Query X → Query X) (q : Query X) : Env X := ("root_span", .handle "root_span") ::
    ("query", queryV (change q)) :: ("b3_info", .ext (T.ids m false)) :: ("ctx", contextV (T.ids m false) q) :: env s
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 7)) 1 = deep
  have strato : seq (T.world d (n + 7)) deep (front 1 (bodyOf Src.followingUrtHandler)) env0 = pure (.unit, env1 (T.base.stratoOf m)) := by
    rw [show front 1 (bodyOf Src.followingUrtHandler) = front 1 (bodyOf Src.rankedUrtHandler) by decide]
    exact T.strato_step d (n + 7) deep m _ _
  generalize T.base.stratoOf m = s at strato ⊢
  have rest : seq (T.world d (n + 7)) deep (front 6 (back 1 (bodyOf Src.followingUrtHandler))) (env1 s) = pure (.unit, env s) := by
    obtain ⟨_, i, _⟩ := s
    cases i <;> computes
  let fields (q : Query X) : Query X := Services.urtFields s p { q with inNetworkOnly := true }
  have opens (q : Query X) : seq (T.world d (n + 7)) deep (front 6 (back 8 (bodyOf Src.followingUrtHandler))) (("ctx", contextV (T.ids m false) q) :: env s) =
      pure (.unit, env' s fields q) := by computes
  have cursor (q : Query X) : seq (T.world d (n + 7)) deep (front 1 (back 14 (bodyOf Src.followingUrtHandler))) (env' s fields q) =
      pure (.unit, env' s (T.followingChange s p) q) := by
    rw [show front 1 (back 14 (bodyOf Src.followingUrtHandler)) = front 1 (back 13 Services.serveUrtBody) by decide]
    exact T.cursor_step d (n + 7) deep p.cursor _ _ _ (by computes) (by computes) (by computes)
  exact handler_shape (T.world d (n + 7)) deep (bodyOf Src.followingUrtHandler) 7 7 env0 (env s) (env' s (T.followingChange s p)) "urt" (T.ids m false) _
    T.followingServer "get_following_feed_urt" (builder := T.S.builder)
    (as := [.ext (T.ids m false), protoV p, enc ([] : List (String × String)), .str "following_feed_urt", enc Entry.RequestType.following])
    (next := T.followingUrt) (change := T.followingChange s p) (fun _ => []) (by decide) (by decide) (by decide)
    (by
      have split := seq_split (T.world d (n + 7)) deep 1 (front 7 (bodyOf Src.followingUrtHandler)) env0 (by decide) (by decide) (by decide)
      rw [show front 1 (front 7 (bodyOf Src.followingUrtHandler)) = front 1 (bodyOf Src.followingUrtHandler) by decide, strato, pure_bind,
        show back 1 (front 7 (bodyOf Src.followingUrtHandler)) = front 6 (back 1 (bodyOf Src.followingUrtHandler)) by decide] at split
      exact split.trans rest)
    (by computes) (by computes) (by computes) (T.reach_build (n + 3) (T.ids m false) p [] _ .following)
    (fun q => by
      have split := seq_split (T.world d (n + 7)) deep 6 (front 7 (back 8 (bodyOf Src.followingUrtHandler))) (("ctx", contextV (T.ids m false) q) :: env s)
        (by decide) (by decide) (by decide)
      rw [show front 6 (front 7 (back 8 (bodyOf Src.followingUrtHandler))) = front 6 (back 8 (bodyOf Src.followingUrtHandler)) by decide, opens, pure_bind,
        show back 6 (front 7 (back 8 (bodyOf Src.followingUrtHandler))) = front 1 (back 14 (bodyOf Src.followingUrtHandler)) by decide] at split
      exact split.trans (cursor q))
    (by computes) (fun q => by computes) (by decide) (fun q => by computes) (T.following_urt_called n) (fun q v => by computes)

/-- Without a query it is refused before any call. -/
theorem following_urt_handler_missing (m : X) :
    run (T.world d (n + 7)) Src.followingUrtHandler [T.followingServer, requestOf m (feedMessageOf "FollowingFeedQuery" none none)] =
      pure (.err (statusV (.invalidArgument "query must be specified")), []) := by
  let env0 : Env X := [("self", T.followingServer), ("request", requestOf m (feedMessageOf "FollowingFeedQuery" none none))]
  rw [run_body _ _ _ env0 ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 7)) 1 = deep
  have start (s : Entry.StratoContext) : seq (T.world d (n + 7)) deep (front 3 (back 1 (bodyOf Src.followingUrtHandler))) (("strato_ctx", stratoV s) :: env0) =
      exit (.err (statusV (.invalidArgument "query must be specified")), ("feed_query", feedMessageOf "FollowingFeedQuery" none none) ::
        ("b3_info", .ext (T.ids m false)) :: ("strato_ctx", stratoV s) :: env0) := by computes
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), show front 1 (bodyOf Src.followingUrtHandler) = front 1 (bodyOf Src.rankedUrtHandler) by decide, T.strato_step d (n + 7) deep m _ _,
    pure_bind, seq_split _ _ 3 _ _ (by decide) (by decide) (by decide), start, exit_bind, catching_exit, pure_bind]

end Servers
end HandlerProof
