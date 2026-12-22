import ServerProof.Urt

/-! The gRPC methods `get_for_you_feed_urt` and `get_debug_for_you_feed_urt`, run from their text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

def urtMessage (b : X) : V X := .struct "ForYouFeedUrtResponse" [("urt", bytesV b)]

namespace Services
variable (S : Services X K)

/-- `strato_context::parse(..).unwrap_or_default()`. -/
def stratoOf (m : X) : Entry.StratoContext := (S.strato m).getD {}

/-- The query after the cursor of the request. One that does not decode, or that is of another kind, changes nothing. -/
def withCursor (text : String) (q : Query X) : Query X :=
  if text = "" then q else
  match S.cursor text with
  | some (some c) => { q with
      isBottomRequest := c.cursorType == some .bottom
      isTopRequest := c.cursorType == some .top
      cursor := some c }
  | _ => q

/-- What the URT methods set before the cursor. -/
def urtFields (s : Entry.StratoContext) (p : Entry.ProtoQuery) (q : Query X) : Query X :=
  { q with
    requestContext := p.requestContext
    isPolling := s.isPolling || p.isPolling
    mobileDeviceId := s.mobileDeviceId
    mobileDeviceAdId := s.adId }

/-- What the URT methods change between `build` and the feed. -/
def adjustUrt (s : Entry.StratoContext) (p : Entry.ProtoQuery) (q : Query X) : Query X := S.withCursor p.cursor (urtFields s p q)

/-- `get_for_you_feed_urt`, from the request to the response. -/
def serveUrt (m : X) (p : Option Entry.ProtoQuery) : M (Event X K) Empty (Except Entry.Status X) :=
  S.admitted p [] >>= fun
    | .ok q => S.feedUrt (S.adjustUrt (S.stratoOf m) (p.getD {}) q)
    | .error s => pure (.error s)

/-- `get_debug_for_you_feed_urt`. -/
def serveUrtDebug (m : X) (p : Option Entry.ProtoQuery) (os : List (String × String)) : M (Event X K) Empty (Except Entry.Status X) :=
  S.admitted p os >>= fun
    | .ok q => S.feedUrt (S.adjustUrt (S.stratoOf m) (p.getD {}) { q with returnBackboneScores := true })
    | .error s => pure (.error s)

/-! ## The cursor -/

def serveUrtBody : Rs := match Src.forYouUrtHandler with | .fn _ _ _ (.blk b) => b | _ => .nil
def serveUrtParams : Rs := match Src.forYouUrtHandler with | .fn _ ps _ _ => ps | _ => .nil
def debugUrtBody : Rs := match Src.debugForYouUrtHandler with | .fn _ _ _ (.blk b) => b | _ => .nil
def debugUrtParams : Rs := match Src.debugForYouUrtHandler with | .fn _ ps _ _ => ps | _ => .nil

/-- The assignments of a cursor, on the fields of the query. -/
theorem cursor_fields (q : Query X) (c : Entry.Cursor) (b t : Bool) : ∃ fs f1 f2 f3, queryV q = .struct "ScoredPostsQuery" fs ∧
    replace "is_bottom_request" (.bool b) fs = .some f1 ∧ replace "is_top_request" (.bool t) f1 = .some f2 ∧
    replace "cursor" (.some (enc c)) f2 = .some f3 ∧
    queryV { q with isBottomRequest := b, isTopRequest := t, cursor := some c } = .struct "ScoredPostsQuery" f3 :=
  ⟨q.fields, { q with isBottomRequest := b }.fields, { q with isBottomRequest := b, isTopRequest := t }.fields,
    { q with isBottomRequest := b, isTopRequest := t, cursor := some c }.fields, by computes, by computes, by computes, by computes, by computes⟩

section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X))

/-- The statement that reads the cursor, in both methods. -/
theorem cursor_step (text : String) (q : Query X) (span : V X) (rest : Env X)
    (h : lookup "cursor_str" rest = .some (.str text)) (f1 : lookup "cursor_utils::decode_ordered_cursor" rest = .none)
    (f2 : lookup "tracing::warn!" rest = .none) :
    seq (S.world n) deep (front 1 (back 13 serveUrtBody)) (("root_span", span) :: ("query", queryV q) :: rest) =
      pure (.unit, ("root_span", span) :: ("query", queryV (S.withCursor text q)) :: rest) := by
  by_cases e : text = ""
  · runs [front, back, serveUrtBody, Src.forYouUrtHandler, h, e, pureCall, withCursor, beq_self_eq_true]
  have e' : (text == "") = false := by simpa using e
  rcases c : S.cursor text with _ | _ | ⟨i, id_, t, g⟩
  · runs [front, back, serveUrtBody, Src.forYouUrtHandler, h, f1, f2, e, e', c, pureCall, withCursor, replyV]
  · runs [front, back, serveUrtBody, Src.forYouUrtHandler, h, f1, f2, e, e', c, pureCall, withCursor, replyV]
  · obtain ⟨fs, a1, a2, a3, h0, h1, h2, h3, h4⟩ := cursor_fields q ⟨i, id_, t, g⟩ (t == some .bottom) (t == some .top)
    have cv : (enc (⟨i, id_, t, g⟩ : Entry.Cursor) : V X) = .struct "UrtOrderedCursor" [("initial_sort_index", .int i), ("id", enc id_),
      ("cursor_type", enc t), ("gap_boundary_id", enc g)] := rfl
    rw [show S.withCursor text q = { q with isBottomRequest := t == some .bottom, isTopRequest := t == some .top, cursor := some ⟨i, id_, t, g⟩ } by
      simp only [withCursor, e, ite_false, c], h4, h0]
    rw [cv] at h3
    have bottom : eqV (enc t : V X) (.some (.tag "CursorType::BOTTOM")) = .some (t == some .bottom) := by
      rcases t with _ | _ | _ | _ | _ <;> rfl
    have top : eqV (enc t : V X) (.some (.tag "CursorType::TOP")) = .some (t == some .top) := by
      rcases t with _ | _ | _ | _ | _ <;> rfl
    runs [front, back, serveUrtBody, Src.forYouUrtHandler, h, f1, f2, e', c, pureCall, replyV, cv, bottom, top, h1, h2, h3]

end

/-- **`get_for_you_feed_urt`**, from its text. -/
theorem serve_urt_source (n : Nat) (m : X) (p : Option Entry.ProtoQuery) :
    run (S.world (n + 6)) Src.forYouUrtHandler [S.server, requestV m p none] =
      gives (replyOf (S.traceHeader (S.traceInfo m)) urtMessage) (S.serveUrt m p) := by
  have text : ∃ m r, Src.forYouUrtHandler = .fn m serveUrtParams r (.blk serveUrtBody) := ⟨_, _, rfl⟩
  have ps : params serveUrtParams [S.server, requestV m p none] = .some [("self", S.server), ("request", requestV m p none)] := by computes
  have no : mutParams serveUrtParams = [] := by computes
  obtain ⟨_, _, text⟩ := text
  rw [text]
  simp only [run, ps, no, show evalN (S.world (n + 6)) 2 = eval (S.world (n + 6)) (evalN (S.world (n + 6)) 1) from rfl, eval]
  generalize evalN (S.world (n + 6)) 1 = deep
  let b3 := (S.traceInfo m)
  have strato : seq (S.world (n + 6)) deep (front 1 serveUrtBody) [("self", S.server), ("request", requestV m p none)] =
      pure (.unit, [("strato_ctx", stratoV (S.stratoOf m)), ("self", S.server), ("request", requestV m p none)]) := by
    cases e : S.strato m <;>
      runs [front, serveUrtBody, Src.forYouUrtHandler, requestV, e, pureCall, stratoOf, Services.default, Option.getD_some, Option.getD_none]
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), strato, pure_bind, seq_split _ _ 6 _ _ (by decide) (by decide) (by decide)]
  generalize hs : S.stratoOf m = s
  cases p with
  | none =>
    have start : seq (S.world (n + 6)) deep (front 6 (back 1 serveUrtBody)) [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m none none)] =
        exit (.err (statusV (.invalidArgument "query must be specified")), ("feed_query", .struct "ForYouFeedQuery" [("query", .none)]) ::
          ("b3_info", .ext b3) :: [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m none none)]) := by computes
    simp only
    rw [start]
    runs [serveUrt, admitted, gives, replyOf]
  | some p =>
    let base_ : Env X := ("cursor_str", .str p.cursor) :: ("proto_query", protoV p) :: ("feed_query", .struct "ForYouFeedQuery" [("query", .some (protoV p))]) ::
          ("b3_info", .ext b3) :: [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m (some p) none)]
    let env : Env X := ("is_polling", .bool (s.isPolling || p.isPolling)) :: ("request_context", .str p.requestContext) :: base_
    have start : seq (S.world (n + 6)) deep (front 6 (back 1 serveUrtBody)) [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m (some p) none)] =
        pure (.unit, env) := by
      obtain ⟨_, i, _⟩ := s
      cases i <;> computes
    have build := await_try (S.world (n + 6)) deep "ctx" (awaited (back 7 serveUrtBody)) env S.builder "build"
      [.ext b3, protoV p, enc ([] : List (String × String)), .str "for_you_feed_urt", enc Entry.RequestType.forYou] (by computes) (by computes) (by decide)
      (builtV b3) (S.built p [] .forYou) ((S.reach_text (n + 5) S.builder "build" _ Src.build rfl).trans (S.build_source (n + 2) b3 p [] _ .forYou))
    have t1 : front 1 (back 7 serveUrtBody) = .cons (.letS (.var "ctx") .nil (.tryE (.field (awaited (back 7 serveUrtBody)) "await")) .nil) .nil := by computes
    simp only
    rw [start, pure_bind, show back 6 (back 1 serveUrtBody) = back 7 serveUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, build]
    simp only [serveUrt, hs, admitted, bind_assoc, catching_lift, lift_self, gives, Option.getD_some]
    refine step_congr rfl fun r => ?_
    cases r with
    | error s => runs [builtV, replyOf]
    | ok q =>
      let q0 : Query X := q
      let q' := S.adjustUrt s p q0
      let env' (q : Query X) (q1 : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV q1) :: ("b3_info", .ext b3) :: ("ctx", contextV b3 q) :: env
      have open_ : seq (S.world (n + 6)) deep (front 5 (back 8 serveUrtBody)) (("ctx", contextV b3 q) :: env) = pure (.unit, env' q (urtFields s p q0)) := by
        computes
      have cursor : seq (S.world (n + 6)) deep (front 1 (back 13 serveUrtBody)) (env' q (urtFields s p q0)) = pure (.unit, env' q q') := by
        rw [show front 1 (back 13 serveUrtBody) = front 1 (back 13 serveUrtBody) by decide]
        exact S.cursor_step (n + 6) deep p.cursor _ _ _ (by computes) (by computes) (by computes)
      have feed := await_try (S.world (n + 6)) deep "urt" (awaited (back 14 serveUrtBody)) (env' q q') S.server "get_for_you_feed_urt" [queryV q']
        (by computes) (by computes) (by decide) _ (S.feedUrt q') ((S.reach_text (n + 5) S.server "get_for_you_feed_urt" _ Src.getForYouFeedUrt rfl).trans
          (S.feed_urt_source n q'))
      have t2 : front 1 (back 14 serveUrtBody) = .cons (.letS (.var "urt") .nil (.tryE (.field (awaited (back 14 serveUrtBody)) "await")) .nil) .nil := by computes
      have finish (b : X) : seq (S.world (n + 6)) deep (back 15 serveUrtBody) (("urt", bytesV b) :: env' q q') =
          pure (.ok (respondV (S.traceHeader b3) (urtMessage b)), ("response", respondV (S.traceHeader b3) (urtMessage b)) :: ("urt", bytesV b) :: env' q q') := by
        computes
      simp only [builtV, pure_bind]
      rw [show back 1 (back 7 serveUrtBody) = back 8 serveUrtBody by decide, seq_split _ _ 5 _ _ (by decide) (by decide) (by decide), open_, pure_bind,
        show back 5 (back 8 serveUrtBody) = back 13 serveUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), cursor, pure_bind,
        show back 1 (back 13 serveUrtBody) = back 14 serveUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t2, feed]
      simp only [bind_assoc, catching_lift, lift_self]
      refine step_congr rfl fun r => ?_
      cases r with
      | error s => runs [urtV, replyOf]
      | ok b =>
        simp only [urtV, pure_bind, show back 1 (back 14 serveUrtBody) = back 15 serveUrtBody by decide, finish, catching_pure, List.mapM_nil, orStuck_some,
          Option.pure_def, replyOf]
        rfl

/-- **`get_debug_for_you_feed_urt`**, from its text. -/
theorem serve_urt_debug_source (n : Nat) (m : X) (p : Option Entry.ProtoQuery) (os : List (String × String)) :
    run (S.world (n + 6)) Src.debugForYouUrtHandler [S.server, requestV m p (some os)] =
      gives (replyOf (S.traceHeader (S.forceSample (S.traceInfo m))) urtMessage) (S.serveUrtDebug m p os) := by
  have text : ∃ m r, Src.debugForYouUrtHandler = .fn m debugUrtParams r (.blk debugUrtBody) := ⟨_, _, rfl⟩
  have ps : params debugUrtParams [S.server, requestV m p (some os)] = .some [("self", S.server), ("request", requestV m p (some os))] := by computes
  have no : mutParams debugUrtParams = [] := by computes
  obtain ⟨_, _, text⟩ := text
  rw [text]
  simp only [run, ps, no, show evalN (S.world (n + 6)) 2 = eval (S.world (n + 6)) (evalN (S.world (n + 6)) 1) from rfl, eval]
  generalize evalN (S.world (n + 6)) 1 = deep
  let b3 := (S.forceSample (S.traceInfo m))
  have strato : seq (S.world (n + 6)) deep (front 1 debugUrtBody) [("self", S.server), ("request", requestV m p (some os))] =
      pure (.unit, [("strato_ctx", stratoV (S.stratoOf m)), ("self", S.server), ("request", requestV m p (some os))]) := by
    cases e : S.strato m <;>
      runs [front, debugUrtBody, Src.debugForYouUrtHandler, requestV, e, pureCall, stratoOf, Services.default, Option.getD_some, Option.getD_none]
  rw [seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), strato, pure_bind, seq_split _ _ 8 _ _ (by decide) (by decide) (by decide)]
  generalize hs : S.stratoOf m = s
  cases p with
  | none =>
    have start : seq (S.world (n + 6)) deep (front 8 (back 1 debugUrtBody)) [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m none (some os))] =
        exit (.err (statusV (.invalidArgument "query must be specified")), ("fs_overrides", enc os) :: ("debug_query", .struct "ForYouFeedQuery" [("query", .none), ("feature_switch_overrides", enc os)]) ::
          ("b3_info", .ext b3) :: [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m none (some os))]) := by computes
    simp only
    rw [start]
    runs [serveUrtDebug, admitted, gives, replyOf]
  | some p =>
    let base_ : Env X := ("cursor_str", .str p.cursor) :: ("proto_query", protoV p) :: ("fs_overrides", enc os) :: ("debug_query", .struct "ForYouFeedQuery" [("query", .some (protoV p)), ("feature_switch_overrides", enc os)]) ::
          ("b3_info", .ext b3) :: [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m (some p) (some os))]
    let env : Env X := ("is_polling", .bool (s.isPolling || p.isPolling)) :: ("request_context", .str p.requestContext) :: base_
    have start : seq (S.world (n + 6)) deep (front 8 (back 1 debugUrtBody)) [("strato_ctx", stratoV s), ("self", S.server), ("request", requestV m (some p) (some os))] =
        pure (.unit, env) := by
      obtain ⟨_, i, _⟩ := s
      cases i <;> computes
    have build := await_try (S.world (n + 6)) deep "ctx" (awaited (back 9 debugUrtBody)) env S.builder "build"
      [.ext b3, protoV p, enc (os : List (String × String)), .str "debug_for_you_feed_urt", enc Entry.RequestType.forYou] (by computes) (by computes) (by decide)
      (builtV b3) (S.built p os .forYou) ((S.reach_text (n + 5) S.builder "build" _ Src.build rfl).trans (S.build_source (n + 2) b3 p os _ .forYou))
    have t1 : front 1 (back 9 debugUrtBody) = .cons (.letS (.var "ctx") .nil (.tryE (.field (awaited (back 9 debugUrtBody)) "await")) .nil) .nil := by computes
    simp only
    rw [start, pure_bind, show back 8 (back 1 debugUrtBody) = back 9 debugUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, build]
    simp only [serveUrtDebug, hs, admitted, bind_assoc, catching_lift, lift_self, gives, Option.getD_some]
    refine step_congr rfl fun r => ?_
    cases r with
    | error s => runs [builtV, replyOf]
    | ok q =>
      let q0 : Query X := { q with returnBackboneScores := true }
      let q' := S.adjustUrt s p q0
      let env' (q : Query X) (q1 : Query X) : Env X := ("root_span", .handle "root_span") :: ("query", queryV q1) :: ("b3_info", .ext b3) :: ("ctx", contextV b3 q) :: env
      have open_ : seq (S.world (n + 6)) deep (front 6 (back 10 debugUrtBody)) (("ctx", contextV b3 q) :: env) = pure (.unit, env' q (urtFields s p q0)) := by
        computes
      have cursor : seq (S.world (n + 6)) deep (front 1 (back 16 debugUrtBody)) (env' q (urtFields s p q0)) = pure (.unit, env' q q') := by
        rw [show front 1 (back 16 debugUrtBody) = front 1 (back 13 serveUrtBody) by decide]
        exact S.cursor_step (n + 6) deep p.cursor _ _ _ (by computes) (by computes) (by computes)
      have feed := await_try (S.world (n + 6)) deep "urt" (awaited (back 17 debugUrtBody)) (env' q q') S.server "get_for_you_feed_urt" [queryV q']
        (by computes) (by computes) (by decide) _ (S.feedUrt q') ((S.reach_text (n + 5) S.server "get_for_you_feed_urt" _ Src.getForYouFeedUrt rfl).trans
          (S.feed_urt_source n q'))
      have t2 : front 1 (back 17 debugUrtBody) = .cons (.letS (.var "urt") .nil (.tryE (.field (awaited (back 17 debugUrtBody)) "await")) .nil) .nil := by computes
      have finish (b : X) : seq (S.world (n + 6)) deep (back 18 debugUrtBody) (("urt", bytesV b) :: env' q q') =
          pure (.ok (respondV (S.traceHeader b3) (urtMessage b)), ("response", respondV (S.traceHeader b3) (urtMessage b)) :: ("urt", bytesV b) :: env' q q') := by
        computes
      simp only [builtV, pure_bind]
      rw [show back 1 (back 9 debugUrtBody) = back 10 debugUrtBody by decide, seq_split _ _ 6 _ _ (by decide) (by decide) (by decide), open_, pure_bind,
        show back 6 (back 10 debugUrtBody) = back 16 debugUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), cursor, pure_bind,
        show back 1 (back 16 debugUrtBody) = back 17 debugUrtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t2, feed]
      simp only [bind_assoc, catching_lift, lift_self]
      refine step_congr rfl fun r => ?_
      cases r with
      | error s => runs [urtV, replyOf]
      | ok b =>
        simp only [urtV, pure_bind, show back 1 (back 17 debugUrtBody) = back 18 debugUrtBody by decide, finish, catching_pure, List.mapM_nil, orStuck_some,
          Option.pure_def, replyOf]
        rfl

end Services
end ServerProof
