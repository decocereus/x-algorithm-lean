import ServerProof.Query
import ServerProof.Feed

/-! The gRPC methods `get_for_you_feed` and `get_debug_for_you_feed`, run from their text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- `tonic::Response` with the trace header. -/
def respondV (header : X) (message : V X) : V X := .struct "Response" [("message", message), ("metadata", .ext header)]

def feedMessage (f : Feed X) : V X := .struct "ForYouFeedResponse" [("items", itemsV f.items), ("pipeline_trace", traceV f.trace)]

/-- What a method returns to tonic. -/
def replyOf {α : Type} (header : X) (message : α → V X) : Except Entry.Status α → V X
  | .ok a => .ok (respondV header (message a))
  | .error s => .err (statusV s)

/-! ## Awaited calls -/

/-- `let p = f(..).await?;` for a call that the text or a service answers. `ok` says what `?` does with the answer. -/
theorem await_try {E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (x : String) (e : Rs) (env : Env X)
    (who : V X) (m : String) (as : List (V X)) (h : eval G deep e env = pure (.fut who m as [], env))
    (r : G.remote ⟨who, m, as⟩ = none) (j : m ≠ "join_all") {α : Type} (g : α → V X) (c : M E Empty α)
    (call : G.call ⟨who, m, as⟩ = gives g c) :
    seq G deep (.cons (.letS (.var x) .nil (.tryE (.field e "await")) .nil) .nil) env =
      lift c >>= fun a => match g a with
        | .some w | .ok w => pure (.unit, (x, w) :: env)
        | .none => exit (.none, env)
        | .err w => exit (.err w, env)
        | _ => stuck := by
  simp only [seq, eval, h, pure_bind, ite_true, await, j, ite_false, awaitCall, r, call, gives, lift_bind, bind_assoc, lift_pure, writeBack,
    orStuck_some]
  refine step_congr rfl fun a => ?_
  cases g a <;> simp only [pure_bind, exit_bind, stuck_bind, orStuck_some, matchPat, bound, List.cons_append, List.nil_append]

/-- The awaited expression of a statement `let p = e.await?;`. -/
def awaited (ss : Rs) : Rs := match ss with | .cons (.letS _ _ (.tryE (.field e _)) _) _ => e | _ => .nil

namespace Services
variable (S : Services X K)

/-- The query of a request, admitted by `build`. -/
def admitted (p : Option Entry.ProtoQuery) (os : List (String × String)) : M (Event X K) Empty (Except Entry.Status (Query X)) :=
  match p with
  | some p => S.built p os .forYou
  | none => pure (.error (.invalidArgument "query must be specified"))

/-- `get_for_you_feed`, from the request to the response. -/
def serve (p : Option Entry.ProtoQuery) : M (Event X K) Empty (Except Entry.Status (Feed X)) :=
  S.admitted p [] >>= fun
    | .ok q => S.feed q >>= fun f => pure (.ok f)
    | .error s => pure (.error s)

/-- `get_debug_for_you_feed`. -/
def serveDebug (p : Option Entry.ProtoQuery) (os : List (String × String)) : M (Event X K) Empty (Except Entry.Status (Feed X)) :=
  S.admitted p os >>= fun
    | .ok q => S.feed { q with returnBackboneScores := true } >>= fun f => pure (.ok f)
    | .error s => pure (.error s)

def serveBody : Rs := match Src.forYouHandler with | .fn _ _ _ (.blk b) => b | _ => .nil
def serveParams : Rs := match Src.forYouHandler with | .fn _ ps _ _ => ps | _ => .nil

/-- **`get_for_you_feed`** of the gRPC service, from its text. -/
theorem serve_source (n : Nat) (m : X) (p : Option Entry.ProtoQuery) :
    run (S.world (n + 5)) Src.forYouHandler [S.server, requestV m p none] =
      gives (replyOf (S.traceHeader (S.traceInfo m)) feedMessage) (S.serve p) := by
  have text : ∃ m r, Src.forYouHandler = .fn m serveParams r (.blk serveBody) := ⟨_, _, rfl⟩
  have ps : params serveParams [S.server, requestV m p none] = .some [("self", S.server), ("request", requestV m p none)] := by computes
  have no : mutParams serveParams = [] := by computes
  obtain ⟨_, _, text⟩ := text
  rw [text]
  simp only [run, ps, no, show evalN (S.world (n + 5)) 2 = eval (S.world (n + 5)) (evalN (S.world (n + 5)) 1) from rfl, eval]
  generalize evalN (S.world (n + 5)) 1 = deep
  rw [seq_split _ _ 3 _ _ (by decide) (by decide) (by decide)]
  let b3 := S.traceInfo m
  cases p with
  | none =>
    have start : seq (S.world (n + 5)) deep (front 3 serveBody) [("self", S.server), ("request", requestV m none none)] =
        exit (.err (statusV (.invalidArgument "query must be specified")), ("feed_query", .struct "ForYouFeedQuery" [("query", .none)]) ::
          ("b3_info", .ext b3) :: [("self", S.server), ("request", requestV m none none)]) := by computes
    rw [start]
    runs [serve, admitted, gives, replyOf]
  | some p =>
    let env : Env X := ("proto_query", protoV p) :: ("feed_query", .struct "ForYouFeedQuery" [("query", .some (protoV p))]) ::
          ("b3_info", .ext b3) :: [("self", S.server), ("request", requestV m (some p) none)]
    have start : seq (S.world (n + 5)) deep (front 3 serveBody) [("self", S.server), ("request", requestV m (some p) none)] = pure (.unit, env) := by
      computes
    have build := await_try (S.world (n + 5)) deep "ctx" (awaited (back 3 serveBody)) env S.builder "build"
      [.ext b3, protoV p, enc ([] : List (String × String)), .str "for_you_feed", enc Entry.RequestType.forYou] (by computes) (by computes) (by decide)
      (builtV b3) (S.built p [] .forYou) ((S.reach_text (n + 4) S.builder "build" _ Src.build rfl).trans (S.build_source (n + 1) b3 p [] _ .forYou))
    have t1 : front 1 (back 3 serveBody) = .cons (.letS (.var "ctx") .nil (.tryE (.field (awaited (back 3 serveBody)) "await")) .nil) .nil := by computes
    rw [start, pure_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, build]
    simp only [serve, admitted, bind_assoc, catching_lift, lift_self, gives]
    refine step_congr rfl fun r => ?_
    cases r with
    | error s => runs [builtV, replyOf]
    | ok q =>
      let env' : Env X := ("root_span", .handle "root_span") :: ("query", queryV q) :: ("b3_info", .ext b3) :: ("ctx", contextV b3 q) :: env
      have open_ : seq (S.world (n + 5)) deep (front 1 (back 4 serveBody)) (("ctx", contextV b3 q) :: env) = pure (.unit, env') := by computes
      have feed := await_try (S.world (n + 5)) deep "output" (awaited (back 5 serveBody)) env' S.server "get_for_you_feed" [queryV q]
        (by computes) (by computes) (by decide) _ (S.feed q) ((S.reach_text (n + 4) S.server "get_for_you_feed" _ Src.getForYouFeed rfl).trans (S.feed_source n q))
      have t2 : front 1 (back 5 serveBody) = .cons (.letS (.var "output") .nil (.tryE (.field (awaited (back 5 serveBody)) "await")) .nil) .nil := by computes
      have finish (f : Feed X) : seq (S.world (n + 5)) deep (back 6 serveBody) (("output", feedV f) :: env') =
          pure (.ok (respondV (S.traceHeader b3) (feedMessage f)), ("response", respondV (S.traceHeader b3) (feedMessage f)) :: ("output", feedV f) :: env') := by
        computes
      simp only [builtV, pure_bind]
      rw [show back 1 (back 3 serveBody) = back 4 serveBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), open_, pure_bind,
        show back 1 (back 4 serveBody) = back 5 serveBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t2, feed]
      simp only [bind_assoc, pure_bind, catching_lift, lift_self, show back 1 (back 5 serveBody) = back 6 serveBody by decide, finish, catching_pure,
        List.mapM_nil, orStuck_some, Option.pure_def, replyOf]
      rfl

def debugBody : Rs := match Src.debugForYouHandler with | .fn _ _ _ (.blk b) => b | _ => .nil
def debugParams : Rs := match Src.debugForYouHandler with | .fn _ ps _ _ => ps | _ => .nil

/-- **`get_debug_for_you_feed`**, from its text. -/
theorem serve_debug_source (n : Nat) (m : X) (p : Option Entry.ProtoQuery) (os : List (String × String)) :
    run (S.world (n + 5)) Src.debugForYouHandler [S.server, requestV m p (some os)] =
      gives (replyOf (S.traceHeader (S.forceSample (S.traceInfo m))) feedMessage) (S.serveDebug p os) := by
  have text : ∃ m r, Src.debugForYouHandler = .fn m debugParams r (.blk debugBody) := ⟨_, _, rfl⟩
  have ps : params debugParams [S.server, requestV m p (some os)] = .some [("self", S.server), ("request", requestV m p (some os))] := by computes
  have no : mutParams debugParams = [] := by computes
  obtain ⟨_, _, text⟩ := text
  rw [text]
  simp only [run, ps, no, show evalN (S.world (n + 5)) 2 = eval (S.world (n + 5)) (evalN (S.world (n + 5)) 1) from rfl, eval]
  generalize evalN (S.world (n + 5)) 1 = deep
  rw [seq_split _ _ 5 _ _ (by decide) (by decide) (by decide)]
  let b3 := S.forceSample (S.traceInfo m)
  cases p with
  | none =>
    have start : seq (S.world (n + 5)) deep (front 5 debugBody) [("self", S.server), ("request", requestV m none (some os))] =
        exit (.err (statusV (.invalidArgument "query must be specified")), ("fs_overrides", enc os) :: ("debug_query", .struct "ForYouFeedQuery" [("query", .none), ("feature_switch_overrides", enc os)]) ::
          ("b3_info", .ext b3) :: [("self", S.server), ("request", requestV m none (some os))]) := by computes
    rw [start]
    runs [serveDebug, admitted, gives, replyOf]
  | some p =>
    let env : Env X := ("proto_query", protoV p) :: ("fs_overrides", enc os) :: ("debug_query", .struct "ForYouFeedQuery" [("query", .some (protoV p)), ("feature_switch_overrides", enc os)]) ::
          ("b3_info", .ext b3) :: [("self", S.server), ("request", requestV m (some p) (some os))]
    have start : seq (S.world (n + 5)) deep (front 5 debugBody) [("self", S.server), ("request", requestV m (some p) (some os))] = pure (.unit, env) := by
      computes
    have build := await_try (S.world (n + 5)) deep "ctx" (awaited (back 5 debugBody)) env S.builder "build"
      [.ext b3, protoV p, enc os, .str "debug_for_you_feed", enc Entry.RequestType.forYou] (by computes) (by computes) (by decide)
      (builtV b3) (S.built p os .forYou) ((S.reach_text (n + 4) S.builder "build" _ Src.build rfl).trans (S.build_source (n + 1) b3 p os _ .forYou))
    have t1 : front 1 (back 5 debugBody) = .cons (.letS (.var "ctx") .nil (.tryE (.field (awaited (back 5 debugBody)) "await")) .nil) .nil := by computes
    rw [start, pure_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, build]
    simp only [serveDebug, admitted, bind_assoc, catching_lift, lift_self, gives]
    refine step_congr rfl fun r => ?_
    cases r with
    | error s => runs [builtV, replyOf]
    | ok q =>
      let q' : Query X := { q with returnBackboneScores := true }
      let env' : Env X := ("root_span", .handle "root_span") :: ("query", queryV q') :: ("b3_info", .ext b3) :: ("ctx", contextV b3 q) :: env
      have open_ : seq (S.world (n + 5)) deep (front 2 (back 6 debugBody)) (("ctx", contextV b3 q) :: env) = pure (.unit, env') := by computes
      have feed := await_try (S.world (n + 5)) deep "output" (awaited (back 8 debugBody)) env' S.server "get_for_you_feed" [queryV q']
        (by computes) (by computes) (by decide) _ (S.feed q') ((S.reach_text (n + 4) S.server "get_for_you_feed" _ Src.getForYouFeed rfl).trans (S.feed_source n q'))
      have t2 : front 1 (back 8 debugBody) = .cons (.letS (.var "output") .nil (.tryE (.field (awaited (back 8 debugBody)) "await")) .nil) .nil := by computes
      have finish (f : Feed X) : seq (S.world (n + 5)) deep (back 9 debugBody) (("output", feedV f) :: env') =
          pure (.ok (respondV (S.traceHeader b3) (feedMessage f)), ("response", respondV (S.traceHeader b3) (feedMessage f)) :: ("output", feedV f) :: env') := by
        computes
      simp only [builtV, pure_bind]
      rw [show back 1 (back 5 debugBody) = back 6 debugBody by decide, seq_split _ _ 2 _ _ (by decide) (by decide) (by decide), open_, pure_bind,
        show back 2 (back 6 debugBody) = back 8 debugBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t2, feed]
      simp only [bind_assoc, pure_bind, catching_lift, lift_self, show back 1 (back 8 debugBody) = back 9 debugBody by decide, finish, catching_pure,
        List.mapM_nil, orStuck_some, Option.pure_def, replyOf]
      rfl

end Services
end ServerProof
