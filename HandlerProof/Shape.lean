import HandlerProof.Posts
import HandlerProof.Urt
import ServerProof.UrtHandlers

/-!
The shape of the eight handlers of `server.rs`: read the request, `build`, change the query, call a server, answer.
-/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

/-! ## Messages -/

/-- `tonic::Request`. -/
def requestOf (m : X) (message : V X) : V X := .struct "Request" [("metadata", .ext m), ("message", message)]

def givenV (p : Option Entry.ProtoQuery) : V X := match p with | some p => .some (protoV p) | none => .none

/-- A message with a query and, for the debug methods, overrides. -/
def feedMessageOf (name : String) (p : Option Entry.ProtoQuery) (overrides : Option (List (String × String))) : V X :=
  .struct name (("query", givenV p) :: match overrides with | some os => [("feature_switch_overrides", enc os)] | none => [])

/-- `PhoenixScoresQuery`. -/
def phoenixMessage (p : Option Entry.ProtoQuery) (ids : List Nat) : V X :=
  .struct "PhoenixScoresQuery" [("query", givenV p), ("candidate_tweet_ids", enc ids)]

/-- `DebugPhoenixScoresQuery`. Its query is a `PhoenixScoresQuery`, which can be missing. -/
def debugPhoenixMessage (inner : Option (Option Entry.ProtoQuery × List Nat)) (os : List (String × String)) : V X :=
  .struct "DebugPhoenixScoresQuery" [("query", match inner with | some r => .some (phoenixMessage r.1 r.2) | none => .none),
    ("feature_switch_overrides", enc os)]

/-! ## The shape -/

/-- `Result<_, Status>`. -/
def resultV {α : Type} (f : α → V X) : Except Entry.Status α → V X
  | .ok a => .ok (f a)
  | .error s => .err (statusV s)

/-- The query that `build` makes, handed to `next`. A refusal goes back to the caller. -/
def onward {E α β : Type} (built : M E Empty (Except Entry.Status α)) (next : α → M E Empty (Except Entry.Status β)) :
    M E Empty (Except Entry.Status β) :=
  built >>= fun | .ok q => next q | .error s => pure (.error s)

theorem gives_ok {E α β : Type} (f : α → β) (m : M E Empty α) (g : Except Entry.Status α → β) (h : ∀ a, g (.ok a) = f a) :
    gives f m = gives g (m >>= fun a => pure (.ok a)) := by
  simp only [gives, bind_assoc, pure_bind, h]

theorem handler_shape {β : Type} (G : World X (Event X K)) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (body : Rs) (a b : Nat)
    (env0 env : Env X) (env' : Query X → Env X) (x : String) (b3 header : X)
    (who : V X) (meth : String) {builder : V X} {as : List (V X)}
    {built : M (Event X K) Empty (Except Entry.Status (Query X))} {next : Query X → M (Event X K) Empty (Except Entry.Status β)}
    {change : Query X → Query X} {f message : β → V X}
    (extra : β → Env X)
    (a0 : a ≠ 0) (b0 : b ≠ 0)
    (long : ∀ k ∈ [a, a + 1, a + 1 + b, a + 1 + b + 1], back k body ≠ .wild ∧ back k body ≠ .nil)
    (start : seq G deep (front a body) env0 = pure (.unit, env))
    (t1 : front 1 (back a body) = .cons (.letS (.var "ctx") .nil (.tryE (.field (awaited (back a body)) "await")) .nil) .nil)
    (build : eval G deep (awaited (back a body)) env = pure (.fut builder "build" as [], env))
    (local1 : G.remote ⟨builder, "build", as⟩ = none)
    (built_ : G.call ⟨builder, "build", as⟩ = gives (Services.builtV b3) built)
    (opens : ∀ q, seq G deep (front b (back (a + 1) body)) (("ctx", contextV b3 q) :: env) = pure (.unit, env' q))
    (t2 : front 1 (back (a + 1 + b) body) = .cons (.letS (.var x) .nil (.tryE (.field (awaited (back (a + 1 + b) body)) "await")) .nil) .nil)
    (call : ∀ q, eval G deep (awaited (back (a + 1 + b) body)) (env' q) = pure (.fut who meth [queryV (change q)] [], env' q))
    (m : meth ≠ "join_all")
    (local2 : ∀ q, G.remote ⟨who, meth, [queryV q]⟩ = none)
    (called : ∀ q, G.call ⟨who, meth, [queryV q]⟩ = gives (resultV f) (next q))
    (finish : ∀ q v, seq G deep (back (a + 1 + b + 1) body) ((x, f v) :: env' q) =
      pure (.ok (respondV header (message v)), ("response", respondV header (message v)) :: (extra v ++ (x, f v) :: env' q))) :
    (catching (seq G deep body env0) >>= fun r => pure (r.1, []) : M (Event X K) Empty (V X × List (V X))) =
      gives (replyOf header message) (onward built fun q => next (change q)) := by
  have l1 := long a (by simp)
  have l2 := long (a + 1) (by simp)
  have l3 := long (a + 1 + b) (by simp)
  have l4 := long (a + 1 + b + 1) (by simp)
  have build := await_try G deep "ctx" (awaited (back a body)) env builder "build" as build local1 (by decide) _ _ built_
  rw [← t1] at build
  rw [seq_split G deep a body env0 l1.1 l1.2 a0, start, pure_bind]
  simp only
  rw [seq_split G deep 1 (back a body) _ (by rw [back_back]; exact l2.1) (by rw [back_back]; exact l2.2) (by decide), build, back_back]
  simp only [onward, gives, bind_assoc, catching_lift, lift_self]
  refine step_congr rfl fun r => ?_
  cases r with
  | error s => simp only [Services.builtV, exit_bind, catching_exit, pure_bind, replyOf]
  | ok q =>
    simp only [Services.builtV, pure_bind]
    have next_ := await_try G deep x (awaited (back (a + 1 + b) body)) (env' q) who meth _ (call q) (local2 _) m _ _ (called (change q))
    rw [← t2] at next_
    rw [seq_split G deep b (back (a + 1) body) _ (by rw [back_back]; exact l3.1) (by rw [back_back]; exact l3.2) b0, opens, pure_bind, back_back]
    simp only
    rw [seq_split G deep 1 (back (a + 1 + b) body) _ (by rw [back_back]; exact l4.1) (by rw [back_back]; exact l4.2) (by decide), next_, back_back]
    simp only [bind_assoc, catching_lift, lift_self]
    refine step_congr rfl fun r => ?_
    cases r with
    | error s => simp only [resultV, exit_bind, catching_exit, pure_bind, replyOf]
    | ok v =>
      simp only [resultV, pure_bind, finish, catching_pure, replyOf]

/-! ## What each handler changes -/

/-- `get_debug_scored_posts`. -/
def debugScored (q : Query X) : Query X := { q with returnBackboneScores := true, isDebugRequest := true }
/-- The debug methods of the two following feeds. -/
def debugFollowing (q : Query X) : Query X := { q with returnBackboneScores := true, inNetworkOnly := true }
/-- The two methods for Phoenix scores. -/
def seeded (ids : List Nat) (q : Query X) : Query X := { q with seedCandidatePostIds := ids }

namespace Servers
variable (T : Servers X K)

/-- The URT methods of the two following feeds. -/
def followingChange (s : Entry.StratoContext) (p : Entry.ProtoQuery) (q : Query X) : Query X := T.S.adjustUrt s p { q with inNetworkOnly := true }

/-- The trace IDs of the request. A debug method samples it. -/
def ids (m : X) (debug : Bool) : X := if debug then T.base.forceSample (T.base.traceInfo m) else T.base.traceInfo m


end Servers
end HandlerProof
