import HandlerProof.Methods
import HandlerProof.Body

/-! The URT methods of the two following feeds, run from their text. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
variable {X K : Type}

namespace Servers
variable (T : Servers X K)

/-- What `make_urt_timeline` receives for the ranked feed. Apart from the items, all of it is from before the pipeline. -/
def rankedArgs (q : Query X) (items : List X) : List (V X) :=
  [extsV items, enc q.cursor, .str q.requestContext, .int q.clientAppId, .nat q.userId, .str q.languageCode, Services.countryV q.countryCode,
   .none, enc q.requestType, .nat q.requestId, .bool false, .bool false]

/-- The same for the Following feed, which has a function of its own. -/
def followingArgs (q : Query X) (r : List X × X) : List (V X) :=
  [extsV r.1, enc q.cursor, .str q.requestContext, .int q.clientAppId, .nat q.userId, .str q.languageCode, Services.countryV q.countryCode, .ext r.2]

abbrev chronologicalCall (as : List (V X)) : Call X := ⟨.unit, "make_urt_timeline", as⟩

/-- The bytes of a timeline, or `Status::internal`. -/
def bytesOf (t : X) : Except Entry.Status X := match T.base.serialize t with
  | some b => .ok b
  | none => .error .internal

/-- `get_ranked_following_feed_urt` of the server. -/
def rankedUrt (q : Query X) : M (Event X K) Empty (Except Entry.Status X) := do
  let items ← T.ranked q
  let t ← observed (Services.timelineCall (rankedArgs q items)) _root_.id (T.base.timeline (rankedArgs q items))
  return T.bytesOf t

/-- `get_following_feed_urt` of the server. -/
def followingUrt (q : Query X) : M (Event X K) Empty (Except Entry.Status X) := do
  let r ← T.following q
  let t ← observed (chronologicalCall (followingArgs q r)) _root_.id (T.chronological (followingArgs q r))
  return T.bytesOf t

theorem pure_long (m : String) (a b c d : V X) (vs : List (V X)) (h : m ≠ "set" ∧ m ≠ "get" ∧ m ≠ "cloned") :
    T.pureCall .unit m (a :: b :: c :: d :: vs) = none := by
  simp [pureCall, h.1, h.2.1, h.2.2, future, Services.pureCall]

def rankedBody : Rs := bodyOf Src.getRankedFeedUrt
def followingBody : Rs := bodyOf Src.getFollowingFeedUrt

section
variable (d : V X) (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X)

def rankedEnv : Env X :=
  [("request_id", .nat q.requestId), ("request_type", enc q.requestType), ("country_code", .str q.countryCode), ("language_code", .str q.languageCode),
   ("viewer_id", .nat q.userId), ("client_app_id", .int q.clientAppId), ("request_context", .str q.requestContext), ("cursor", enc q.cursor),
   ("self", T.rankedServer), ("query", queryV q)]

def followingEnv : Env X :=
  [("country_code", .str q.countryCode), ("language_code", .str q.languageCode), ("viewer_id", .nat q.userId), ("client_app_id", .int q.clientAppId),
   ("request_context", .str q.requestContext), ("cursor", enc q.cursor), ("self", T.followingServer), ("query", queryV q)]

theorem ranked_read : seq (T.world d n) deep (front 9 rankedBody) [("self", T.rankedServer), ("query", queryV q)] = pure (.unit, T.rankedEnv q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
  cases c <;> computes

theorem following_read : seq (T.world d n) deep (front 7 followingBody) [("self", T.followingServer), ("query", queryV q)] =
    pure (.unit, T.followingEnv q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
  cases c <;> computes

/-- The arguments of the call that statement `k` binds. -/
def argsText (k : Nat) (b : Rs) : Rs := match front 1 (back k b) with
  | .cons (.letS _ _ (.call _ as) _) _ => as
  | _ => .nil

/-- `if country_code.is_empty() { None } else { Some(&country_code) }` -/
theorem country_arg (env : Env X) (h : lookup "country_code" env = .some (.str q.countryCode)) :
    args (T.world d n) deep (.cons (.ite (.mcall (.var "country_code") "is_empty" .nil .nil)
        (.blk (.cons (.path "None") .nil)) (.blk (.cons (.call (.path "Some") (.cons (.addr (.var "country_code")) .nil)) .nil))) .nil) env =
      pure ([Services.countryV q.countryCode], [], env) := by
  by_cases c : q.countryCode = ""
  · runs [h, c, worldOf, pureCall, future, Services.pureCall, Services.countryV, beq_self_eq_true]
  · have c' : (q.countryCode == "") = false := by simpa using c
    runs [h, c, c', worldOf, pureCall, future, Services.pureCall, Services.countryV]

/-- `let timeline_response = f(..);` -/
theorem timeline_let (f : String) (as : Rs) (vs : List (V X)) (env : Env X) (g : History X K → X)
    (name : f = "urt::make_urt_timeline" ∨ f = "make_urt_timeline") (hidden : lookup f env = .none)
    (given : args (T.world d (n + 1)) deep as env = pure (vs, [], env)) (none_ : T.pureCall .unit f vs = none)
    (reached : T.reach (n + 1) ⟨.unit, f, vs⟩ = gives .ext (observed ⟨.unit, f, vs⟩ _root_.id g)) :
    seq (T.world d (n + 1)) deep (.cons (.letS (.var "timeline_response") .nil (.call (.var f) as) .nil) .nil) env =
      lift (observed ⟨.unit, f, vs⟩ _root_.id g) >>= fun t => pure (.unit, ("timeline_response", .ext t) :: env) := by
  have call : function (T.world d (n + 1)) f vs [] env = lift (observed ⟨.unit, f, vs⟩ _root_.id g) >>= fun t => pure (.ext t, env) := by
    have lib : libMethod f .unit vs = .none := by rcases name with rfl | rfl <;> simp (decide := true) [libMethod]
    have sync : isAsync (X := X) .unit f = false := by rcases name with rfl | rfl <;> rfl
    have step : function (T.world d (n + 1)) f vs [] env = method (T.world d (n + 1)) .unit f vs [] env := by
      rcases name with rfl | rfl <;> simp (decide := true) only [function, ite_false]
    rw [step]
    simp only [method, sync, Bool.false_eq_true, ite_false, worldOf, none_, lib, reached, gives, lift_bind, bind_assoc, lift_pure, pure_bind, writeBack,
      orStuck_some]
  have e1 : isLog f = false := by rcases name with rfl | rfl <;> decide
  rcases name with rfl | rfl <;>
    simp (decide := true) only [seq, eval, hidden, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true, given, pure_bind, call, bind_assoc,
      orStuck_some, matchPat, bound, List.cons_append, List.nil_append]

theorem ranked_timeline (items : List X) :
    seq (T.world d (n + 1)) deep (front 1 (back 10 rankedBody)) (("output", rankedV items) :: T.rankedEnv q) =
      lift (observed (Services.timelineCall (rankedArgs q items)) _root_.id (T.base.timeline (rankedArgs q items))) >>= fun t =>
        pure (.unit, ("timeline_response", .ext t) :: ("output", rankedV items) :: T.rankedEnv q) := by
  have given : args (T.world d (n + 1)) deep (argsText 10 rankedBody) (("output", rankedV items) :: T.rankedEnv q) =
      pure (rankedArgs q items, [], ("output", rankedV items) :: T.rankedEnv q) := by
    have before : args (T.world d (n + 1)) deep (front 6 (argsText 10 rankedBody)) (("output", rankedV items) :: T.rankedEnv q) =
        pure ((rankedArgs q items).take 6, [], ("output", rankedV items) :: T.rankedEnv q) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
      cases c <;> computes
    have after : args (T.world d (n + 1)) deep (back 1 (back 6 (argsText 10 rankedBody))) (("output", rankedV items) :: T.rankedEnv q) =
        pure ((rankedArgs q items).drop 7, [], ("output", rankedV items) :: T.rankedEnv q) := by computes
    rw [args_split _ _ 6 _ _ (by decide), before, pure_bind]
    simp only
    rw [args_split _ _ 1 _ _ (by decide), show front 1 (back 6 (argsText 10 rankedBody)) = _ from rfl]
    erw [T.country_arg d (n + 1) deep q _ (by computes)]
    rw [pure_bind, after]
    rfl
  exact T.timeline_let d n deep "urt::make_urt_timeline" (argsText 10 rankedBody) (rankedArgs q items) _ _ (.inl rfl) (by computes) given
    (T.pure_long _ _ _ _ _ _ (by decide))
    ((T.reach_base n _ rfl rfl).trans ((T.S.reach_outside n .unit "urt::make_urt_timeline" _ rfl).trans (by computes)))

theorem following_timeline (r : List X × X) :
    seq (T.world d (n + 1)) deep (front 1 (back 8 followingBody)) (("output", followingV r) :: T.followingEnv q) =
      lift (observed (chronologicalCall (followingArgs q r)) _root_.id (T.chronological (followingArgs q r))) >>= fun t =>
        pure (.unit, ("timeline_response", .ext t) :: ("output", followingV r) :: T.followingEnv q) := by
  have given : args (T.world d (n + 1)) deep (argsText 8 followingBody) (("output", followingV r) :: T.followingEnv q) =
      pure (followingArgs q r, [], ("output", followingV r) :: T.followingEnv q) := by
    have before : args (T.world d (n + 1)) deep (front 6 (argsText 8 followingBody)) (("output", followingV r) :: T.followingEnv q) =
        pure ((followingArgs q r).take 6, [], ("output", followingV r) :: T.followingEnv q) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
      cases c <;> computes
    have after : args (T.world d (n + 1)) deep (back 1 (back 6 (argsText 8 followingBody))) (("output", followingV r) :: T.followingEnv q) =
        pure ((followingArgs q r).drop 7, [], ("output", followingV r) :: T.followingEnv q) := by computes
    rw [args_split _ _ 6 _ _ (by decide), before, pure_bind]
    simp only
    rw [args_split _ _ 1 _ _ (by decide), show front 1 (back 6 (argsText 8 followingBody)) = _ from rfl]
    erw [T.country_arg d (n + 1) deep q _ (by computes)]
    rw [pure_bind, after]
    rfl
  exact T.timeline_let d n deep "make_urt_timeline" (argsText 8 followingBody) (followingArgs q r) _ _ (.inr rfl) (by computes) given
    (T.pure_long _ _ _ _ _ _ (by decide)) (T.reach_outside n _ _ rfl rfl)

/-- The last statement of the URT methods. -/
theorem serialize_step (t : X) (env : Env X) (h : lookup "xai_urt_thrift::serialize_binary" env = .none)
    (h' : lookup "Status::internal" env = .none) (h'' : lookup "format!" env = .none) :
    seq (T.world d n) deep (back 11 rankedBody) (("timeline_response", .ext t) :: env) =
      pure (Services.urtV (T.bytesOf t), ("timeline_response", .ext t) :: env) := by
  cases e : T.base.serialize t <;>
    runs [back, rankedBody, bodyOf, Src.getRankedFeedUrt, h, h', h'', worldOf, pureCall, future, Services.pureCall, e, replyV, Services.urtV, statusV, bytesOf]
end

/-- **`get_ranked_following_feed_urt`** of the server, from its text. -/
theorem ranked_urt_source (d : V X) (n : Nat) (q : Query X) :
    run (T.world d (n + 6)) Src.getRankedFeedUrt [T.rankedServer, queryV q] = gives Services.urtV (T.rankedUrt q) := by
  rw [run_body _ _ _ [("self", T.rankedServer), ("query", queryV q)] ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 6)) 1 = deep
  change catching (seq _ deep rankedBody _) >>= _ = _
  have feed := await_try (T.world d (n + 6)) deep "output" (awaited (back 9 rankedBody)) (T.rankedEnv q) T.rankedServer "get_ranked_following_feed" [queryV q]
    (by computes) (by computes) (by decide) _ (T.ranked q) ((T.reach_text (n + 5) T.rankedServer "get_ranked_following_feed" [queryV q] Src.getRankedFeed rfl).trans (T.ranked_source (protoV {}) n q))
  have t1 : front 1 (back 9 rankedBody) = .cons (.letS (.var "output") .nil (.tryE (.field (awaited (back 9 rankedBody)) "await")) .nil) .nil := by computes
  rw [seq_split _ _ 9 _ _ (by decide) (by decide) (by decide), ranked_read, pure_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, feed]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self, rankedUrt, gives]
  refine step_congr rfl fun f => ?_
  rw [show back 1 (back 9 rankedBody) = back 10 rankedBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide),
    show n + 6 = (n + 5) + 1 from rfl, ranked_timeline]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self]
  refine step_congr rfl fun t => ?_
  rw [show back 1 (back 10 rankedBody) = back 11 rankedBody by decide, T.serialize_step _ _ _ _ _ (by computes) (by computes) (by computes)]
  simp only [pure_bind, catching_pure]

/-- **`get_following_feed_urt`** of the server, from its text. -/
theorem following_urt_source (d : V X) (n : Nat) (q : Query X) :
    run (T.world d (n + 6)) Src.getFollowingFeedUrt [T.followingServer, queryV q] = gives Services.urtV (T.followingUrt q) := by
  rw [run_body _ _ _ [("self", T.followingServer), ("query", queryV q)] ⟨_, _, rfl⟩ (by computes) (by computes)]
  generalize evalN (T.world d (n + 6)) 1 = deep
  change catching (seq _ deep followingBody _) >>= _ = _
  have feed := await_try (T.world d (n + 6)) deep "output" (awaited (back 7 followingBody)) (T.followingEnv q) T.followingServer "get_following_feed" [queryV q]
    (by computes) (by computes) (by decide) _ (T.following q) ((T.reach_text (n + 5) T.followingServer "get_following_feed" [queryV q] Src.getFollowingFeed rfl).trans (T.following_source (protoV {}) n q))
  have t1 : front 1 (back 7 followingBody) = .cons (.letS (.var "output") .nil (.tryE (.field (awaited (back 7 followingBody)) "await")) .nil) .nil := by
    computes
  rw [seq_split _ _ 7 _ _ (by decide) (by decide) (by decide), following_read, pure_bind, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, feed]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self, followingUrt, gives]
  refine step_congr rfl fun f => ?_
  rw [show back 1 (back 7 followingBody) = back 8 followingBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide),
    show n + 6 = (n + 5) + 1 from rfl, following_timeline]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self]
  refine step_congr rfl fun t => ?_
  rw [show back 1 (back 8 followingBody) = back 11 rankedBody by decide, T.serialize_step _ _ _ _ _ (by computes) (by computes) (by computes)]
  simp only [pure_bind, catching_pure]

end Servers
end HandlerProof
