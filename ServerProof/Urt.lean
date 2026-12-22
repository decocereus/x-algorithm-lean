import ServerProof.Handlers

/-! `ForYouFeedServer::get_for_you_feed_urt`, and how the URT methods use the cursor, run from their text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- Arguments can be evaluated in two parts. -/
theorem args_split {X E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (n : Nat) (as : Rs) (env : Env X)
    (len : back n as ≠ .wild) :
    args G deep as env = args G deep (front n as) env >>= fun r => args G deep (back n as) r.2.2 >>= fun s =>
      pure (r.1 ++ s.1, r.2.1 ++ s.2.1, s.2.2) := by
  induction n generalizing as env with
  | zero => simp [front, back, args]
  | succ n ih =>
    cases as with
    | cons a r =>
      have next (env) := ih r env len
      unfold front back
      by_cases h : ∃ x, a = .addrMut (.var x)
      · obtain ⟨x, rfl⟩ := h
        simp only [args, next, bind_assoc, pure_bind, List.cons_append]
      · have h' : ∀ x, a = .addrMut (.var x) → False := fun x e => h ⟨x, e⟩
        rw [args.eq_3 _ _ _ _ _ h', args.eq_3 _ _ _ _ _ h']
        simp only [next, bind_assoc, pure_bind, List.cons_append]
    | _ => exact absurd rfl len

namespace Services
variable (S : Services X K)

/-! ## The timeline -/

def nonceV (b : Bool) (id : Nat) : V X := if b then .some (.nat id) else .none
def countryV (c : String) : V X := if c = "" then .none else .some (.str c)

/-- What `make_urt_timeline` receives: the items, and fields of the query from before the pipeline. -/
def timelineArgs (q : Query X) (f : Feed X) : List (V X) :=
  [itemsV f.items, enc q.cursor, .str q.requestContext, .int q.clientAppId, .nat q.userId, .str q.languageCode, countryV q.countryCode,
   nonceV (S.switches q).entryIdRandomHash q.requestId, enc q.requestType, .nat q.requestId, .bool (S.flags q.params.x).carouselIcon,
   .bool (S.flags q.params.x).carouselSeeLess]

abbrev timelineCall (as : List (V X)) : Call X := ⟨.unit, "urt::make_urt_timeline", as⟩

/-- `ForYouFeedServer::get_for_you_feed_urt`. -/
def feedUrt (q : Query X) : M (Event X K) Empty (Except Entry.Status X) := do
  let f ← S.feed q
  let t ← observed (timelineCall (S.timelineArgs q f)) _root_.id (S.timeline (S.timelineArgs q f))
  return match S.serialize t with
    | some b => .ok b
    | none => .error .internal

def urtV : Except Entry.Status X → V X
  | .ok b => .ok (bytesV b)
  | .error s => .err (statusV s)

def urtBody : Rs := match Src.getForYouFeedUrt with | .fn _ _ _ (.blk b) => b | _ => .nil
def urtParams : Rs := match Src.getForYouFeedUrt with | .fn _ ps _ _ => ps | _ => .nil

/-- The variables that the text reads from the query. -/
def urtEnv (q : Query X) : Env X :=
  [("video_carousel_see_less_often", .bool (S.flags q.params.x).carouselSeeLess), ("video_carousel_header_icon", .bool (S.flags q.params.x).carouselIcon),
   ("entry_id_nonce", nonceV (S.switches q).entryIdRandomHash q.requestId), ("request_id", .nat q.requestId), ("request_type", enc q.requestType),
   ("country_code", .str q.countryCode), ("language_code", .str q.languageCode), ("viewer_id", .nat q.userId), ("client_app_id", .int q.clientAppId),
   ("request_context", .str q.requestContext), ("cursor", enc q.cursor), ("self", S.server), ("query", queryV q)]

section
variable (n : Nat) (deep : Rs → Env X → Ev X (Event X K) (V X × Env X)) (q : Query X)

theorem read_step : seq (S.world n) deep (front 12 urtBody) (S.callEnv q) = pure (.unit, S.urtEnv q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
  cases c <;> computes

theorem pure_long (m : String) (a b c d : V X) (vs : List (V X)) : S.pureCall .unit m (a :: b :: c :: d :: vs) = .none := by
  simp [pureCall]

def timelineText : Rs := match front 1 (back 13 urtBody) with
  | .cons (.letS _ _ (.call _ as) _) _ => as
  | _ => .nil

theorem timeline_step (f : Feed X) : seq (S.world (n + 1)) deep (front 1 (back 13 urtBody)) (("output", feedV f) :: S.urtEnv q) =
    lift (observed (timelineCall (S.timelineArgs q f)) _root_.id (S.timeline (S.timelineArgs q f))) >>= fun t =>
      pure (.unit, ("timeline_response", .ext t) :: ("output", feedV f) :: S.urtEnv q) := by
  have given : args (S.world (n + 1)) deep timelineText (("output", feedV f) :: S.urtEnv q) =
      pure (S.timelineArgs q f, [], ("output", feedV f) :: S.urtEnv q) := by
    have before : args (S.world (n + 1)) deep (front 6 timelineText) (("output", feedV f) :: S.urtEnv q) =
        pure ((S.timelineArgs q f).take 6, [], ("output", feedV f) :: S.urtEnv q) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := q
      cases c <;> computes
    have country : args (S.world (n + 1)) deep (front 1 (back 6 timelineText)) (("output", feedV f) :: S.urtEnv q) =
        pure ([countryV q.countryCode], [], ("output", feedV f) :: S.urtEnv q) := by
      have text : front 1 (back 6 timelineText) = .cons (.ite (.mcall (.var "country_code") "is_empty" .nil .nil)
        (.blk (.cons (.path "None") .nil)) (.blk (.cons (.call (.path "Some") (.cons (.addr (.var "country_code")) .nil)) .nil))) .nil := by computes
      rw [text]
      by_cases c : q.countryCode = ""
      · runs [urtEnv, c, pureCall, countryV, beq_self_eq_true]
      · have c' : (q.countryCode == "") = false := by simpa using c
        runs [urtEnv, c, c', pureCall, countryV]
    have after : args (S.world (n + 1)) deep (back 1 (back 6 timelineText)) (("output", feedV f) :: S.urtEnv q) =
        pure ((S.timelineArgs q f).drop 7, [], ("output", feedV f) :: S.urtEnv q) := by computes
    rw [args_split _ _ 6 _ _ (by decide), before, pure_bind]
    simp only
    rw [args_split _ _ 1 _ _ (by decide), country, pure_bind, after]
    rfl
  have text : front 1 (back 13 urtBody) = .cons (.letS (.var "timeline_response") .nil (.call (.var "urt::make_urt_timeline") timelineText) .nil) .nil := by
    computes
  have hidden : lookup "urt::make_urt_timeline" (("output", feedV f) :: S.urtEnv q) = .none := by computes
  have reached : S.reach (n + 1) ⟨.unit, "urt::make_urt_timeline", S.timelineArgs q f⟩ =
      gives .ext (observed (timelineCall (S.timelineArgs q f)) _root_.id (S.timeline (S.timelineArgs q f))) :=
    (S.reach_outside n .unit "urt::make_urt_timeline" (S.timelineArgs q f) rfl).trans (by computes)
  have call (env : Env X) : function (S.world (n + 1)) "urt::make_urt_timeline" (S.timelineArgs q f) [] env =
      lift (S.reach (n + 1) ⟨.unit, "urt::make_urt_timeline", S.timelineArgs q f⟩) >>= fun r =>
        orStuck (writeBack [] r.2 env) >>= fun env => pure (r.1, env) := by
    have pure_ : S.pureCall .unit "urt::make_urt_timeline" (S.timelineArgs q f) = .none := S.pure_long _ _ _ _ _ _
    have lib : libMethod "urt::make_urt_timeline" .unit (S.timelineArgs q f) = .none := by computes
    have sync : isAsync (X := X) .unit "urt::make_urt_timeline" = false := by computes
    simp (decide := true) only [function, ite_false, method, sync, Bool.false_eq_true, base, pure_, lib]
  simp only [reached, gives, lift_bind, bind_assoc, lift_pure, pure_bind, writeBack, orStuck_some] at call
  rw [text]
  simp (decide := true) only [seq, eval, hidden, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true, given, pure_bind, call, bind_assoc,
    orStuck_some, matchPat, bound, List.cons_append, List.nil_append]

theorem serialize_step (t : X) (env : Env X) (h : lookup "xai_urt_thrift::serialize_binary" env = .none)
    (h' : lookup "Status::internal" env = .none) (h'' : lookup "format!" env = .none) :
    seq (S.world n) deep (back 14 urtBody) (("timeline_response", .ext t) :: env) =
    pure (urtV (match S.serialize t with | some b => .ok b | none => .error .internal), ("timeline_response", .ext t) :: env) := by
  cases e : S.serialize t <;> runs [back, urtBody, Src.getForYouFeedUrt, h, h', h'', pureCall, e, replyV, urtV, statusV]

/-- **`ForYouFeedServer::get_for_you_feed_urt`**, from its text. -/
theorem feed_urt_source (n : Nat) (q : Query X) :
    run (S.world (n + 5)) Src.getForYouFeedUrt [S.server, queryV q] = gives urtV (S.feedUrt q) := by
  have text : ∃ m r, Src.getForYouFeedUrt = .fn m urtParams r (.blk urtBody) := ⟨_, _, rfl⟩
  have ps : params urtParams [S.server, queryV q] = .some (S.callEnv q) := by computes
  have no : mutParams urtParams = [] := by computes
  obtain ⟨_, _, text⟩ := text
  rw [text]
  simp only [run, ps, no, show evalN (S.world (n + 5)) 2 = eval (S.world (n + 5)) (evalN (S.world (n + 5)) 1) from rfl, eval]
  generalize evalN (S.world (n + 5)) 1 = deep
  have t1 : front 1 (back 12 urtBody) = .cons (.letS (.var "output") .nil (.tryE (.field (awaited (back 12 urtBody)) "await")) .nil) .nil := by computes
  have feed := await_try (S.world (n + 5)) deep "output" (awaited (back 12 urtBody)) (S.urtEnv q) S.server "get_for_you_feed" [queryV q]
    (by computes) (by computes) (by decide) _ (S.feed q) ((S.reach_text (n + 4) S.server "get_for_you_feed" _ Src.getForYouFeed rfl).trans (S.feed_source n q))
  rw [seq_split _ _ 12 _ _ (by decide) (by decide) (by decide), read_step, pure_bind,
    seq_split _ _ 1 _ _ (by decide) (by decide) (by decide), t1, feed]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self, feedUrt, gives]
  refine step_congr rfl fun f => ?_
  rw [show back 1 (back 12 urtBody) = back 13 urtBody by decide, seq_split _ _ 1 _ _ (by decide) (by decide) (by decide),
    show n + 5 = (n + 4) + 1 from rfl, timeline_step]
  simp only [bind_assoc, pure_bind, catching_lift, lift_self]
  refine step_congr rfl fun t => ?_
  rw [show back 1 (back 13 urtBody) = back 14 urtBody by decide, S.serialize_step _ _ _ _ (by computes) (by computes) (by computes)]
  simp only [pure_bind, catching_pure, List.mapM_nil, orStuck_some, Option.pure_def]

end

end Services
end ServerProof
