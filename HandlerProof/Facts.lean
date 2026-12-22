import HandlerProof.Received
import ServerProof.Model

/-! What follows for the query that a pipeline receives, and that `Entry.lean` allows it. -/
namespace HandlerProof
open Bridge (Rs)
open ServerProof
open ForYou
open Entry (Endpoint)
variable {X K : Type}

namespace Servers
variable (T : Servers X K) {n : Nat} {e : Endpoint} {m : X} {a : Ask} {h : History X K} {q : Query X}

/-- `sent`, opened. -/
theorem sent_iff : T.sent e m a h = some q ↔ ∃ p v r, asked e a = some p ∧ p.viewerId ≠ 0 ∧ p.viewerId ∉ Entry.testUsers ∧
    T.base.viewerReply p h = some v ∧ T.base.revivedReply p h = some r ∧
    q = T.adapt e (T.base.stratoOf m) p (seedsOf e a)
      (T.base.queryAt p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h) := by
  unfold sent
  constructor
  · intro is
    split at is
    · cases is
    · rename_i p ask
      split at is
      · cases is
      · rename_i no
        rw [not_or] at no
        split at is
        · rename_i v r hv hr
          cases is
          exact ⟨p, v, r, ask, no.1, no.2, hv, hr, rfl⟩
        · cases is
  · rintro ⟨p, v, r, ask, valid, test, hv, hr, rfl⟩
    rw [ask]
    simp only [valid, test, or_self, ite_false, hv, hr]

/-! ## What happens around the call -/

/-- If a query is sent, then the calls of `build` come first, the pipeline receives the query, and the pipeline and the rest of the
method decide the outcome. -/
theorem around_call (is : T.sent e m a h = some q) : ∃ calls, receptions calls = [] ∧ T.handle n e m a h =
    (T.reply e m (T.answered e q) (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)]))).after (calls ++ [.call (stagesCall (pipeOf e) q)]) := by
  obtain ⟨p, v, r, ask, valid, test, hv, hr, rfl⟩ := T.sent_iff.mp is
  refine ⟨_, build_quiet p (T.base.matchedOn p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h), ?_⟩
  rw [request_eq, path, ask]
  simp only [valid, test, ite_false, hv, hr]

/-- The pipeline of a method on a query, without its answer. -/
def ran (e : Endpoint) (q : Query X) : M (Event X K) Empty Unit := match pipeOf e with
  | .forYou => T.base.stages q >>= fun _ => pure ()
  | p => T.stages p q >>= fun _ => pure ()

theorem never_first {E R α β : Type} {x : M E R α} {f : α → M E R β} {g u : List E} (e : (x >>= fun _ => (pure () : M E R Unit)) g = .never u) :
    (x >>= f) g = .never u := by
  simp only [bind_def, M.bind] at e ⊢
  cases k : x g <;> rw [k] at e <;> cases e; rfl

theorem panic_first {E R α β : Type} {x : M E R α} {f : α → M E R β} {g u : List E} (e : (x >>= fun _ => (pure () : M E R Unit)) g = .panic u) :
    (x >>= f) g = .panic u := by
  simp only [bind_def, M.bind] at e ⊢
  cases k : x g <;> rw [k] at e <;> cases e; rfl

/-- **Nothing limits the pipeline here.** If it hangs, no response comes. If it panics, so does the request. The query was received. -/
theorem pipeline_decides (is : T.sent e m a h = some q) : ∃ calls, receptions calls = [] ∧
    let before := calls ++ [.call (stagesCall (pipeOf e) q)]
    (∀ u, T.ran e q (h ++ before) = .never u → T.handle n e m a h = .never (before ++ u)) ∧
    (∀ u, T.ran e q (h ++ before) = .panic u → T.handle n e m a h = .panic (before ++ u)) := by
  obtain ⟨calls, quiet, eq⟩ := T.around_call (n := n) is
  refine ⟨calls, quiet, fun u hung => ?_, fun u hung => ?_⟩ <;> rw [eq]
  · have : T.reply e m (T.answered e q) (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)])) = .never u := by
      cases e <;> simp only [reply, gives, answered, bind_assoc] <;> exact never_first hung
    rw [this]; rfl
  · have : T.reply e m (T.answered e q) (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)])) = .panic u := by
      cases e <;> simp only [reply, gives, answered, bind_assoc] <;> exact panic_first hung
    rw [this]; rfl

/-- What follows `x` and is quiet adds no reception. -/
theorem receptions_first {α β : Type} {x : M (Event X K) Empty α} {f : α → M (Event X K) Empty β} (quiet : ∀ a, Quiet (f a)) {g : History X K}
    (ends : (x >>= f) g ≠ .stuck) :
    receptions (eventsOf ((x >>= f) g)) = receptions (eventsOf ((x >>= fun _ => (pure () : M (Event X K) Empty Unit)) g)) := by
  simp only [bind_def, M.bind] at ends ⊢
  cases k : x g with
  | ok a t =>
    rw [k] at ends
    have some_ : f a (g ++ t) ≠ .stuck := fun c => ends (by simp only [c]; rfl)
    simp only [events_after _ _ some_, receptions_append, quiet a (g ++ t), List.append_nil]
    simp [pure_def, Out.after, eventsOf]
  | _ => rfl

theorem answered_receptions (e : Endpoint) (m : X) (q : Query X) {g : History X K} (ends : T.reply e m (T.answered e q) g ≠ .stuck) :
    receptions (eventsOf (T.reply e m (T.answered e q) g)) = receptions (eventsOf (T.ran e q g)) := by
  have found (r : Found X) := T.quiet_found (K := K) r
  have after (r : Answer X) := T.quiet_after (K := K) r
  cases e
  case scoredPosts | debugScoredPosts | debugRankedFollowing | debugFollowing | phoenixScores | debugPhoenixScores =>
    simp only [reply, gives, answered, bind_assoc] at ends ⊢
    exact receptions_first (fun r => .bind (found r) fun _ => .bind (.pure _) fun _ => .pure _) ends
  case rankedFollowingUrt | followingUrt =>
    simp only [reply, gives, answered, bind_assoc] at ends ⊢
    exact receptions_first (fun r => .bind (found r) fun _ => .bind (T.quiet_timeline _ _ _ (by simp)) fun _ => .pure _) ends
  case forYou | debugForYou =>
    simp only [reply, gives, answered, bind_assoc] at ends ⊢
    exact receptions_first (fun r => .bind (after r) fun _ => .bind (.pure _) fun _ => .pure _) ends
  case forYouUrt | debugForYouUrt =>
    simp only [reply, gives, answered, bind_assoc] at ends ⊢
    exact receptions_first (fun r => .bind (after r) fun _ => .bind (T.quiet_timeline _ _ _ (by simp)) fun _ => .pure _) ends

/-- **The query that a method hands over, whatever its pipeline does next.** The first query that any pipeline receives is `sent`, at the
pipeline of the method. The queries after it are those that this pipeline hands on while it runs. If `sent` is `none`, no
pipeline receives any. Pipelines that ask others are allowed, as in the release. `request_total` gives `ends`. -/
theorem handed (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) (ends : T.handle n e m a h ≠ .stuck) :
    match T.sent e m a h with
    | none => receptions (eventsOf (T.handle n e m a h)) = []
    | some q => ∃ calls, receptions calls = [] ∧ receptions (eventsOf (T.handle n e m a h)) =
        (pipeOf e, q) :: receptions (eventsOf (T.ran e q (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)])))) := by
  cases is : T.sent e m a h with
  | some q =>
    obtain ⟨calls, quiet, eq⟩ := T.around_call (n := n) is
    refine ⟨calls, quiet, ?_⟩
    rw [eq] at ends ⊢
    have some_ : T.reply e m (T.answered e q) (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)])) ≠ .stuck := fun c => ends (by rw [c]; rfl)
    rw [events_after _ _ some_, receptions_append, receptions_append, quiet, T.answered_receptions e m q some_]
    simp only [receptions, List.filterMap_cons, reception_stages, List.filterMap_nil, List.nil_append, List.singleton_append]
  | none =>
    simp only
    rw [request_eq, path]
    unfold sent at is
    cases ask : asked e a with
    | none => rfl
    | some p =>
      rw [ask] at is
      simp only at is ⊢
      by_cases valid : p.viewerId = 0
      · simp only [valid, ite_true]; rfl
      simp only [valid, false_or, ite_false] at is ⊢
      cases hv : T.base.viewerReply p h with
      | none => simp [eventsOf, receptions, reception_other]
      | some v => cases hr : T.base.revivedReply p h with
        | none => simp [eventsOf, receptions, reception_other]
        | some r =>
          by_cases test : p.viewerId ∈ Entry.testUsers
          · simp only [test, ite_true]
            exact Quiet.after _ _ (build_quiet _ _) (T.quiet_reply e m (T.quiet_empty e _) _)
          · simp [test, hv, hr] at is

/-! ## The flags -/

theorem cursor_shape (text : String) (q : Query X) : ∃ b t c, T.S.withCursor text q = { q with isBottomRequest := b, isTopRequest := t, cursor := c } := by
  unfold Services.withCursor
  split
  · exact ⟨_, _, _, rfl⟩
  · split <;> exact ⟨_, _, _, rfl⟩

/-- **The fields that methods treat differently.** The profile `v.getD viewerDefault` is the one of `profile_used`. `in_network_only` is
a flag of the query. What the pipeline does with it is not said here. -/
theorem sent_fields (is : T.sent e m a h = some q) : ∃ p v, asked e a = some p ∧ T.base.viewerReply p h = some v ∧
    (q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨
      (v.getD T.base.viewerDefault).allowForYouRecommendations = some false) ∧
    q.returnBackboneScores = (e.debug && e != .debugPhoenixScores) ∧ q.isDebugRequest = (e == .debugScoredPosts) ∧
    q.seedCandidatePostIds = seedsOf e a ∧ q.requestType = e.requestType ∧ q.userId = p.viewerId := by
  obtain ⟨p, v, r, ask, -, -, hv, -, rfl⟩ := T.sent_iff.mp is
  refine ⟨p, v, ask, hv, ?_⟩
  have made : ∀ v r, ∃ q0 : Query X, T.base.queryAt p (overridesOf e a) e.requestType v r h = q0 ∧
      (q0.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ v.allowForYouRecommendations = some false) ∧ q0.returnBackboneScores = false ∧
      q0.isDebugRequest = false ∧ q0.seedCandidatePostIds = [] ∧ q0.requestType = e.requestType ∧ q0.userId = p.viewerId := fun v r =>
    ⟨_, rfl, by simp [Services.queryAt, Services.queryOf, Services.newArgs, Services.NewArgs.query], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q0, eq, a1, a2, a3, a4, a5, a6⟩ := made (v.getD T.base.viewerDefault) (r.getD none)
  rw [eq]
  have cursor := T.cursor_shape p.cursor
  cases e <;>
    simp only [adapt, debugScored, debugFollowing, seeded, followingChange, Services.adjustUrt, Entry.Endpoint.followingOnly, seedsOf,
      Entry.Endpoint.requestType, Entry.Endpoint.debug] at * <;>
    first
    | (refine ⟨by simp [a1], ?_, ?_, ?_, a5, a6⟩ <;> simp (decide := true) [a2, a3, a4])
    | (obtain ⟨_, _, _, c⟩ := cursor (Services.urtFields (T.base.stratoOf m) p q0)
       rw [c]; refine ⟨by simp [Services.urtFields, a1], ?_, ?_, ?_, a5, a6⟩ <;> simp (decide := true) [Services.urtFields, a2, a3, a4])
    | (obtain ⟨_, _, _, c⟩ := cursor (Services.urtFields (T.base.stratoOf m) p { q0 with returnBackboneScores := true })
       rw [c]; refine ⟨by simp [Services.urtFields, a1], ?_, ?_, ?_, a5, a6⟩ <;> simp (decide := true) [Services.urtFields, a3, a4])
    | (obtain ⟨_, _, _, c⟩ := cursor (Services.urtFields (T.base.stratoOf m) p { q0 with inNetworkOnly := true })
       rw [c]; refine ⟨by simp [Services.urtFields], ?_, ?_, ?_, a5, a6⟩ <;> simp (decide := true) [Services.urtFields, a2, a3, a4])

/-- **What the URT methods take from the request**, past `build`: the context, polling and the device IDs of the header, and a cursor
that can be read. -/
theorem sent_urt (is : T.sent e m a h = some q) (urt : e.urt = true) :
    ∃ p, asked e a = some p ∧ q.requestContext = p.requestContext ∧ q.isPolling = ((T.base.stratoOf m).isPolling || p.isPolling) ∧
      q.mobileDeviceId = (T.base.stratoOf m).mobileDeviceId ∧ q.mobileDeviceAdId = (T.base.stratoOf m).adId ∧
      ∀ c, p.cursor ≠ "" → T.base.cursor p.cursor = some (some c) →
        q.cursor = some c ∧ q.isBottomRequest = (c.cursorType == some .bottom) ∧ q.isTopRequest = (c.cursorType == some .top) := by
  obtain ⟨p, v, r, ask, -, -, -, -, rfl⟩ := T.sent_iff.mp is
  refine ⟨p, ask, ?_⟩
  generalize T.base.queryAt p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h = q0
  have fields (q1 : Query X) : let q := T.S.adjustUrt (T.base.stratoOf m) p q1
      q.requestContext = p.requestContext ∧ q.isPolling = ((T.base.stratoOf m).isPolling || p.isPolling) ∧
      q.mobileDeviceId = (T.base.stratoOf m).mobileDeviceId ∧ q.mobileDeviceAdId = (T.base.stratoOf m).adId ∧
      ∀ c, p.cursor ≠ "" → T.base.cursor p.cursor = some (some c) →
        q.cursor = some c ∧ q.isBottomRequest = (c.cursorType == some .bottom) ∧ q.isTopRequest = (c.cursorType == some .top) := by
    obtain ⟨_, _, _, shape⟩ := T.cursor_shape p.cursor (Services.urtFields (T.base.stratoOf m) p q1)
    refine ⟨?_, ?_, ?_, ?_, fun c some_ read => ?_⟩
    iterate 4 (simp only [Services.adjustUrt]; rw [shape]; rfl)
    simp only [Services.adjustUrt, Services.withCursor, ite_eq_right some_]
    rw [show T.S.cursor p.cursor = some (some c) from read]
    exact ⟨rfl, rfl, rfl⟩

  cases e <;> first | exact fields _ | cases urt

/-- **The profile in use.** An answer before 200 ms is used. One that comes later is used only if tokio still picks it up (`late`). After an
error, no answer, or a late panic, `viewerDefault` stands for the profile, and what that says is not known. -/
theorem profile_used {p : Entry.ProtoQuery} {v : Option Entry.ViewerData} (is : T.base.viewerReply p h = some v) :
    match T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)]) with
    | .returns ms late (some w) => v.getD T.base.viewerDefault = if ms < 200 ∨ late = true then w else T.base.viewerDefault
    | _ => v.getD T.base.viewerDefault = T.base.viewerDefault := by
  unfold Services.viewerReply at is
  cases reply : T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)]) with
  | returns ms late w =>
    simp only [reply, Remote.within, Option.some.injEq] at is
    subst is
    cases w with
    | none => simp
    | some w => simp only; split <;> rfl
  | panics ms late =>
    simp only [reply, Remote.within] at is
    split at is <;> cases is
    rfl
  | hangs => simp only [reply, Remote.within, Option.some.injEq] at is; subst is; rfl

/-- **A query for a following feed always has the flag**, whatever the request and the profile say. -/
theorem following_flag (is : T.sent e m a h = some q) (f : e.followingOnly = true) : q.inNetworkOnly = true := by
  obtain ⟨p, v, -, -, flag, -⟩ := T.sent_fields is
  exact flag.mpr (.inr (.inl f))

/-- **An opt-out can be lost.** On every other method, if the profile service fails, or is not heard in time, and `viewerDefault` does not opt
out, then the pipeline receives the flag of the request alone. -/
theorem opt_out_lost (is : T.sent e m a h = some q) (f : e.followingOnly = false) {p : Entry.ProtoQuery} (ask : asked e a = some p)
    (slow : T.base.viewerReply p h = some none) (default : T.base.viewerDefault.allowForYouRecommendations ≠ some false) :
    q.inNetworkOnly = p.inNetworkOnly := by
  obtain ⟨p', v, ask', hv, flag, -⟩ := T.sent_fields is
  rw [ask] at ask'; cases ask'
  rw [slow] at hv; cases hv
  cases c : p.inNetworkOnly <;> simp_all

/-- If `viewerDefault` opts out, the same request sends the flag. So the text does not settle what a late profile means. -/
theorem opt_out_default (is : T.sent e m a h = some q) {p : Entry.ProtoQuery} (ask : asked e a = some p)
    (slow : T.base.viewerReply p h = some none) (default : T.base.viewerDefault.allowForYouRecommendations = some false) : q.inNetworkOnly = true := by
  obtain ⟨p', v, ask', hv, flag, -⟩ := T.sent_fields is
  rw [ask] at ask'; cases ask'
  rw [slow] at hv; cases hv
  exact flag.mpr (.inr (.inr default))

/-! ## `Entry.lean` -/

variable {T} (R : Reading T.base)

/-- The environment of the model for one request to any method. `ServerProof` has it for the For You feed. -/
def envOf (_ : Reading T.base) (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) (v : Entry.ViewerData) (r : Option Int)
    (h : History X K) : Entry.Env :=
  let i := T.base.matchedOn p os rt v r h
  let before (n : Nat) := h ++ (Services.buildCalls p i).take n
  let sw := fun i : Entry.SwitchInputs => T.base.toParams (T.base.overridden (T.base.matched i (before 4)) i.overrides)
  { datacenter := T.base.datacenter
    switchClockMs := i.nowMs
    requestClockMs := wrap64 ((T.base.clock (before 7)).getD 0)
    predictionId := T.base.predictionId (before 5)
    resolveRequestId := fun n => T.base.requestId n (before 6)
    evalSwitches := fun i => (T.base.flags (sw i)).flags
    isShadow := fun _ n => T.base.isShadow (sw i) n
    timeZone := T.base.timeZone
    networkType := T.base.networkType
    decodeCursor := T.base.cursor }

theorem query_values (p : Entry.ProtoQuery) (os : List (String × String)) (rt : Entry.RequestType) (v : Entry.ViewerData) (r : Option Int) :
    R.query (T.base.queryAt p os rt v r h) = Entry.buildQuery (envOf R p os rt v r h) rt os p (.ok v) (.ok r) := by
  have but_id : R.query (T.base.queryAt p os rt v r h) =
      { Entry.buildQuery (envOf R p os rt v r h) rt os p (.ok v) (.ok r) with pushToHomePostId := T.base.nonZero p.pushToHomePostId } := by computes
  have same : Entry.buildQuery (envOf R p os rt v r h) rt os p (.ok v) (.ok r) =
      { Entry.buildQuery (envOf R p os rt v r h) rt os p (.ok v) (.ok r) with pushToHomePostId := Entry.nonZero p.pushToHomePostId } := by computes
  rw [but_id, R.nonZero, ← same]

/-- The request of the model. -/
def modelled (e : Endpoint) (s : Entry.StratoContext) (a : Ask) : Entry.Request :=
  if e = .debugPhoenixScores ∧ a.scoresQuery = false then ⟨none, a.overrides, s, []⟩ else ⟨a.query, a.overrides, s, a.candidateIds⟩

theorem requested_model {p : Entry.ProtoQuery} (s : Entry.StratoContext) (ask : asked e a = some p) : Entry.requested e (modelled e s a) = .ok p := by
  obtain ⟨query, os, ids, given⟩ := a
  cases e <;> cases query <;> cases given <;> simp_all [asked, modelled, Entry.requested, Entry.Endpoint.defaultsQuery]

theorem adapt_model (env : Entry.Env) (cursor : env.decodeCursor = T.base.cursor) (s : Entry.StratoContext) (p : Entry.ProtoQuery) (q : Query X)
    (b : q.returnBackboneScores = false) (d : q.isDebugRequest = false) (c : q.seedCandidatePostIds = []) :
    R.query (T.adapt e s p (seedsOf e a) q) = Entry.adjust env e (modelled e s a) p (R.query q) := by
  have cur (q : Query X) : R.query (T.S.withCursor p.cursor q) = Entry.applyCursor env p.cursor (R.query q) := by
    unfold Services.withCursor Entry.applyCursor
    split
    · rfl
    · rw [cursor]
      show _ = match T.base.cursor p.cursor with | some (some c) => _ | _ => _
      change R.query (match T.base.cursor p.cursor with | some (some c) => _ | _ => _) = _
      rcases T.base.cursor p.cursor with _ | _ | c <;> rfl
  obtain ⟨_, _, _, _, _, _, on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := q
  cases b; cases d; cases c
  obtain ⟨query, os, ids, given⟩ := a
  cases e <;> cases given <;> simp only [adapt, followingChange, Services.adjustUrt, cur] <;> cases on <;> rfl

/-- **`Entry.lean` allows the query that the pipeline receives.** This is for its own type of queries, which leaves out the decider and
the fields that `build` only sets to an empty value. -/
theorem sent_model (is : T.sent e m a h = some q) : ∃ env p, asked e a = some p ∧
    Entry.Admits env e (modelled e (T.base.stratoOf m) a) (T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)])).toModel
      (T.base.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)])).toModel (.ok (R.query q)) := by
  obtain ⟨p, v, r, ask, valid, -, hv, hr, rfl⟩ := T.sent_iff.mp is
  obtain ⟨v', sv, ev⟩ := within_settles hv
  obtain ⟨r', sr, er⟩ := within_settles hr
  refine ⟨envOf R p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h, p, ask, v', r', sv, sr, ?_⟩
  have os : (if e.debug then (modelled e (T.base.stratoOf m) a).overrides else []) = overridesOf e a := by
    unfold overridesOf modelled
    by_cases d : e.debug = true
    · rw [ite_eq_left d, ite_eq_left d]; split <;> rfl
    · rw [ite_eq_right d, ite_eq_right d]
  have flat (env : Entry.Env) : Entry.buildQuery env e.requestType (overridesOf e a) p v' r' =
      Entry.buildQuery env e.requestType (overridesOf e a) p (.ok (v.getD T.base.viewerDefault)) (.ok (r.getD none)) := by
    rw [← ev, ← er, R.viewerDefault]; cases v' <;> cases r' <;> rfl
  simp only [Entry.admit, requested_model _ ask, Entry.build, ite_eq_right valid, os, flat]
  rw [adapt_model R (envOf R p (overridesOf e a) e.requestType (v.getD T.base.viewerDefault) (r.getD none) h) rfl _ p _ rfl rfl rfl, query_values R]

end Servers
end HandlerProof
