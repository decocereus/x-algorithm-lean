import ServerProof.Request

/-!
`Entry.lean` is a handwritten model of the same methods, and `RequestFlow` and `FeedComposition` build on it. Here every
response of the text is one that this model allows. `Reading` lists what has to be known about unpublished and unparsed
functions for that.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}

/-- The model has no panics. Here a late panic counts as no answer. -/
def Remote.toModel {α : Type} : Remote (Option α) → Entry.Remote α
  | .returns ms _ a => .returns ms a
  | .panics _ _ | .hangs => .hangs

theorem within_settles {α : Type} {limit : Nat} {r : Remote (Option α)} {a : Option α} (h : r.within limit = some a) :
    ∃ o, Entry.Settles limit r.toModel o ∧ o.get? = a := by
  cases r with
  | returns ms late b =>
    simp only [Remote.within, Option.some.injEq] at h
    by_cases c : ms < limit ∨ late = true
    · rw [ite_eq_left c] at h
      subst h
      exact ⟨.ofReply b, .inl rfl, by cases b <;> rfl⟩
    · rw [ite_eq_right c] at h
      subst h
      exact ⟨.timedOut, .inr ⟨by omega, rfl⟩, rfl⟩
  | panics ms late =>
    by_cases c : ms < limit ∨ late = true
    · simp [Remote.within, c] at h
    · simp only [Remote.within, c, ite_false, Option.some.injEq] at h
      exact ⟨.timedOut, rfl, h⟩
  | hangs =>
    simp only [Remote.within, Option.some.injEq] at h
    exact ⟨.timedOut, rfl, h⟩

/-- The switch inputs of a query that did not come from `build`. No request path has one. -/
def noInputs : Entry.SwitchInputs := ⟨0, "", "", 0, none, [], "", false, none, none, none, "", 0, []⟩

/-- **What the model takes for granted about the outside.** -/
structure Reading (S : Services X K) where
  /-- An item that is neither a post nor a frame. -/
  other : X → Entry.Item
  other_post : ∀ x p, other x ≠ .post p
  /-- The trace of the pipeline, and the one of the response. `pipeline_trace` was not parsed. -/
  trace : X → Entry.Trace
  wire : X → Entry.WireTrace
  wire_trace : ∀ x, wire (S.wireTrace x) = (trace x).wire
  /-- `heads_card::body` was not parsed. -/
  body : ∀ p e s, (S.cardBody p e s).isSome = Entry.wantsCard (.post p)
  viewerDefault : S.viewerDefault = {}
  nonZero : S.nonZero = Entry.nonZero

namespace Reading
variable {S : Services X K} (R : Reading S)

/-- The part of the query that the model has. -/
def query (_ : Reading S) (q : Query X) : Entry.Query where
  userId := q.userId
  clientAppId := q.clientAppId
  countryCode := q.countryCode
  languageCode := q.languageCode
  seenIds := q.seenIds
  servedIds := q.servedIds
  inNetworkOnly := q.inNetworkOnly
  requestType := q.requestType
  isBottomRequest := q.isBottomRequest
  isTopRequest := q.isTopRequest
  mutedKeywords := q.userFeatures.mutedKeywords
  followerCount := q.userFeatures.followerCount
  userRoles := q.userRoles
  switches := (S.flags q.params.x).flags
  requestId := q.requestId
  predictionId := q.predictionId
  requestTimeMs := q.requestTimeMs
  returnBackboneScores := q.returnBackboneScores
  isDebugRequest := q.isDebugRequest
  topicIds := q.topicIds
  excludedTopicIds := q.excludedTopicIds
  excludeVideos := q.excludeVideos
  ipAddress := q.ipAddress
  userAgent := q.userAgent
  timeZone := q.timeZone
  timeZoneName := q.timeZoneName
  networkType := q.deviceNetworkType
  clientVersion := q.clientVersion
  deviceId := q.deviceId
  mobileDeviceId := q.mobileDeviceId
  mobileDeviceAdId := q.mobileDeviceAdId
  deviceState := q.deviceState
  dspClientContext := q.dspClientContext
  ageInYears := q.userAgeInYears
  createdAtMsec := q.userCreatedAtMsec
  resurrectionTimeMs := q.resurrectionTimeMs
  switchInputs := q.fsRecipientInputs.getD noInputs
  subscriptionLevel := q.subscriptionLevel
  isShadowTraffic := q.isShadowTraffic
  isUnderTheHoodRequest := q.isUnderTheHoodRequest
  underTheHoodSettingEnabled := q.underTheHoodSettingEnabled
  underTheHoodTraceLimited := q.underTheHoodTraceLimited
  isPreview := q.isPreview
  isPolling := q.isPolling
  cursor := q.cursor
  requestContext := q.requestContext
  pushToHomePostId := q.pushToHomePostId
  seedCandidatePostIds := q.seedCandidatePostIds

def item : Item X → Entry.Item
  | .post p => .post p
  | .frame f => .frame f
  | .other x => R.other x
  | .unset => .unset

def feedItem (i : FeedItem X) : Entry.FeedItem := ⟨i.position, R.item i.item⟩

def feed (f : Feed X) : Entry.Feed := ⟨f.items.map R.feedItem, f.trace.map R.wire⟩

def client (_ : Reading S) (isIos isAndroid : Int → Bool) : Entry.Client := ⟨S.context, isIos, isAndroid⟩

/-! ## Cards -/

theorem item_post {i : Item X} {p : Entry.Post} (h : R.item i = .post p) : i = .post p := by
  cases i with
  | post q => simpa [item] using h
  | other x => exact absurd h (R.other_post x p)
  | _ => simp [item] at h

theorem attach_agrees (o : Option String) (x : FeedItem X) :
    R.feedItem (match o with | some s => Services.attachTo s x | none => x) = Entry.attach o (R.feedItem x) := by
  obtain ⟨n, i⟩ := x
  cases o with
  | none => simp [Entry.attach]
  | some s => cases i with
    | other x =>
      simp only [Services.attachTo, feedItem, item, Entry.attach]
      split
      · rename_i e; exact absurd e (R.other_post x _)
      · rfl
    | _ => rfl

theorem attach_model (card : Nat → Option String) (reply : Nat → Entry.Outcome (Option String)) (xs : List (FeedItem X)) (k : Nat)
    (same : ∀ i x, xs[i]? = some x → card (k + i) = Entry.cardFor reply (k + i) (R.feedItem x)) :
    (attachFrom card k xs).map R.feedItem = Entry.attachCards reply k (xs.map R.feedItem) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have here := same 0 x rfl
    have next := ih (k + 1) fun i y e => by
      have := same (i + 1) y (by simpa using e)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    rw [Nat.add_zero] at here
    simp only [attachFrom, List.map_cons, Entry.attachCards, next, ← here]
    exact congrArg (· :: _) (R.attach_agrees _ x)

theorem insert_model (card : Nat → Option String) (reply : Nat → Entry.Outcome (Option String)) (xs : List (FeedItem X)) (k occ : Nat)
    (same : ∀ i x, xs[i]? = some x → card (k + i) = Entry.cardFor reply (k + i) (R.feedItem x)) :
    (insertFrom card k occ xs).map R.feedItem = Entry.insertCards reply k occ (xs.map R.feedItem) := by
  induction xs generalizing k occ with
  | nil => rfl
  | cons x xs ih =>
    have here := same 0 x rfl
    have next (occ : Nat) := ih (k + 1) occ fun i y e => by
      have := same (i + 1) y (by simpa using e)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    rw [Nat.add_zero] at here
    simp only [insertFrom, List.map_cons, Entry.insertCards, ← here]
    cases card k with
    | none => simp only [List.map_cons, next]
    | some s => simp only [List.map_cons, next]; rfl

end Reading

namespace Services
variable (S : Services X K)

theorem within_card (r : Remote (Option (Option String))) (h : History X K) {a : Reply} {t : History X K}
    (done : (settleCard r : M (Event X K) Empty Reply) h = .ok a t) : ∃ b, r.within 300 = some b ∧ a.payload? = b.getD none := by
  cases r with
  | returns ms late b =>
    obtain ⟨rfl, -⟩ := ok_pure.mp done
    refine ⟨_, rfl, ?_⟩
    by_cases c : ms < 300 ∨ late = true
    · simp only [c, ite_true]
      rcases b with _ | _ | p <;> rfl
    · simp only [c, ite_false]; rfl
  | panics ms late =>
    by_cases c : ms < 300 ∨ late = true
    · simp [settleCard, c, panic] at done
    · simp only [settleCard, c, ite_false] at done
      obtain ⟨rfl, -⟩ := ok_pure.mp done
      exact ⟨none, by simp [Remote.within, c], rfl⟩
  | hangs =>
    obtain ⟨rfl, -⟩ := ok_pure.mp done
    exact ⟨none, rfl, rfl⟩

/-- The answers for the cards, by the index of the item. Each is one that Jetfuel gave in this request. -/
theorem ask_model (q : Query X) (bs : List (Nat × String)) (up : Ascends bs) {h t : History X K} {rs : List Reply}
    (done : S.askAll q bs h = .ok rs t) : ∃ (card : Nat → Entry.Remote (Option String)) (reply : Nat → Entry.Outcome (Option String)),
      (∀ i, Entry.Settles Entry.cardBudgetMs (card i) (reply i)) ∧
      (∀ b ∈ bs, ∃ h', card b.1 = (S.jetfuel Entry.headsRoute b.2 q h').toModel) ∧
      ∀ i, payloadAt (arrived bs rs) i = if i ∈ bs.map (·.1) then (reply i).get?.getD none else none := by
  induction bs generalizing h t rs with
  | nil => exact ⟨fun _ => .hangs, fun _ => .timedOut, fun _ => rfl, by simp, by simp [arrived, payloadAt]⟩
  | cons b bs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp up
    obtain ⟨r, t1, t2, one, more, -⟩ := ok_bind.mp done
    obtain ⟨rs', t3, t4, all, last, -⟩ := ok_bind.mp more
    obtain ⟨rfl, -⟩ := ok_pure.mp last
    obtain ⟨card, reply, settles, real, at_⟩ := ih rest all
    obtain ⟨a, t5, t6, seen, settled, -⟩ := ok_bind.mp one
    obtain ⟨rfl, -⟩ := ok_observed.mp seen
    obtain ⟨a', w, payload⟩ := within_card _ _ settled
    obtain ⟨o, so, eo⟩ := within_settles w
    let asked := (S.jetfuel Entry.headsRoute b.2 q (h ++ [.call (jetfuelCall Entry.headsRoute b.2 q)])).toModel
    refine ⟨fun i => if i = b.1 then asked else card i, fun i => if i = b.1 then o else reply i, ?_, ?_, ?_⟩
    · intro i
      by_cases e : i = b.1
      · simp only [e, ite_true]; exact so
      · simp only [e, ite_false]; exact settles i
    · intro c m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, ite_eq_left rfl⟩
      · have : c.1 ≠ b.1 := by have := first c m; omega
        obtain ⟨h', e⟩ := real c m
        exact ⟨h', by simp only [this, ite_false]; exact e⟩
    · intro i
      have none_ : ∀ {i}, i ≤ b.1 → payloadAt (arrived bs rs') i = none := by
        intro i le
        rw [at_, ite_eq_right]
        intro m
        obtain ⟨c, m, e⟩ := List.mem_map.mp m
        have := first c m
        omega
      by_cases e : i = b.1
      · subst e
        simp only [List.map_cons, List.mem_cons, true_or, ite_true, eo]
        rw [← payload]
        simp only [arrived, List.zip_cons_cons, List.filterMap_cons] at none_ ⊢
        cases r.payload? with
        | none => exact none_ (Nat.le_refl _)
        | some p => simp [payloadAt]
      · simp only [List.map_cons, List.mem_cons, e, false_or, ite_false]
        rw [← at_ i]
        simp only [arrived, List.zip_cons_cons, List.filterMap_cons]
        cases r.payload? with
        | none => rfl
        | some p => simp [payloadAt, Ne.symm e]

theorem insert_none (xs : List (FeedItem X)) (k occ : Nat) : insertFrom (fun _ => none) k occ xs = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [insertFrom, ih]

theorem attach_none (xs : List (FeedItem X)) (k : Nat) : attachFrom (fun _ => none) k xs = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [attachFrom, ih]

theorem mem_bodies (R : Reading S) (exact supplementary : Bool) (items : List (FeedItem X)) (i : Nat) (x : FeedItem X) (at_ : items[i]? = some x) :
    i ∈ (S.bodies exact supplementary items).map (·.1) ↔ Entry.wantsCard (R.feedItem x).item = true := by
  have wants : Entry.wantsCard (R.feedItem x).item = (S.bodyOf exact supplementary x).isSome := by
    obtain ⟨n, i⟩ := x
    cases i with
    | post p => exact (R.body _ _ _).symm
    | other x =>
      show Entry.wantsCard (R.other x) = false
      cases e : R.other x with
      | post p => exact absurd e (R.other_post x p)
      | _ => rfl
    | _ => rfl
  rw [wants]
  simp only [bodies, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨⟨y, j⟩, m, b, e, rfl⟩, rfl⟩
    have : items[j]? = some y := by simpa using List.mem_zipIdx_iff_getElem?.mp m
    rw [at_] at this
    cases this
    simp [e]
  · intro h
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, ⟨(x, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using at_), b, e, rfl⟩, rfl⟩

/-- **`add_cards` is `Entry.addCards`.** -/
theorem cards_model (R : Reading S) (q : Query X) (items : List (FeedItem X)) {h t : History X K} {ys : List (FeedItem X)}
    (done : S.addCards q items h = .ok ys t) : ∃ (card : Nat → Entry.Remote (Option String)) (reply : Nat → Entry.Outcome (Option String)),
      (∀ i, Entry.Settles Entry.cardBudgetMs (card i) (reply i)) ∧
      (∀ b ∈ S.bodies (S.switches q).exactPostHeads (S.switches q).supplementaryFrame items,
        ∃ h', card b.1 = (S.jetfuel Entry.headsRoute b.2 q h').toModel) ∧
      ys.map R.feedItem = Entry.addCards (S.switches q) reply (items.map R.feedItem) := by
  unfold addCards at done
  generalize ex : (S.switches q).exactPostHeads = exact at done
  generalize su : (S.switches q).supplementaryFrame = sup at done
  have asked : ∃ rs t', S.askAll q (S.bodies exact sup items) h = .ok rs t' ∧
      ys = placed sup items (arrived (S.bodies exact sup items) rs) := by
    split at done
    · rename_i e
      obtain ⟨rfl, -⟩ := ok_pure.mp done
      refine ⟨[], [], by rw [e]; rfl, ?_⟩
      rw [placed_eq, e]
      cases sup
      · exact (insert_none _ _ _).symm
      · exact (attach_none _ _).symm
    · obtain ⟨rs, t1, _, all, last, -⟩ := ok_bind.mp done
      obtain ⟨rfl, -⟩ := ok_pure.mp last
      exact ⟨rs, t1, all, rfl⟩
  obtain ⟨rs, t', all, rfl⟩ := asked
  obtain ⟨card, reply, settles, real, at_⟩ := S.ask_model q _ (bodies_ascend S _ _ _) all
  refine ⟨card, reply, settles, real, ?_⟩
  have same : ∀ i x, items[i]? = some x → payloadAt (arrived (S.bodies exact sup items) rs) (0 + i) = Entry.cardFor reply (0 + i) (R.feedItem x) := by
    intro i x e
    rw [Nat.zero_add, at_, Entry.cardFor]
    have m := S.mem_bodies R exact sup items i x e
    by_cases w : Entry.wantsCard (R.feedItem x).item = true
    · rw [ite_eq_left (m.mpr w), ite_eq_left w]
    · rw [ite_eq_right (fun k => w (m.mp k)), ite_eq_right w]
  rw [placed_eq, Entry.addCards, su]
  cases sup
  · exact R.insert_model _ _ _ _ _ same
  · exact R.attach_model _ _ _ _ same

end Services

/-! ## The whole feed -/

/-- The replies of the model come from the services of this request. -/
structure Real (S : Services X K) (p : Entry.ProtoQuery) (h : History X K) (calls : Entry.Calls) : Prop where
  viewer : calls.viewer = (S.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)])).toModel
  resurrection : calls.resurrection =
    (S.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)])).toModel

namespace Reading
variable {S : Services X K} (R : Reading S) (isIos isAndroid : Int → Bool)

/-- What the pipeline of the model gives: the answer of the runner, and the trace that it left. -/
def output (r : Answer X) (s : Option X) : Entry.PipelineOutput := ⟨R.query r.query, r.selected.map R.feedItem, s.map R.trace⟩

/-- The rest of the calls of the model, for a finished feed. If the trace frame was asked for, `Entry.Finishes` rules out
that its call hangs. -/
def Finished (_ : Reading S) (r : Answer X) (trace : Entry.Remote (Option String)) (card : Nat → Entry.Remote (Option String)) : Prop :=
  (∀ b ∈ S.bodies (S.switches r.query).exactPostHeads (S.switches r.query).supplementaryFrame r.selected,
    S.showsCards r.query = true → ∃ h, card b.1 = (S.jetfuel Entry.headsRoute b.2 r.query h).toModel) ∧
  (trace = .hangs ∨ ∃ x h, trace = (S.jetfuel Entry.traceRoute (S.traceBody x) r.query h).toModel)

theorem shows_model (q : Query X) : Entry.showsTraceFrame (R.client isIos isAndroid) (R.query q) = S.showsTrace q := by
  simp only [Entry.showsTraceFrame, Services.showsTrace, Services.visible, query, client, Bool.and_assoc]

theorem heads_model (q : Query X) : Entry.headsShown (R.query q) = S.showsCards q := by
  simp only [Entry.headsShown, Entry.headsEligible, Services.showsCards, Services.eligible, query]

/-- **`get_for_you_feed` after the pipeline is `Entry.finish`.** -/
theorem finish_model (r : Answer X) (s : Option X) {h t : History X K} {f : Feed X} (done : S.finished (r, s) h = .ok f t) :
    ∃ trace card, R.Finished r trace card ∧ ∀ v u, Entry.Finishes (R.client isIos isAndroid)
      ⟨v, u, trace, card⟩ (R.output r s) (R.feed f) := by
  unfold Services.finished at done
  obtain ⟨frame, t1, t2, traced, rest, -⟩ := ok_bind.mp done
  have traced := beside_ok.mp traced
  obtain ⟨items, t3, t4, carded, last, -⟩ := ok_bind.mp rest
  obtain ⟨rfl, -⟩ := ok_pure.mp last
  have cards : ∃ (card : Nat → Entry.Remote (Option String)) (reply : Nat → Entry.Outcome (Option String)),
      (∀ i, Entry.Settles Entry.cardBudgetMs (card i) (reply i)) ∧
      (∀ b ∈ S.bodies (S.switches r.query).exactPostHeads (S.switches r.query).supplementaryFrame r.selected,
        S.showsCards r.query = true → ∃ h, card b.1 = (S.jetfuel Entry.headsRoute b.2 r.query h).toModel) ∧
      items.map R.feedItem = if S.showsCards r.query then Entry.addCards (S.switches r.query) reply (r.selected.map R.feedItem)
        else r.selected.map R.feedItem := by
    unfold Services.cardBlock at carded
    split at carded
    · rename_i on
      obtain ⟨card, reply, a, b, c⟩ := S.cards_model R _ _ carded
      exact ⟨card, reply, a, fun x m _ => b x m, by rw [ite_eq_left on]; exact c⟩
    · rename_i off
      obtain ⟨rfl, -⟩ := ok_pure.mp carded
      exact ⟨fun _ => .hangs, fun _ => .timedOut, fun _ => rfl, fun _ _ k => absurd k off, (ite_eq_right off).symm⟩
  have frames : ∃ (trace : Entry.Remote (Option String)) (reply : Entry.Outcome (Option String)),
      (Entry.requestsTraceFrame (R.client isIos isAndroid) (R.output r s) = true → Entry.Awaited trace reply) ∧
      (trace = .hangs ∨ ∃ x h, trace = (S.jetfuel Entry.traceRoute (S.traceBody x) r.query h).toModel) ∧
      frame = (if S.showsTrace r.query && s.isSome then reply.get?.getD none else none).map fun p => Entry.cardFrame Entry.traceRoute p 0 := by
    unfold Services.traceBlock at traced
    cases s with
    | none =>
      have : S.rendered r.query none = none := by simp [Services.rendered]
      simp only [this, Option.filter_none] at traced
      obtain ⟨rfl, -⟩ := ok_pure.mp traced
      exact ⟨.hangs, .timedOut, by simp [Entry.requestsTraceFrame, output], .inl rfl, by simp⟩
    | some x =>
      cases c : S.showsTrace r.query with
      | false =>
        have : (S.rendered r.query (some x)).filter (fun _ => S.showsTrace r.query) = none := by
          cases S.rendered r.query (some x) <;> simp [c]
        simp only [this] at traced
        obtain ⟨rfl, -⟩ := ok_pure.mp traced
        exact ⟨.hangs, .timedOut, by simp [Entry.requestsTraceFrame, output, shows_model, c], .inl rfl, by simp⟩
      | true =>
        have : (S.rendered r.query (some x)).filter (fun _ => S.showsTrace r.query) = some (S.wireTrace x) := by
          simp [Services.rendered, c]
        simp only [this, Services.fetchTrace] at traced
        obtain ⟨a, _, _, seen, given, -⟩ := ok_bind.mp traced
        obtain ⟨e, -⟩ := ok_observed.mp seen
        cases a with
        | returns ms late a =>
          obtain ⟨rfl, -⟩ := ok_pure.mp given
          refine ⟨.returns ms a, .ofReply a, fun _ => rfl, .inr ⟨_, _, by rw [show S.jetfuel _ _ _ _ = _ from e.symm]; rfl⟩, ?_⟩
          rcases a with _ | _ | a <;> rfl
        | panics => cases given
        | hangs => cases given
  obtain ⟨card, reply, settles, real, ei⟩ := cards
  obtain ⟨trace, answer, awaits, given, ef⟩ := frames
  refine ⟨trace, card, ⟨real, given⟩, fun v u => ⟨answer, reply, awaits, settles, ?_⟩⟩
  have shown : (if S.showsTrace r.query || r.query.isUnderTheHoodRequest then (s.map R.trace).map Entry.Trace.wire else none) =
      (S.rendered r.query s).map R.wire := by
    simp only [Services.rendered]
    split
    · cases s <;> simp [R.wire_trace]
    · rfl
  have some_ : (S.showsTrace r.query && ((S.rendered r.query s).map R.wire).isSome) = (S.showsTrace r.query && s.isSome) := by
    cases c : S.showsTrace r.query <;> cases s <;> simp [Services.rendered, c]
  simp only [Entry.finish, output, shows_model, heads_model, feed]
  rw [show (R.query r.query).isUnderTheHoodRequest = r.query.isUnderTheHoodRequest from rfl,
    show (R.query r.query).switches = S.switches r.query from rfl, shown, some_, ← ei, ef]
  congr 1
  · cases (if (S.showsTrace r.query && s.isSome) = true then answer.get?.getD none else none) <;> rfl
  · cases r.query.isUnderTheHoodRequest <;> rfl

/-! ## The query -/

/-- The environment of the model for one request. -/
def env (_ : Reading S) (p : Entry.ProtoQuery) (os : List (String × String)) (v : Entry.ViewerData) (r : Option Int) (h : History X K) : Entry.Env :=
  let i := S.matchedOn p os .forYou v r h
  let before (n : Nat) := h ++ (Services.buildCalls p i).take n
  let sw := fun i : Entry.SwitchInputs => S.toParams (S.overridden (S.matched i (before 4)) i.overrides)
  { datacenter := S.datacenter
    switchClockMs := i.nowMs
    requestClockMs := wrap64 ((S.clock (before 7)).getD 0)
    predictionId := S.predictionId (before 5)
    resolveRequestId := fun n => S.requestId n (before 6)
    evalSwitches := fun i => (S.flags (sw i)).flags
    isShadow := fun _ n => S.isShadow (sw i) n
    timeZone := S.timeZone
    networkType := S.networkType
    decodeCursor := S.cursor }

theorem query_values (p : Entry.ProtoQuery) (os : List (String × String)) (h : History X K) (v : Entry.ViewerData) (r : Option Int) :
    R.query (S.queryAt p os .forYou v r h) = Entry.buildQuery (R.env p os v r h) .forYou os p (.ok v) (.ok r) := by
  have but_id : R.query (S.queryAt p os .forYou v r h) =
      { Entry.buildQuery (R.env p os v r h) .forYou os p (.ok v) (.ok r) with pushToHomePostId := S.nonZero p.pushToHomePostId } := by computes
  have same : Entry.buildQuery (R.env p os v r h) .forYou os p (.ok v) (.ok r) =
      { Entry.buildQuery (R.env p os v r h) .forYou os p (.ok v) (.ok r) with pushToHomePostId := Entry.nonZero p.pushToHomePostId } := by computes
  rw [but_id, R.nonZero, ← same]

/-- **`build` makes the query of `Entry.buildQuery`.** -/
theorem query_model (p : Entry.ProtoQuery) (os : List (String × String)) (h : History X K) (v : Entry.Outcome Entry.ViewerData)
    (r : Entry.Outcome (Option Int)) : R.query (S.queryAt p os .forYou (v.get?.getD S.viewerDefault) (r.get?.getD none) h) =
      Entry.buildQuery (R.env p os (v.get?.getD S.viewerDefault) (r.get?.getD none) h) .forYou os p v r := by
  have flat (e : Entry.Env) : Entry.buildQuery e .forYou os p v r =
      Entry.buildQuery e .forYou os p (.ok (v.get?.getD S.viewerDefault)) (.ok (r.get?.getD none)) := by
    rw [R.viewerDefault]; cases v <;> cases r <;> rfl
  rw [flat]
  generalize v.get?.getD S.viewerDefault = v'
  generalize r.get?.getD none = r'
  exact R.query_values p os h v' r'

/-- The method of the model. -/
def endpoint (debug urt : Bool) : Entry.Endpoint :=
  if debug then if urt then .debugForYouUrt else .debugForYou else if urt then .forYouUrt else .forYou

/-- What the method changes in the query. -/
def adapted (S : Services X K) (debug urt : Bool) (s : Entry.StratoContext) (p : Entry.ProtoQuery) (q : Query X) : Query X :=
  let q := if debug then { q with returnBackboneScores := true } else q
  if urt then S.adjustUrt s p q else q

theorem adjust_model (debug urt : Bool) (s : Entry.StratoContext) (p : Entry.ProtoQuery) (os : List (String × String)) (v : Entry.ViewerData)
    (r : Option Int) (h : History X K) :
    R.query (adapted S debug urt s p (S.queryAt p os .forYou v r h)) =
      Entry.adjust (R.env p os v r h) (endpoint debug urt) ⟨some p, os, s, []⟩ p (R.query (S.queryAt p os .forYou v r h)) := by
  have cursor (q : Query X) : R.query (S.withCursor p.cursor q) = Entry.applyCursor (R.env p os v r h) p.cursor (R.query q) := by
    unfold Services.withCursor Entry.applyCursor
    split
    · rfl
    · show _ = match S.cursor p.cursor with | some (some c) => _ | _ => _
      rcases S.cursor p.cursor with _ | _ | c <;> rfl
  generalize made : S.queryAt p os .forYou v r h = q
  have a : q.returnBackboneScores = false := by rw [← made]; rfl
  have b : q.isDebugRequest = false := by rw [← made]; rfl
  have c : q.seedCandidatePostIds = [] := by rw [← made]; rfl
  obtain ⟨_, _, _, _, _, _, on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := q
  cases a; cases b; cases c
  cases debug <;> cases urt <;> simp only [adapted, Services.adjustUrt, Bool.false_eq_true, ite_true, ite_false, cursor] <;> cases on <;> rfl

/-! ## The methods -/

/-- A pipeline of the model that allows every answer of the runner. -/
def Allows (P : Entry.Pipeline) : Prop := ∀ q h r t, S.stages q h = .ok r t →
  P (R.query q) (R.output r ((S.summary (h ++ t ++ [.call Services.summaryCall])).map S.finishTrace))

variable {P : Entry.Pipeline} (allows : R.Allows P)
include allows

theorem feed_model {q : Query X} {h t : History X K} {f : Feed X} (done : S.feed q h = .ok f t) :
    ∃ trace card, (q.userId ∉ Entry.testUsers → ∃ r t', S.stages q h = .ok r t' ∧ R.Finished r trace card) ∧ ∀ v u, Entry.FeedFor (R.client isIos isAndroid) P ⟨v, u, trace, card⟩ (R.query q) (R.feed f) := by
  rw [Services.feed] at done
  split at done
  · rename_i m
    obtain ⟨rfl, -⟩ := ok_pure.mp done
    exact ⟨.hangs, fun _ => .hangs, fun k => absurd m k, fun _ _ => by rw [Entry.FeedFor, ite_eq_left (show (R.query q).userId ∈ _ from m)]; rfl⟩
  · rename_i m
    obtain ⟨⟨r, s⟩, t1, t2, traced, finish, -⟩ := ok_bind.mp done
    obtain ⟨r', t3, t4, ran, k, -⟩ := ok_bind.mp traced
    obtain ⟨s', t5, t6, seen, l, -⟩ := ok_bind.mp k
    obtain ⟨rfl, -⟩ := ok_observed.mp seen
    obtain ⟨pair, -⟩ := ok_pure.mp l
    injection pair with k1 k2
    subst k1
    obtain ⟨trace, card, drawn, all⟩ := R.finish_model isIos isAndroid _ _ finish
    refine ⟨trace, card, fun _ => ⟨_, _, ran, drawn⟩, fun v u => ?_⟩
    rw [Entry.FeedFor, ite_eq_right (show ¬ (R.query q).userId ∈ _ from m)]
    refine ⟨_, allows _ _ _ _ ran, ?_⟩
    have := all v u
    rw [← k2] at this
    exact this
omit allows

theorem admits_model {debug urt : Bool} {s : Entry.StratoContext} {p : Entry.ProtoQuery} {os : List (String × String)} (plain : debug = false → os = [])
    {h t : History X K} {q : Query X} (a : S.Admitted p os .forYou h q t) : ∃ env : Entry.Env, ∀ calls, Real S p h calls →
      Entry.Admits env (endpoint debug urt) ⟨some p, os, s, []⟩ calls.viewer calls.resurrection (.ok (R.query (adapted S debug urt s p q))) := by
  obtain ⟨valid, v, r, hv, hr, rfl, -⟩ := a
  obtain ⟨v', sv, ev⟩ := within_settles hv
  obtain ⟨r', sr, er⟩ := within_settles hr
  refine ⟨R.env p os (v.getD S.viewerDefault) (r.getD none) h, fun calls real => ⟨v', r', by rw [real.viewer]; exact sv, by rw [real.resurrection]; exact sr, ?_⟩⟩
  have o : (if (endpoint debug urt).debug then os else []) = os := by cases debug <;> cases urt <;> simp [endpoint, Entry.Endpoint.debug, plain]
  have k : (endpoint debug urt).requestType = .forYou := by cases debug <;> cases urt <;> rfl
  simp only [Entry.admit, Entry.requested, Entry.build, ite_eq_right valid, o, k, adjust_model]
  rw [← ev, ← er, query_model]

/-- **All replies of the model come from the services of this request.** `adapt` is what the method changes in the query. -/
structure Replies (p : Entry.ProtoQuery) (os : List (String × String)) (adapt : Query X → Query X) (h : History X K) (calls : Entry.Calls) : Prop
    extends Real S p h calls where
  jetfuel : ∀ q t, S.Admitted p os .forYou h q t → (adapt q).userId ∉ Entry.testUsers →
    ∃ r t', S.stages (adapt q) (h ++ t) = .ok r t' ∧ R.Finished r calls.traceFrame calls.card

theorem Replies.of {p : Entry.ProtoQuery} {os : List (String × String)} {adapt : Query X → Query X} {h t : History X K} {calls : Entry.Calls}
    {q : Query X} (a : S.Admitted p os .forYou h q t) (real : Real S p h calls) (rest : (adapt q).userId ∉ Entry.testUsers →
      ∃ r t', S.stages (adapt q) (h ++ t) = .ok r t' ∧ R.Finished r calls.traceFrame calls.card) : R.Replies p os adapt h calls := by
  refine ⟨real, fun q' t' a' n => ?_⟩
  have := a.built.symm.trans a'.built
  injection this with e1 e2
  injection e1 with e1
  subst e1 e2
  exact rest n

theorem Replies.refused {p : Entry.ProtoQuery} {os : List (String × String)} {adapt : Query X → Query X} {h t : History X K} {calls : Entry.Calls}
    {e : Entry.Status} (no : Refused (some p) e t) (real : Real S p h calls) : R.Replies p os adapt h calls := by
  refine ⟨real, fun q' t' a _ => ?_⟩
  rcases no with ⟨-, ⟨k, -⟩ | ⟨p', k, zero, -⟩⟩
  · cases k
  · cases k; exact absurd zero a.viewer

/-- Calls whose profile replies are those of the request. -/
def asks (p : Entry.ProtoQuery) (h : History X K) : Entry.Calls where
  viewer := (S.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)])).toModel
  resurrection := (S.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)])).toModel
  traceFrame := .hangs
  card _ := .hangs

theorem refused_model {debug urt : Bool} {s : Entry.StratoContext} {p : Option Entry.ProtoQuery} {os : List (String × String)} {e : Entry.Status}
    {t : History X K} (no : Refused p e t) (env : Entry.Env) (viewer : Entry.Remote Entry.ViewerData) (resurrection : Entry.Remote (Option Int)) :
    Entry.Admits env (endpoint debug urt) ⟨p, os, s, []⟩ viewer resurrection (.error e) := by
  refine ⟨_, _, Entry.settled_settles _ _, Entry.settled_settles _ _, ?_⟩
  rcases no with ⟨-, ⟨rfl, rfl⟩ | ⟨p', rfl, zero, rfl⟩⟩
  · cases debug <;> cases urt <;> rfl
  · simp only [Entry.admit, Entry.requested, Entry.build, ite_eq_left zero]
include allows

/-- The handlers without a timeline, with what they pass on. -/
theorem serves_model {debug : Bool} {s : Entry.StratoContext} {p : Option Entry.ProtoQuery} {os : List (String × String)}
    (plain : debug = false → os = []) {h t : History X K} {r : Except Entry.Status (Feed X)}
    (done : (S.admitted p os >>= fun
      | .ok q => S.feed (adapted S debug false s (p.getD {}) q) >>= fun f => pure (.ok f)
      | .error s => pure (.error s)) h = .ok r t) :
    ∃ env calls, (∀ p', p = some p' → R.Replies p' os (adapted S debug false s p') h calls) ∧
      Entry.Serves env (R.client isIos isAndroid) P (endpoint debug false) ⟨p, os, s, []⟩ calls (r.map R.feed) := by
  obtain ⟨a, t1, t2, admitted, rest, -⟩ := ok_bind.mp done
  rcases admitted_cases admitted with ⟨err, rfl, no⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, -⟩ := ok_pure.mp rest
    let p' := p.getD {}
    exact ⟨R.env p' os {} none h, asks p' h, fun _ e => by cases e; exact Replies.refused R no ⟨rfl, rfl⟩, _, refused_model no _ _ _, rfl⟩
  · obtain ⟨f, t3, t4, fed, last, -⟩ := ok_bind.mp rest
    obtain ⟨rfl, -⟩ := ok_pure.mp last
    obtain ⟨trace, card, drawn, feed⟩ := R.feed_model isIos isAndroid allows fed
    obtain ⟨env, admits⟩ := R.admits_model (urt := false) (s := s) plain ok
    have real : Real S p' h ⟨_, _, trace, card⟩ := ⟨rfl, rfl⟩
    exact ⟨env, _, fun _ e => by cases e; exact Replies.of R ok real drawn, _, admits _ real, _, feed _ _, rfl⟩

/-- **`get_for_you_feed` is `Entry.Serves`.** Every response of the text is one that the handwritten model allows for
the endpoint `forYou`, with replies that the services gave in this request. -/
theorem for_you_model (s : Entry.StratoContext) {p : Option Entry.ProtoQuery} {h t : History X K} {r : Except Entry.Status (Feed X)}
    (done : S.serve p h = .ok r t) : ∃ env calls, (∀ p', p = some p' → R.Replies p' [] (fun q => q) h calls) ∧
      Entry.Serves env (R.client isIos isAndroid) P .forYou ⟨p, [], s, []⟩ calls (r.map R.feed) :=
  R.serves_model (debug := false) (s := s) isIos isAndroid allows (fun _ => rfl) done

theorem for_you_debug_model (s : Entry.StratoContext) {p : Option Entry.ProtoQuery} {os : List (String × String)} {h t : History X K}
    {r : Except Entry.Status (Feed X)} (done : S.serveDebug p os h = .ok r t) : ∃ env calls, (∀ p', p = some p' → R.Replies p' os (fun q => { q with returnBackboneScores := true }) h calls) ∧
      Entry.Serves env (R.client isIos isAndroid) P .debugForYou ⟨p, os, s, []⟩ calls (r.map R.feed) :=
  R.serves_model (debug := true) (s := s) isIos isAndroid allows (fun e => by cases e) done

/-! ## Timelines -/

omit allows in
/-- What the model takes for granted about `make_urt_timeline` and the encoder, which were not parsed. -/
structure Timelines (isIos isAndroid : Int → Bool) (serializes : Entry.Timeline → Bool) where
  bytes : X → Entry.Timeline
  line : ∀ q f h, ∃ nowId, let t := Entry.timeline (R.client isIos isAndroid) nowId .home (Entry.forYouInput (R.client isIos isAndroid) (R.query q)) (f.items.map R.feedItem)
    match S.serialize (S.timeline (S.timelineArgs q f) h) with
    | some b => serializes t = true ∧ bytes b = t
    | none => serializes t = false

theorem urt_model {serializes : Entry.Timeline → Bool} (T : R.Timelines isIos isAndroid serializes) {debug : Bool} {s : Entry.StratoContext}
    {p : Option Entry.ProtoQuery} {os : List (String × String)} (plain : debug = false → os = []) {h t : History X K} {r : Except Entry.Status X}
    (done : (S.admitted p os >>= fun
      | .ok q => S.feedUrt (adapted S debug true s (p.getD {}) q)
      | .error s => pure (.error s)) h = .ok r t) :
    ∃ env nowId calls, (∀ p', p = some p' → R.Replies p' os (adapted S debug true s p') h calls) ∧
      Entry.ServesUrt env (R.client isIos isAndroid) nowId serializes P (endpoint debug true) ⟨p, os, s, []⟩ calls (r.map T.bytes) := by
  obtain ⟨a, t1, t2, admitted, rest, -⟩ := ok_bind.mp done
  rcases admitted_cases admitted with ⟨err, rfl, no⟩ | ⟨p', q, rfl, rfl, ok⟩
  · obtain ⟨rfl, -⟩ := ok_pure.mp rest
    let p' := p.getD {}
    exact ⟨R.env p' os {} none h, 0, asks p' h, fun _ e => by cases e; exact Replies.refused R no ⟨rfl, rfl⟩, _, refused_model no _ _ _, rfl⟩
  · obtain ⟨f, t3, t4, fed, more, -⟩ := ok_bind.mp rest
    obtain ⟨a, t5, t6, seen, last, -⟩ := ok_bind.mp more
    obtain ⟨rfl, -⟩ := ok_observed.mp seen
    obtain ⟨rfl, -⟩ := ok_pure.mp last
    obtain ⟨trace, card, drawn, feed⟩ := R.feed_model isIos isAndroid allows fed
    obtain ⟨env, admits⟩ := R.admits_model (urt := true) (s := s) plain ok
    have real : Real S p' h ⟨_, _, trace, card⟩ := ⟨rfl, rfl⟩
    obtain ⟨nowId, line⟩ := T.line _ f _
    refine ⟨env, nowId, _, fun _ e => by cases e; exact Replies.of R ok real drawn, _, admits _ real, _, feed _ _, ?_⟩
    simp only [id] at line ⊢
    split at line <;> rename_i e
    · rw [e]
      simp only [Except.map, line.2]
      exact (ite_eq_left line.1).symm
    · rw [e]
      exact (ite_eq_right (by intro k; exact Bool.noConfusion (k.symm.trans line))).symm

/-- **`get_for_you_feed_urt` is `Entry.ServesUrt`.** -/
theorem for_you_urt_model {serializes : Entry.Timeline → Bool} (T : R.Timelines isIos isAndroid serializes) {m : X} {p : Option Entry.ProtoQuery}
    {h t : History X K} {r : Except Entry.Status X} (done : S.serveUrt m p h = .ok r t) :
    ∃ env nowId calls, (∀ p', p = some p' → R.Replies p' [] (S.adjustUrt (S.stratoOf m) p') h calls) ∧
      Entry.ServesUrt env (R.client isIos isAndroid) nowId serializes P .forYouUrt ⟨p, [], S.stratoOf m, []⟩ calls (r.map T.bytes) :=
  R.urt_model (debug := false) (s := S.stratoOf m) isIos isAndroid allows T (fun _ => rfl) done

theorem for_you_urt_debug_model {serializes : Entry.Timeline → Bool} (T : R.Timelines isIos isAndroid serializes) {m : X}
    {p : Option Entry.ProtoQuery} {os : List (String × String)} {h t : History X K} {r : Except Entry.Status X}
    (done : S.serveUrtDebug m p os h = .ok r t) :
    ∃ env nowId calls, (∀ p', p = some p' → R.Replies p' os (fun q => S.adjustUrt (S.stratoOf m) p' { q with returnBackboneScores := true }) h calls) ∧
      Entry.ServesUrt env (R.client isIos isAndroid) nowId serializes P .debugForYouUrt ⟨p, os, S.stratoOf m, []⟩ calls (r.map T.bytes) :=
  R.urt_model (debug := true) (s := S.stratoOf m) isIos isAndroid allows T (fun e => by cases e) done

end Reading
end ServerProof
