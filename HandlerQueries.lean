import HandlerProof.Refused

/-!
**The query that each method hands to its pipeline**, for every request to each of the twelve gRPC methods of `home-mixer/server.rs`, from
their exact Rust text.

`QueryBuilder::build` makes a query, and most methods change it before a pipeline gets it. `ServerPath.lean` proves both for the
four For You methods. Here are the other eight, with the methods of the four servers behind them, up to the call of
`execute_stages`. The statements below cover all twelve.

Main theorems: `handed` and `query_of_request`. In the release two sources run a pipeline inside a pipeline, with the hydrated query. That
query is not described here. The flag `in_network_only` is a field of the query. Nothing here says which posts a pipeline returns for it.
-/
namespace HandlerQueries
open Bridge (Rs)
open ServerProof HandlerProof
open ForYou
open Entry (Endpoint)

section
variable {X K : Type} (T : Servers X K) {n : Nat} {e : Endpoint} {m : X} {a : Ask} {h : History X K} {q : Query X}

/-! ## 1. Every request -/

/-- **entry-1. The query that each method hands to its pipeline.** In a request to any method, the first query that a pipeline receives is
`T.sent e m a h`, and it is the pipeline of this method that receives it. All later ones are those that this pipeline hands on while it
runs, as For You does in the release. If `sent` is `none`, no pipeline receives any. `sent_none` says when that is, and
`received_fields` and `received_urt` say what is in the query. `always_ends` gives `ends`. -/
theorem handed (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) (ends : T.handle n e m a h ≠ .stuck) :
    match T.sent e m a h with
    | none => receptions (eventsOf (T.handle n e m a h)) = []
    | some q => ∃ calls, receptions calls = [] ∧ receptions (eventsOf (T.handle n e m a h)) =
        (pipeOf e, q) :: receptions (eventsOf (T.ran e q (h ++ (calls ++ [.call (stagesCall (pipeOf e) q)])))) := T.handed n e m a h ends

/-- Every request has a meaning, if each pipeline answers, panics or hangs. -/
theorem always_ends (pipes : T.Ends) (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) : T.handle n e m a h ≠ .stuck :=
  T.request_total pipes n e m a h

/-- **With pipelines that ask no other,** the query `sent` is the only one that any pipeline receives. This is not so for For You, Ranked
Following and Following in the release. `handed` covers them. -/
theorem received (inner : T.Inner) (n : Nat) (e : Endpoint) (m : X) (a : Ask) (h : History X K) :
    receptions (eventsOf (T.handle n e m a h)) = ((T.sent e m a h).map fun q => (pipeOf e, q)).toList :=
  T.received_query inner n e m a h

/-- **When no pipeline receives a query:** the query is missing and the method does not replace it, the viewer is 0, the viewer is a test
user, or a profile client panics in time. An error, a timeout or silence of the profile clients is not in this list. -/
theorem sent_none : T.sent e m a h = none ↔ asked e a = none ∨ ∃ p, asked e a = some p ∧
    (p.viewerId = 0 ∨ p.viewerId ∈ Entry.testUsers ∨ T.base.viewerReply p h = none ∨ T.base.revivedReply p h = none) := by
  unfold Servers.sent
  cases ask : asked e a with
  | none => simp
  | some p =>
    simp only [reduceCtorEq, Option.some.injEq, exists_eq_left', false_or]
    by_cases valid : p.viewerId = 0
    · simp [valid]
    by_cases test : p.viewerId ∈ Entry.testUsers
    · simp [test]
    · simp only [valid, test, or_self, ite_false, false_or]
      cases T.base.viewerReply p h <;> cases T.base.revivedReply p h <;> simp

/-- **What the requests without a pipeline get.** A missing query and viewer 0 are refused without a call. A profile client that panics
takes the request with it. -/
theorem stopped (n : Nat) :
    (asked e a = none → T.handle n e m a h = .ok (.err (statusV (.invalidArgument "query must be specified")), []) []) ∧
    ∀ p, asked e a = some p →
      (p.viewerId = 0 → T.handle n e m a h = .ok (.err (statusV (.invalidArgument "viewer_id must be specified")), []) []) ∧
      (p.viewerId ≠ 0 → T.base.viewerReply p h = none ∨ T.base.revivedReply p h = none → ∃ t, T.handle n e m a h = .panic t) := by
  constructor
  · intro ask; rw [Servers.request_eq, Servers.path, ask]
  · intro p ask
    rw [Servers.request_eq, Servers.path, ask]
    constructor
    · intro zero; simp only [zero, ite_true]
    · intro valid bad
      simp only [valid, ite_false]
      cases hv : T.base.viewerReply p h with
      | none => exact ⟨_, rfl⟩
      | some v => cases hr : T.base.revivedReply p h with
        | none => exact ⟨_, rfl⟩
        | some r => rw [hv, hr] at bad; rcases bad with bad | bad <;> cases bad

/-- **Test users.** `build` runs for them, with its calls. Then the method answers with an empty message, and no pipeline is asked. -/
theorem test_user {p : Entry.ProtoQuery} {v : Option Entry.ViewerData} {r : Option (Option Int)} (ask : asked e a = some p)
    (test : p.viewerId ∈ Entry.testUsers) (hv : T.base.viewerReply p h = some v) (hr : T.base.revivedReply p h = some r) :
    ∃ q calls, receptions calls = [] ∧ T.handle n e m a h = (T.reply e m (T.empty e q) (h ++ calls)).after calls := by
  have valid : p.viewerId ≠ 0 := by intro z; rw [z] at test; revert test; decide
  let v' := v.getD T.base.viewerDefault
  refine ⟨T.adapt e (T.base.stratoOf m) p (seedsOf e a) (T.base.queryAt p (overridesOf e a) e.requestType v' (r.getD none) h), _,
    Servers.build_quiet p (T.base.matchedOn p (overridesOf e a) e.requestType v' (r.getD none) h), ?_⟩
  rw [Servers.request_eq, Servers.path, ask]
  simp only [valid, test, ite_false, ite_true, hv, hr]
  rfl

/-- **What is in the query.** `v` is the reply of the profile service that `build` used, `none` after an error, a timeout or silence. Then
`viewerDefault` takes its place. `profile_used` says which replies are used. -/
theorem received_fields (is : T.sent e m a h = some q) : ∃ p v, asked e a = some p ∧ T.base.viewerReply p h = some v ∧
    (q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨
      (v.getD T.base.viewerDefault).allowForYouRecommendations = some false) ∧
    q.returnBackboneScores = (e.debug && e != .debugPhoenixScores) ∧ q.isDebugRequest = (e == .debugScoredPosts) ∧
    q.seedCandidatePostIds = seedsOf e a ∧ q.requestType = e.requestType ∧ q.userId = p.viewerId := T.sent_fields is

/-- **What the four URT methods add** to the query of `build`. The device IDs are those of the header, also if it has none. -/
theorem received_urt (is : T.sent e m a h = some q) (urt : e.urt = true) :
    ∃ p, asked e a = some p ∧ q.requestContext = p.requestContext ∧ q.isPolling = ((T.base.stratoOf m).isPolling || p.isPolling) ∧
      q.mobileDeviceId = (T.base.stratoOf m).mobileDeviceId ∧ q.mobileDeviceAdId = (T.base.stratoOf m).adId ∧
      ∀ c, p.cursor ≠ "" → T.base.cursor p.cursor = some (some c) →
        q.cursor = some c ∧ q.isBottomRequest = (c.cursorType == some .bottom) ∧ q.isTopRequest = (c.cursorType == some .top) := T.sent_urt is urt

/-- **200 ms.** See `Servers.profile_used`. `late` is an input of the model and is not proved of Tokio. -/
theorem profile_used {p : Entry.ProtoQuery} {v : Option Entry.ViewerData} (is : T.base.viewerReply p h = some v) :
    match T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)]) with
    | .returns ms late (some w) => v.getD T.base.viewerDefault = if ms < 200 ∨ late = true then w else T.base.viewerDefault
    | _ => v.getD T.base.viewerDefault = T.base.viewerDefault := T.profile_used is

/-- **After an error or a timeout the flag is that of the request, of the method, or of `ViewerData::default()`.** The release does not
define that default, so both cases of `d` are possible. -/
theorem fallback_flag (is : T.sent e m a h = some q) {p : Entry.ProtoQuery} (ask : asked e a = some p) (slow : T.base.viewerReply p h = some none) :
    let d := T.base.viewerDefault.allowForYouRecommendations = some false
    (d → q.inNetworkOnly = true) ∧ (¬ d → q.inNetworkOnly = (p.inNetworkOnly || e.followingOnly)) := by
  refine ⟨T.opt_out_default is ask slow, fun open_ => ?_⟩
  cases f : e.followingOnly with
  | true => rw [T.following_flag is f, Bool.or_true]
  | false => rw [T.opt_out_lost is f ask slow open_, Bool.or_false]

/-- What a run of the text shows is `sent`: the first query that a pipeline receives, and the pipeline that receives it. -/
theorem first_is_sent {p : Pipe} {rest : List (Pipe × Query X)} (ends : T.handle n e m a h ≠ .stuck)
    (got : receptions (eventsOf (T.handle n e m a h)) = (p, q) :: rest) : p = pipeOf e ∧ T.sent e m a h = some q := by
  have all := handed T n e m a h ends
  cases is : T.sent e m a h with
  | none => rw [is] at all; rw [show receptions (eventsOf (T.handle n e m a h)) = [] from all] at got; cases got
  | some q' =>
    rw [is] at all
    obtain ⟨_, _, all⟩ := all
    rw [all] at got; injection got with same _; injection same with p_ q_
    exact ⟨p_.symm, congrArg some q_⟩

/-- **entry-1, in one statement about the text.** Run the text of any method on any request. If a pipeline receives a query, the first one is
this: `queryAt`, the query of `build` for the request, the overrides of a debug method and a profile, with the changes `adapt` of the
method. The profile is the answer of the service before 200 ms. At or after 200 ms it is that answer if the task still picks it up
(`late`), and else `ViewerData::default()`. That is also the profile after an error, silence or a late panic. The flag `in_network_only`
is set exactly if the request, the method or this profile asks for it. -/
theorem query_of_request {pipe : Pipe} {rest : List (Pipe × Query X)} (ends : T.handle n e m a h ≠ .stuck)
    (got : receptions (eventsOf (T.handle n e m a h)) = (pipe, q) :: rest) :
    ∃ p profile revived, pipe = pipeOf e ∧ asked e a = some p ∧ p.viewerId ≠ 0 ∧ p.viewerId ∉ Entry.testUsers ∧
      q = T.adapt e (T.base.stratoOf m) p (seedsOf e a) (T.base.queryAt p (overridesOf e a) e.requestType profile revived h) ∧
      (match T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)]) with
        | .returns ms late (some w) => profile = if ms < 200 ∨ late = true then w else T.base.viewerDefault
        | _ => profile = T.base.viewerDefault) ∧
      (match T.base.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)]) with
        | .returns ms late (some t) => revived = if ms < 200 ∨ late = true then t else none
        | _ => revived = none) ∧
      (q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨ profile.allowForYouRecommendations = some false) := by
  obtain ⟨pipe_, is⟩ := first_is_sent T ends got
  obtain ⟨p, v, r, ask, valid, test, hv, hr, eq⟩ := T.sent_iff.mp is
  obtain ⟨p', v', ask', hv', flag, -⟩ := T.sent_fields is
  rw [ask] at ask'; cases ask'
  rw [hv] at hv'; cases hv'
  refine ⟨p, v.getD T.base.viewerDefault, r.getD none, pipe_, ask, valid, test, eq, T.profile_used hv, ?_, flag⟩
  unfold Services.revivedReply at hr
  cases reply : T.base.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)]) with
  | returns ms late w =>
    simp only [reply, Remote.within, Option.some.injEq] at hr
    subst hr
    cases w with
    | none => simp
    | some w => simp only; split <;> rfl
  | panics ms late =>
    simp only [reply, Remote.within] at hr
    split at hr <;> cases hr
    rfl
  | hangs => simp only [reply, Remote.within, Option.some.injEq] at hr; subst hr; rfl

/-- **The pipeline decides the end.** If it hangs after it received the query, no response comes. If it panics, so does the request. -/
theorem pipeline_decides (is : T.sent e m a h = some q) : ∃ calls, receptions calls = [] ∧
    let before := calls ++ [.call (stagesCall (pipeOf e) q)]
    (∀ u, T.ran e q (h ++ before) = .never u → T.handle n e m a h = .never (before ++ u)) ∧
    (∀ u, T.ran e q (h ++ before) = .panic u → T.handle n e m a h = .panic (before ++ u)) := T.pipeline_decides is

/-- **The handwritten model.** `Entry.lean` allows each query that a pipeline receives, for the same request and replies. -/
theorem modelled {T : Servers X K} (R : Reading T.base) (is : T.sent e m a h = some q) : ∃ env p, asked e a = some p ∧
    Entry.Admits env e (Servers.modelled e (T.base.stratoOf m) a) (T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)])).toModel
      (T.base.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)])).toModel
      (.ok (R.query q)) := Servers.sent_model R is

/-- The same for the query that the run of the text shows. -/
theorem text_modelled {T : Servers X K} (R : Reading T.base) {pipe : Pipe} {rest : List (Pipe × Query X)} (ends : T.handle n e m a h ≠ .stuck)
    (got : receptions (eventsOf (T.handle n e m a h)) = (pipe, q) :: rest) : ∃ env p, asked e a = some p ∧
    Entry.Admits env e (Servers.modelled e (T.base.stratoOf m) a) (T.base.viewer p.viewerId (h ++ [.call (Services.viewerCall p.viewerId)])).toModel
      (T.base.revived p.viewerId (h ++ [.call (Services.viewerCall p.viewerId), .call (Services.revivedCall p.viewerId)])).toModel
      (.ok (R.query q)) := modelled R (first_is_sent T ends got).2
end

/-! ## 2. One set of servers, run by the kernel -/

section
open HandlerProof.Example

/-- **Every method reaches its pipeline**, so the theorems are about something. Viewer 5 sends two posts to score and one override. -/
theorem every_method : endpoints.map (request {} · five) =
    [(.answered, [⟨.phoenix, false, false, false, [], 0, 5⟩]), (.answered, [⟨.phoenix, false, true, true, [], 1, 5⟩]),
     (.answered, [⟨.forYou, false, false, false, [], 0, 5⟩]), (.answered, [⟨.forYou, false, false, false, [], 0, 5⟩]),
     (.answered, [⟨.forYou, false, true, false, [], 1, 5⟩]), (.answered, [⟨.forYou, false, true, false, [], 1, 5⟩]),
     (.answered, [⟨.rankedFollowing, true, false, false, [], 0, 5⟩]), (.answered, [⟨.rankedFollowing, true, true, false, [], 1, 5⟩]),
     (.answered, [⟨.following, true, false, false, [], 0, 5⟩]), (.answered, [⟨.following, true, true, false, [], 1, 5⟩]),
     (.answered, [⟨.scores, false, false, false, [7, 8], 0, 5⟩]), (.answered, [⟨.scores, false, false, false, [7, 8], 1, 5⟩])] := by
  simp only [request_path]; decide +kernel

/-- What `modelled` assumes about unparsed code can be met too. -/
def reading : Reading (servers {}).base where
  other _ := .survey
  other_post _ _ e := by cases e
  trace _ := .mk "" "" 0 []
  wire _ := (Entry.Trace.mk "" "" 0 []).wire
  wire_trace _ := rfl
  body p e s := by
    show (if Entry.wantsCard (.post p) then some _ else none : Option String).isSome = _
    cases Entry.wantsCard (.post p) <;> rfl
  viewerDefault := rfl
  nonZero := rfl

/-- **Without a pipeline.** The two test users get an answer. A missing query, viewer 0 and a panic of the profile client give none. -/
theorem without_pipeline : ∀ e ∈ endpoints,
    (∀ id ∈ Entry.testUsers, request {} e { five with query := some { viewerId := id } } = (.answered, [])) ∧
    request {} e { five with query := none } = (.refused, []) ∧ request {} e { five with query := some {} } = (.refused, []) ∧
    request { viewer := .panics 10 false } e five = (.panicked, []) := by
  simp only [request_path]; decide +kernel

/-- The flag that the pipeline of each method receives. -/
def flags (s : Setting) (a : Ask := five) : List (List Bool) := endpoints.map fun e => (request s e a).2.map (·.inNetwork)
def optedOut : Entry.ViewerData := { allowForYouRecommendations := some false }
/-- The flag on every method, and on the four methods of the following feeds alone. -/
def onAll : List (List Bool) := endpoints.map fun _ => [true]
def onFollowing : List (List Bool) := endpoints.map fun e => [e.followingOnly]

/-- **The opt-out of an account, by time.** After 10 ms it sets the flag everywhere. After 200 ms it is lost outside the following feeds,
unless the task was polled late and still found the answer. The same after an error or silence, if the default profile does
not opt out. If it does, the flag is set everywhere. A request that asks for the network keeps its flag. -/
theorem opt_out_by_time :
    flags { viewer := .returns 10 false (some optedOut) } = onAll ∧ flags { viewer := .returns 199 false (some optedOut) } = onAll ∧
    flags { viewer := .returns 200 false (some optedOut) } = onFollowing ∧ flags { viewer := .returns 200 true (some optedOut) } = onAll ∧
    flags { viewer := .hangs } = onFollowing ∧ flags { viewer := .returns 10 false none } = onFollowing ∧
    flags { viewer := .panics 200 false } = onFollowing ∧
    flags { viewer := .hangs, fallback := optedOut } = onAll ∧
    flags { viewer := .hangs } { query := some { viewerId := 5, inNetworkOnly := true } } = onAll ∧
    onAll ≠ onFollowing := by
  simp only [flags, request_sent]; decide +kernel

/-- **A pipeline that hangs or panics** has received the same query, and the request ends as the pipeline does. -/
theorem pipeline_faults :
    (∀ s d e a, (request { s with does := d } e a).2 = (request s e a).2) ∧
    ∀ e ∈ endpoints, (request { does := .hangs } e five).1 = .silent ∧ (request { does := .panics } e five).1 = .panicked := by
  refine ⟨fun s d e a => ?_, ?_⟩
  · rw [request_sent, request_sent]; rfl
  · simp only [request_path]; decide +kernel

/-- **A pipeline inside a pipeline.** Here For You gives a changed copy of its query to the parsed `run_pipeline` of the scored posts. Both
receptions are seen, in order, and the first is the one of the method. `received` does not apply, and `handed` does. -/
theorem nested_pipeline :
    (∀ e m a h, nesting.handle 0 e m a h ≠ .stuck) ∧ ¬ nesting.Inner ∧
    (got (nesting.handle 0 .forYou 1 five [])).2 = [⟨.forYou, false, false, false, [], 0, 5⟩, ⟨.phoenix, false, false, false, [9], 0, 5⟩] := by
  have two : (got (nesting.handle 0 .forYou 1 five [])).2 = [⟨.forYou, false, false, false, [], 0, 5⟩, ⟨.phoenix, false, false, false, [9], 0, 5⟩] := by
    rw [Servers.request_eq]; decide +kernel
  refine ⟨fun e m a h => always_ends _ nesting_ends 0 e m a h, fun inner => ?_, two⟩
  have once := received nesting inner 0 .forYou 1 five []
  have long := congrArg List.length two
  simp only [got, List.length_map] at long
  rw [once] at long
  cases k : nesting.sent .forYou 1 five [] <;> rw [k] at long <;> cases long

/-- What a method of a server does with the query of viewer `id`. -/
def direct (who : Servers Nat ServerProof.Example.K → V Nat) (id : Nat) (f : Rs) : End × List Pipe :=
  let T := servers {}
  let r := got (run (T.world (protoV {}) 7) f [who T, queryV (T.S.queryAt { viewerId := id } [] .scoredPosts {} none [])] [])
  (r.1, r.2.map (·.pipe))

/-- What the pipelines receive if a method has another text. The kernel runs that text. -/
def sentBy (e : Endpoint) (f : Rs) : List Got := (request {} e five f).2

/-- **Edited text sends something else.** Without its line, each following method sends the query with the flag off. So the
theorems about the text do not hold for just any text. -/
theorem flag_edits :
    sentBy .followingUrt Edited.openFollowing = [⟨.following, false, false, false, [], 0, 5⟩] ∧
    sentBy .rankedFollowingUrt Edited.openRanked = [⟨.rankedFollowing, false, false, false, [], 0, 5⟩] ∧
    sentBy .debugFollowing Edited.openDebugFollowing = [⟨.following, false, true, false, [], 1, 5⟩] ∧
    sentBy .debugRankedFollowing Edited.openDebugRanked = [⟨.rankedFollowing, false, true, false, [], 1, 5⟩] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Without their lines, the posts to score, the wish for scores and the overrides are gone. -/
theorem other_edits :
    sentBy .phoenixScores Edited.noSeeds = [⟨.scores, false, false, false, [], 0, 5⟩] ∧
    sentBy .debugScoredPosts Edited.noScores = [⟨.phoenix, false, false, true, [], 1, 5⟩] ∧
    sentBy .debugPhoenixScores Edited.noOverrides = [⟨.scores, false, false, false, [7, 8], 0, 5⟩] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Without the test, a test user reaches the pipeline. With the test turned round, nobody else does. -/
theorem test_user_edits :
    direct (·.scoredServer) 123 Src.runScoredPosts = (.answered, []) ∧ direct (·.scoredServer) 123 Edited.noTestUsers = (.answered, [.phoenix]) ∧
    direct (·.followingServer) 5 Src.getFollowingFeed = (.answered, [.following]) ∧
    direct (·.followingServer) 5 HandlerProof.Edited.turned = (.answered, []) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
end

end HandlerQueries
