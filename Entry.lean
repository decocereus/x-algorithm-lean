/-!
Home Mixer's entry and exit at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122: request to query, remote calls at
the server edge, posts to wire format, trace and heads cards, URT timelines,
and the candidate utilities shared by filters and selectors.

The candidate pipeline itself is an argument here. It is a relation from the
query to an output, so a proof about the pipeline can be put in its place.
Every remote call is an argument too: it returns after some time, fails, or
never returns.

checks/Entry.py runs these definitions against the pinned Rust.
See notes/Entry.md for the source map, the assumptions and the limits.
-/
namespace ForYou.Entry
set_option maxHeartbeats 1000000

/-! ## 1. Remote calls -/

/-- What the caller observes. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  | failed
  | timedOut
  deriving Repr, DecidableEq

/-- What the remote side does. `none` is an `Err` reply. -/
inductive Remote (α : Type) where
  | returns (ms : Nat) (reply : Option α)
  | hangs
  deriving Repr

def Outcome.ofReply {α : Type} : Option α → Outcome α
  | some a => .ok a
  | none => .failed

def Outcome.get? {α : Type} : Outcome α → Option α
  | .ok a => some a
  | _ => none

/-- `tokio::time::timeout`. The inner future is polled first, so a reply that is
ready before the limit is never lost. A later reply may or may not be seen,
depending on when the task is polled. -/
def Settles {α : Type} (limit : Nat) : Remote α → Outcome α → Prop
  | .returns ms r, o => o = .ofReply r ∨ (limit ≤ ms ∧ o = .timedOut)
  | .hangs, o => o = .timedOut

/-- A plain `.await`, with no timeout in Home Mixer. -/
def Awaited {α : Type} : Remote α → Outcome α → Prop
  | .returns _ r, o => o = .ofReply r
  | .hangs, _ => False

/-- The outcome when the task is polled as soon as something is ready. -/
def settled {α : Type} (limit : Nat) : Remote α → Outcome α
  | .returns ms r => if ms < limit then .ofReply r else .timedOut
  | .hangs => .timedOut

def settleTime {α : Type} (limit : Nat) : Remote α → Nat
  | .returns ms _ => min ms limit
  | .hangs => limit

theorem settled_settles {α : Type} (limit : Nat) (r : Remote α) :
    Settles limit r (settled limit r) := by
  cases r with
  | hangs => rfl
  | returns ms r =>
    by_cases h : ms < limit
    · exact Or.inl (by simp [settled, h])
    · exact Or.inr ⟨by omega, by simp [settled, h]⟩

/-- The outcome when a busy task is first polled at `seenAt`, at or after the limit. -/
def polled {α : Type} (seenAt : Nat) : Remote α → Outcome α
  | .returns ms r => if ms ≤ seenAt then .ofReply r else .timedOut
  | .hangs => .timedOut

/-- checks/Entry.py runs the service with prompt and with late polls. Both are
among the outcomes that the theorems cover. -/
theorem polled_settles {α : Type} {limit seenAt : Nat} (h : limit ≤ seenAt) (r : Remote α) :
    Settles limit r (polled seenAt r) := by
  cases r with
  | hangs => rfl
  | returns ms r =>
    by_cases hm : ms ≤ seenAt
    · exact Or.inl (by simp [polled, hm])
    · exact Or.inr ⟨by omega, by simp [polled, hm]⟩

/-- A reply before the limit has exactly one outcome. -/
theorem early_reply_is_used {α : Type} {limit ms : Nat} {r : Option α} {o : Outcome α}
    (early : ms < limit) (h : Settles limit (.returns ms r) o) : o = .ofReply r := by
  rcases h with h | ⟨late, _⟩
  · exact h
  · omega

/-- Two calls joined under one limit finish within it, not within twice it. -/
theorem joined_calls_share_the_limit {α β : Type} (limit : Nat) (a : Remote α) (b : Remote β) :
    max (settleTime limit a) (settleTime limit b) ≤ limit := by
  cases a <;> cases b <;> simp only [settleTime] <;> omega

theorem unlimited_await_can_block {α : Type} : ¬ ∃ o, Awaited (.hangs : Remote α) o := by
  rintro ⟨_, h⟩
  exact h

/-! ## 2. Request to query

`QueryBuilder::build` in server.rs:80 and the twelve handlers from server.rs:286.
Strings, IDs and scores are carried as data. Feature switches, time zone and
network enums, sampling and cursor decoding live in unpublished crates, so they
are functions in `Env`. -/

inductive Status where
  | invalidArgument (message : String)
  | internal
  deriving Repr, DecidableEq

inductive RequestType where
  | forYou | rankedFollowing | following | scoredPosts | phoenixScores
  deriving Repr, DecidableEq

/-- The derived `Display`, sent to feature switches as `product`. -/
def RequestType.product : RequestType → String
  | .forYou => "ForYou"
  | .rankedFollowing => "RankedFollowing"
  | .following => "Following"
  | .scoredPosts => "ScoredPosts"
  | .phoenixScores => "PhoenixScores"

/-- `f64` fields are bit patterns. -/
structure DeviceState where
  batteryLevel : Option Nat := none
  isCharging : Option Bool := none
  brightnessLevel : Option Nat := none
  videoMuted : Option Bool := none
  volumeLevel : Option Nat := none
  audioRoute : Option String := none
  currSessionTime : Option Nat := none
  currSessionDepth : Option Nat := none
  prevSessionGap : Option Nat := none
  deriving Repr, DecidableEq

structure DeviceStatus where
  state : DeviceState := {}
  timeZone : String := ""
  networkType : String := ""
  ipAddress : String := ""
  userAgent : String := ""
  clientVersion : String := ""
  deviceId : String := ""
  mobileDeviceId : String := ""
  mobileDeviceAdId : String := ""
  deriving Repr, DecidableEq

/-- `pb::ScoredPostsQuery`. The defaults are the protobuf defaults. -/
structure ProtoQuery where
  viewerId : Nat := 0
  clientAppId : Int := 0
  countryCode : String := ""
  languageCode : String := ""
  seenIds : List Nat := []
  servedIds : List Nat := []
  inNetworkOnly : Bool := false
  isBottomRequest : Bool := false
  topicIds : List Int := []
  excludedTopicIds : List Int := []
  excludeVideos : Bool := false
  requestId : Nat := 0
  isPreview : Bool := false
  pushToHomePostId : Nat := 0
  isUnderTheHoodRequest : Bool := false
  isPolling : Bool := false
  cursor : String := ""
  requestContext : String := ""
  device : Option DeviceStatus := none
  dspClientContext : Option Nat := none
  deriving Repr, DecidableEq

/-- `ViewerData` from Gizmoduck. The defaults are those of `ViewerData::default()`,
which is outside the release and assumed to be derived. -/
structure ViewerData where
  roles : List String := []
  mutedKeywords : List String := []
  followerCount : Option Int := none
  subscriptionLevel : Option Nat := none
  hasPhoneNumber : Bool := false
  ageInYears : Option Int := none
  createdAtMsec : Option Int := none
  allowForYouRecommendations : Option Bool := none
  deriving Repr, DecidableEq

/-- The switches read by the code in this file. -/
structure Switches where
  underTheHood : Bool := false
  underTheHoodFrame : Bool := false
  underTheHoodSetting : Bool := false
  postHeadsCard : Bool := false
  ranking : Bool := true
  exactPostHeads : Bool := false
  supplementaryFrame : Bool := false
  entryIdRandomHash : Bool := false
  deriving Repr, DecidableEq

structure SwitchInputs where
  userId : Nat
  countryCode : String
  languageCode : String
  clientAppId : Int
  clientVersion : Option String
  userRoles : List String
  datacenter : String
  hasPhoneNumber : Bool
  subscriptionLevel : Option Nat
  followerCount : Option Int
  resurrectionTimeMs : Option Int
  product : String
  nowMs : Int
  overrides : List (String × String)
  deriving Repr, DecidableEq

inductive CursorType where
  | top | bottom | gap | other
  deriving Repr, DecidableEq

structure Cursor where
  initialSortIndex : Int
  id : Option Int
  cursorType : Option CursorType
  gapBoundaryId : Option Int
  deriving Repr, DecidableEq

structure Env where
  datacenter : String
  switchClockMs : Int
  requestClockMs : Int
  predictionId : Nat
  resolveRequestId : Nat → Nat
  evalSwitches : SwitchInputs → Switches
  isShadow : Switches → Nat → Bool
  timeZone : String → Nat
  networkType : String → Nat
  /-- `none` is a decode error. `some none` is a cursor of another kind. -/
  decodeCursor : String → Option (Option Cursor)

/-- The part of `ScoredPostsQuery` that entry code sets to something other than
an empty value. checks/Entry.py confirms that every other field starts empty. -/
structure Query where
  userId : Nat
  clientAppId : Int
  countryCode : String
  languageCode : String
  seenIds : List Nat
  servedIds : List Nat
  inNetworkOnly : Bool
  requestType : RequestType
  isBottomRequest : Bool
  isTopRequest : Bool := false
  mutedKeywords : List String
  followerCount : Option Int
  userRoles : List String
  switches : Switches
  requestId : Nat
  predictionId : Nat
  requestTimeMs : Int
  returnBackboneScores : Bool := false
  isDebugRequest : Bool := false
  topicIds : List Int
  excludedTopicIds : List Int
  excludeVideos : Bool
  ipAddress : String
  userAgent : String
  timeZone : Nat
  timeZoneName : String
  networkType : Nat
  clientVersion : String
  deviceId : String
  mobileDeviceId : String
  mobileDeviceAdId : String
  deviceState : DeviceState
  dspClientContext : Option Nat
  ageInYears : Option Int
  createdAtMsec : Option Int
  resurrectionTimeMs : Option Int
  switchInputs : SwitchInputs
  subscriptionLevel : Option Nat
  isShadowTraffic : Bool
  isUnderTheHoodRequest : Bool
  /-- Set later, by query hydrators. -/
  underTheHoodSettingEnabled : Bool := false
  underTheHoodTraceLimited : Bool := false
  isPreview : Bool
  isPolling : Bool := false
  cursor : Option Cursor := none
  requestContext : String := ""
  pushToHomePostId : Option Nat
  seedCandidatePostIds : List Nat := []
  deriving Repr, DecidableEq

def nonZero (n : Nat) : Option Nat := if n = 0 then none else some n

/-- server.rs:100-186, after both joined calls have settled. -/
def buildQuery (env : Env) (rt : RequestType) (overrides : List (String × String))
    (p : ProtoQuery) (viewer : Outcome ViewerData) (resurrection : Outcome (Option Int)) : Query :=
  let v := viewer.get?.getD {}
  let revived := resurrection.get?.getD none
  let inputs : SwitchInputs := {
    userId := p.viewerId, countryCode := p.countryCode, languageCode := p.languageCode
    clientAppId := p.clientAppId, clientVersion := p.device.map (·.clientVersion)
    userRoles := v.roles, datacenter := env.datacenter, hasPhoneNumber := v.hasPhoneNumber
    subscriptionLevel := v.subscriptionLevel, followerCount := v.followerCount
    resurrectionTimeMs := revived, product := rt.product, nowMs := env.switchClockMs, overrides }
  let sw := env.evalSwitches inputs
  let d := p.device.getD {}
  { userId := p.viewerId, clientAppId := p.clientAppId, countryCode := p.countryCode
    languageCode := p.languageCode, seenIds := p.seenIds, servedIds := p.servedIds
    inNetworkOnly := p.inNetworkOnly || v.allowForYouRecommendations == some false
    requestType := rt, isBottomRequest := p.isBottomRequest
    mutedKeywords := v.mutedKeywords, followerCount := v.followerCount, userRoles := v.roles
    switches := sw, requestId := env.resolveRequestId p.requestId
    predictionId := env.predictionId, requestTimeMs := env.requestClockMs
    topicIds := p.topicIds, excludedTopicIds := p.excludedTopicIds
    excludeVideos := p.excludeVideos, ipAddress := d.ipAddress, userAgent := d.userAgent
    timeZone := env.timeZone d.timeZone, timeZoneName := d.timeZone
    networkType := env.networkType d.networkType, clientVersion := d.clientVersion
    deviceId := d.deviceId, mobileDeviceId := d.mobileDeviceId
    mobileDeviceAdId := d.mobileDeviceAdId, deviceState := d.state
    dspClientContext := p.dspClientContext, ageInYears := v.ageInYears
    createdAtMsec := v.createdAtMsec, resurrectionTimeMs := revived, switchInputs := inputs
    subscriptionLevel := v.subscriptionLevel, isShadowTraffic := env.isShadow sw env.predictionId
    isUnderTheHoodRequest := p.isUnderTheHoodRequest && sw.underTheHood
    isPreview := p.isPreview, pushToHomePostId := nonZero p.pushToHomePostId }

/-- `QueryBuilder::build`, server.rs:80. -/
def build (env : Env) (rt : RequestType) (overrides : List (String × String)) (p : ProtoQuery)
    (viewer : Outcome ViewerData) (resurrection : Outcome (Option Int)) : Except Status Query :=
  if p.viewerId = 0 then .error (.invalidArgument "viewer_id must be specified")
  else .ok (buildQuery env rt overrides p viewer resurrection)

/-- The gRPC methods of server.rs, in source order. -/
inductive Endpoint where
  | scoredPosts | debugScoredPosts
  | forYou | forYouUrt | debugForYou | debugForYouUrt
  | rankedFollowingUrt | debugRankedFollowing
  | followingUrt | debugFollowing
  | phoenixScores | debugPhoenixScores
  deriving Repr, DecidableEq

namespace Endpoint
def requestType : Endpoint → RequestType
  | .scoredPosts | .debugScoredPosts => .scoredPosts
  | .forYou | .forYouUrt | .debugForYou | .debugForYouUrt => .forYou
  | .rankedFollowingUrt | .debugRankedFollowing => .rankedFollowing
  | .followingUrt | .debugFollowing => .following
  | .phoenixScores | .debugPhoenixScores => .phoenixScores

/-- Takes `feature_switch_overrides` from the request. -/
def debug : Endpoint → Bool
  | .debugScoredPosts | .debugForYou | .debugForYouUrt | .debugRankedFollowing
  | .debugFollowing | .debugPhoenixScores => true
  | _ => false

def urt : Endpoint → Bool
  | .forYouUrt | .debugForYouUrt | .rankedFollowingUrt | .followingUrt => true
  | _ => false

def followingOnly : Endpoint → Bool
  | .rankedFollowingUrt | .debugRankedFollowing | .followingUrt | .debugFollowing => true
  | _ => false

/-- Uses `unwrap_or_default` for a missing query. The others return an error. -/
def defaultsQuery : Endpoint → Bool
  | .scoredPosts | .debugScoredPosts | .phoenixScores | .debugPhoenixScores => true
  | _ => false
end Endpoint

/-- `strato_context::parse(..).unwrap_or_default()`. -/
structure StratoContext where
  adId : String := ""
  isPolling : Bool := false
  mobileDeviceId : String := ""
  deriving Repr, DecidableEq

structure Request where
  query : Option ProtoQuery := none
  overrides : List (String × String) := []
  strato : StratoContext := {}
  candidateTweetIds : List Nat := []
  deriving Repr, DecidableEq

/-- server.rs:431-443. A cursor that does not decode is ignored. -/
def applyCursor (env : Env) (text : String) (q : Query) : Query :=
  if text = "" then q else
  match env.decodeCursor text with
  | some (some c) => { q with
      isBottomRequest := c.cursorType == some .bottom
      isTopRequest := c.cursorType == some .top
      cursor := some c }
  | _ => q

/-- What each handler changes between `build` and its feed server. -/
def adjust (env : Env) (e : Endpoint) (r : Request) (p : ProtoQuery) (q : Query) : Query :=
  let q := { q with
    returnBackboneScores := e.debug && e != .debugPhoenixScores
    isDebugRequest := e == .debugScoredPosts
    inNetworkOnly := q.inNetworkOnly || e.followingOnly
    seedCandidatePostIds :=
      if e.requestType = .phoenixScores then r.candidateTweetIds else [] }
  if e.urt then
    applyCursor env p.cursor { q with
      requestContext := p.requestContext
      isPolling := r.strato.isPolling || p.isPolling
      mobileDeviceId := r.strato.mobileDeviceId
      mobileDeviceAdId := r.strato.adId }
  else q

def requested (e : Endpoint) (r : Request) : Except Status ProtoQuery :=
  match r.query with
  | some p => .ok p
  | none => if e.defaultsQuery then .ok {} else .error (.invalidArgument "query must be specified")

def admit (env : Env) (e : Endpoint) (r : Request) (viewer : Outcome ViewerData)
    (resurrection : Outcome (Option Int)) : Except Status Query :=
  match requested e r with
  | .error s => .error s
  | .ok p =>
    match build env e.requestType (if e.debug then r.overrides else []) p viewer resurrection with
    | .error s => .error s
    | .ok q => .ok (adjust env e r p q)

/-- `VIEWER_ROLES_TIMEOUT_MS`, used for both calls. -/
def viewerTimeoutMs : Nat := 200

/-- Every query the handler may pass on, given what the two services do. -/
def Admits (env : Env) (e : Endpoint) (r : Request) (viewer : Remote ViewerData)
    (resurrection : Remote (Option Int)) (out : Except Status Query) : Prop :=
  ∃ v t, Settles viewerTimeoutMs viewer v ∧ Settles viewerTimeoutMs resurrection t ∧
    out = admit env e r v t

/-- Rejection depends on the request alone, never on a remote call. -/
theorem admit_error_iff (env : Env) (e : Endpoint) (r : Request) (v : Outcome ViewerData)
    (t : Outcome (Option Int)) (s : Status) :
    admit env e r v t = .error s ↔
      (r.query = none ∧ e.defaultsQuery = false ∧
        s = .invalidArgument "query must be specified") ∨
      ((r.query.getD {}).viewerId = 0 ∧ (r.query.isSome ∨ e.defaultsQuery = true) ∧
        s = .invalidArgument "viewer_id must be specified") := by
  unfold admit requested build
  cases hq : r.query with
  | none => cases hd : e.defaultsQuery <;> simp <;> exact ⟨Eq.symm, Eq.symm⟩
  | some p =>
    by_cases h : p.viewerId = 0 <;> simp [h]
    exact ⟨Eq.symm, Eq.symm⟩

theorem admits_some (env : Env) (e : Endpoint) (r : Request) (viewer : Remote ViewerData)
    (resurrection : Remote (Option Int)) : ∃ out, Admits env e r viewer resurrection out :=
  ⟨_, _, _, settled_settles _ _, settled_settles _ _, rfl⟩

theorem applyCursor_shape (env : Env) (text : String) (q : Query) : ∃ bottom top cur,
    applyCursor env text q =
      { q with isBottomRequest := bottom, isTopRequest := top, cursor := cur } := by
  unfold applyCursor
  split
  · exact ⟨_, _, _, rfl⟩
  · split <;> exact ⟨_, _, _, rfl⟩

/-- Handlers leave every field alone except the ones listed here. -/
theorem adjust_shape (env : Env) (e : Endpoint) (r : Request) (p : ProtoQuery) (q : Query) :
    ∃ bottom top cur ctx poll device ad backbone debug seeds, adjust env e r p q = { q with
      isBottomRequest := bottom, isTopRequest := top, cursor := cur, requestContext := ctx
      isPolling := poll, mobileDeviceId := device, mobileDeviceAdId := ad
      returnBackboneScores := backbone, isDebugRequest := debug, seedCandidatePostIds := seeds
      inNetworkOnly := q.inNetworkOnly || e.followingOnly } := by
  unfold adjust
  dsimp only
  split
  · obtain ⟨b, t, c, h⟩ := applyCursor_shape env p.cursor _
    exact ⟨_, _, _, _, _, _, _, _, _, _, h⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

theorem admit_ok {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {v : Outcome ViewerData} {t : Outcome (Option Int)} {q : Query} (hq : r.query = some p) :
    admit env e r v t = .ok q ↔ p.viewerId ≠ 0 ∧ q = adjust env e r p
      (buildQuery env e.requestType (if e.debug then r.overrides else []) p v t) := by
  unfold admit requested build
  by_cases h : p.viewerId = 0 <;> simp [hq, h]
  exact ⟨Eq.symm, Eq.symm⟩

/-- A valid request reaches the pipeline whatever Gizmoduck and Manhattan do. -/
theorem valid_request_is_admitted {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {viewer : Remote ViewerData} {resurrection : Remote (Option Int)} {out : Except Status Query}
    (hq : r.query = some p) (hv : p.viewerId ≠ 0) (h : Admits env e r viewer resurrection out) :
    ∃ q, out = .ok q ∧ q.userId = p.viewerId := by
  obtain ⟨v, t, _, _, rfl⟩ := h
  refine ⟨_, (admit_ok hq).2 ⟨hv, rfl⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := adjust_shape env e r p
    (buildQuery env e.requestType (if e.debug then r.overrides else []) p v t)
  rw [h]
  rfl

/-- A failed call, a timed-out call and an empty profile give the same query. -/
theorem failure_is_an_empty_profile (env : Env) (e : Endpoint) (r : Request)
    (t : Outcome (Option Int)) :
    admit env e r .failed t = admit env e r (.ok {}) t ∧
    admit env e r .timedOut t = admit env e r (.ok {}) t := ⟨rfl, rfl⟩

theorem missing_resurrection_is_none (env : Env) (e : Endpoint) (r : Request)
    (v : Outcome ViewerData) :
    admit env e r v .failed = admit env e r v (.ok none) ∧
    admit env e r v .timedOut = admit env e r v (.ok none) := ⟨rfl, rfl⟩

/-- The only three ways a query becomes in-network only. -/
theorem in_network_only_iff {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {v : Outcome ViewerData} {t : Outcome (Option Int)} {q : Query}
    (hq : r.query = some p) (h : admit env e r v t = .ok q) :
    q.inNetworkOnly = true ↔ p.inNetworkOnly = true ∨ e.followingOnly = true ∨
      ∃ d, v = .ok d ∧ d.allowForYouRecommendations = some false := by
  obtain ⟨_, rfl⟩ := (admit_ok hq).1 h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := adjust_shape env e r p
    (buildQuery env e.requestType (if e.debug then r.overrides else []) p v t)
  rw [h]
  cases v <;> simp [buildQuery, Outcome.get?] <;> grind

/-- The opt-out is honoured when Gizmoduck answers inside 200 ms. -/
theorem opt_out_honoured {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {ms : Nat} {d : ViewerData} {resurrection : Remote (Option Int)} {q : Query}
    (hq : r.query = some p) (off : d.allowForYouRecommendations = some false)
    (fast : ms < viewerTimeoutMs)
    (h : Admits env e r (.returns ms (some d)) resurrection (.ok q)) : q.inNetworkOnly = true := by
  obtain ⟨v, t, hv, _, h⟩ := h
  have : v = .ok d := early_reply_is_used fast hv
  subst this
  exact (in_network_only_iff hq h.symm).2 (.inr (.inr ⟨d, rfl, off⟩))

/-- The opt-out fails open. If Gizmoduck fails or hangs, a viewer who turned
recommendations off gets a query that allows out-of-network posts and carries
no muted keywords. -/
theorem opt_out_lost_on_failure {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {ms : Nat} {resurrection : Remote (Option Int)} {viewer : Remote ViewerData} {q : Query}
    (hq : r.query = some p) (ask : p.inNetworkOnly = false) (feed : e.followingOnly = false)
    (down : viewer = .returns ms none ∨ viewer = .hangs)
    (h : Admits env e r viewer resurrection (.ok q)) :
    q.inNetworkOnly = false ∧ q.mutedKeywords = [] := by
  obtain ⟨v, t, hv, _, h⟩ := h
  have hv : v = .failed ∨ v = .timedOut := by
    rcases down with rfl | rfl
    · rcases hv with hv | hv
      · exact .inl hv
      · exact .inr hv.2
    · exact .inr hv
  have net : q.inNetworkOnly = false := by
    rw [← Bool.not_eq_true, in_network_only_iff hq h.symm]
    rcases hv with rfl | rfl <;> simp [ask, feed]
  refine ⟨net, ?_⟩
  obtain ⟨_, rfl⟩ := (admit_ok hq).1 h.symm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := adjust_shape env e r p
    (buildQuery env e.requestType (if e.debug then r.overrides else []) p v t)
  rw [h]
  rcases hv with rfl | rfl <;> rfl

/-- A timed-out reply that does carry the opt-out has the same effect. -/
theorem slow_opt_out_may_be_lost (env : Env) (r : Request) (p : ProtoQuery) (d : ViewerData)
    (hq : r.query = some p) (hv : p.viewerId ≠ 0) (ask : p.inNetworkOnly = false) :
    ∃ q, Admits env .forYou r (.returns viewerTimeoutMs (some d)) (.returns 0 (some none)) (.ok q) ∧
      q.inNetworkOnly = false := by
  obtain ⟨q, hok, _⟩ := valid_request_is_admitted (env := env) (e := .forYou) (r := r)
    (viewer := .hangs) (resurrection := .hangs) hq hv ⟨.timedOut, .timedOut, rfl, rfl, rfl⟩
  refine ⟨q, ⟨.timedOut, .ok none, .inr ⟨Nat.le_refl _, rfl⟩, .inl rfl, hok.symm⟩, ?_⟩
  rw [← Bool.not_eq_true, in_network_only_iff hq hok]
  simp [ask, Endpoint.followingOnly]

/-- Fields copied from the request, on every endpoint. -/
theorem request_fields_kept {env : Env} {e : Endpoint} {r : Request} {p : ProtoQuery}
    {v : Outcome ViewerData} {t : Outcome (Option Int)} {q : Query}
    (hq : r.query = some p) (h : admit env e r v t = .ok q) :
    q.userId = p.viewerId ∧ q.requestType = e.requestType ∧ q.seenIds = p.seenIds ∧
    q.servedIds = p.servedIds ∧ q.topicIds = p.topicIds ∧
    q.excludedTopicIds = p.excludedTopicIds ∧ q.excludeVideos = p.excludeVideos ∧
    q.countryCode = p.countryCode ∧ q.languageCode = p.languageCode ∧
    q.clientAppId = p.clientAppId ∧ q.pushToHomePostId = nonZero p.pushToHomePostId ∧
    q.switchInputs.overrides = if e.debug then r.overrides else [] := by
  obtain ⟨_, rfl⟩ := (admit_ok hq).1 h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := adjust_shape env e r p
    (buildQuery env e.requestType (if e.debug then r.overrides else []) p v t)
  rw [h]
  simp [buildQuery]

/-- URT endpoints take device IDs from the Strato header alone. Without the
header the IDs in the request body are dropped. -/
theorem urt_device_ids_come_from_strato {env : Env} {e : Endpoint} {r : Request}
    {v : Outcome ViewerData} {t : Outcome (Option Int)} {q : Query}
    (hu : e.urt = true) (h : admit env e r v t = .ok q) :
    q.mobileDeviceId = r.strato.mobileDeviceId ∧ q.mobileDeviceAdId = r.strato.adId := by
  unfold admit at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      unfold adjust
      dsimp only
      rw [ite_eq_left hu]
      obtain ⟨_, _, _, h⟩ := applyCursor_shape env _ _
      rw [h]
      exact ⟨rfl, rfl⟩

/-- A cursor never makes a request both a top and a bottom request. -/
theorem cursor_direction {env : Env} {text : String} {c : Cursor} (q : Query)
    (ht : text ≠ "") (hc : env.decodeCursor text = some (some c)) :
    ((applyCursor env text q).isBottomRequest = true ↔ c.cursorType = some .bottom) ∧
    ((applyCursor env text q).isTopRequest = true ↔ c.cursorType = some .top) ∧
    ((applyCursor env text q).isBottomRequest && (applyCursor env text q).isTopRequest) = false := by
  simp only [applyCursor, ht, hc, ite_false]
  cases c.cursorType with
  | none => simp
  | some k => cases k <;> simp

theorem bad_cursor_ignored {env : Env} {text : String} (q : Query)
    (h : env.decodeCursor text = none ∨ env.decodeCursor text = some none) :
    applyCursor env text q = q := by
  unfold applyCursor
  split
  · rfl
  · rcases h with h | h <;> simp [h]

/-! ## 3. Score narrowing

`score as f32` in scored_posts_server.rs:130, on IEEE bit patterns. Rust rounds
to nearest, ties to even, and overflows to infinity. -/

def halfEven (x k : Nat) : Nat :=
  let q := x / 2 ^ k
  let r := x % 2 ^ k
  if 2 ^ k < 2 * r ∨ (2 * r = 2 ^ k ∧ q % 2 = 1) then q + 1 else q

/-- A finite binary64 magnitude as a multiple of 2^-1074. -/
def scaled (m : Nat) : Nat :=
  if m / 2 ^ 52 = 0 then m % 2 ^ 52 else (2 ^ 52 + m % 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1)

def infinity64 : Nat := 2047 * 2 ^ 52
def infinity32 : Nat := 255 * 2 ^ 23

/-- Magnitude bits. The first branch is NaN, whose payload Rust leaves open. -/
def narrowMagnitude (m : Nat) : Nat :=
  if infinity64 < m then infinity32 + 2 ^ 22
  else if m < 897 * 2 ^ 52 then halfEven (scaled m) 925
  else min (halfEven (m - 896 * 2 ^ 52) 29) infinity32

def narrow (bits : Nat) : Nat :=
  if bits < 2 ^ 63 then narrowMagnitude bits else 2 ^ 31 + narrowMagnitude (bits - 2 ^ 63)

/-- IEEE order on non-NaN bit patterns with sign bit `w`. Both zeros map to 0. -/
def order (w bits : Nat) : Int :=
  if bits < 2 ^ w then (bits : Int) else -((bits - 2 ^ w : Nat) : Int)

/-- A binary64 bit pattern that is not NaN. Infinities are allowed. -/
def Ordered (bits : Nat) : Prop :=
  if bits < 2 ^ 63 then bits ≤ infinity64 else bits - 2 ^ 63 ≤ infinity64

theorem halfEven_mono (k : Nat) {x y : Nat} (h : x ≤ y) : halfEven x k ≤ halfEven y k := by
  have hq : x / 2 ^ k ≤ y / 2 ^ k := Nat.div_le_div_right h
  have hx := Nat.div_add_mod x (2 ^ k)
  have hy := Nat.div_add_mod y (2 ^ k)
  unfold halfEven
  dsimp only
  by_cases same : x / 2 ^ k = y / 2 ^ k
  · rw [same] at hx ⊢
    split <;> split <;> omega
  · split <;> split <;> omega

theorem halfEven_exact (q k : Nat) : halfEven (q * 2 ^ k) k = q := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  unfold halfEven
  dsimp only
  rw [Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
  exact ite_eq_right (by omega)

theorem scaled_mono {x y : Nat} (h : x ≤ y) : scaled x ≤ scaled y := by
  have hq : x / 2 ^ 52 ≤ y / 2 ^ 52 := Nat.div_le_div_right h
  have rx : x % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have ry : y % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hx := Nat.div_add_mod x (2 ^ 52)
  have hy := Nat.div_add_mod y (2 ^ 52)
  unfold scaled
  generalize x / 2 ^ 52 = a at *
  generalize y / 2 ^ 52 = b at *
  generalize x % 2 ^ 52 = u at *
  generalize y % 2 ^ 52 = v at *
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp only [ha, hb, ite_true]
      subst ha hb
      omega
    · simp only [ha, hb, ite_true, ite_false]
      have : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
      calc u ≤ (2 ^ 52 + v) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ this
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ite_false]
    by_cases hab : a = b
    · subst hab
      exact Nat.mul_le_mul_right _ (by omega)
    · have step : 2 ^ (a - 1) * 2 ≤ 2 ^ (b - 1) := by
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      calc (2 ^ 52 + u) * 2 ^ (a - 1) ≤ (2 ^ 52 * 2) * 2 ^ (a - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ 52 * (2 ^ (a - 1) * 2) := by
            rw [Nat.mul_assoc, Nat.mul_comm 2]
        _ ≤ 2 ^ 52 * 2 ^ (b - 1) := Nat.mul_le_mul_left _ step
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem scaled_at_boundary : halfEven (scaled (897 * 2 ^ 52)) 925 = 2 ^ 23 := by decide +kernel

theorem narrowMagnitude_mono {x y : Nat} (h : x ≤ y) (hy : y ≤ infinity64) :
    narrowMagnitude x ≤ narrowMagnitude y := by
  have hx : ¬ infinity64 < x := by omega
  have hy' : ¬ infinity64 < y := by omega
  simp only [narrowMagnitude, hx, hy', ite_false]
  by_cases sx : x < 897 * 2 ^ 52
  · simp only [sx, ite_true]
    by_cases sy : y < 897 * 2 ^ 52
    · simp only [sy, ite_true]
      exact halfEven_mono _ (scaled_mono h)
    · simp only [sy, ite_false]
      have low : halfEven (scaled x) 925 ≤ 2 ^ 23 := by
        rw [← scaled_at_boundary]
        exact halfEven_mono _ (scaled_mono (by omega))
      have high : 2 ^ 23 ≤ halfEven (y - 896 * 2 ^ 52) 29 := by
        have := halfEven_mono 29 (x := 2 ^ 23 * 2 ^ 29) (y := y - 896 * 2 ^ 52) (by omega)
        rwa [halfEven_exact] at this
      have : 2 ^ 23 ≤ infinity32 := by decide
      omega
  · have sy : ¬ y < 897 * 2 ^ 52 := by omega
    simp only [sx, sy, ite_false]
    have := halfEven_mono 29 (x := x - 896 * 2 ^ 52) (y := y - 896 * 2 ^ 52) (by omega)
    omega

theorem narrowMagnitude_le {m : Nat} (h : m ≤ infinity64) : narrowMagnitude m ≤ infinity32 := by
  have := narrowMagnitude_mono h (Nat.le_refl _)
  have top : narrowMagnitude infinity64 = infinity32 := by decide +kernel
  omega

theorem order_nonneg {w m : Nat} (h : m < 2 ^ w) : order w m = m := ite_eq_left h

theorem order_neg (w m : Nat) : order w (2 ^ w + m) = -(m : Int) := by
  have h : ¬ 2 ^ w + m < 2 ^ w := by omega
  unfold order
  rw [ite_eq_right h, Nat.add_sub_cancel_left]

/-- Narrowing never swaps two scores. -/
theorem narrow_mono {a b : Nat} (ha : Ordered a) (hb : Ordered b)
    (h : order 63 a ≤ order 63 b) : order 31 (narrow a) ≤ order 31 (narrow b) := by
  have cap : infinity32 < 2 ^ 31 := by decide
  unfold Ordered at ha hb
  unfold order at h
  have pos : ∀ {m}, m ≤ infinity64 → order 31 (narrowMagnitude m) = narrowMagnitude m := by
    intro m hm
    have hn := narrowMagnitude_le hm
    generalize narrowMagnitude m = n at hn ⊢
    have lt : n < 2 ^ 31 := by omega
    exact order_nonneg lt
  by_cases sa : a < 2 ^ 63 <;> by_cases sb : b < 2 ^ 63 <;>
    simp only [narrow, sa, sb, ite_true, ite_false] at ha hb h ⊢
  · rw [pos ha, pos hb]
    exact Int.ofNat_le.2 (narrowMagnitude_mono (Int.ofNat_le.1 h) hb)
  · have za : a = 0 := by omega
    have zb : b - 2 ^ 63 = 0 := by omega
    rw [za, zb]
    decide +kernel
  · rw [order_neg, pos hb]
    omega
  · rw [order_neg, order_neg]
    have := narrowMagnitude_mono (Int.ofNat_le.1 (Int.neg_le_neg_iff.1 h)) ha
    exact Int.neg_le_neg (Int.ofNat_le.2 this)

/-- A descending list stays descending, though not strictly. -/
theorem narrow_keeps_descending {scores : List Nat} (ok : ∀ s ∈ scores, Ordered s)
    (h : scores.Pairwise fun a b => order 63 b ≤ order 63 a) :
    (scores.map narrow).Pairwise fun a b => order 31 b ≤ order 31 a := by
  rw [List.pairwise_map]
  exact h.imp_of_mem fun ha hb hab => narrow_mono (ok _ hb) (ok _ ha) hab

/-- 1.0 and the next binary64 number become equal. A client cannot recover the
order of close posts from the response score. The list order still has it. -/
theorem close_scores_collapse :
    order 63 0x3FF0000000000000 < order 63 0x3FF0000000000001 ∧
    narrow 0x3FF0000000000000 = narrow 0x3FF0000000000001 := by decide +kernel

/-- The largest finite binary64 number becomes infinity. -/
theorem finite_score_can_overflow :
    0x7FEFFFFFFFFFFFFF < infinity64 ∧ narrow 0x7FEFFFFFFFFFFFFF = infinity32 := by decide +kernel

/-! ## 4. Posts on the wire

`candidates_to_scored_posts` in scored_posts_server.rs:116. `f64` fields are
binary64 bits and `f32` fields are binary32 bits. -/

structure Frame where
  payload : String
  height : Int := 0
  dismissible : Bool := false
  placementId : Int := 0
  route : String
  occurrence : Nat := 0
  fetchRoute : String
  deriving Repr, DecidableEq

structure Head where
  name : String
  contribution : Nat
  share : Nat
  deriving Repr, DecidableEq

structure HeadScores where
  weightedScore : Option Nat
  valueModel : String
  topHeads : List Head
  deriving Repr, DecidableEq

/-- `pb::ScoredPost`. -/
structure Post where
  tweetId : Nat := 0
  authorId : Nat := 0
  retweetedTweetId : Nat := 0
  retweetedUserId : Nat := 0
  inReplyToTweetId : Nat := 0
  score : Nat := 0
  inNetwork : Bool := false
  servedType : Int := 0
  lastScoredMs : Nat := 0
  predictionRequestId : Nat := 0
  ancestors : List Nat := []
  tombstoneAncestorIds : List Nat := []
  ancestorUsers : List Nat := []
  quotedUserId : Nat := 0
  screenNames : List (Nat × String) := []
  visibilityReason : Option Nat := none
  tweetTypeMetrics : List Nat := []
  followingRepliedUserIds : List Nat := []
  brandSafetyVerdict : Int := 0
  sfaScore : Option Nat := none
  safetyLabelTypes : List Int := []
  tweetText : String := ""
  predictedDwellSec : Option Nat := none
  topicFeedbackTopic : Option String := none
  topicFeedbackTopicId : Option String := none
  aiTrendName : Option String := none
  aiTrendId : Option String := none
  underTheHood : Option HeadScores := none
  nsfwAuthorAds : Bool := false
  supplementaryFrame : Option Frame := none
  deriving Repr, DecidableEq

inductive Source where
  | popularVideo | moe | other
  deriving Repr, DecidableEq

/-- The fields of `PostCandidate` read by this file. -/
structure Candidate where
  tweetId : Nat
  authorId : Nat := 0
  retweetedTweetId : Option Nat := none
  retweetedUserId : Option Nat := none
  inReplyToTweetId : Option Nat := none
  score : Option Nat := none
  inNetwork : Option Bool := none
  servedType : Option Int := none
  lastScoredAtMs : Option Nat := none
  predictionRequestId : Option Nat := none
  ancestors : List Nat := []
  tombstoneAncestorIds : List Nat := []
  ancestorUsers : List Nat := []
  quotedTweetId : Option Nat := none
  quotedUserId : Option Nat := none
  authorScreenName : Option String := none
  retweetedScreenName : Option String := none
  visibilityReason : Option Nat := none
  tweetTypeMetrics : Option (List Nat) := none
  followingRepliedUserIds : List Nat := []
  brandSafetyVerdict : Option Int := none
  sfaScore : Option Nat := none
  safetyLabels : List Int := []
  tweetText : String := ""
  dwellTime : Option Nat := none
  topicFeedbackTopic : Option String := none
  topicFeedbackTopicId : Option String := none
  aiTrendName : Option String := none
  aiTrendId : Option String := none
  weightedScore : Option Nat := none
  topHeads : List Head := []
  nsfwAuthorAds : Option Bool := none
  minVideoDurationMs : Option Int := none
  quotedVideoDurationMs : Option Int := none
  retrievalSources : List Source := []
  carouselOnly : Bool := false
  carouselExtra : Bool := false
  hasVideo : Option Bool := none
  mediaCount : Option Int := none
  videoOpenScore : Option Nat := none
  /-- `ratio < 1.0`, with `false` for a missing ratio. -/
  vertical : Bool := false
  videoMediaId : Option Nat := none
  videoMd5Hashes : List String := []
  semanticIds : Option (List Int) := none
  videoEmbedding : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- heads_card.rs:23. -/
def headsEligible (q : Query) : Bool :=
  q.requestType == .forYou && !q.isUnderTheHoodRequest && q.userId != 0 &&
  q.switches.underTheHood && q.switches.underTheHoodFrame && q.switches.postHeadsCard &&
  q.switches.ranking

/-- heads_card.rs:33. -/
def headsShown (q : Query) : Bool :=
  headsEligible q && (!q.switches.underTheHoodSetting || q.underTheHoodSettingEnabled)

/-- `CandidateHelpers::get_screen_names`. The reposted author wins a shared key. -/
def screenNames (c : Candidate) : List (Nat × String) :=
  let author := (c.authorScreenName.map (c.authorId, ·)).toList
  match c.retweetedScreenName, c.retweetedUserId with
  | some name, some id => (id, name) :: author.filter (·.1 != id)
  | _, _ => author

/-- `d.is_finite() && d > 0.0` on bits. -/
def finitePositive (bits : Nat) : Bool := 0 < bits && bits < infinity64

/-- One response post. `label` is `safety_label_to_proto`. -/
def toPost (q : Query) (label : Int → Option Int) (c : Candidate) : Post where
  tweetId := c.tweetId
  authorId := c.authorId
  retweetedTweetId := c.retweetedTweetId.getD 0
  retweetedUserId := c.retweetedUserId.getD 0
  inReplyToTweetId := c.inReplyToTweetId.getD 0
  score := narrow (c.score.getD 0)
  inNetwork := c.inNetwork.getD false
  servedType := c.servedType.getD 0
  lastScoredMs := c.lastScoredAtMs.getD 0
  predictionRequestId := c.predictionRequestId.getD 0
  ancestors := c.ancestors
  tombstoneAncestorIds := c.tombstoneAncestorIds
  ancestorUsers := c.ancestorUsers
  quotedUserId := c.quotedUserId.getD 0
  screenNames := screenNames c
  visibilityReason := c.visibilityReason
  tweetTypeMetrics := c.tweetTypeMetrics.getD []
  followingRepliedUserIds := c.followingRepliedUserIds
  brandSafetyVerdict := c.brandSafetyVerdict.getD 3
  sfaScore := c.sfaScore
  safetyLabelTypes := c.safetyLabels.filterMap label
  tweetText := c.tweetText
  predictedDwellSec := (c.dwellTime.filter finitePositive).map narrow
  topicFeedbackTopic := c.topicFeedbackTopic
  topicFeedbackTopicId := c.topicFeedbackTopicId
  aiTrendName := c.aiTrendName
  aiTrendId := c.aiTrendId
  underTheHood := if q.isUnderTheHoodRequest || headsShown q then some {
    weightedScore := c.weightedScore
    valueModel := if q.switches.ranking then "vm_ranker" else "weighted"
    topHeads := c.topHeads } else none
  nsfwAuthorAds := c.nsfwAuthorAds.getD false

def toPosts (q : Query) (label : Int → Option Int) (cs : List Candidate) : List Post :=
  cs.map (toPost q label)

/-- Same posts, same order, one for one, and nothing depends on a neighbour. -/
theorem toPosts_order (q : Query) (label : Int → Option Int) (cs : List Candidate) :
    (toPosts q label cs).length = cs.length ∧
    (toPosts q label cs).map (·.tweetId) = cs.map (·.tweetId) ∧
    (toPosts q label cs).map (·.authorId) = cs.map (·.authorId) ∧
    (toPosts q label cs).map (·.ancestors) = cs.map (·.ancestors) ∧
    ∀ i : Nat, (toPosts q label cs)[i]? = (cs[i]?).map (toPost q label) := by
  refine ⟨by simp [toPosts], ?_, ?_, ?_, fun i => by simp [toPosts]⟩ <;>
    simp [toPosts, toPost, Function.comp_def]

/-- Absent and zero reference IDs look the same on the wire. Real post and user
IDs are not zero, so with that assumption nothing is lost. -/
theorem references_kept (q : Query) (label : Int → Option Int) (c : Candidate)
    (h : c.retweetedTweetId ≠ some 0 ∧ c.retweetedUserId ≠ some 0 ∧
      c.inReplyToTweetId ≠ some 0) :
    nonZero (toPost q label c).retweetedTweetId = c.retweetedTweetId ∧
    nonZero (toPost q label c).retweetedUserId = c.retweetedUserId ∧
    nonZero (toPost q label c).inReplyToTweetId = c.inReplyToTweetId := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ o : Option Nat, o ≠ some 0 → nonZero (o.getD 0) = o := by
    intro o ho
    cases o with
    | none => rfl
    | some n =>
      have : n ≠ 0 := fun h => ho (h ▸ rfl)
      simp [nonZero, this]
  exact ⟨key _ h1, key _ h2, key _ h3⟩

/-- If every candidate has a score and the list is descending, so are the
response scores. -/
theorem response_scores_descend (q : Query) (label : Int → Option Int) {cs : List Candidate}
    (scored : ∀ c ∈ cs, ∃ s, c.score = some s ∧ Ordered s)
    (h : cs.Pairwise fun a b => order 63 (b.score.getD 0) ≤ order 63 (a.score.getD 0)) :
    (toPosts q label cs).Pairwise fun a b => order 31 b.score ≤ order 31 a.score := by
  unfold toPosts
  rw [List.pairwise_map]
  refine h.imp_of_mem fun ha hb hab => ?_
  obtain ⟨_, ea, oa⟩ := scored _ ha
  obtain ⟨_, eb, ob⟩ := scored _ hb
  simp only [ea, eb, Option.getD_some] at hab
  simpa [toPost, ea, eb] using narrow_mono ob oa hab

/-- `TopKScoreSelector` ranks a missing score as negative infinity, but the
response reports 0.0. After a post scored -1.0, an unscored post shows a higher
score than the post ranked above it. -/
theorem missing_score_reads_as_zero (q : Query) (label : Int → Option Int) :
    let ranked : List Candidate := [{ tweetId := 1, score := some 0xBFF0000000000000 },
      { tweetId := 2, score := none }]
    (ranked.map fun c => order 63 (c.score.getD 0xFFF0000000000000)).Pairwise (· ≥ ·) ∧
    (toPosts q label ranked).map (·.score) = [0xBF800000, 0] ∧
    order 31 0xBF800000 < order 31 0 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have h : narrow 0xBFF0000000000000 = 0xBF800000 ∧ narrow 0 = 0 := by decide +kernel
  simp [toPosts, toPost, h.1, h.2]

/-- Dwell time is checked for finiteness before narrowing, not after. -/
theorem dwell_can_be_infinite (q : Query) (label : Int → Option Int) :
    (toPost q label { tweetId := 1, dwellTime := some 0x7FEFFFFFFFFFFFFF }).predictedDwellSec =
      some infinity32 := by
  have h : finitePositive 0x7FEFFFFFFFFFFFFF = true := by decide +kernel
  simp [toPost, Option.filter, h, finite_score_can_overflow.2]

/-! ## 5. Pipeline trace

`pipeline_trace` in under_the_hood.rs:28. Counts are `usize as u32`. -/

structure Component where
  name : String
  typeName : String
  offsetUs : Nat
  latencyUs : Nat
  input : Option Nat
  fetched : Option Nat
  kept : Option Nat
  removed : Option Nat
  deriving Repr, DecidableEq

mutual
inductive Trace where
  | mk (pipeline typeName : String) (latencyUs : Nat) (stages : List Stage)
inductive Stage where
  | mk (name : String) (total enabled offsetUs : Nat) (latencyUs size kept removed : Option Nat)
      (components : List Component) (nested : List Trace)
end

structure WireComponent where
  name : String
  offsetUs : Nat
  latencyUs : Nat
  input : Option Nat
  candidates : Option Nat
  kept : Option Nat
  removed : Option Nat
  /-- Removed and total. The service divides them as `f32`, or sends 0 when the total is 0. -/
  filterRate : Option (Nat × Nat)
  codeUrl : String
  deriving Repr, DecidableEq

mutual
inductive WireTrace where
  | mk (pipeline : String) (latencyUs : Nat) (stages : List WireStage) (codeUrl : String)
inductive WireStage where
  | mk (name : String) (total enabled offsetUs latencyUs : Nat)
      (input candidates kept removed : Option Nat)
      (components : List WireComponent) (nested : List WireTrace)
end

def u32 (n : Nat) : Nat := n % 2 ^ 32

/-- Module path of a Home Mixer type, from the segments of its type name. -/
def codePath : List String → Option (List String)
  | crate :: a :: b :: rest =>
    if crate = "xai_home_mixer" then some (a :: b :: rest).dropLast else none
  | _ => none

/-- under_the_hood.rs:16. -/
def codeUrl (typeName : String) : String :=
  match codePath (((typeName.splitOn "<").headD "").splitOn "::") with
  | some path => "https://github.com/xai-org/x-algorithm/blob/main/home-mixer/" ++
      "/".intercalate path ++ ".rs"
  | none => ""

def both : Option Nat → Option Nat → Option (Nat × Nat)
  | some a, some b => some (a, b)
  | _, _ => none

def Component.wire (c : Component) : WireComponent where
  name := c.name
  offsetUs := c.offsetUs
  latencyUs := c.latencyUs
  input := c.input.map u32
  candidates := c.fetched.map u32
  kept := c.kept.map u32
  removed := c.removed.map u32
  filterRate := (both c.kept c.removed).map fun (k, r) => (r, k + r)
  codeUrl := codeUrl c.typeName

mutual
def Trace.wire : Trace → WireTrace
  | .mk pipeline typeName latency stages => .mk pipeline latency (wireStages stages) (codeUrl typeName)
def Stage.wire : Stage → WireStage
  | .mk name total enabled offset latency size kept removed components nested =>
    .mk name (u32 total) (u32 enabled) offset (latency.getD 0)
      ((both kept removed).map fun (k, r) => u32 (k + r)) (size.map u32) (kept.map u32)
      (removed.map u32) (components.map Component.wire) (wireTraces nested)
def wireStages : List Stage → List WireStage
  | [] => []
  | s :: ss => s.wire :: wireStages ss
def wireTraces : List Trace → List WireTrace
  | [] => []
  | t :: ts => t.wire :: wireTraces ts
end

/-- Stages and nested pipelines are converted one for one, in order. -/
theorem trace_order (ss : List Stage) (ts : List Trace) :
    wireStages ss = ss.map Stage.wire ∧ wireTraces ts = ts.map Trace.wire := by
  constructor
  · induction ss with
    | nil => rfl
    | cons s ss ih => simp [wireStages, ih]
  · induction ts with
    | nil => rfl
    | cons t ts ih => simp [wireTraces, ih]

/-- Below 2^32 every count is exact, and the filter rate is at most one. -/
theorem component_counts (c : Component) {k r : Nat} (hk : c.kept = some k)
    (hr : c.removed = some r) (small : k < 2 ^ 32 ∧ r < 2 ^ 32) :
    c.wire.kept = some k ∧ c.wire.removed = some r ∧ c.wire.filterRate = some (r, k + r) ∧
      r ≤ k + r := by
  simp [Component.wire, hk, hr, both, u32, Nat.mod_eq_of_lt small.1, Nat.mod_eq_of_lt small.2]

/-- Links go only to types of this crate that sit inside a module. -/
theorem codePath_some {segments path : List String} (h : codePath segments = some path) :
    path ≠ [] ∧ ∃ typeName, segments = "xai_home_mixer" :: path ++ [typeName] := by
  match segments with
  | crate :: a :: b :: rest =>
    simp only [codePath, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp, (a :: b :: rest).getLast (by simp), ?_⟩
    rw [List.cons_append, List.dropLast_concat_getLast]

/-! ## 6. The feed response

`get_for_you_feed` in for_you_server.rs:39 and `add_cards` in heads_card.rs:42. -/

/-- `PushToHomePost`. -/
structure Push where
  tweetId : Nat
  inReplyToTweetId : Nat := 0
  conversationId : Nat := 0
  deriving Repr, DecidableEq

/-- What `marshal_prompt` makes of a prompt. Its Thrift types are unpublished. -/
inductive Prompt where
  | entry (id : String)
  | cover
  | invalid
  deriving Repr, DecidableEq

/-- `feed_item::Item`. Ads, prompts and Who to Follow keep only what decides
their place in a timeline. `unset` is `None`. -/
inductive Item where
  | post (p : Post)
  | pushToHome (p : Push)
  | ad (entryId : String)
  | whoToFollow (hasResponse : Bool)
  | prompt (p : Prompt)
  | frame (f : Frame)
  | survey
  | carousel (videos : List Post)
  | unset
  deriving Repr, DecidableEq

structure FeedItem where
  position : Int := 0
  item : Item
  deriving Repr, DecidableEq

def headsRoute : String := "/cards/under_the_hood/heads"
def traceRoute : String := "/cards/under_the_hood/trace"

def cardFrame (route payload : String) (occurrence : Nat) : Frame :=
  { payload, route, occurrence, fetchRoute := route }

/-- A card is requested for a post that carries at least one head. -/
def wantsCard : Item → Bool
  | .post p => p.underTheHood.any (!·.topHeads.isEmpty)
  | _ => false

/-- The post shown on the card: the original of a repost. -/
def cardTweetId (p : Post) : Nat := if p.retweetedTweetId = 0 then p.tweetId else p.retweetedTweetId

/-- The payload for item `i`. An error, a timeout and an empty reply all give none. -/
def cardFor (reply : Nat → Outcome (Option String)) (i : Nat) (x : FeedItem) : Option String :=
  if wantsCard x.item then (reply i).get?.getD none else none

def attach (payload : Option String) (x : FeedItem) : FeedItem :=
  match payload, x.item with
  | some s, .post p =>
    { x with item := .post { p with supplementaryFrame := some (cardFrame headsRoute s 0) } }
  | _, _ => x

def attachCards (reply : Nat → Outcome (Option String)) (i : Nat) : List FeedItem → List FeedItem
  | [] => []
  | x :: xs => attach (cardFor reply i x) x :: attachCards reply (i + 1) xs

def insertCards (reply : Nat → Outcome (Option String)) (i occurrence : Nat) :
    List FeedItem → List FeedItem
  | [] => []
  | x :: xs =>
    match cardFor reply i x with
    | some s => x :: { position := x.position, item := .frame (cardFrame headsRoute s occurrence) }
        :: insertCards reply (i + 1) (occurrence + 1) xs
    | none => x :: insertCards reply (i + 1) occurrence xs

def addCards (sw : Switches) (reply : Nat → Outcome (Option String)) (xs : List FeedItem) :
    List FeedItem :=
  if sw.supplementaryFrame then attachCards reply 0 xs else insertCards reply 0 0 xs

/-- The parsed `request_context` values that entry code compares against. -/
inductive Context where
  | pullToRefresh | launch | navigate | manualRefresh | viewportAwareRefresh
  | tweetSelfThread | backgroundFetch | other
  deriving Repr, DecidableEq

/-- `RequestContext::parse` and `ClientPlatform`, from an unpublished library. -/
structure Client where
  context : String → Context
  isIos : Int → Bool
  isAndroid : Int → Bool

/-- What a candidate pipeline returns: its hydrated query, the selected items
and its trace. -/
structure PipelineOutput where
  query : Query
  selected : List FeedItem
  trace : Option Trace

structure Feed where
  items : List FeedItem
  trace : Option WireTrace

/-- for_you_server.rs:53. -/
def showsTraceFrame (client : Client) (q : Query) : Bool :=
  q.switches.underTheHoodFrame && q.switches.underTheHood &&
  (!q.switches.underTheHoodSetting || q.underTheHoodSettingEnabled) &&
  !q.underTheHoodTraceLimited && !q.isPolling &&
  client.context q.requestContext != .backgroundFetch

/-- for_you_server.rs:51-93, after both joined calls are done. -/
def finish (client : Client) (out : PipelineOutput) (traceReply : Outcome (Option String))
    (cards : Nat → Outcome (Option String)) : Feed :=
  let q := out.query
  let shown := showsTraceFrame client q
  let rendered := if shown || q.isUnderTheHoodRequest then out.trace.map Trace.wire else none
  let items := if headsShown q then addCards q.switches cards out.selected else out.selected
  let frame := if shown && rendered.isSome then traceReply.get?.getD none else none
  { items := match frame with
      | some s => { position := 0, item := .frame (cardFrame traceRoute s 0) } :: items
      | none => items
    trace := if q.isUnderTheHoodRequest then rendered else none }

/-- A frame that the server itself adds. -/
def added (x : FeedItem) : Bool :=
  match x.item with
  | .frame f => f.route = headsRoute || f.route = traceRoute
  | _ => false

/-- An item without the frame that `add_cards` may attach to a post. -/
def bare (x : FeedItem) : FeedItem :=
  match x.item with
  | .post p => { x with item := .post { p with supplementaryFrame := none } }
  | _ => x

/-- `ys` is `xs` in the same order, with server frames inserted and possibly a
supplementary frame set on some posts. -/
inductive Extends : List FeedItem → List FeedItem → Prop
  | nil : Extends [] []
  | keep {x y xs ys} : bare y = bare x → Extends xs ys → Extends (x :: xs) (y :: ys)
  | insert {y xs ys} : added y = true → Extends xs ys → Extends xs (y :: ys)

theorem Extends.refl : ∀ xs, Extends xs xs
  | [] => .nil
  | _ :: xs => .keep rfl (Extends.refl xs)

theorem added_bare (x : FeedItem) : added (bare x) = added x := by
  obtain ⟨position, item⟩ := x
  cases item <;> rfl

/-- Dropping the server's frames gives back the pipeline's items. -/
theorem Extends.erase {xs ys : List FeedItem} (h : Extends xs ys) :
    (ys.filter (!added ·)).map bare = (xs.filter (!added ·)).map bare := by
  induction h with
  | nil => rfl
  | @keep x y _ _ e _ ih =>
    have : added y = added x := by rw [← added_bare y, e, added_bare]
    cases h : added x <;> simp [this, h, ih, e]
  | insert a _ ih => simp [a, ih]

/-- Any property of the pipeline's items that ignores supplementary frames holds
for every response item the server did not add. -/
theorem Extends.transfer {xs ys : List FeedItem} (h : Extends xs ys) (P : FeedItem → Prop)
    (hp : ∀ x ∈ xs, P (bare x)) : ∀ y ∈ ys, added y = true ∨ P (bare y) := by
  induction h with
  | nil => simp
  | @keep x y _ _ e _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr (e ▸ hp x (by simp))
    · exact ih (fun a ha => hp a (by simp [ha])) z hz
  | insert a _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl a
    · exact ih hp z hz

theorem bare_attach (payload : Option String) (x : FeedItem) : bare (attach payload x) = bare x := by
  obtain ⟨position, item⟩ := x
  cases payload <;> cases item <;> rfl

theorem attachCards_extends (reply : Nat → Outcome (Option String)) (xs : List FeedItem) :
    ∀ i, Extends xs (attachCards reply i xs) := by
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih => exact fun i => .keep (bare_attach _ x) (ih _)

theorem insertCards_extends (reply : Nat → Outcome (Option String)) (xs : List FeedItem) :
    ∀ i n, Extends xs (insertCards reply i n xs) := by
  induction xs with
  | nil => exact fun _ _ => .nil
  | cons x xs ih =>
    intro i n
    unfold insertCards
    split
    · exact .keep rfl (.insert (by simp [added, cardFrame]) (ih _ _))
    · exact .keep rfl (ih _ _)

theorem addCards_extends (sw : Switches) (reply : Nat → Outcome (Option String))
    (xs : List FeedItem) : Extends xs (addCards sw reply xs) := by
  unfold addCards
  split
  · exact attachCards_extends reply xs 0
  · exact insertCards_extends reply xs 0 0

/-- In supplementary mode no item is added or moved. -/
theorem supplementary_mode_keeps_rows {sw : Switches} (h : sw.supplementaryFrame = true)
    (reply : Nat → Outcome (Option String)) (xs : List FeedItem) :
    (addCards sw reply xs).map bare = xs.map bare := by
  simp only [addCards, h, ite_true]
  suffices ∀ i, (attachCards reply i xs).map bare = xs.map bare from this 0
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => exact fun i => by simp [attachCards, bare_attach, ih]

/-- The whole response relates to the pipeline's items in this way, whatever
Jetfuel replies. -/
theorem finish_extends (client : Client) (out : PipelineOutput)
    (traceReply : Outcome (Option String)) (cards : Nat → Outcome (Option String)) :
    Extends out.selected (finish client out traceReply cards).items := by
  have base : Extends out.selected
      (if headsShown out.query then addCards out.query.switches cards out.selected
        else out.selected) := by
    split
    · exact addCards_extends _ _ _
    · exact .refl _
  unfold finish
  dsimp only
  generalize (if (showsTraceFrame client out.query && _) = true then _ else none) = frame
  cases frame with
  | none => exact base
  | some s => exact .insert (by simp [added, cardFrame]) base

/-- No payload is available. -/
def NoPayload (o : Outcome (Option String)) : Prop := o.get?.getD none = none

/-- Without any card or trace payload the response is the pipeline's list itself. -/
theorem finish_without_jetfuel (client : Client) (out : PipelineOutput)
    {traceReply : Outcome (Option String)} {cards : Nat → Outcome (Option String)}
    (ht : NoPayload traceReply) (hc : ∀ i, NoPayload (cards i)) :
    (finish client out traceReply cards).items = out.selected := by
  have none_for : ∀ i x, cardFor cards i x = none := by
    intro i x
    unfold cardFor
    split
    · exact hc i
    · rfl
  have a : ∀ xs i, attachCards cards i xs = xs := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih => exact fun i => by simp [attachCards, none_for, ih, attach]
  have b : ∀ xs i n, insertCards cards i n xs = xs := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x xs ih => exact fun i n => by simp [insertCards, none_for, ih]
  have : traceReply.get?.getD none = none := ht
  simp [finish, this, addCards, a, b]

/-- The trace frame, when there is one, is the first item. -/
theorem trace_frame_is_first (client : Client) (out : PipelineOutput) {payload : String}
    {cards : Nat → Outcome (Option String)} (shown : showsTraceFrame client out.query = true)
    (traced : out.trace.isSome = true) :
    (finish client out (.ok (some payload)) cards).items.head? =
      some { position := 0, item := .frame (cardFrame traceRoute payload 0) } := by
  simp [finish, shown, traced, Outcome.get?]

/-- The trace itself is returned only to an under-the-hood request. -/
theorem trace_needs_request (client : Client) (out : PipelineOutput)
    (traceReply : Outcome (Option String)) (cards : Nat → Outcome (Option String)) :
    (finish client out traceReply cards).trace =
      if out.query.isUnderTheHoodRequest then out.trace.map Trace.wire else none := by
  unfold finish
  dsimp only
  cases out.query.isUnderTheHoodRequest <;> simp

/-! ## 7. URT timelines

`make_urt_timeline` in util/urt/mod.rs:34 for For You and Ranked Following, and
in util/urt/reverse_chron_following/mod.rs:21 for Following. -/

inductive Surface where
  | home
  | chronological
  deriving Repr, DecidableEq

inductive Kind where
  | post | conversation | pushToHome | ad | whoToFollow | prompt | frame | survey | carousel
  | cursor
  deriving Repr, DecidableEq

/-- One timeline entry: where it is, what it is, and which posts it shows. -/
structure Entry where
  id : String
  kind : Kind
  sortIndex : Int := 0
  /-- Post IDs shown, in order. For a post or a conversation the last is the post itself. -/
  tweets : List Int := []
  /-- `all_tweet_ids` of a conversation module. -/
  conversation : List Int := []
  frame : Option Frame := none
  cursor : Option Cursor := none
  deriving Repr, DecidableEq

/-- Rust's `as i64` on a `u64`. -/
def i64 (n : Nat) : Int := if n < 2 ^ 63 then (n : Int) else (n : Int) - 2 ^ 64

theorem i64_injective {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : i64 a = i64 b) :
    a = b := by
  unfold i64 at h
  split at h <;> split at h <;> omega

/-- convo_marshaller.rs:16. The root, the newest other ancestor, then the post.
Tombstoned ancestors are hidden. -/
def moduleIds (p : Post) : List Nat :=
  let sorted := p.ancestors.mergeSort (· ≤ ·)
  let newest := if 1 < sorted.length then sorted.getLast? else none
  (sorted.head?.toList ++ newest.toList ++ [p.tweetId]).filter fun id =>
    id == p.tweetId || !p.tombstoneAncestorIds.contains id

def withNonce (nonce : Option Nat) (id : String) : String :=
  match nonce with
  | some n => s!"{id}-{n}"
  | none => id

def isModule (s : Surface) (p : Post) : Bool :=
  !p.ancestors.isEmpty || (s == .home && !p.followingRepliedUserIds.isEmpty)

def renderPost (s : Surface) (nonce : Option Nat) (p : Post) : Entry :=
  if isModule s p then {
    id := withNonce nonce s!"home-conversation-{p.tweetId}", kind := .conversation
    tweets := (moduleIds p).map i64
    conversation := ((p.ancestors ++ [p.tweetId]).mergeSort (· ≤ ·)).map i64
    frame := p.supplementaryFrame }
  else {
    id := withNonce nonce s!"tweet-{p.tweetId}", kind := .post
    tweets := [i64 p.tweetId], frame := p.supplementaryFrame }

/-- push_to_home_marshaller.rs:14. -/
def renderPush (p : Push) : Entry :=
  let root := if p.conversationId ≠ 0 ∧ p.conversationId ≠ p.tweetId then [p.conversationId] else []
  let known := (nonZero p.conversationId).toList
  let known := if p.inReplyToTweetId ≠ 0 ∧ ¬ known.contains p.inReplyToTweetId
    then known ++ [p.inReplyToTweetId] else known
  let known := if known.contains p.tweetId then known else known ++ [p.tweetId]
  { id := s!"push-to-home-{p.tweetId}", kind := .pushToHome
    tweets := (root ++ [p.tweetId]).map i64, conversation := known.map i64 }

def slug (route : String) : String :=
  String.ofList ((route.toList.dropWhile (· == '/')).map fun c => if c = '/' then '-' else c)

/-- frame_marshaller.rs:42. A heads card is named after the last post before it. -/
def frameId (init : Int) (lastPost : Option String) (f : Frame) : String :=
  match if f.route = headsRoute then lastPost else none with
  | some post => s!"frame-{slug f.route}-{post}"
  | none => s!"frame-{slug f.route}-{init}-{f.occurrence}"

/-- The carousel shows the original of a repost. -/
def sourceTweetId (p : Post) : Nat := cardTweetId p

def renderItem (s : Surface) (init : Int) (nonce : Option Nat) (lastPost : Option String) :
    Item → Option Entry
  | .post p => some (renderPost s nonce p)
  | .ad id => some { id, kind := .ad }
  | .whoToFollow true => some { id := s!"who-to-follow-{init}", kind := .whoToFollow }
  | .whoToFollow false => none
  | .prompt (.entry id) => some { id, kind := .prompt }
  | .prompt _ => none
  | .unset => none
  | item => if s = .chronological then none else
    match item with
    | .pushToHome p => some (renderPush p)
    | .frame f => some { id := frameId init lastPost f, kind := .frame, frame := some f }
    | .survey => some { id := "relevanceprompt-feed-survey-prompt", kind := .survey }
    | .carousel (v :: vs) => some {
        id := s!"video-carousel-{init}", kind := .carousel
        tweets := (v :: vs).map fun p => i64 (sourceTweetId p) }
    | _ => none

def Item.isPost : Item → Bool
  | .post _ => true
  | _ => false

def renderAll (s : Surface) (init : Int) (nonce : Option Nat) :
    Option String → List Item → List Entry
  | _, [] => []
  | last, x :: xs =>
    match renderItem s init nonce last x with
    | some e => e :: renderAll s init nonce (if x.isPost then some e.id else last) xs
    | none => renderAll s init nonce last xs

/-- Sort indexes count down from `init`. -/
def place (init : Int) : List Entry → List Entry
  | [] => []
  | e :: es => { e with sortIndex := init } :: place (init - 1) es

/-- `cursors::initial_sort_index`. `nowId` is `current_time_to_id()`. -/
def initialSortIndex (nowId : Int) : Option Cursor → Int
  | some c => if c.cursorType = some .top then nowId else c.initialSortIndex
  | none => nowId

/-- `cursor_post_ids`: the first and last post. -/
def postIds (items : List Item) : List Int :=
  items.filterMap fun
    | .post p => if 0 < p.tweetId then some (i64 p.tweetId) else none
    | _ => none

/-- `FollowingPaginationMeta`. -/
structure Pagination where
  truncated : Bool := false
  bottomTweetId : Option Nat := none
  deriving Repr, DecidableEq

def cursorEntry (name : String) (sort : Int) (c : Cursor) : Entry :=
  { id := s!"{name}-{sort}", kind := .cursor, sortIndex := sort, cursor := some c }

def positive (o : Option Int) : Option Int := o.filter (0 < ·)

/-- `should_emit_gap_cursor`. -/
def emitsGap (cursor : Option Cursor) (items : List Item) (page : Pagination) : Bool :=
  (cursor.bind (·.cursorType)).any (fun t => t = .top || t = .gap) &&
  page.truncated && !(postIds items).isEmpty

def topCursor (s : Surface) (sort : Int) (cursor : Option Cursor) (items : List Item) : Entry :=
  let id := match s with
    | .home => some ((postIds items).head?.getD 0)
    | .chronological => (postIds items).head?.or (positive (cursor.bind (·.id)))
  cursorEntry "cursor-top" sort ⟨sort + 10000, id, some .top, none⟩

def bottomCursor (s : Surface) (sort : Int) (cursor : Option Cursor) (page : Pagination)
    (items : List Item) : Entry :=
  match s with
  | .home => cursorEntry "cursor-bottom" sort
      ⟨sort - 2, some ((postIds items).getLast?.getD 0), some .bottom, none⟩
  | .chronological =>
    let bottom := (page.bottomTweetId.map i64).or (postIds items).getLast?
    let inbound := positive (cursor.bind (·.id))
    if emitsGap cursor items page then
      let boundary := (positive (cursor.bind (·.gapBoundaryId))).or inbound
      cursorEntry "cursor-gap" sort ⟨sort - 2, bottom.or boundary, some .gap, boundary⟩
    else cursorEntry "cursor-bottom" sort ⟨sort - 2, bottom.or inbound, some .bottom, none⟩

/-- Instructions other than the entries. -/
inductive Instruction where
  | clearCache
  | navigateToTop
  | newPostsPill (delayMs : Int) (users : Option (List Int))
  | cover
  deriving Repr, DecidableEq

/-- navigation.rs:10. -/
def navigation (client : Client) (ctx : Context) (app : Int) (items : List Item) :
    List Instruction :=
  let ios := client.isIos app
  let android := client.isAndroid app
  let clears := if ios then
      [Context.pullToRefresh, .launch, .navigate, .manualRefresh, .viewportAwareRefresh].contains ctx
    else android && [Context.pullToRefresh, .launch].contains ctx
  let push := items.any fun | .pushToHome _ => true | _ => false
  let moves := if ios then [Context.launch, .navigate, .manualRefresh].contains ctx
    else android && ctx == .launch
  (if (clears || push) && 10 ≤ (items.filter (·.isPost)).length then [.clearCache] else []) ++
  (if moves then [.navigateToTop] else [])

/-- The author shown for a post: the original author of a repost. -/
def shownAuthor (p : Post) : Nat := if p.retweetedTweetId ≠ 0 then p.retweetedUserId else p.authorId

/-- `extract_pill_user_ids`: the first three distinct authors other than the viewer. -/
def pillUsers (viewer : Nat) : List Int → List Item → List Int
  | seen, [] => seen
  | seen, .post p :: xs =>
    let a := shownAuthor p
    if a ≠ viewer ∧ a ≠ 0 ∧ ¬ seen.contains (i64 a) then
      if seen.length = 2 then seen ++ [i64 a] else pillUsers viewer (seen ++ [i64 a]) xs
    else pillUsers viewer seen xs
  | seen, _ :: xs => pillUsers viewer seen xs

/-- new_tweets_pill.rs:20. -/
def pill (s : Surface) (ctx : Context) (viewer : Nat) (cursor : Option Cursor)
    (items : List Item) : List Instruction :=
  let users := pillUsers viewer [] items
  let users := if 3 ≤ users.length then some users else none
  if cursor.bind (·.cursorType) ≠ some .top ∨ ctx = .pullToRefresh ∨
      (s = .home ∧ users = none) then []
  else [.newPostsPill (if ctx = .tweetSelfThread ∨ ctx = .manualRefresh then 0 else 240000) users]

def covers (items : List Item) : List Instruction :=
  items.filterMap fun | .prompt .cover => some .cover | _ => none

structure Timeline where
  page : String
  instructions : List Instruction
  entries : List Entry
  deriving Repr, DecidableEq

structure TimelineInput where
  cursor : Option Cursor
  context : Context
  clientAppId : Int
  viewerId : Nat
  nonce : Option Nat := none
  page : String
  pagination : Pagination := {}

def timeline (client : Client) (nowId : Int) (s : Surface) (t : TimelineInput)
    (feed : List FeedItem) : Timeline :=
  let items := feed.map (·.item)
  let init := initialSortIndex nowId t.cursor
  let body := place init (renderAll s init t.nonce none items)
  let top := (body.head?.map (·.sortIndex + 1)).getD (init + 1)
  let bottom := (body.getLast?.map (·.sortIndex - 1)).getD init
  { page := t.page
    instructions := (if s = .home then navigation client t.context t.clientAppId items else []) ++
      pill s t.context t.viewerId t.cursor items ++ covers items
    entries := topCursor s top t.cursor items :: body ++
      [bottomCursor s bottom t.cursor t.pagination items] }

/-! ### What a timeline preserves -/

/-- The post that an entry stands for. -/
def Entry.focal (e : Entry) : Option Int :=
  if e.kind = .post ∨ e.kind = .conversation then e.tweets.getLast? else none

theorem renderPost_focal (s : Surface) (nonce : Option Nat) (p : Post) :
    (renderPost s nonce p).focal = some (i64 p.tweetId) := by
  unfold renderPost
  split <;> simp [Entry.focal, moduleIds, List.filter_append]

theorem renderItem_focal {s : Surface} {init : Int} {nonce : Option Nat} {last : Option String}
    {x : Item} {e : Entry} (hx : x.isPost = false) (h : renderItem s init nonce last x = some e) :
    e.focal = none := by
  cases x with
  | post p => cases hx
  | whoToFollow b => cases b <;> simp [renderItem] at h <;> subst h <;> rfl
  | prompt r => cases r <;> simp [renderItem] at h <;> subst h <;> rfl
  | carousel vs => cases vs <;> simp [renderItem] at h <;> obtain ⟨_, rfl⟩ := h <;> rfl
  | ad | unset => simp [renderItem] at h <;> subst h <;> rfl
  | pushToHome | frame | survey => simp [renderItem] at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

/-- The posts of a feed as `i64`, in order. -/
def shownPosts (items : List Item) : List Int :=
  items.filterMap fun | .post p => some (i64 p.tweetId) | _ => none

theorem renderAll_posts (s : Surface) (init : Int) (nonce : Option Nat) (items : List Item) :
    ∀ last, (renderAll s init nonce last items).filterMap Entry.focal = shownPosts items := by
  induction items with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro last
    cases hx : x.isPost with
    | true =>
      cases x with
      | post p => simp [renderAll, renderItem, renderPost_focal, ih, shownPosts]
      | _ => cases hx
    | false =>
      have skip : shownPosts (x :: xs) = shownPosts xs := by
        cases x <;> first | rfl | cases hx
      rw [skip, renderAll]
      split
      · next h => rw [List.filterMap_cons_none (renderItem_focal hx h), ih]
      · exact ih _

theorem place_focal (es : List Entry) : ∀ init,
    (place init es).filterMap Entry.focal = es.filterMap Entry.focal := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun init => by simp only [place, List.filterMap_cons, ih]; rfl

theorem place_length (es : List Entry) : ∀ init, (place init es).length = es.length := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun init => by simp [place, ih]

theorem place_sorts (es : List Entry) : ∀ init,
    (place init es).map (·.sortIndex) = (List.range es.length).map fun i : Nat => init - i := by
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro init
    simp only [place, List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_map]
    simp only [Function.comp_def, List.cons.injEq]
    refine ⟨by simp, List.map_congr_left fun i _ => ?_⟩
    omega

theorem topCursor_facts (s : Surface) (sort : Int) (c : Option Cursor) (items : List Item) :
    (topCursor s sort c items).focal = none ∧ (topCursor s sort c items).sortIndex = sort := by
  cases s <;> exact ⟨rfl, rfl⟩

theorem bottomCursor_facts (s : Surface) (sort : Int) (c : Option Cursor) (page : Pagination)
    (items : List Item) : (bottomCursor s sort c page items).focal = none ∧
      (bottomCursor s sort c page items).sortIndex = sort := by
  cases s with
  | home => exact ⟨rfl, rfl⟩
  | chronological =>
    unfold bottomCursor
    dsimp only
    split <;> exact ⟨rfl, rfl⟩

/-- Every post of the feed has exactly one entry, in feed order, and no entry
stands for any other post. This holds for both timeline builders. -/
theorem timeline_posts (client : Client) (nowId : Int) (s : Surface) (t : TimelineInput)
    (feed : List FeedItem) :
    (timeline client nowId s t feed).entries.filterMap Entry.focal =
      shownPosts (feed.map (·.item)) := by
  simp only [timeline, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    (topCursor_facts ..).1, (bottomCursor_facts ..).1, place_focal, renderAll_posts,
    List.append_nil]

/-- Sort indexes fall by one from the top cursor to the bottom cursor, so a client
that sorts by them sees the feed order. The service computes them in `i64`. -/
theorem timeline_sorts (client : Client) (nowId : Int) (s : Surface) (t : TimelineInput)
    (feed : List FeedItem) :
    let es := (timeline client nowId s t feed).entries
    es.map (·.sortIndex) =
      (List.range es.length).map fun i : Nat => initialSortIndex nowId t.cursor + 1 - i := by
  dsimp only [timeline]
  generalize initialSortIndex nowId t.cursor = init
  generalize renderAll s init t.nonce none (feed.map (·.item)) = es
  have key := place_sorts es init
  have len := place_length es init
  have first : ((place init es).head?.map (·.sortIndex + 1)).getD (init + 1) = init + 1 := by
    cases es <;> simp [place]
  have last : ((place init es).getLast?.map (·.sortIndex - 1)).getD init = init - es.length := by
    have h : (place init es).getLast?.map (·.sortIndex) =
        ((List.range es.length).map fun i : Nat => init - i).getLast? := by
      rw [← key, List.getLast?_map]
    cases es with
    | nil => simp [place]
    | cons e es =>
      rw [List.length_cons, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_concat, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, hs⟩ := h
      simp only [ha, Option.map_some, Option.getD_some, hs, List.length_cons]
      omega
  rw [first, last]
  simp only [List.map_cons, List.map_append, List.map_nil, (topCursor_facts ..).2,
    (bottomCursor_facts ..).2, key, List.length_cons, List.length_append, List.length_nil, len,
    List.cons_append]
  rw [show es.length + (0 + 1) + 1 = (es.length + 1) + 1 from by omega, List.range_succ_eq_map,
    List.range_succ, List.map_cons, List.map_map, List.map_append]
  simp only [Function.comp_def, List.cons.injEq]
  refine ⟨by simp, ?_⟩
  congr 1
  · exact List.map_congr_left fun i _ => by omega
  · simp
    omega

theorem timeline_strictly_descends (client : Client) (nowId : Int) (s : Surface)
    (t : TimelineInput) (feed : List FeedItem) :
    (timeline client nowId s t feed).entries.Pairwise fun a b => b.sortIndex < a.sortIndex := by
  have h := timeline_sorts client nowId s t feed
  dsimp only at h
  have down : ((timeline client nowId s t feed).entries.map (·.sortIndex)).Pairwise
      fun a b => b < a := by
    rw [h, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  exact List.pairwise_map.1 down

/-- `position` does not affect the timeline, though it is logged with each post. -/
theorem positions_ignored (client : Client) (nowId : Int) (s : Surface) (t : TimelineInput)
    {a b : List FeedItem} (h : a.map (·.item) = b.map (·.item)) :
    timeline client nowId s t a = timeline client nowId s t b := by
  simp only [timeline, h]

/-- The Following timeline has no case for these four kinds and drops them. -/
theorem following_drops_modules (init : Int) (last : Option String) (p : Push) (f : Frame)
    (vs : List Post) :
    renderItem .chronological init none last (.pushToHome p) = none ∧
    renderItem .chronological init none last (.frame f) = none ∧
    renderItem .chronological init none last .survey = none ∧
    renderItem .chronological init none last (.carousel vs) = none := by
  simp [renderItem]

/-- In row mode each heads card is named after the post directly above it. -/
theorem card_is_named_after_its_post (init : Int) (nonce : Option Nat) (last : Option String)
    (p : Post) (payload : String) (n : Nat) (rest : List Item) :
    ∃ e₁ e₂ es, renderAll .home init nonce last
        (.post p :: .frame (cardFrame headsRoute payload n) :: rest) = e₁ :: e₂ :: es ∧
      e₁.focal = some (i64 p.tweetId) ∧
      e₂.id = s!"frame-{slug headsRoute}-{e₁.id}" := by
  exact ⟨renderPost .home nonce p, _, _, rfl, renderPost_focal .., by
    simp [frameId, cardFrame, Item.isPost]⟩

theorem mem_moduleIds {p : Post} {id : Nat} (h : id ∈ moduleIds p) :
    id = p.tweetId ∨ (id ∈ p.ancestors ∧ id ∉ p.tombstoneAncestorIds) := by
  have sorted : ∀ {x}, x ∈ p.ancestors.mergeSort (· ≤ ·) → x ∈ p.ancestors :=
    fun h => (List.mergeSort_perm _ _).mem_iff.1 h
  simp only [moduleIds, List.mem_filter, List.mem_append, List.mem_singleton, Option.mem_toList,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨(h | h) | h, k⟩ := h
  · exact k.imp_right fun k => ⟨sorted (List.mem_of_mem_head? h), k⟩
  · split at h
    · exact k.imp_right fun k => ⟨sorted (List.mem_of_getLast? h), k⟩
    · cases h
  · exact .inl h

/-- A conversation shows at most three posts. With distinct ancestors that are
older than the post, IDs strictly increase, so nothing is shown twice. -/
theorem moduleIds_ascending {p : Post} (distinct : p.ancestors.Nodup)
    (older : ∀ a ∈ p.ancestors, a < p.tweetId) :
    (moduleIds p).Pairwise (· < ·) ∧ (moduleIds p).length ≤ 3 := by
  have perm := List.mergeSort_perm p.ancestors (· ≤ ·)
  have mem : ∀ x ∈ p.ancestors.mergeSort (· ≤ ·), x < p.tweetId :=
    fun x hx => older x (perm.mem_iff.1 hx)
  have sorted : (p.ancestors.mergeSort (· ≤ ·)).Pairwise (· < ·) := by
    have le := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) p.ancestors
    have ne := perm.nodup_iff.2 distinct
    exact (le.and ne).imp fun ⟨a, b⟩ => by simp at a; omega
  unfold moduleIds
  dsimp only
  generalize p.ancestors.mergeSort (· ≤ ·) = l at mem sorted
  suffices h : (l.head?.toList ++ (if 1 < l.length then l.getLast? else none).toList ++
      [p.tweetId]).Pairwise (· < ·) ∧ (l.head?.toList ++
      (if 1 < l.length then l.getLast? else none).toList ++ [p.tweetId]).length ≤ 3 from
    ⟨h.1.filter _, Nat.le_trans (List.length_filter_le ..) h.2⟩
  match l with
  | [] => simp
  | [a] => simpa using mem a (by simp)
  | a :: b :: rest =>
    have hl : (a :: b :: rest).getLast? = some ((b :: rest).getLast (by simp)) := by
      simp [List.getLast?_eq_some_getLast]
    have m := List.getLast_mem (l := b :: rest) (by simp)
    have one := (List.pairwise_cons.1 sorted).1 _ m
    have two := mem _ (List.mem_cons_of_mem a m)
    have three := mem a (by simp)
    simp only [List.length_cons, hl]
    simp
    omega

/-! ## 8. Serving a request

These relations say which responses are possible. `pipeline q out` says that the
candidate pipeline may return `out` for `q`. Put a pipeline contract there to get
a statement about responses. -/

/-- `params::TEST_USER_IDS`. The feed servers return nothing for them. -/
def testUsers : List Nat := [123, 234]

/-- heads_card.rs `BUDGET`. -/
def cardBudgetMs : Nat := 300

structure Calls where
  viewer : Remote ViewerData
  resurrection : Remote (Option Int)
  /-- Jetfuel's reply for the trace frame. Home Mixer sets no timeout on it. -/
  traceFrame : Remote (Option String)
  /-- Jetfuel's reply for the card of item `i`. -/
  card : Nat → Remote (Option String)

abbrev Pipeline := Query → PipelineOutput → Prop

def requestsTraceFrame (client : Client) (out : PipelineOutput) : Bool :=
  showsTraceFrame client out.query && out.trace.isSome

def Finishes (client : Client) (calls : Calls) (out : PipelineOutput) (feed : Feed) : Prop :=
  ∃ t c, (requestsTraceFrame client out = true → Awaited calls.traceFrame t) ∧
    (∀ i, Settles cardBudgetMs (calls.card i) (c i)) ∧ feed = finish client out t c

/-- `ForYouFeedServer::get_for_you_feed`. -/
def FeedFor (client : Client) (pipeline : Pipeline) (calls : Calls) (q : Query) (feed : Feed) :
    Prop :=
  if q.userId ∈ testUsers then feed = ⟨[], none⟩
  else ∃ out, pipeline q out ∧ Finishes client calls out feed

/-- `get_for_you_feed` and `get_debug_for_you_feed`, from request to response. -/
def Serves (env : Env) (client : Client) (pipeline : Pipeline) (e : Endpoint) (r : Request)
    (calls : Calls) (response : Except Status Feed) : Prop :=
  ∃ a, Admits env e r calls.viewer calls.resurrection a ∧
    match a with
    | .error s => response = .error s
    | .ok q => ∃ feed, FeedFor client pipeline calls q feed ∧ response = .ok feed

/-- for_you_server.rs:101, where the timeline reads the query from before the pipeline. -/
def forYouInput (client : Client) (q : Query) : TimelineInput where
  cursor := q.cursor
  context := client.context q.requestContext
  clientAppId := q.clientAppId
  viewerId := q.userId
  nonce := if q.switches.entryIdRandomHash then some q.requestId else none
  page := "for_you"

/-- `get_for_you_feed_urt`, from request to response. `serializes` is the Thrift
encoder, whose failure becomes an internal error. -/
def ServesUrt (env : Env) (client : Client) (nowId : Int) (serializes : Timeline → Bool)
    (pipeline : Pipeline) (e : Endpoint) (r : Request) (calls : Calls)
    (response : Except Status Timeline) : Prop :=
  ∃ a, Admits env e r calls.viewer calls.resurrection a ∧
    match a with
    | .error s => response = .error s
    | .ok q => ∃ feed, FeedFor client pipeline calls q feed ∧
        let t := timeline client nowId .home (forYouInput client q) feed.items
        response = if serializes t then .ok t else .error .internal

theorem finishes_extends {client : Client} {calls : Calls} {out : PipelineOutput} {feed : Feed}
    (h : Finishes client calls out feed) : Extends out.selected feed.items := by
  obtain ⟨t, c, _, _, rfl⟩ := h
  exact finish_extends ..

/-- Every successful response comes from an admitted query and a pipeline output
for that query. Its items are that output's items in order, plus server frames. -/
theorem response_from_pipeline {env : Env} {client : Client} {pipeline : Pipeline}
    {e : Endpoint} {r : Request} {calls : Calls} {feed : Feed}
    (h : Serves env client pipeline e r calls (.ok feed)) :
    ∃ q, Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ((q.userId ∈ testUsers ∧ feed = ⟨[], none⟩) ∨
        ∃ out, pipeline q out ∧ Extends out.selected feed.items) := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | error s => cases h
  | ok q =>
    obtain ⟨f, hf, h⟩ := h
    cases h
    refine ⟨q, ha, ?_⟩
    unfold FeedFor at hf
    split at hf
    · exact .inl ⟨by assumption, hf⟩
    · obtain ⟨out, hp, hf⟩ := hf
      exact .inr ⟨out, hp, finishes_extends hf⟩

/-- Composition. A property that the pipeline guarantees for every selected item,
and that ignores supplementary frames, holds for every response item except the
server's own frames, whichever remote calls fail. -/
theorem pipeline_property_reaches_client {env : Env} {client : Client} {pipeline : Pipeline}
    {e : Endpoint} {r : Request} {calls : Calls} {feed : Feed} (P : Query → FeedItem → Prop)
    (contract : ∀ q out, pipeline q out → ∀ x ∈ out.selected, P q (bare x))
    (h : Serves env client pipeline e r calls (.ok feed)) :
    ∃ q, Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ∀ y ∈ feed.items, added y = true ∨ P q (bare y) := by
  obtain ⟨q, ha, ⟨_, rfl⟩ | ⟨out, hp, hx⟩⟩ := response_from_pipeline h
  · exact ⟨q, ha, by simp⟩
  · exact ⟨q, ha, hx.transfer _ (contract q out hp)⟩

theorem Extends.shownPosts_eq {xs ys : List FeedItem} (h : Extends xs ys) :
    shownPosts (ys.map (·.item)) = shownPosts (xs.map (·.item)) := by
  induction h with
  | nil => rfl
  | @keep x y _ _ e _ ih =>
    simp only [List.map_cons]
    have : shownPosts [y.item] = shownPosts [x.item] := by
      have b : ∀ z : FeedItem, shownPosts [(bare z).item] = shownPosts [z.item] := by
        intro ⟨_, item⟩
        cases item <;> rfl
      rw [← b y, e, b x]
    rw [← List.singleton_append, ← List.singleton_append (l := List.map _ _)]
    unfold shownPosts at *
    rw [List.filterMap_append, List.filterMap_append, this, ih]
  | @insert y _ _ a _ ih =>
    obtain ⟨_, item⟩ := y
    cases item <;> first | exact ih | cases a

/-- The posts in a For You timeline are the pipeline's posts, in the same order. -/
theorem timeline_shows_pipeline_posts {env : Env} {client : Client} {nowId : Int}
    {serializes : Timeline → Bool} {pipeline : Pipeline} {e : Endpoint} {r : Request}
    {calls : Calls} {t : Timeline}
    (h : ServesUrt env client nowId serializes pipeline e r calls (.ok t)) :
    ∃ q, Admits env e r calls.viewer calls.resurrection (.ok q) ∧
      ((q.userId ∈ testUsers ∧ t.entries.filterMap Entry.focal = []) ∨
        ∃ out, pipeline q out ∧
          t.entries.filterMap Entry.focal = shownPosts (out.selected.map (·.item))) := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | error s => cases h
  | ok q =>
    obtain ⟨feed, hf, h⟩ := h
    dsimp only at h
    split at h
    · cases h
      refine ⟨q, ha, ?_⟩
      rw [timeline_posts]
      unfold FeedFor at hf
      split at hf
      · subst hf
        exact .inl ⟨by assumption, rfl⟩
      · obtain ⟨out, hp, hf⟩ := hf
        exact .inr ⟨out, hp, (finishes_extends hf).shownPosts_eq⟩
    · cases h

/-- The only errors are a missing query, viewer 0 and a failed encoding. No
remote failure becomes an error. -/
theorem urt_errors {env : Env} {client : Client} {nowId : Int} {serializes : Timeline → Bool}
    {pipeline : Pipeline} {e : Endpoint} {r : Request} {calls : Calls} {s : Status}
    (h : ServesUrt env client nowId serializes pipeline e r calls (.error s)) :
    (r.query = none ∨ (r.query.getD {}).viewerId = 0) ∨
      (s = .internal ∧ ∃ t, serializes t = false) := by
  obtain ⟨a, ⟨v, u, _, _, rfl⟩, h⟩ := h
  cases ha : admit env e r v u with
  | error s' =>
    rcases (admit_error_iff ..).1 ha with h | h
    · exact .inl (.inl h.1)
    · exact .inl (.inr h.1)
  | ok q =>
    simp only [ha] at h
    obtain ⟨feed, _, h⟩ := h
    split at h
    · cases h
    · next no => cases h; exact .inr ⟨rfl, _, by simpa using no⟩

/-- A response exists for every valid request when the pipeline answers and the
trace call returns or is not made. Other calls may fail or hang. -/
theorem response_exists {env : Env} {client : Client} {pipeline : Pipeline} {e : Endpoint}
    {r : Request} {p : ProtoQuery} (calls : Calls) (hq : r.query = some p)
    (hv : p.viewerId ≠ 0)
    (runs : ∀ q, ∃ out, pipeline q out ∧
      (requestsTraceFrame client out = true → ∃ o, Awaited calls.traceFrame o)) :
    ∃ feed, Serves env client pipeline e r calls (.ok feed) := by
  obtain ⟨a, ha⟩ := admits_some env e r calls.viewer calls.resurrection
  obtain ⟨q, rfl, _⟩ := valid_request_is_admitted hq hv ha
  by_cases ht : q.userId ∈ testUsers
  · exact ⟨⟨[], none⟩, _, ha, _, by simp only [FeedFor, ht, ite_true], rfl⟩
  · obtain ⟨out, hp, hn⟩ := runs q
    have : ∃ t, requestsTraceFrame client out = true → Awaited calls.traceFrame t := by
      by_cases hr : requestsTraceFrame client out = true
      · exact (hn hr).imp fun _ h _ => h
      · exact ⟨.failed, fun h => absurd h hr⟩
    obtain ⟨t, hw⟩ := this
    refine ⟨finish client out t fun i => settled cardBudgetMs (calls.card i), _, ha, _, ?_, rfl⟩
    simp only [FeedFor, ht, ite_false]
    exact ⟨out, hp, t, _, hw, fun i => settled_settles _ _, rfl⟩

/-- If a trace frame is wanted and Jetfuel never answers, the finished feed never
leaves Home Mixer. A deadline in the Jetfuel client or at the caller must end it. -/
theorem hung_trace_blocks_the_feed {client : Client} {calls : Calls} {out : PipelineOutput}
    (wanted : requestsTraceFrame client out = true) (hung : calls.traceFrame = .hangs) :
    ¬ ∃ feed, Finishes client calls out feed := by
  rintro ⟨_, _, _, h, _⟩
  have := h wanted
  rw [hung] at this
  exact this

/-- When every card call is late or fails and the trace call fails, the response
is exactly the pipeline's list. -/
theorem jetfuel_outage_keeps_the_feed {client : Client} {calls : Calls} {out : PipelineOutput}
    {feed : Feed} {ms : Nat} (ht : calls.traceFrame = .returns ms none)
    (hc : ∀ i, calls.card i = .hangs ∨ ∃ ms, calls.card i = .returns ms none)
    (h : Finishes client calls out feed) : feed.items = out.selected := by
  obtain ⟨t, c, hw, hs, rfl⟩ := h
  have cards : ∀ i, NoPayload (c i) := by
    intro i
    have := hs i
    rcases hc i with h | ⟨_, h⟩ <;> rw [h] at this
    · rw [show c i = .timedOut from this]
      rfl
    · rcases this with h | ⟨_, h⟩ <;> rw [h] <;> rfl
  by_cases on : requestsTraceFrame client out = true
  · have := hw on
    rw [ht] at this
    exact finish_without_jetfuel client out (by rw [show t = .failed from this]; rfl) cards
  · have same : finish client out t c = finish client out .failed c := by
      unfold requestsTraceFrame at on
      cases hs : showsTraceFrame client out.query <;> cases ho : out.trace <;>
        simp_all [finish]
    rw [same]
    exact finish_without_jetfuel client out rfl cards

/-! ## 9. Candidate utilities

candidates_util.rs, conversation_grouping.rs and video_carousel.rs. Filters,
selectors and scorers call these. The definitions keep only the fields that the
utility reads, so another model can be compared with them directly. -/

/-- `get_related_post_ids` and `related_post_ids_iter`, which agree. The seen and
served filters drop a post if any of these IDs is known. -/
def relatedIds (c : Candidate) : List Nat :=
  c.tweetId :: (c.retweetedTweetId.toList ++ c.inReplyToTweetId.toList)

theorem mem_relatedIds (c : Candidate) (id : Nat) : id ∈ relatedIds c ↔
    id = c.tweetId ∨ c.retweetedTweetId = some id ∨ c.inReplyToTweetId = some id := by
  simp [relatedIds]

/-- Ancestors above the parent and quoted posts are not related IDs. A post is
not dropped because the viewer saw its root or the post it quotes. -/
theorem root_and_quote_not_related :
    let c : Candidate := { tweetId := 3, inReplyToTweetId := some 2, ancestors := [2, 1],
                           quotedTweetId := some 9 }
    1 ∉ relatedIds c ∧ 9 ∉ relatedIds c := by decide

def longer (ms : Option Int) (limit : Int) : Bool := ms.any (limit < ·)

/-- `vqv_eligible`. A viewer with 10,000 followers or more gets no video credit. -/
def vqvEligible (followers : Option Int) (c : Candidate) (minMs : Int) : Bool :=
  !followers.any (10000 ≤ ·) && longer c.minVideoDurationMs minMs

def quotedVqvEligible (c : Candidate) (minMs : Int) (checks : Bool) : Bool :=
  !checks || longer c.quotedVideoDurationMs minMs

theorem vqvEligible_iff (f : Option Int) (c : Candidate) (minMs : Int) :
    vqvEligible f c minMs = true ↔ (∀ n, f = some n → n < 10000) ∧
      ∃ ms, c.minVideoDurationMs = some ms ∧ minMs < ms := by
  cases f <;> cases h : c.minVideoDurationMs <;> simp [vqvEligible, longer, h]

/-! ### Conversation grouping -/

def postsOf (items : List FeedItem) : List Post :=
  items.filterMap fun x => match x.item with | .post p => some p | _ => none

def isReply (p : Post) : Bool := p.inReplyToTweetId != 0 && !p.ancestors.isEmpty
def rootOf (p : Post) : Nat := p.ancestors.min?.getD 0

/-- The newest reply under a root. -/
def focalOf (replies : List Post) (root : Nat) : Nat :=
  ((replies.filter (rootOf · == root)).map (·.tweetId)).max?.getD 0

def focals (replies : List Post) : List Nat := replies.map fun r => focalOf replies (rootOf r)

/-- The map keeps the last ancestors inserted for an ID. -/
def ancestorsOf (replies : List Post) (id : Nat) : List Nat :=
  ((replies.filter (·.tweetId == id)).getLast?.map (·.ancestors)).getD []

def absorbed (replies : List Post) : List Nat :=
  ((replies.map (·.tweetId)).filter (!(focals replies).contains ·)) ++
  (focals replies).flatMap fun f =>
    (ancestorsOf replies f).filter (!(focals replies).contains ·)

/-- Whether `select_conversation_modules` keeps an item of the list. -/
def keepsItem (items : List FeedItem) (x : FeedItem) : Bool :=
  let replies := (postsOf items).filter isReply
  let fs := focals replies
  let gone := absorbed replies
  let reposts := ((postsOf items).filter fun p => p.retweetedTweetId != 0 &&
    (gone.contains p.retweetedTweetId || fs.contains p.retweetedTweetId)).map (·.tweetId)
  match x.item with
  | .post p => fs.contains p.tweetId || !(gone.contains p.tweetId || reposts.contains p.tweetId)
  | _ => true

def groupConversations (items : List FeedItem) : List FeedItem × List FeedItem :=
  items.partition (keepsItem items)

/-- Kept items stay in order. Nothing is lost, and only posts are removed. -/
theorem grouping_partitions (items : List FeedItem) :
    (groupConversations items).1.Sublist items ∧
    ((groupConversations items).1 ++ (groupConversations items).2).Perm items ∧
    ∀ x ∈ (groupConversations items).2, x.item.isPost = true := by
  simp only [groupConversations, List.partition_eq_filter_filter]
  refine ⟨List.filter_sublist, List.filter_append_perm _ _, fun x hx => ?_⟩
  simp only [List.mem_filter, Function.comp_apply, Bool.not_eq_true'] at hx
  obtain ⟨_, h⟩ := hx
  cases hi : x.item with
  | post p => rfl
  | _ => simp [keepsItem, hi] at h

theorem focalOf_spec {replies : List Post} {p : Post} (h : p ∈ replies) :
    p.tweetId ≤ focalOf replies (rootOf p) ∧
    ∃ q ∈ replies, rootOf q = rootOf p ∧ q.tweetId = focalOf replies (rootOf p) := by
  have mem : p.tweetId ∈ (replies.filter (rootOf · == rootOf p)).map (·.tweetId) :=
    List.mem_map.2 ⟨p, by simp [h], rfl⟩
  unfold focalOf
  cases hm : ((replies.filter (rootOf · == rootOf p)).map (·.tweetId)).max? with
  | none =>
    rw [List.max?_eq_none_iff] at hm
    simp [hm] at mem
  | some m =>
    have spec := List.max?_eq_some_iff.1 hm
    obtain ⟨q, hq, e⟩ := List.mem_map.1 spec.1
    simp only [List.mem_filter, beq_iff_eq] at hq
    exact ⟨spec.2 _ mem, q, hq.1, hq.2, e⟩

theorem reply_kept_iff {items : List FeedItem} {x : FeedItem} {p : Post} (hx : x.item = .post p)
    (mem : x ∈ items) (reply : isReply p = true) :
    keepsItem items x = true ↔ p.tweetId ∈ focals ((postsOf items).filter isReply) := by
  have hp : p ∈ (postsOf items).filter isReply :=
    List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨x, mem, by simp [hx]⟩, reply⟩
  by_cases h : p.tweetId ∈ focals ((postsOf items).filter isReply)
  · simp [keepsItem, hx, h]
  · have : p.tweetId ∈ absorbed ((postsOf items).filter isReply) := by
      simp only [absorbed, List.mem_append]
      exact .inl (List.mem_filter.2 ⟨List.mem_map.2 ⟨p, hp, rfl⟩, by simpa using h⟩)
    simp [keepsItem, hx, h, this]

/-- With distinct post IDs, two kept replies never share a root. -/
theorem one_reply_per_root {items : List FeedItem} {x y : FeedItem} {p q : Post}
    (distinct : ∀ a ∈ postsOf items, ∀ b ∈ postsOf items, a.tweetId = b.tweetId → a = b)
    (hx : x.item = .post p) (hy : y.item = .post q)
    (kx : x ∈ (groupConversations items).1) (ky : y ∈ (groupConversations items).1)
    (rp : isReply p = true) (rq : isReply q = true) (same : rootOf p = rootOf q) : p = q := by
  simp only [groupConversations, List.partition_eq_filter_filter, List.mem_filter] at kx ky
  have inPosts : ∀ {z : FeedItem} {s : Post}, z ∈ items → z.item = .post s → s ∈ postsOf items :=
    fun hz hs => List.mem_filterMap.2 ⟨_, hz, by simp [hs]⟩
  have newest : ∀ {s : Post}, s ∈ postsOf items → isReply s = true →
      s.tweetId ∈ focals ((postsOf items).filter isReply) →
      s.tweetId = focalOf ((postsOf items).filter isReply) (rootOf s) := by
    intro s hs _ hf
    obtain ⟨r, hr, e⟩ := List.mem_map.1 hf
    obtain ⟨_, o, ho, root, eo⟩ := focalOf_spec hr
    have : o = s := distinct o (List.mem_filter.1 ho).1 s hs (by rw [eo, e])
    subst this
    rw [root, e]
  have hp := inPosts kx.1 hx
  have hq := inPosts ky.1 hy
  apply distinct p hp q hq
  rw [newest hp rp ((reply_kept_iff hx kx.1 rp).1 kx.2),
    newest hq rq ((reply_kept_iff hy ky.1 rq).1 ky.2), same]

/-- The newest reply under each root is kept. -/
theorem newest_reply_kept {items : List FeedItem} {x : FeedItem} {p : Post}
    (hx : x.item = .post p) (mem : x ∈ items) (reply : isReply p = true)
    (newest : ∀ q ∈ postsOf items, isReply q = true → rootOf q = rootOf p →
      q.tweetId ≤ p.tweetId) : x ∈ (groupConversations items).1 := by
  simp only [groupConversations, List.partition_eq_filter_filter, List.mem_filter]
  refine ⟨mem, (reply_kept_iff hx mem reply).2 ?_⟩
  have hp : p ∈ (postsOf items).filter isReply :=
    List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨x, mem, by simp [hx]⟩, reply⟩
  obtain ⟨le, q, hq, root, e⟩ := focalOf_spec hp
  have hq := List.mem_filter.1 hq
  have := newest q hq.1 hq.2 root
  exact List.mem_map.2 ⟨p, hp, by omega⟩

/-- The choice is by ID, not by place in the list. A reply listed first loses to
a newer reply under the same root. -/
theorem list_order_does_not_choose_reply :
    let reply (id : Nat) : FeedItem :=
      { item := .post { tweetId := id, inReplyToTweetId := 10, ancestors := [10] } }
    groupConversations [reply 20, reply 30] = ([reply 30], [reply 20]) := by decide +kernel

/-! ### Video carousel -/

def originalTweetId (c : Candidate) : Nat := c.retweetedTweetId.getD c.tweetId
def originalAuthorId (c : Candidate) : Nat := c.retweetedUserId.getD c.authorId

def isCarouselVideo (c : Candidate) : Bool :=
  c.hasVideo == some true && c.mediaCount.all (· ≤ 1) && c.inReplyToTweetId.isNone &&
  c.videoOpenScore.isSome

def isCarouselOnly (moeCarouselOnly : Bool) (c : Candidate) : Bool :=
  c.carouselOnly || (!c.retrievalSources.isEmpty && c.retrievalSources.all fun
    | .popularVideo => true
    | .moe => moeCarouselOnly
    | .other => false)

/-- `moeOnly` already includes the condition that the SID source is off. -/
def allowedSource (moeOnly popularOnly : Bool) (c : Candidate) : Bool :=
  !(moeOnly || popularOnly) || c.retrievalSources.any fun
    | .moe => moeOnly
    | .popularVideo => popularOnly
    | .other => false

def wasSeen (seen : List Nat) (c : Candidate) : Bool :=
  seen.contains c.tweetId || seen.contains (originalTweetId c)

def sharesHash (a b : Candidate) : Bool := a.videoMd5Hashes.any b.videoMd5Hashes.contains

def showsCarouselVideo (post : Candidate) (carousel : List Candidate) : Bool :=
  carousel.any fun v => v.tweetId == post.tweetId ||
    v.videoMediaId.any (post.videoMediaId == some ·) || sharesHash v post

structure CarouselOptions where
  byAuthor : Bool
  semanticLevels : Nat
  /-- `cosine_similarity(picked, new) >= threshold`, or `none` when the check is off. -/
  near : Option (List Nat → List Nat → Bool)

def semanticPrefix (levels : Nat) (c : Candidate) : Option (List Int) :=
  (c.semanticIds.filter fun ids => levels ≤ ids.length && 0 < levels).map (·.take levels)

def embeddingOf (c : Candidate) : Option (List Nat) :=
  if c.quotedTweetId.isNone then c.videoEmbedding else none

/-- `video` cannot follow `picked` in one carousel. -/
def conflicts (o : CarouselOptions) (picked video : Candidate) : Bool :=
  video.videoMediaId.any (picked.videoMediaId == some ·) || sharesHash video picked ||
  (o.byAuthor && originalAuthorId picked == originalAuthorId video) ||
  (semanticPrefix o.semanticLevels video).any
    (semanticPrefix o.semanticLevels picked == some ·) ||
  match o.near, embeddingOf picked, embeddingOf video with
  | some near, some a, some b => near a b
  | _, _, _ => false

def inFeed (feed : List Candidate) (video : Candidate) : Bool :=
  feed.any fun post => video.videoMediaId.any (post.videoMediaId == some ·) || sharesHash video post

/-- `take_distinct`. The sets that the source builds hold exactly the keys of the
videos picked so far, so they are written here as a scan of `picked`. -/
def takeDistinct (o : CarouselOptions) (feed : List Candidate) :
    List Candidate → Nat → List Candidate → List Candidate
  | _, _, [] => []
  | _, 0, _ => []
  | picked, room + 1, v :: vs =>
    if inFeed feed v || picked.any (conflicts o · v) then takeDistinct o feed picked (room + 1) vs
    else v :: takeDistinct o feed (picked ++ [v]) room vs

/-- `select_videos`. `ahead a b` is `rank(a, b) != Greater`. -/
def selectVideos (o : CarouselOptions) (ahead : Candidate → Candidate → Bool)
    (feed pool : List Candidate) : List Candidate :=
  let ranked := (pool.filter fun c => isCarouselVideo c && c.vertical).mergeSort ahead
  let videos := takeDistinct o feed [] 5 ranked
  if videos.length < 3 then [] else videos

/-- `top_videos_by_carousel_score`. -/
def topVideos (ahead : Candidate → Candidate → Bool) (count : Nat) (seen : List Nat)
    (pool : List Candidate) : List Candidate :=
  (((pool.filter fun c => isCarouselVideo c && !wasSeen seen c).mergeSort ahead).take count).map
    fun c => { c with carouselExtra := true }

theorem takeDistinct_spec (o : CarouselOptions) (feed vs : List Candidate) :
    ∀ picked room, (takeDistinct o feed picked room vs).Sublist vs ∧
      (takeDistinct o feed picked room vs).length ≤ room ∧
      (∀ v ∈ takeDistinct o feed picked room vs, inFeed feed v = false ∧
        ∀ p ∈ picked, conflicts o p v = false) ∧
      (takeDistinct o feed picked room vs).Pairwise fun a b => conflicts o a b = false := by
  induction vs with
  | nil => intro picked room; cases room <;> simp [takeDistinct]
  | cons v vs ih =>
    intro picked room
    cases room with
    | zero => simp [takeDistinct]
    | succ room =>
      unfold takeDistinct
      split
      · obtain ⟨a, b, c⟩ := ih picked (room + 1)
        exact ⟨a.cons _, b, c⟩
      · next h =>
        simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and,
          Bool.not_eq_true] at h
        obtain ⟨a, b, c, d⟩ := ih (picked ++ [v]) room
        refine ⟨a.cons_cons _, by simp; omega, ?_, List.pairwise_cons.2 ⟨?_, d⟩⟩
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact h
          · exact ⟨(c w hw).1, fun p hp => (c w hw).2 p (by simp [hp])⟩
        · exact fun w hw => (c w hw).2 v (by simp)

/-- A carousel is empty or has three to five videos. Each one comes from the
pool, is a vertical single-video post that is not a reply, repeats no media of
the posts above it, and does not conflict with an earlier video. -/
theorem selectVideos_contract (o : CarouselOptions) (ahead : Candidate → Candidate → Bool)
    (feed pool : List Candidate) :
    let videos := selectVideos o ahead feed pool
    (videos = [] ∨ (3 ≤ videos.length ∧ videos.length ≤ 5)) ∧
    (∀ v ∈ videos, v ∈ pool ∧ isCarouselVideo v = true ∧ v.vertical = true ∧
      inFeed feed v = false) ∧
    videos.Pairwise fun a b => conflicts o a b = false := by
  dsimp only [selectVideos]
  generalize hr : (pool.filter fun c => isCarouselVideo c && c.vertical).mergeSort ahead = ranked
  obtain ⟨sub, len, ok, pair⟩ := takeDistinct_spec o feed ranked [] 5
  split
  · simp
  · refine ⟨.inr ⟨by omega, len⟩, fun v hv => ?_, pair⟩
    have hv' := sub.subset hv
    rw [← hr, (List.mergeSort_perm _ _).mem_iff, List.mem_filter, Bool.and_eq_true] at hv'
    exact ⟨hv'.1, hv'.2.1, hv'.2.2, (ok v hv).1⟩

/-- With author dedupe on, no original author appears twice. -/
theorem carousel_authors_distinct {o : CarouselOptions} (h : o.byAuthor = true)
    (ahead : Candidate → Candidate → Bool) (feed pool : List Candidate) :
    ((selectVideos o ahead feed pool).map originalAuthorId).Nodup := by
  refine List.pairwise_map.2 ((selectVideos_contract o ahead feed pool).2.2.imp fun hab e => ?_)
  simp [conflicts, h, e] at hab

/-- The extras added to the 50 selected posts: at most `count`, all carousel
videos from the pool that the viewer has not seen, and all marked as extras. -/
theorem topVideos_contract (ahead : Candidate → Candidate → Bool) (count : Nat)
    (seen : List Nat) (pool : List Candidate) :
    (topVideos ahead count seen pool).length ≤ count ∧
    ∀ v ∈ topVideos ahead count seen pool, v.carouselExtra = true ∧
      ∃ c ∈ pool, v = { c with carouselExtra := true } ∧ isCarouselVideo c = true ∧
        wasSeen seen c = false := by
  refine ⟨by simp only [topVideos, List.length_map, List.length_take]; omega, fun v hv => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  have := (List.mergeSort_perm _ _).mem_iff.1 (List.mem_of_mem_take hc)
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨rfl, c, this.1, rfl, this.2.1, this.2.2⟩

/-- A repost of a video the viewer saw counts as seen. -/
theorem seen_original_blocks_repost {seen : List Nat} {c : Candidate} {id : Nat}
    (repost : c.retweetedTweetId = some id) (h : id ∈ seen) : wasSeen seen c = true := by
  simp [wasSeen, originalTweetId, repost, h]

/-! ## 10. The scored-posts source

`ScoredPostsServer::run_pipeline` never returns an error, and
sources/scored_posts_source.rs turns its output into feed items. -/

/-- Feed items from the selected posts and the carousel that VideoCarouselFilter stored. -/
def sourceItems (q : Query) (label : Int → Option Int) (selected : List Candidate)
    (carousel : Option (List Candidate)) : List FeedItem :=
  (toPosts q label selected).map (fun p => { item := .post p }) ++
  match carousel with
  | some (v :: vs) => [{ item := .carousel (toPosts q label (v :: vs)) }]
  | _ => []

/-- Posts enter the feed pipeline with the ranker's order and IDs. A carousel adds
no post of its own. -/
theorem sourceItems_posts (q : Query) (label : Int → Option Int) (selected : List Candidate)
    (carousel : Option (List Candidate)) :
    shownPosts ((sourceItems q label selected carousel).map (·.item)) =
      selected.map fun c => i64 c.tweetId := by
  have posts : shownPosts (((toPosts q label selected).map fun p =>
      ({ item := .post p } : FeedItem)).map (·.item)) = selected.map fun c => i64 c.tweetId := by
    simp [shownPosts, toPosts, toPost, List.filterMap_map, Function.comp_def]
  unfold sourceItems
  rw [List.map_append]
  unfold shownPosts at posts ⊢
  rw [List.filterMap_append, posts]
  split <;> simp

/-! ## 11. The Following feeds

following_feed_server.rs:32 and ranked_following_feed_server.rs:28. Neither adds
frames nor calls Jetfuel, so the feed is the pipeline's list. -/

/-- The pipeline of a Following feed: query, items, and `following_pagination_meta`. -/
abbrev FollowingPipeline := Query → List FeedItem → Pagination → Prop

/-- `page` is unused by Ranked Following, whose cursors do not read it. -/
def followingInput (client : Client) (e : Endpoint) (q : Query) (page : Pagination) :
    TimelineInput :=
  { forYouInput client q with
    nonce := none
    page := if e.requestType = .following then "following" else "ranked_following"
    pagination := page }

def Endpoint.surface (e : Endpoint) : Surface :=
  if e.requestType = .following then .chronological else .home

def ServesFollowingUrt (env : Env) (client : Client) (nowId : Int) (serializes : Timeline → Bool)
    (pipeline : FollowingPipeline) (e : Endpoint) (r : Request) (calls : Calls)
    (response : Except Status Timeline) : Prop :=
  ∃ a, Admits env e r calls.viewer calls.resurrection a ∧
    match a with
    | .error s => response = .error s
    | .ok q => ∃ items page,
        (if q.userId ∈ testUsers then items = [] ∧ page = {} else pipeline q items page) ∧
        let t := timeline client nowId e.surface (followingInput client e q page) items
        response = if serializes t then .ok t else .error .internal

/-- Both Following feeds ask their pipeline for in-network posts only, whatever
the request says and whether or not Gizmoduck answers. The timeline then shows
the posts of the pipeline, in its order. -/
theorem following_timeline {env : Env} {client : Client} {nowId : Int}
    {serializes : Timeline → Bool} {pipeline : FollowingPipeline} {e : Endpoint} {r : Request}
    {calls : Calls} {t : Timeline} (he : e.followingOnly = true)
    (h : ServesFollowingUrt env client nowId serializes pipeline e r calls (.ok t)) :
    ∃ q, Admits env e r calls.viewer calls.resurrection (.ok q) ∧ q.inNetworkOnly = true ∧
      ((q.userId ∈ testUsers ∧ t.entries.filterMap Entry.focal = []) ∨
        ∃ items page, pipeline q items page ∧
          t.entries.filterMap Entry.focal = shownPosts (items.map (·.item))) := by
  obtain ⟨a, ha, h⟩ := h
  cases a with
  | error s => cases h
  | ok q =>
    obtain ⟨items, page, hp, h⟩ := h
    have net : q.inNetworkOnly = true := by
      obtain ⟨v, u, _, _, hok⟩ := ha
      cases hq : r.query with
      | some p => exact (in_network_only_iff hq hok.symm).2 (.inr (.inl he))
      | none =>
        have : e.defaultsQuery = false := by cases e <;> simp_all [Endpoint.followingOnly, Endpoint.defaultsQuery]
        simp [admit, requested, hq, this] at hok
    dsimp only at h
    split at h
    · cases h
      refine ⟨q, ha, net, ?_⟩
      rw [timeline_posts]
      split at hp
      · obtain ⟨rfl, _⟩ := hp
        exact .inl ⟨by assumption, rfl⟩
      · exact .inr ⟨items, page, hp, rfl⟩
    · cases h

end ForYou.Entry
