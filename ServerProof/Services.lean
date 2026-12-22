import ServerProof.Values
import RunnerComposition

/-!
Everything that the request path calls and that its text does not contain.

`Services` lists it with Lean types: two profile services, Jetfuel, clocks, IDs, the feature switches, and the
candidate pipeline. Each may answer in any way and may look at everything that happened before. `Services.world` says
which Rust call each of them answers, and runs the parsed functions for the rest.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou

/-! ## Requests, profiles and items -/

section
variable {X : Type}

/-- `DeviceStatus`. The state fields are flat in the request. -/
instance : Rep X Entry.DeviceStatus where
  enc d := .struct "DeviceStatus"
    [("battery_level", enc d.state.batteryLevel), ("is_charging", enc d.state.isCharging),
     ("brightness_level", enc d.state.brightnessLevel), ("video_muted", enc d.state.videoMuted),
     ("volume_level", enc d.state.volumeLevel), ("audio_route", enc d.state.audioRoute),
     ("curr_session_time", enc d.state.currSessionTime), ("curr_session_depth", enc d.state.currSessionDepth),
     ("prev_session_gap", enc d.state.prevSessionGap), ("time_zone", enc d.timeZone),
     ("device_network_type", enc d.networkType), ("ip_address", enc d.ipAddress), ("user_agent", enc d.userAgent),
     ("client_version", enc d.clientVersion), ("device_id", enc d.deviceId), ("mobile_device_id", enc d.mobileDeviceId),
     ("mobile_device_ad_id", enc d.mobileDeviceAdId)]
  dec
    | .struct _ fs => do
      let (a, fs) ← pop "battery_level" fs
      let (b, fs) ← pop "is_charging" fs
      let (c, fs) ← pop "brightness_level" fs
      let (d, fs) ← pop "video_muted" fs
      let (e, fs) ← pop "volume_level" fs
      let (f, fs) ← pop "audio_route" fs
      let (g, fs) ← pop "curr_session_time" fs
      let (h, fs) ← pop "curr_session_depth" fs
      let (i, fs) ← pop "prev_session_gap" fs
      let (j, fs) ← pop "time_zone" fs
      let (k, fs) ← pop "device_network_type" fs
      let (l, fs) ← pop "ip_address" fs
      let (m, fs) ← pop "user_agent" fs
      let (n, fs) ← pop "client_version" fs
      let (o, fs) ← pop "device_id" fs
      let (p, fs) ← pop "mobile_device_id" fs
      let (q, _) ← pop "mobile_device_ad_id" fs
      return ⟨⟨a, b, c, d, e, f, g, h, i⟩, j, k, l, m, n, o, p, q⟩
    | _ => .none
  dec_enc d := by simp

/-- `pb::ScoredPostsQuery`, the request message. -/
def protoV (p : Entry.ProtoQuery) : V X := .struct "pb::ScoredPostsQuery"
  [("viewer_id", enc p.viewerId), ("client_app_id", enc p.clientAppId), ("country_code", enc p.countryCode),
   ("language_code", enc p.languageCode), ("seen_ids", enc p.seenIds), ("served_ids", enc p.servedIds),
   ("in_network_only", enc p.inNetworkOnly), ("is_bottom_request", enc p.isBottomRequest), ("topic_ids", enc p.topicIds),
   ("excluded_topic_ids", enc p.excludedTopicIds), ("exclude_videos", enc p.excludeVideos), ("request_id", enc p.requestId),
   ("is_preview", enc p.isPreview), ("push_to_home_post_id", enc p.pushToHomePostId),
   ("is_under_the_hood_request", enc p.isUnderTheHoodRequest), ("is_polling", enc p.isPolling), ("cursor", enc p.cursor),
   ("request_context", enc p.requestContext), ("device_status", enc p.device), ("dsp_client_context", enc p.dspClientContext)]

/-- `ViewerData` from Gizmoduck. -/
def viewerV (v : Entry.ViewerData) : V X := .struct "ViewerData"
  [("roles", enc v.roles), ("muted_keywords", enc v.mutedKeywords), ("follower_count", enc v.followerCount),
   ("subscription_level", enc v.subscriptionLevel), ("has_phone_number", enc v.hasPhoneNumber),
   ("age_in_years", enc v.ageInYears), ("created_at_msec", enc v.createdAtMsec),
   ("allow_for_you_recommendations", enc v.allowForYouRecommendations)]

/-- `StratoContext`, from the request header. -/
def stratoV (s : Entry.StratoContext) : V X := .struct "StratoContext"
  [("ad_id", enc s.adId), ("is_polling", enc s.isPolling), ("mobile_device_id", enc s.mobileDeviceId)]

/-- `feed_item::Item`. The server reads and writes posts and frames. Every other kind is `other`, with all it holds. -/
inductive Item (X : Type)
  | post (p : Entry.Post)
  | frame (f : Entry.Frame)
  | other (x : X)
  /-- The field is `None`. -/
  | unset

structure FeedItem (X : Type) where
  position : Int := 0
  item : Item X

def innerV : Item X → V X
  | .post p => .some (.con "Item::Post" (.post p))
  | .frame f => .some (.con "Item::Frame" (frameV f))
  | .other x => .some (.con "Item::other" (.ext x))
  | .unset => .none

abbrev itemV (i : FeedItem X) : V X := .struct "FeedItem" [("position", .int i.position), ("item", innerV i.item)]

def asInner : V X → Option (Item X)
  | .some (.con _ (.post p)) => .some (.post p)
  | .some (.con _ (.ext x)) => .some (.other x)
  | .some (.con _ (.struct n fs)) => (asFrame (.struct n fs)).map .frame
  | .none => .some .unset
  | _ => .none

def asItem : V X → Option (FeedItem X)
  | .struct _ [(_, .int p), (_, i)] => (asInner i).map fun i => ⟨p, i⟩
  | _ => .none

@[simp] theorem asItem_enc (i : FeedItem X) : asItem (itemV i) = .some i := by
  obtain ⟨p, i⟩ := i
  cases i <;> rfl

abbrev itemsV (is : List (FeedItem X)) : V X := .list (is.map itemV)

def asItems : V X → Option (List (FeedItem X))
  | .list vs => vs.mapM asItem
  | _ => .none

@[simp] theorem asItems_enc (is : List (FeedItem X)) : asItems (itemsV is) = .some is := by
  show (is.map itemV).mapM asItem = .some is
  induction is with
  | nil => rfl
  | cons a as ih => simp [ih]

/-! ## Services -/

/-- `PipelineResult`. -/
structure Answer (X : Type) where
  retrieved : List (FeedItem X)
  filtered : List (FeedItem X)
  selected : List (FeedItem X)
  query : Query X

abbrev answerV (r : Answer X) : V X := .struct "PipelineResult"
  [("retrieved_candidates", itemsV r.retrieved), ("filtered_candidates", itemsV r.filtered),
   ("selected_candidates", itemsV r.selected), ("query", queryV r.query)]

/-- What the switches in the text of the request path say. `flags` holds those that `Entry.lean` knows. -/
structure Flags where
  flags : Entry.Switches
  carouselIcon : Bool := false
  carouselSeeLess : Bool := false

/-- The name is that of the constant, with or without the module in front. -/
def Flags.get (s : Flags) (n : String) : Option Bool :=
  if n = "params::EnableUnderTheHood" ∨ n = "EnableUnderTheHood" then .some s.flags.underTheHood
  else if n = "params::EnableUnderTheHoodFrame" ∨ n = "EnableUnderTheHoodFrame" then .some s.flags.underTheHoodFrame
  else if n = "params::EnableUnderTheHoodSetting" ∨ n = "EnableUnderTheHoodSetting" then .some s.flags.underTheHoodSetting
  else if n = "EnablePostHeadsCard" then .some s.flags.postHeadsCard
  else if n = "EnableRanking" then .some s.flags.ranking
  else if n = "EnableExactPostHeads" then .some s.flags.exactPostHeads
  else if n = "EnablePostHeadsSupplementaryFrame" then .some s.flags.supplementaryFrame
  else if n = "params::EnableEntryIdRandomHash" then .some s.flags.entryIdRandomHash
  else if n = "params::EnableVideoCarouselHeaderIcon" then .some s.carouselIcon
  else if n = "params::EnableVideoCarouselSeeLessOften" then .some s.carouselSeeLess
  else .none

/-- `RequestContext::parse` gives an enum of an unpublished library. The text only compares it with one variant. -/
def contextTag (c : Entry.Context) : String :=
  if c = .backgroundFetch then "RequestContext::BackgroundFetch" else "RequestContext::other"

/-- A serialized timeline. -/
def bytesV (b : X) : V X := .con "bytes" (.ext b)

/-- An event of a request: a call of a service, or a call that the pipeline runner made. -/
inductive Event (X K : Type)
  | call (c : Call X)
  | stage (e : StageProof.Event (Query X) (FeedItem X) K)

abbrev History (X K : Type) := List (Event X K)

/-- What is outside the text. `none` in a reply is an `Err`. -/
structure Services (X K : Type) where
  -- Remote services.
  viewer : Nat → History X K → Remote (Option Entry.ViewerData)
  revived : Nat → History X K → Remote (Option (Option Int))
  /-- `post_frame(route, body, view)`. The view is made from the query. -/
  jetfuel : String → String → Query X → History X K → Remote (Option (Option String))
  /-- `execute_stages`. -/
  stages : Query X → M (Event X K) Empty (Answer X)
  -- Clocks and IDs. The clock is `none` if it is before 1970.
  clock : History X K → Option Nat
  predictionId : History X K → Nat
  requestId : Nat → History X K → Nat
  -- Switches.
  /-- `match_recipient(&inputs.recipient())`. The recipient holds the age of the account, so time matters. -/
  matched : Entry.SwitchInputs → History X K → X
  override : X → String → String → X
  toParams : X → X
  flags : X → Flags
  -- Unpublished functions without effects.
  viewerDefault : Entry.ViewerData
  datacenter : String
  decider : X
  decide : X → Nat → X
  isShadow : X → Nat → Bool
  timeZone : String → Nat
  networkType : String → Nat
  nonZero : Nat → Option Nat
  context : String → Entry.Context
  /-- `heads_card::body`, the JSON that asks for a card. -/
  cardBody : Entry.Post → Bool → String → Option String
  /-- `trace_json(trace).to_string()`. -/
  traceBody : X → String
  forceSample : X → X
  traceInfo : X → X
  traceHeader : X → X
  strato : X → Option Entry.StratoContext
  /-- `decode_ordered_cursor`. `none` is an `Err`. -/
  cursor : String → Option (Option Entry.Cursor)
  -- The trace that telemetry collected, and what the server makes of it.
  summary : History X K → Option X
  finishTrace : X → X
  wireTrace : X → X
  -- The URT timeline.
  timeline : List (V X) → History X K → X
  serialize : X → Option X

variable {K : Type}

/-- A service that sees the history, the call included. -/
def observed {α β : Type} (c : Call X) (f : α → β) (g : History X K → α) : M (Event X K) Empty β :=
  record (.call c) fun h => .ok (f (g h)) []

def Remote.map {α β : Type} (f : α → β) : Remote α → Remote β
  | .returns ms late a => .returns ms late (f a)
  | .panics ms late => .panics ms late
  | .hangs => .hangs

/-- `Result<T, E>`. The text only logs an error. -/
def replyV {α : Type} (f : α → V X) : Option α → V X
  | .some a => .ok (f a)
  | .none => .err (.handle "error")

def gives {α β : Type} {E : Type} (f : α → β) (m : M E Empty α) : M E Empty (β × List β) :=
  m >>= fun a => pure (f a, [])

namespace Services
variable (S : Services X K)

def remote (c : Call X) : Option (M (Event X K) Empty (Remote (V X))) :=
  match c.who, c.args with
  | .obj n, [.nat id, .list _] => if n = "GizmoduckClient" ∧ c.name = "get_viewer_data_with_fields" then
      .some (observed c (Remote.map (replyV viewerV)) (S.viewer id)) else .none
  | .obj n, [.nat id] => if n = "ResurrectionDateClient" ∧ c.name = "fetch" then
      .some (observed c (Remote.map (replyV enc)) (S.revived id)) else .none
  | .obj n, [.str route, .str body, .con v q] => if n = "JetfuelClient" ∧ c.name = "post_frame" ∧ v = "view" then
      (match asQuery q with
        | .some q => .some (observed c (Remote.map (replyV enc)) (S.jetfuel route body q))
        | .none => .none) else .none
  | _, _ => .none

/-- Calls that give a value and are neither remote nor in the text. -/
def outside (c : Call X) : M (Event X K) Empty (V X × List (V X)) :=
  match c.who, c.args with
  | .unit, [] =>
    if c.name = "SystemTime::now" then gives id (observed c (fun t => match t with
      | .some ms => .ok (.dur ms) | .none => .err (.dur 0)) S.clock)
    else if c.name = "utils::generate_request_id" ∨ c.name = "generate_request_id" then
      gives .nat (observed c id S.predictionId)
    else stuck
  | .unit, [.nat n] => if c.name = "resolve_request_id" then gives .nat (observed c id (S.requestId n)) else stuck
  | .obj n, [.con r i] => if n = "FeatureSwitches" ∧ c.name = "match_recipient" ∧ r = "recipient" then
      (match dec i with
        | .some i => gives .ext (observed c id (S.matched i))
        | .none => stuck) else stuck
  | .obj n, [q] => if n = "ForYouCandidatePipeline" ∧ c.name = "execute_stages" then
      (match asQuery q with | .some q => gives answerV (S.stages q) | .none => stuck) else stuck
  | .tag t, [.clos _ _] => if t = "ACTIVE" ∧ c.name = "with" then
      gives id (observed c (fun s => match s with | .some x => .some (.ext x) | .none => .none) S.summary) else stuck
  | .ext b3, [.struct _ [(_, m), (_, _)]] => if c.name = "inject_trace_response_header" then
      pure (.unit, [.struct "Response" [("message", m), ("metadata", .ext (S.traceHeader b3))]]) else stuck
  | .unit, vs => if c.name = "urt::make_urt_timeline" then gives .ext (observed c id (S.timeline vs)) else stuck
  | _, _ => stuck

/-- Functions without effects on the request. Logging and statistics give a `handle` or nothing. -/
def pureCall (who : V X) (m : String) (as : List (V X)) : Option (V X) :=
  match who, as with
  | .unit, [] =>
    if m = "HashMap::new" ∨ m = "HashSet::new" ∨ m = "OnceLock::new" then .some (.list [])
    -- As an argument it occurs once in each handler that has no overrides: the empty map `fs_overrides`.
    else if m = "Default::default" then .some (.list [])
    else if m = "global_stats_receiver" then .some (.some (.handle m))
    else if m = "DeviceState::default" then .some (enc ({} : Entry.DeviceState))
    else if m = "ViewerData::default" then .some (viewerV S.viewerDefault)
    else if m = "Arc::default" then .some (.handle m) else .none
  | .unit, [v] =>
    if m = "Status::invalid_argument" ∨ m = "Status::internal" then .some (.con m v)
    else if m = "Response::new" then .some (.struct "Response" [("message", v), ("metadata", .none)])
    else if m = "feed_log::log_feed_response" ∨ m = "feed_log::log_feed_request" ∨ m = "with_active" then .some .unit
    else if m = "type_name_of_val" then .some (.handle m)
    else if m = "jetfuel_direct_frame_source::view" then .some (.con "view" v)
    else match v with
      | .nat n => if m = "non_zero" then .some (enc (S.nonZero n)) else .none
      | .str s => if m = "timezone_string_to_enum" then .some (.nat (S.timeZone s))
        else if m = "network_type_string_to_enum" then .some (.nat (S.networkType s))
        else if m = "RequestContext::parse" then .some (.tag (contextTag (S.context s)))
        else if m = "cursor_utils::decode_ordered_cursor" then .some (replyV enc (S.cursor s)) else .none
      | .ext x => if m = "under_the_hood::pipeline_trace" then .some (.ext (S.wireTrace x))
        else if m = "PipelineSummary::finish" then .some (.ext (S.finishTrace x))
        else if m = "trace_json" then .some (.con m v)
        else if m = "extract_b3_info" then .some (.ext (S.traceInfo x))
        else if m = "strato_context::parse" then .some (match S.strato x with | .some s => .some (stratoV s) | .none => .none)
        else if m = "xai_urt_thrift::serialize_binary" then .some (replyV bytesV (S.serialize x)) else .none
      | _ => .none
  | .unit, [.ext x, .nat n] => if m = "shadow::is_shadow_traffic" then .some (.bool (S.isShadow x n)) else .none
  | .unit, [_, _] => if m = "PipelineSummary::new" then .some (.handle m) else if m = "record" then .some .unit else .none
  | .unit, [.post p, .bool e, .str s] => if m = "body" then .some (enc (S.cardBody p e s)) else .none
  | .ext x, [.tag t] => if m = "get" then ((S.flags x).get t).map .bool else .none
  | .ext x, [.nat n] => if m = "with_recipient" then .some (.ext (S.decide x n)) else .none
  | .ext x, [] => if m = "into" then .some (.ext (S.toParams x)) else .none
  | .ext _, [.handle _] => if m = "root_span" then .some (.handle m) else .none
  | .con c (.ext x), [] => if c = "trace_json" ∧ m = "to_string" then .some (.str (S.traceBody x))
    -- `Vec<u8>` into the bytes of the message.
    else if c = "bytes" ∧ m = "into" then .some (bytesV x) else .none
  | .struct n fs, [] =>
    if n = "FsRecipientInputs" ∧ m = "recipient" then .some (.con m (.struct n fs))
    else if n = "Request" ∧ m = "metadata" then lookup "metadata" fs
    else if n = "Request" ∧ m = "into_inner" then lookup "message" fs else .none
  | .obj n, [] => if n = "ForYouCandidatePipeline" ∧ m = "name" then .some (.handle m) else .none
  | .tag t, [.clos _ _] => if t = "ACTIVE" ∧ m = "try_with" then .some (.handle m) else .none
  | .instant, [] => if m = "elapsed" then .some (.handle m) else .none
  | .handle _, _ => if m = "is_ok" then .some (.bool true) else if m = "to_string" then .none
    else if m = "observe_expo" then .some .unit else .some (.handle m)
  | _, _ => .none

/-- Methods that change an unpublished value. -/
def mutating (who : V X) (m : String) (as : List (V X)) : Option (V X) :=
  match who, as with
  | .ext x, [.str k, .str v] => if m = "override_fs" then .some (.ext (S.override x k v)) else .none
  | .ext x, [] => if m = "force_sample" then .some (.ext (S.forceSample x)) else .none
  | _, _ => .none

/-- `Default::default()` and `unwrap_or_default()`, by the field, type or function they stand at. -/
def default (n : String) : Option (V X) :=
  if n = "device_status" then .some (enc ({} : Entry.DeviceStatus))
  else if n = "strato_context::parse" then .some (stratoV {})
  else if n = "duration_since" then .some (.dur 0)
  else if n = "in_network_replies" then .some (.handle n)
  else if n = "UserFeatures" then .some (enc (X := X) (⟨[], .list [], .list [], .list [], .list [], .none⟩ : UserFeatures X))
  else .none

/-- The functions of `Src` that a call reaches. -/
def program (who : V X) (m : String) : Option Rs :=
  match who with
  | .struct n _ =>
    if n = "QueryBuilder" then
      if m = "build" then .some Src.build
      else if m = "evaluate_feature_switches" then .some Src.evaluateFeatureSwitches
      else if m = "fetch_viewer_data" then .some Src.fetchViewerData
      else if m = "fetch_resurrection_time" then .some Src.fetchResurrectionTime else .none
    else if n = "ForYouFeedServer" then
      if m = "get_for_you_feed" then .some Src.getForYouFeed
      else if m = "get_for_you_feed_urt" then .some Src.getForYouFeedUrt else .none
    else .none
  | .obj n => if n = "ForYouCandidatePipeline" then
      if m = "execute" then .some Src.execute
      else if m = "execute_traced" then .some Src.executeTraced
      else if m = "execute_instrumented" then .some Src.executeInstrumented else .none
    else .none
  | .unit =>
    if m = "ScoredPostsQuery::new" then .some Src.newQuery
    else if m = "current_time_ms" then .some Src.currentTimeMs
    else if m = "pipeline_summary::scope" then .some Src.scope
    else if m = "under_the_hood::is_viewer_visible_request" then .some Src.isViewerVisible
    else if m = "under_the_hood::trace_frame" then .some Src.traceFrame
    else if m = "heads_card::shows" then .some Src.shows
    else if m = "eligible" then .some Src.eligible
    else if m = "heads_card::add_cards" then .some Src.addCards
    else if m = "card_frame" then .some Src.cardFrame else .none
  | _ => .none

/-- A world that answers nothing, for the constants. -/
def void : World X (Event X K) := ⟨fun _ => stuck, fun _ => .none, fun _ _ _ => .none, fun _ _ _ => .none, fun _ => .none, fun _ => .none⟩

def valueOf (c : Rs) : Option (V X) :=
  match constant (void (K := Empty)) c [] with
  | .ok v [] => .some v
  | _ => .none

/-- Constants, read from their text. -/
def const (n : String) : Option (V X) :=
  if n = "params::TEST_USER_IDS" then valueOf Src.testUsers
  else if n = "params::TRACE_USER_IDS" then valueOf Src.traceUsers
  else if n = "VIEWER_ROLES_TIMEOUT_MS" then valueOf Src.viewerTimeout
  else if n = "BUDGET" then valueOf Src.budget
  else if n = "HEADS_CARD_ROUTE" then valueOf Src.cardRoute
  else if n = "TRACE_FRAME_ROUTE" then valueOf Src.traceRoute
  else .none

/-- The arguments of the parsed function, with `self` first if it has one. -/
def withSelf (who : V X) (as : List (V X)) : List (V X) :=
  match who with
  | .unit => as
  | v => v :: as

/-- The world whose calls `f` answers. -/
def base (f : Call X → M (Event X K) Empty (V X × List (V X))) : World X (Event X K) :=
  ⟨f, S.remote, S.pureCall, S.mutating, Services.default, const⟩

/-- Answer a call by the parsed function that it reaches, or by a service. `n` bounds how deep they call each other. -/
def reach : Nat → Call X → M (Event X K) Empty (V X × List (V X))
  | 0, _ => stuck
  | n+1, c => match program c.who c.name with
    | .some f => run (S.base (reach n)) f (withSelf c.who c.args)
    | .none => S.outside c

/-- The world of the request path. -/
abbrev world (n : Nat) : World X (Event X K) := S.base (S.reach n)

/-- `QueryBuilder`. -/
def builder : V X := .struct "QueryBuilder"
  [("feature_switches", .obj "FeatureSwitches"), ("decider", .ext S.decider), ("datacenter", .str S.datacenter),
   ("gizmoduck_client", .obj "GizmoduckClient"), ("resurrection_date_client", .obj "ResurrectionDateClient")]

/-- `ForYouFeedServer`. -/
def server : V X := .struct "ForYouFeedServer"
  [("query_builder", S.builder), ("pipeline", .obj "ForYouCandidatePipeline"), ("jetfuel_client", .obj "JetfuelClient")]

end Services

/-- A gRPC request: metadata and the message. The message is the request query and, for the debug methods, overrides. -/
def requestV (meta_ : X) (p : Option Entry.ProtoQuery) (overrides : Option (List (String × String))) : V X :=
  .struct "Request" [("metadata", .ext meta_), ("message", .struct "ForYouFeedQuery" (("query", match p with
    | .some p => .some (protoV p) | .none => .none) :: match overrides with
    | .some os => [("feature_switch_overrides", enc os)] | .none => []))]

/-! ## The runner -/

/-- Answer `execute_stages` by the parsed runner of `RunnerComposition`. Its components may depend on what the request
did before. The runner's calls join the history of the request. -/
def onRunner (L : History X K → StageProof.Leaves (Query X) (FeedItem X) K)
    (F : History X K → StageProof.Fetches (Query X) (FeedItem X) K)
    (H : History X K → RunnerProof.Crew (Query X) (FeedItem X) K) (q : Query X) : M (Event X K) Empty (Answer X) := fun h =>
  match StageProof.run (RunnerProof.composed (L h) (F h) (H h)) StageProof.Src.executeStages [.self, .query q] [] with
  | .ok (.struct _ [(_, .cands r), (_, .cands f), (_, .cands s), (_, .arc (.query q))], []) t =>
    .ok ⟨r, f, s, q⟩ (t.map .stage)
  | .ok _ _ => .stuck
  | .panic t => .panic (t.map .stage)
  | .never t => .never (t.map .stage)
  | .stuck => .stuck

end
end ServerProof
