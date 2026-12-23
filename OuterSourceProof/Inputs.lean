import OuterSourceProof.Eval
import Entry

/-!
What the seven sources get from outside, with types, and how the evaluator sees it.

* `Asked` is the part of `ScoredPostsQuery` that they read.
* `Clients` has one function for each remote call and each helper whose text is not here. Every function is arbitrary. A remote call may fail,
  panic or never come back.
-/
namespace OuterSource
open Bridge (Rs)
open ForYou

/-- How a remote call ends. `never` covers a task that is dropped while it waits. -/
inductive Call (α : Type)
  | gave (a : α)
  | panics
  | never

/-- `Placement` of `frames/placement.rs`. -/
inductive Placement
  | pinned (rank : Nat)
  | atSlot (slot : Nat)
  | every (first interval : Nat) (rotating : Bool)
  deriving Repr, DecidableEq

/-- The fields of `FrameDef` that the sources read. `height` is `none` for `Fetch::Strato`. -/
structure Frame where
  route : String
  height : Option Int
  dismissible : Bool := true
  placementId : Int := 0
  placement : Placement
  deriving Repr, DecidableEq

/-- An entry of the served history: the name of its type, such as `EntityIdType::WHO_TO_FOLLOW`, and the `user_id` of each of its items. -/
structure ServedEntry where
  kind : String
  users : Option (List (Option Int)) := none

/-- `DspClientContext`, as far as the ads source reads it. `rest` is the remainder. -/
structure Dsp where
  google : Option (String × List String)
  rest : Val := .unit

structure Asked where
  userId : Nat
  requestType : Entry.RequestType := .forYou
  clientAppId : Int := 0
  countryCode : String := ""
  languageCode : String := ""
  ipAddress : String := ""
  userAgent : String := ""
  userRoles : List String := []
  deviceId : String := ""
  mobileDeviceId : String := ""
  mobileDeviceAdId : String := ""
  clientVersion : String := ""
  timeZoneName : String := ""
  requestContext : String := ""
  cursor : Option Val := none
  seenIds : List Nat := []
  dsp : Option Dsp := none
  /-- `decider`, if there is one. -/
  decider : Option (String → Bool) := none
  history : List (List ServedEntry) := []
  pushedPost : Option Nat := none

/-- `PureCoreData`, as far as the push source reads it. -/
structure Core where
  author : Nat
  replyTo : Option Nat := none
  conversation : Option Nat := none

structure Clients where
  /-- `get_eligible_ads(request, sr_router_enabled)`, the `ad_info` of its response. -/
  ads : Val → Bool → Call (Except Val (List Val))
  /-- `get_wtf_recommendations(request)`: the `user_recommendations` of its response, and the rest of it. -/
  recommend : Val → Call (Except Val (List Val × Val))
  injections : Val → Call (Except Val (List Val))
  /-- `xai_prompts_thrift::serialize_binary` -/
  serialize : Val → Except Val Val
  /-- `get_tweet_core_datas(ids)`: a map from ids. -/
  core : List Nat → Call (List (Nat × Except Val (Option Core)))
  /-- `get_scored_replies(viewer, focal, focal, author)`: the `author_id` of each reply. -/
  replies : Nat → Nat → Nat → Nat → Call (Except Val (List (Option Int)))
  /-- `get_jetfuel_payload(route, viewer)`. The number is the position of the request, so equal requests may have different answers. -/
  strato : Nat → String → Val → Call (Except Val (Option (String × Int)))
  /-- `fetch_payload(route, view)` -/
  jetfuel : Nat → String → Val → Call (Except Val (Option String))
  /-- `query.get_viewer()` -/
  viewer : Val := .tag "viewer"
  /-- `frames::eligible(query)` -/
  eligible : List Frame := []
  /-- `placement.occurrences(MAX_ORGANIC_FEED_LEN)` -/
  occurrences : Placement → Nat := fun _ => 1
  /-- `frames::resume_index(&query.served_history, route)` -/
  resume : String → Option Nat := fun _ => none
  /-- Whether `global_stats_receiver()` gives one. -/
  stats : Bool := false

/-! ## As values -/

def opt {α : Type} (f : α → Val) : Option α → Val | some a => .some (f a) | none => .none
def nat (n : Nat) : Val := .int n
def nats (ns : List Nat) : Val := .list (ns.map nat)
def result {α : Type} (f : α → Val) : Except Val α → Val | .ok a => .ok (f a) | .error e => .err e
def Call.future {α : Type} (f : α → Val) : Call α → Val | .gave a => .ready (f a) | .panics => .panicking | .never => .pending

def fetchV : Option Int → Val | some h => .struct "Fetch::Jetfuel" [("height", .int h)] | none => .tag "Fetch::Strato"
def placementV : Placement → Val
  | .pinned r => .struct "Placement::Pinned" [("rank", nat r)]
  | .atSlot s => .struct "Placement::AtSlot" [("slot", nat s)]
  | .every f i r => .struct "Placement::EveryNItems" [("first_slot", nat f), ("interval", nat i), ("rotating", .bool r)]
def frameV (f : Frame) : Val := .struct "FrameDef" [("route", .str f.route), ("fetch", fetchV f.height), ("is_dismissible", .bool f.dismissible),
  ("placement_id", .int f.placementId), ("placement", placementV f.placement)]

def userV (u : Option Int) : Val := .struct "ItemIds" [("user_id", opt .int u)]
def entryV (e : ServedEntry) : Val := .struct "EntityIds" [("entity_type", .tag e.kind), ("item_ids", opt (fun us => .list (us.map userV)) e.users)]
def servedV (es : List ServedEntry) : Val := .struct "ServedHistory" [("entries", .list (es.map entryV))]
def googleV (g : String × List String) : Val := .struct "GoogleSdk" [("gsig_native", .str g.1), ("gsigs_native", .list (g.2.map .str))]
def dspV (d : Dsp) : Val := .struct "DspClientContext" [("google_sdk", opt googleV d.google), ("rest", d.rest)]
def typeV : Entry.RequestType → Val
  | .forYou => .tag "RequestType::ForYou"
  | .rankedFollowing => .tag "RequestType::RankedFollowing"
  | .following => .tag "RequestType::Following"
  | .scoredPosts => .tag "RequestType::ScoredPosts"
  | .phoenixScores => .tag "RequestType::PhoenixScores"

def queryV (a : Asked) : Val := .struct "ScoredPostsQuery" [
  ("user_id", nat a.userId), ("request_type", typeV a.requestType), ("client_app_id", .int a.clientAppId),
  ("country_code", .str a.countryCode), ("language_code", .str a.languageCode), ("ip_address", .str a.ipAddress), ("user_agent", .str a.userAgent),
  ("user_roles", .list (a.userRoles.map .str)), ("device_id", .str a.deviceId), ("mobile_device_id", .str a.mobileDeviceId),
  ("mobile_device_ad_id", .str a.mobileDeviceAdId), ("client_version", .str a.clientVersion), ("time_zone_name", .str a.timeZoneName),
  ("request_context", .str a.requestContext), ("cursor", opt id a.cursor), ("seen_ids", nats a.seenIds), ("dsp_client_context", opt dspV a.dsp),
  ("decider", opt (fun _ => .tag "decider") a.decider), ("served_history", .list (a.history.map servedV)),
  ("push_to_home_post_id", opt nat a.pushedPost)]

def coreV (c : Core) : Val := .struct "PureCoreData" [("author_id", nat c.author), ("in_reply_to_tweet_id", opt nat c.replyTo), ("conversation_id", opt nat c.conversation)]
def coresV (m : List (Nat × Except Val (Option Core))) : Val := .map (m.map fun (k, r) => ((k : Int), result (opt coreV) r))
def replyV (r : Option Int) : Val := .struct "ScoredReply" [("author_id", opt .int r)]
def adsV (l : List Val) : Val := .struct "AdIndexResponse" [("ad_info", .list l)]
def usersV (r : List Val × Val) : Val := .struct "AccountRecommendationsMixerResponse" [("user_recommendations", .list r.1), ("rest", r.2)]
def payloadV (p : String × Int) : Val := .tup [.str p.1, .int p.2]

/-- Read back what the clients get. -/
def readNats (vs : List Val) : Option (List Nat) := vs.mapM fun | .int n => if 0 ≤ n then some n.toNat else none | _ => none

/-! ## The world of the sources -/

def consts (p : String) : Option Val :=
  if p = "MAX_WHO_TO_FOLLOW_USERS" then constant Src.maxWhoToFollow
  else if p = "EXCLUDED_USER_IDS_LIMIT" then constant Src.excludedLimit
  else if p = "MAX_REPLIERS" then constant Src.maxRepliers
  else if p = "FEED_SURVEY_POSITION" then constant Src.surveyPosition
  else if p = "MAX_JETFUEL_FRAMES_PER_RESPONSE" then constant Src.maxFrames
  else if p = "via_strato" ∨ p = "via_jetfuel" then some (.tag p)
  else none

/-- A placement, read back. -/
def placementOf (v : Val) : Option Placement := match v with
  | .struct "Placement::Pinned" [(_, .int r)] => some (.pinned r.toNat)
  | .struct "Placement::AtSlot" [(_, .int s)] => some (.atSlot s.toNat)
  | .struct "Placement::EveryNItems" [(_, .int f), (_, .int i), (_, .bool r)] => some (.every f.toNat i.toNat r)
  | _ => none

/-- Library functions that are only passed on, and the helpers that call nothing else. -/
def leafFn (C : Clients) (f : String) (vs : List Val) : Option Val :=
  match f, vs with
  | "RequestContext::parse", vs | "FeedRequestContext::from", vs | "feed_cursor_direction", vs => some (.app f vs)
  | "xai_prompts_thrift::serialize_binary", [v] => some (result id (C.serialize v))
  | "eligible", [_] => some (.list (C.eligible.map frameV))
  | "resume_index", [_, .str r] => some (opt nat (C.resume r))
  | "global_stats_receiver", [] => some (bif C.stats then .some (.tag "receiver") else .none)
  | "ComponentStats::begin", _ => some (.tag "stats")
  | "type_name_of_val", _ => some (.tag "type")
  | "via_strato", vs => (run { const := consts } Src.viaStrato vs).value
  | "via_jetfuel", vs => (run { const := consts } Src.viaJetfuel vs).value
  | _, _ => none

/-- The clients. `none` for a call that no source makes. -/
def clientAsk (C : Clients) (a : Asked) (turn : Nat) (m : String) (v : Val) (vs : List Val) : Option Val :=
  match m, v, vs with
  | "enabled", .tag "decider", [.tag d] => a.decider.map fun f => .bool (f d)
  | "get_eligible_ads", .tag "ad_index_client", [r, .bool b] => some ((C.ads r b).future (result adsV))
  | "get_wtf_recommendations", .tag "who_to_follow_client", [r] => some ((C.recommend r).future (result usersV))
  | "get_injections", .tag "prompts_client", [r] => some ((C.injections r).future (result .list))
  | "get_tweet_core_datas", .tag "tes_client", [.list l] => (readNats l).map fun ns => (C.core ns).future coresV
  | "get_scored_replies", .tag "reply_mixer_client", [.int a, .int b, .int c, .int d] =>
    some ((C.replies a.toNat b.toNat c.toNat d.toNat).future (result fun rs => .list (rs.map replyV)))
  | "get_viewer", .struct "ScoredPostsQuery" _, [] => some C.viewer
  | "get_jetfuel_payload", .tag "strato_client", [.str r, w] => some ((C.strato turn r w).future (result (opt payloadV)))
  | "fetch_payload", .tag "jetfuel_client", [.str r, w] => some ((C.jetfuel turn r w).future (result (opt .str)))
  | "occurrences", v, [_] => (placementOf v).map fun p => nat (C.occurrences p)
  | _, _, _ => none

def leaf (C : Clients) (a : Asked) : World := { const := consts, fn := leafFn C, ask := clientAsk C a }

/-- `leaf` with the helpers of the seven files, from their texts. -/
def helped (C : Clients) (a : Asked) : World := { leaf C a with
  fn := fun f vs => match f with
    | "build_ad_index_request" => (run (leaf C a) Src.adsRequest vs).value
    | "get_excluded_user_ids" => (run (leaf C a) Src.whoExcluded vs).value
    | "build_get_injections_request" => (run (leaf C a) Src.promptsRequest vs).value
    | "view" => (run (leaf C a) Src.jetfuelView vs).value
    | "frames::requests" => (run (leaf C a) Src.frameRequests vs).value
    | "frames::collect" => (run (leaf C a) Src.collectFrames vs).value
    | f => leafFn C f vs
  ask := fun n m v vs => match m, v with
    | "fetch_top_repliers", .tag "self" => (run (leaf C a) Src.topRepliers (v :: vs)).future
    | m, v => clientAsk C a n m v vs }

/-- And with `build_wtf_request`, which calls one of them. -/
def world (C : Clients) (a : Asked) : World := { helped C a with
  fn := fun f vs => match f with
    | "build_wtf_request" => (run (helped C a) Src.whoRequest vs).value
    | f => (helped C a).fn f vs }

/-- What `source` of the text `f` gives. -/
def sourceOf (C : Clients) (a : Asked) (f : Rs) : Done := run (world C a) f [.tag "self", queryV a]

/-- The default method `run` of the trait `Source` around it. -/
def around (C : Clients) (a : Asked) (f text : Rs) : Done := run { world C a with
    ask := fun n m v vs => match m, v, vs with
      | "source", .tag "self", [q] => (run (world C a) f [v, q]).future
      | "name", .tag "self", [] => some (.tag "name")
      | "finish_source", .tag "stats", [_] => some .unit
      | "finish_failed", .tag "stats", [] => some .unit
      | m, v, vs => clientAsk C a n m v vs } text [.tag "self", queryV a, .tag "PipelineStage::Source"]

end OuterSource
