import OuterSourceProof.Laws

/-!
What each source asks and gives, in plain functions. `Texts.lean` proves that the Rust texts do this.
-/
namespace OuterSource
open ForYou

/-- The item of `PushToHomeSource`. -/
structure Pushed where
  post : Nat
  author : Nat
  replyTo : Nat
  conversation : Nat
  /-- Ids of users who replied. -/
  faces : List Int
  deriving Repr

/-- The kinds of item that the seven sources make. None is a post. -/
inductive Piece
  | ad (v : Val)
  | who (users : List Val) (rest : Val)
  | prompt (bytes : Val)
  | push (p : Pushed)
  | frame (f : Entry.Frame)
  | survey
  deriving Repr

structure Made where
  position : Int := 0
  piece : Piece
  deriving Repr

/-- How a source ends. An error is `Err(..)`. -/
abbrev Reply := Call (Except Val (List Made))

/-! ## As values -/

def pushedV (p : Pushed) : Val := .struct "PushToHomePost" [("tweet_id", nat p.post), ("author_id", nat p.author), ("in_reply_to_tweet_id", nat p.replyTo),
  ("conversation_id", nat p.conversation), ("facepile_user_ids", .list (p.faces.map .int)), ("served_type", .app "as i32" [.tag "ServedType::ForYouPushToHome"])]
def frameItemV (f : Entry.Frame) : Val := .struct "Frame" [("payload", .str f.payload), ("height", .int f.height), ("is_dismissible", .bool f.dismissible),
  ("placement_id", .int f.placementId), ("route", .str f.route), ("occurrence", nat f.occurrence), ("fetch_route", .str f.fetchRoute)]
def pieceV : Piece → Val
  | .ad v => .app "Item::Ad" [v]
  | .who us rest => .app "Item::WhoToFollow" [.struct "WhoToFollowModule" [("who_to_follow_response", .some (usersV (us, rest)))]]
  | .prompt b => .app "Item::Prompt" [.struct "Prompt" [("injection", b)]]
  | .push p => .app "Item::PushToHome" [pushedV p]
  | .frame f => .app "Item::Frame" [frameItemV f]
  | .survey => .app "Item::FeedSurvey" [.struct "FeedSurvey" []]
def madeV (m : Made) : Val := .struct "FeedItem" [("position", .int m.position), ("item", .some (pieceV m.piece))]
def itemsV (r : Except Val (List Made)) : Val := result (fun l => .list (l.map madeV)) r
def Call.done {α : Type} (f : α → Val) : Call α → Done | .gave a => .gave (f a) | .panics => .panicked | .never => .never

def Call.then {α β : Type} (c : Call α) (f : α → Call β) : Call β := match c with | .gave a => f a | .panics => .panics | .never => .never
def message (s : String) : Val := .app "format!" [.str s]

/-! ## Ads -/

def defaults : String × Val := ("..", .tag "Default::default")

def surface : Entry.RequestType → String
  | .rankedFollowing => "ProductSurface::HomeTimelineRankedFollowing"
  | .following => "ProductSurface::HomeTimelineLatest"
  | _ => "ProductSurface::HomeTimelineRanking"

/-- The DSP context is sent only with a signal of the Google SDK. -/
def Dsp.sent (d : Dsp) : Bool := match d.google with
  | some (g, gs) => bif !(g == "") then true else (gs.map fun s => !(s == "")).any id
  | none => false

def adsRequest (a : Asked) : Val := .struct "AdIndexRequest" [
  ("user_id", .int (i64 a.userId)), ("product_surface", .app "as i32" [.tag (surface a.requestType)]),
  ("dsp_client_context", match a.dsp with | some d => bif d.sent then .some (dspV d) else .none | none => .none),
  ("client_seen_post_ids", .list (a.seenIds.map fun (n : Nat) => .int (i64 n))),
  ("feed_request_context", .app "as i32" [.app "FeedRequestContext::from" [.app "RequestContext::parse" [.str a.requestContext]]]),
  ("feed_cursor_direction", .app "as i32" [.app "feed_cursor_direction" [opt id a.cursor]]),
  ("client_context", .some (.struct "ClientContext" [("user_id", .int (i64 a.userId)), ("app_id", .int (i64 a.clientAppId)),
    ("country_code", .str a.countryCode), ("language_code", .str a.languageCode), ("ip_address", .str a.ipAddress), ("user_agent", .str a.userAgent),
    ("user_roles", .list (a.userRoles.map .str)), ("device_id", .str a.deviceId), ("mobile_device_id", .str a.mobileDeviceId),
    ("mobile_device_ad_id", .str a.mobileDeviceAdId), ("client_version", .str a.clientVersion), ("time_zone", .str a.timeZoneName), defaults])), defaults]

def router (a : Asked) : Bool := match a.decider with | some d => d "SR_ROUTER_DECIDER" | none => false

/-- **Every ad of the answer, in its order.** -/
def ads (C : Clients) (a : Asked) : Reply := (C.ads (adsRequest a) (router a)).then fun
  | .ok l => .gave (.ok (l.map fun ad => { piece := .ad ad }))
  | .error _ => .gave (.error (message "AdsSource: {e}"))

/-! ## Who to follow -/

/-- The users of the Who To Follow modules in the served history, at most 200. -/
def excluded (a : Asked) : List Int :=
  (((a.history.flatten.filter fun e => e.kind == "EntityIdType::WHO_TO_FOLLOW").flatMap fun e => (e.users.getD []).filterMap id)).take 200

def whoRequest (a : Asked) : Val :=
  let reactive := Val.some (.struct "WhoToFollowReactiveContext" [("excluded_user_ids", .list ((excluded a).map .int)), ("followed_user_id", .none), ("dismissed_user_id", .none)])
  let (product, context) := match a.requestType with
    | .following => ("Product::HomeReverseChronWhoToFollow", Val.app "Context::HomeReverseChronWhoToFollowProductContext" [
        .struct "HomeReverseChronWhoToFollowProductContext" [("wtf_reactive_context", reactive)]])
    | _ => ("Product::HomeWhoToFollow", Val.app "Context::HomeWhoToFollowProductContext" [.struct "HomeWhoToFollowProductContext" [("wtf_reactive_context", reactive)]])
  .struct "AccountRecommendationsMixerRequest" [
    ("client_context", .some (.struct "ClientContext" [("user_id", .some (.int (i64 a.userId))), ("app_id", .some (.int (i64 a.clientAppId))),
      ("country_code", .some (.str a.countryCode)), ("language_code", .some (.str a.languageCode)), ("ip_address", .some (.str a.ipAddress)),
      ("user_agent", .some (.str a.userAgent)), defaults])),
    ("product", .app "as i32" [.tag product]), ("debug_params", .none), ("cursor", .none),
    ("product_context", .some (.struct "ProductContext" [("context", .some context)]))]

/-- **One module with the first three users, or nothing.** -/
def who (C : Clients) (a : Asked) : Reply := (C.recommend (whoRequest a)).then fun
  | .ok ([], _) => .gave (.ok [])
  | .ok (us, rest) => .gave (.ok [{ piece := .who (us.take 3) rest }])
  | .error _ => .gave (.error (message "WhoToFollowSource: {e}"))

/-! ## Prompts -/

def promptsRequest (a : Asked) : Val := .struct "GetInjectionsRequest" [
  ("client_context", .struct "ClientContext" [("user_id", .some (.int (i64 a.userId))), ("client_application_id", .some (.int (i64 a.clientAppId))),
    ("device_id", bif a.deviceId == "" then .none else .some (.str a.deviceId)), ("country_code", .some (.str a.countryCode)),
    ("language_code", .some (.str a.languageCode)), ("user_agent", .some (.str a.userAgent)), ("ip_address", .some (.str a.ipAddress))]),
  ("display_context", .struct "DisplayContext" [("display_location", .tag (match a.requestType with
    | .following => "DisplayLocation::HOME_LATEST_TIMELINE" | _ => "DisplayLocation::HOME_TIMELINE")), ("timeline_id", .none)]),
  ("request_targeting_context", .some (.struct "RequestTargetingContext" [("ranking_disabler_with_latest_controls_avaliable", .none), ("is_empty_state", .none),
    ("is_first_request_after_signup", .none), ("is_end_of_timeline", .none)])),
  ("user_roles", match a.userRoles with | [] => .none | rs => .some (.list (rs.map .str))),
  ("supported_prompt_types", .some (.list [.tag "PromptType::INLINE_PROMPT", .tag "PromptType::FULL_COVER", .tag "PromptType::HALF_COVER", .tag "PromptType::RELEVANCE_PROMPT"]))]

/-- One item for each prompt. **If one cannot be serialized, all are lost.** -/
def serialized (C : Clients) : List Val → Except Val (List Made)
  | [] => .ok []
  | v :: r => match C.serialize v with
    | .error _ => .error (message "PromptsSource: serialization failed: {e}")
    | .ok b => match serialized C r with | .ok l => .ok ({ piece := .prompt b } :: l) | .error e => .error e

def prompts (C : Clients) (a : Asked) : Reply := (C.injections (promptsRequest a)).then fun
  | .ok l => .gave (serialized C l)
  | .error _ => .gave (.error (message "PromptsSource: {e}"))

/-! ## The pushed post -/

/-- A reply counts if its author is known and is not the author of the post. -/
def face (author : Nat) : Option Int → Option Int
  | some n => bif u64 n != (author : Int) then some (u64 n) else none
  | none => none

/-- The first three authors of replies, without the author of the post. If the service fails there are none. -/
def faces (C : Clients) (viewer post author : Nat) : Call (List Int) := (C.replies viewer post post author).then fun
  | .ok rs => .gave ((rs.filterMap (face author)).take 3)
  | .error _ => .gave []

/-- **The pushed post, if the core data service has it.** Otherwise nothing, and nothing in its place. -/
def pushed (C : Clients) (a : Asked) : Reply := match a.pushedPost with
  | none => .gave (.ok [])
  | some id => (C.core [id]).then fun m => match lookup id m with
    | some (.ok (some c)) => (match c.replyTo with | none => faces C a.userId id c.author | some _ => .gave []).then fun fs =>
      .gave (.ok [{ piece := .push ⟨id, c.author, c.replyTo.getD 0, c.conversation.getD 0, fs⟩ }])
    | some (.ok none) => .gave (.ok [])
    | some (.error _) => .gave (.error (message "PushToHomeSource: TES error for tweet {focal_tweet_id}: {e}"))
    | none => .gave (.ok [])

/-! ## Frames -/

structure Request where
  frame : Frame
  occurrence : Nat
  route : String
  deriving Repr

/-- `e.to_string()` -/
def said : Val → Val | .str s => .str s | e => .app "to_string" [e]

def recurs : Placement → Bool | .pinned _ => false | _ => true

/-- What `requests` asks for: pinned frames first, then by occurrence, otherwise in the order of `eligible`, and at most 8. -/
def wanted (C : Clients) (via : Frame → Bool) : List (Frame × Nat) :=
  let all : List (Frame × Nat) := (C.eligible.filter via).flatMap fun f => (List.range (C.occurrences f.placement)).map fun n => (f, n % 4294967296)
  ((sortKeys (all.map fun p => ((recurs p.1.placement, (p.2 : Int)), p))).map (·.2)).take 8

/-- A rotating frame goes on after the card that was served last. -/
def routeOf (C : Clients) (f : Frame) (n : Nat) : String := match f.placement with
  | .every _ _ true => f.route ++ "?i=" ++ toString (((match C.resume f.route with | some l => (l + 1) % 4294967296 | none => 0) + n) % 4294967296)
  | _ => f.route

def requests (C : Clients) (via : Frame → Bool) : List Request := (wanted C via).map fun (f, n) => ⟨f, n, routeOf C f n⟩

abbrev Payload := Except Val (Option (String × Int))

/-- All answers of a join. A panic wins, then a future that never completes. -/
def all {α : Type} : List (Call α) → Call (List α)
  | [] => .gave []
  | c :: r => match c, all r with
    | .panics, _ => .panics
    | _, .panics => .panics
    | .never, _ => .never
    | _, .never => .never
    | .gave a, .gave l => .gave (a :: l)

def shown (r : Request) (p : String) (h : Int) : Made := { piece := .frame {
  payload := p, height := h, dismissible := r.frame.dismissible, placementId := r.frame.placementId, route := r.frame.route, occurrence := r.occurrence, fetchRoute := r.route } }

/-- A frame with a payload that is not empty. -/
def kept : Request × Payload → Option Made
  | (r, .ok (some (p, h))) => bif p == "" then none else some (shown r p h)
  | _ => none
def failed : Request × Payload → Option String
  | (r, .error _) => some r.frame.route
  | _ => none

/-- **An error only if a fetch failed and nothing is left to show.** -/
def collected (l : List (Request × Payload)) : Except Val (List Made) :=
  match l.filterMap failed, l.filterMap kept with
  | [], items => .ok items
  | f :: fs, [] => .error (.app "format!" [.str "jetfuel payload fetch failed for {}", .app "join" [.list ((f :: fs).map .str), .str ", "]])
  | _, items => .ok items

def answered (rs : List Request) (ask : Nat → Request → Call Payload) : Reply :=
  (all (rs.mapIdx fun i r => (ask i r).then fun p => .gave (r, p))).then fun l => .gave (collected l)

def strato (C : Clients) (_ : Asked) : Reply :=
  answered (requests C fun f => f.height.isNone) fun i r => (C.strato i r.route C.viewer).then fun
    | .ok p => .gave (.ok p)
    | .error e => .gave (.error (said e))

def viewOf (a : Asked) : Val := .struct "JetfuelView" [("client_app_id", .int a.clientAppId), ("client_version", .str a.clientVersion), ("user_agent", .str a.userAgent),
  ("locale", .str a.languageCode), ("country_code", .str a.countryCode), ("user_id", bif !((a.userId : Int) == 0) then .some (nat a.userId) else .none), defaults]

def direct (C : Clients) (a : Asked) : Reply :=
  answered (requests C fun f => f.height.isSome) fun i r => (C.jetfuel i r.route (viewOf a)).then fun
    | .ok p => .gave (.ok (p.map fun p => (p, r.frame.height.getD 0)))
    | .error e => .gave (.error (said e))

/-! ## The survey -/

def survey (_ : Clients) (_ : Asked) : Reply := .gave (.ok [{ position := 12, piece := .survey }])

end OuterSource
