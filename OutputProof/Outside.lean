import OutputProof.Posts
import OutputProof.Source

/-!
What `make_urt_timeline` is given and what it calls.

* `Kind` is a feed item with its fields. Fields that only end up in the content of an entry can hold any value.
* `Outside` are the functions whose text is not read here. Each has a result of its Rust type, and that is all that is
  assumed of it. They fill client events, feedback, strings, colours and images, build the instructions before the entries,
  read the clock, encode a cursor and decode a prompt. So they are assumed to return, and to be functions of their arguments.
* `showing` reads from the content of an entry which posts, conversation, frame and cursor it has.
-/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)
open ForYou

variable {X : Type}

/-! ## Feed items -/

/-- `PushToHomePost` -/
structure Push where
  tweetId : Nat
  inReplyToTweetId : Nat := 0
  conversationId : Nat := 0
  facepileUserIds : List Nat := []
  servedType : Int := 0

def Push.v (p : Push) : V X := .struct "PushToHomePost"
  [("tweet_id", .nat p.tweetId), ("in_reply_to_tweet_id", .nat p.inReplyToTweetId), ("conversation_id", .nat p.conversationId),
   ("facepile_user_ids", natsV p.facepileUserIds), ("served_type", .int p.servedType)]

/-- `context_type`. The text names two values of this enum. All others take `_`, so one name stands for them. -/
inductive Context | geo | newUser | other

def Context.v : Context → V X
  | .geo => .tag "ContextType::Geo"
  | .newUser => .tag "ContextType::NewUser"
  | .other => .tag "ContextType::Follow"

structure Person (X : Type) where
  userId : Int
  socialText : Option (V X) := none
  contextType : Context := .other
  /-- `ad_impression`, then its `impression_id`. -/
  impression : Option (Option (V X)) := none
  trackingToken : Option (V X) := none

structure Persons (X : Type) where
  /-- `header`, then its `title`. -/
  header : Option (Option (V X)) := none
  /-- `footer`, then its `action` with title and address. -/
  footer : Option (Option (V X × V X)) := none
  persons : List (Person X) := []

structure Preroll (X : Type) where
  isSponsorship : Bool
  ctaType : String
  ctaUrl : V X
  variants : List (V X × V X × V X)
  mediaId : V X
  duration : V X
  advertiser : V X
  advertiserImage : V X

structure Header (X : Type) where
  imageUrl : V X
  imageWidth : V X
  imageHeight : V X
  dismissOnClick : V X
  buttonText : String
  landingUrl : String
  clickCallbacks : V X
  secondaryButtonText : String
  secondaryLandingUrl : String
  bodyText : String
  headerText : String
  impressionCallbacks : V X

/-- `AdIndexInfo` -/
structure Ad (X : Type) where
  postId : Int
  /-- The type of `impression_id` is not published. The text only prints it in hexadecimal, as `hex`. -/
  impression : V X
  hex : String
  prints : display "x" impression = .some hex
  authorId : V X
  header : Option (Header X) := none
  rtb : Option (V X) := none
  urlParams : List (V X × V X) := []
  urlOverride : String := ""
  urlOverrideType : Int := 0
  preroll : Option (Preroll X) := none
  skan : V X
  unifiedCard : String := ""
  salesCta : V X
  quickPromote : V X
  destinationParams : List (V X × V X) := []
  externalBrowser : V X
  promotedBy : Option Int := none
  overlayMediaId : Int := 0
  overlayOnFirst : V X
  /-- `action_url`, `boosted_by` and `action_text`. -/
  boost : Option (V X × Option Int × Option (V X)) := none
  spineClicks : V X

inductive Kind (X : Type)
  | post (p : Entry.Post)
  | push (p : Push)
  | ad (a : Ad X)
  /-- `who_to_follow_response` -/
  | persons (r : Option (Persons X))
  /-- The encoded injection. -/
  | prompt (injection : V X)
  | frame (f : Entry.Frame)
  | survey (x : V X)
  | carousel (videos : List Entry.Post)
  | unset

def Person.v (p : Person X) : V X := .struct "UserRecommendation"
  [("user_id", .int p.userId), ("social_text", optV id p.socialText), ("context_type", p.contextType.v),
   ("ad_impression", optV (fun i => .struct "AdImpression" [("impression_id", optV id i)]) p.impression), ("tracking_token", optV id p.trackingToken)]

def Persons.v (r : Persons X) : V X := .struct "WhoToFollowResponse"
  [("header", optV (fun t => .struct "Header" [("title", optV id t)]) r.header),
   ("footer", optV (fun a => .struct "Footer" [("action", optV (fun a => .struct "Action" [("title", a.1), ("action_url", a.2)]) a)]) r.footer),
   ("user_recommendations", .list (r.persons.map Person.v))]

def Preroll.v (p : Preroll X) : V X := .struct "PrerollInfo"
  [("is_sponsorship", .bool p.isSponsorship), ("cta_type", .str p.ctaType), ("cta_url", p.ctaUrl),
   ("video_variants", .list (p.variants.map fun v => .struct "Variant" [("url", v.1), ("content_type", v.2.1), ("bitrate", v.2.2)])),
   ("creative_media_id", p.mediaId), ("duration_millis", p.duration), ("advertiser_name", p.advertiser),
   ("advertiser_profile_image_url", p.advertiserImage)]

def Header.v (h : Header X) : V X := .struct "HeaderImagePromptAdInfo"
  [("image_url", h.imageUrl), ("image_width", h.imageWidth), ("image_height", h.imageHeight), ("dismiss_on_click", h.dismissOnClick),
   ("button_text", .str h.buttonText), ("landing_url", .str h.landingUrl), ("click_callback_endpoints", h.clickCallbacks),
   ("secondary_button_text", .str h.secondaryButtonText), ("secondary_landing_url", .str h.secondaryLandingUrl),
   ("body_text", .str h.bodyText), ("header_text", .str h.headerText), ("impression_callback_endpoints", h.impressionCallbacks)]

def pairV (p : V X × V X) : V X := .tup [p.1, p.2]

def Ad.fields (a : Ad X) : List (String × V X) :=
  [("post_id", .int a.postId), ("impression_id", a.impression), ("author_id", a.authorId),
   ("header_image_prompt_ad_info", optV Header.v a.header), ("rtb_ad_metadata", optV id a.rtb), ("url_params", .list (a.urlParams.map pairV)),
   ("click_tracking_url_override", .str a.urlOverride), ("click_tracking_url_override_type", .int a.urlOverrideType),
   ("preroll_info", optV Preroll.v a.preroll), ("sk_ad_network_data", a.skan), ("unified_card_override", .str a.unifiedCard),
   ("render_sales_cta_website_card", a.salesCta), ("is_quick_promote", a.quickPromote),
   ("destination_url_params", .list (a.destinationParams.map pairV)), ("is_external_browser", a.externalBrowser),
   ("promoted_by", optV .int a.promotedBy), ("overlay_media_id", .int a.overlayMediaId), ("overlay_on_first_card", a.overlayOnFirst),
   ("boost_cta", optV (fun b => .struct "BoostCtaInfo" [("action_url", b.1), ("boosted_by", optV .int b.2.1), ("action_text", optV id b.2.2)]) a.boost),
   ("allow_spine_clicks", a.spineClicks)]
def Ad.v (a : Ad X) : V X := .struct "AdIndexInfo" a.fields

/-- `feed_item.item` -/
def Kind.v : Kind X → V X
  | .post p => .some (.con "Item::Post" (.post p))
  | .push p => .some (.con "Item::PushToHome" p.v)
  | .ad a => .some (.con "Item::Ad" a.v)
  | .persons r => .some (.con "Item::WhoToFollow" (.struct "WhoToFollowModule" [("who_to_follow_response", optV Persons.v r)]))
  | .prompt i => .some (.con "Item::Prompt" (.struct "Prompt" [("injection", i)]))
  | .frame f => .some (.con "Item::Frame" (ServerProof.frameV f))
  | .survey x => .some (.con "Item::FeedSurvey" x)
  | .carousel vs => .some (.con "Item::VideoCarousel" (.struct "VideoCarouselModule" [("videos", .list (vs.map .post))]))
  | .unset => .none

structure Placed (X : Type) where
  position : Int
  kind : Kind X

def Placed.v (i : Placed X) : V X := .struct "FeedItem" [("position", .int i.position), ("item", i.kind.v)]

/-! ## Prompts -/

/-- A `RichText` whose `text` is read. -/
structure Rich (X : Type) where
  text : V X
  rest : V X

def Rich.v (r : Rich X) : V X := .struct "RichText" [("text", r.text), ("rest", r.rest)]

structure Inline (X : Type) where
  id : Option String
  image : Option (V X) := none
  headerText : Rich X
  bodyText : Option (Rich X) := none
  primary : Option (V X) := none
  secondary : Option (V X) := none
  socialContext : Option (V X) := none
  facepile : Option (V X) := none
  callbacks : Option (List (V X)) := none
  feedback : Option (V X) := none

/-- `display_type`, a number. The text names three. `other` is any other one. See `displays`. -/
inductive Display | normal | compact | large | other

def Display.v : Display → V X
  | .normal => .tag "FlipRelevanceDisplayType::NORMAL"
  | .compact => .tag "FlipRelevanceDisplayType::COMPACT"
  | .large => .tag "FlipRelevanceDisplayType::LARGE"
  | .other => .tag "FlipRelevanceDisplayType::other"

structure Relevance (X : Type) where
  id : String
  title : Rich X
  relevant : Rich X
  notRelevant : Rich X
  displayType : Display
  subtitle : V X
  callbacks : List (V X) := []

structure Cover (X : Type) where
  displayType : Option (V X) := none
  primaryText : V X
  primary : V X
  secondary : Option (V X) := none
  secondaryText : Option (V X) := none
  image : Option (V X) := none
  detailText : Option (V X) := none
  dismissInfo : Option (V X) := none
  callbacks : Option (List (V X)) := none
  dismissible : V X
  clientEvent : V X

inductive Injection (X : Type)
  | inline (p : Inline X)
  | relevance (p : Relevance X)
  | full (c : Cover X)
  | half (c : Cover X)

def Inline.v (p : Inline X) : V X := .struct "InlinePrompt"
  [("injection_identifier", optV .str p.id), ("image", optV _root_.id p.image), ("header_text", p.headerText.v), ("body_text", optV Rich.v p.bodyText),
   ("primary_action", optV _root_.id p.primary), ("secondary_action", optV _root_.id p.secondary), ("social_context", optV _root_.id p.socialContext),
   ("prompt_user_facepile", optV _root_.id p.facepile), ("impression_callbacks", optV .list p.callbacks), ("feedback_info", optV _root_.id p.feedback)]

def Relevance.v (p : Relevance X) : V X := .struct "RelevancePrompt"
  [("injection_identifier", .str p.id), ("title", p.title.v), ("is_relevant_button", p.relevant.v), ("not_relevant_button", p.notRelevant.v),
   ("display_type", p.displayType.v), ("subtitle", p.subtitle), ("impression_callbacks", .list p.callbacks)]

def Cover.v (c : Cover X) : V X := .struct "Cover"
  [("display_type", optV id c.displayType), ("primary_text", c.primaryText), ("primary_button_action", c.primary),
   ("secondary_button_action", optV id c.secondary), ("secondary_text", optV id c.secondaryText), ("image", optV id c.image),
   ("detail_text", optV id c.detailText), ("dismiss_info", optV id c.dismissInfo), ("impression_callbacks", optV .list c.callbacks),
   ("dismissible", c.dismissible), ("client_event_info", c.clientEvent)]

def Injection.v : Injection X → V X
  | .inline p => .con "Injection::InlinePrompt" p.v
  | .relevance p => .con "Injection::RelevancePrompt" p.v
  | .full c => .con "Injection::FullCover" c.v
  | .half c => .con "Injection::HalfCover" c.v

/-! ## Functions whose text is not read -/

/-- Instructions other than the entries and covers: all that `navigation` and `new_tweets_pill` can build. -/
inductive Order (X : Type)
  | clearCache (v : V X)
  | navigation (v : V X)
  | alert (v : V X)

def Order.v : Order X → V X
  | .clearCache v => .con "TimelineInstruction::ClearCache" v
  | .navigation v => .con "TimelineInstruction::Navigation" v
  | .alert v => .con "TimelineInstruction::ShowAlert" v

/-- `PostFeedback`. Actions are pairs. -/
structure Feedback (X : Type) where
  info : V X
  actions : List (V X)

def Feedback.v (f : Feedback X) : V X := .struct "PostFeedback" [("feedback_info", f.info), ("actions", .con "map" (.list f.actions))]

structure Outside (X : Type) where
  /-- Whether the program panics if an `i64` sum does not fit. -/
  checks : Bool
  /-- String constants that are only shown. -/
  text : String → String
  /-- Functions that make a value which is only stored in the content of an entry. -/
  content : String → List (V X) → V X
  component : List (V X) → String
  /-- `component`, `element` and the rest of `ad_client_event_info`. -/
  adEvent : List (V X) → V X × V X × V X
  /-- `survey_strings`, by field. -/
  survey : List (V X) → String → String
  feedback : List (V X) → Option (Feedback X)
  android : List (V X) → Bool
  navigation : List (V X) → List (Order X)
  pill : List (V X) → Option (Order X)
  /-- `current_time_to_id` -/
  now : Int
  cursorText : V X → Option String
  injection : V X → Except (V X) (Injection X)

/-- The functions of `Outside.content`. -/
def isContent (f : String) : Bool :=
  f == "post_client_event_info" || f == "tweet_context_from_post" || f == "build_client_event_info" || f == "build_frame_client_event_info" ||
  f == "survey_callback" || f == "video_carousel_item_client_event_info" || f == "video_carousel_module_client_event_info" || f == "header" ||
  f == "lookup" || f == "wtf_item_client_event_info" || f == "wtf_module_client_event_info" || f == "to_callbacks" || f == "rtb_ad_metadata" ||
  f == "likely_to_open_link" || f == "convert_skan_list" || f == "convert_skan_cta" || f == "convert_message_image" || f == "convert_button_action" ||
  f == "convert_rich_text" || f == "convert_social_context" || f == "convert_user_facepile" || f == "convert_callback" ||
  f == "build_inline_prompt_client_event_info" || f == "convert_feedback_info" || f == "build_relevance_confirmation" ||
  f == "convert_relevance_callback" || f == "convert_cover_cta" || f == "convert_image_variant" || f == "convert_dismiss_info" ||
  f == "convert_cover_image_display_type" || f == "convert_client_event_info" || f == "convert_half_cover_display_type" || f == "convert_cover_image"

def isText (p : String) : Bool :=
  p == "COMPONENT_FRAME" || p == "COMPONENT" || p == "ELEMENT" || p == "HEADER_KEY" || p == "GOOGLE_SDK_NATIVE_AD" || p == "EMPTY_LANDING_URL" ||
  p == "DEFAULT_DSP_CREATIVE_ID"

def Outside.reach (O : Outside X) (f : String) (as : List (V X)) : Ans X :=
  if isContent f then .ok (O.content f as)
  else if f = "served_type_component" ∨ f = "client_event::served_type_component" then .ok (.str (O.component as))
  else if f = "ad_client_event_info" then
    .ok (.struct "ClientEventInfo" [("component", (O.adEvent as).1), ("element", (O.adEvent as).2.1), ("rest", (O.adEvent as).2.2)])
  else if f = "survey_strings" then .ok (.struct "SurveyStrings"
    [("title", .str (O.survey as "title")), ("confirmation", .str (O.survey as "confirmation")), ("is_relevant", .str (O.survey as "is_relevant")),
     ("not_relevant", .str (O.survey as "not_relevant")), ("neutral", .str (O.survey as "neutral"))])
  else if f = "feedback::build_dont_like_feedback" ∨ f = "feedback::build_video_carousel_feedback" then .ok (optV Feedback.v (O.feedback as))
  else if f = "ClientPlatform::is_android" then .ok (.bool (O.android as))
  else if f = "navigation::build_navigation_instructions" then .ok (.list ((O.navigation as).map Order.v))
  else if f = "new_tweets_pill::build_new_tweets_pill_instruction" then .ok (optV Order.v (O.pill as))
  else if f = "current_time_to_id" then .ok (.int O.now)
  else if f = "xai_urt_thrift::cursor_to_string" then (match as with | [c] => .ok (optV .str (O.cursorText c)) | _ => .stuck)
  else if f = "xai_prompts_thrift::deserialize_binary" then (match as with
    | [b] => .ok (match O.injection b with | .ok i => .ok i.v | .error e => .err e)
    | _ => .stuck)
  else .stuck

/-- The world of one file: its constants, the functions whose text runs, each in its own world, and the rest. -/
def Outside.file (O : Outside X) (consts : List (String × Rs)) (fns : List (String × Rs × World X)) : World X where
  checks := O.checks
  const p := match lookup p consts with
    | .some c => constant c
    | .none => if isText p then .some (.str (O.text p)) else .none
  call f as := match lookup f fns with
    | .some (r, W) => run W r as
    | .none => O.reach f as

/-! ## Entries -/

def entryV (id : String) (sort : Int) (content : V X) : V X := .struct "TimelineEntry"
  [("entry_id", .str id), ("sort_index", .int sort), ("content", content), ("expiry_time", .none)]

/-- What an entry shows. -/
structure Shown where
  /-- Posts that are not ads, from top to bottom. -/
  tweets : List Int := []
  /-- `all_tweet_ids` -/
  conversation : List Int := []
  /-- The payload of a frame, or of the frame below the last post. -/
  frame : Option String := none
  /-- The encoded cursor. -/
  cursor : Option String := none
  deriving Repr, DecidableEq

def inner (c : String) : V X → Option (V X)
  | .con d v => if c = d then .some v else .none
  | _ => .none

def framePayload : V X → Option String
  | .struct _ ((_, .str p) :: _) => .some p
  | _ => .none

/-- The post of a `TimelineItem`, if it has one that is not an ad. -/
def tweetOf (item : V X) : Option Int :=
  ((fieldOf "content" item).bind (inner "TimelineItemContent::Tweet")).bind fun t =>
    match fieldOf "promoted_metadata" t, fieldOf "id" t with
    | .some .none, .some (.int i) => .some i
    | _, _ => .none

def frameOf (item : V X) : Option String :=
  match (fieldOf "content" item).bind (inner "TimelineItemContent::Tweet") with
  | .some t => (match fieldOf "supplementary_frame" t with | .some (.some f) => framePayload f | _ => .none)
  | .none => ((fieldOf "content" item).bind (inner "TimelineItemContent::Frame")).bind framePayload

def ints : V X → List Int
  | .list vs => vs.filterMap number
  | _ => []

def moduleItems (m : V X) : List (V X) :=
  match fieldOf "items" m with
  | .some (.list vs) => vs.filterMap (fieldOf "item")
  | _ => []

/-- `metadata.conversation_metadata.all_tweet_ids` -/
def conversationOf (m : V X) : List Int :=
  match fieldOf "metadata" m with
  | .some (.some d) => (match fieldOf "conversation_metadata" d with
    | .some (.some c) => (match fieldOf "all_tweet_ids" c with | .some (.some v) => ints v | _ => [])
    | _ => [])
  | _ => []

def showing : V X → Shown
  | .con c v =>
    if c = "TimelineEntryContent::Item" then { tweets := (tweetOf v).toList, frame := frameOf v }
    else if c = "TimelineEntryContent::TimelineModule" then
      { tweets := (moduleItems v).filterMap tweetOf, conversation := conversationOf v, frame := (moduleItems v).getLast?.bind frameOf }
    else match (inner "TimelineOperation::Cursor" v).bind (fieldOf "value") with
      | .some (.str s) => { cursor := .some s }
      | _ => {}
  | _ => {}

/-- `v` is an entry with this ID and sort index that shows `s`. -/
def Makes (r : Ans X) (id : String) (sort : Int) (s : Shown) : Prop := ∃ content, r = .ok (entryV id sort content) ∧ showing content = s

end OutputProof
