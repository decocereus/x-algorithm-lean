import ServerProof.Semantics
import ServerProof.Source

/-!
The outside of the request path: typed values and the services that answer its calls.

The query, the request, the profile and the response items are Lean structures. `enc` writes them as the values that
the text works on. `asQuery` and `asItem` read them back, and `asQuery_enc` and `asItem_enc` say that nothing is lost.
Requests and profiles have the types of `Entry.lean`, so results about the text can be compared with that model.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou

/-! ## Typed values -/

/-- A Lean type and how its values look in the evaluator. -/
class Rep (X α : Type) where
  enc : α → V X
  dec : V X → Option α
  dec_enc : ∀ a, dec (enc a) = .some a

export Rep (enc dec dec_enc)
attribute [simp] dec_enc

/-- A value that only unpublished code can read. -/
structure P (X : Type) where
  x : X

section
variable {X α : Type}

instance : Rep X Nat := ⟨.nat, fun | .nat n => .some n | _ => .none, fun _ => rfl⟩
instance : Rep X Int := ⟨.int, fun | .int n => .some n | _ => .none, fun _ => rfl⟩
instance : Rep X Bool := ⟨.bool, fun | .bool n => .some n | _ => .none, fun _ => rfl⟩
instance : Rep X String := ⟨.str, fun | .str n => .some n | _ => .none, fun _ => rfl⟩
instance : Rep X (P X) := ⟨fun p => .ext p.x, fun | .ext x => .some ⟨x⟩ | _ => .none, fun _ => rfl⟩
instance : Rep X (V X) := ⟨id, .some, fun _ => rfl⟩

instance [Rep X α] : Rep X (Option α) where
  enc | .some a => .some (enc a) | .none => .none
  dec | .some v => (dec v).map .some | .none => .some .none | _ => .none
  dec_enc a := by cases a <;> simp

theorem mapM_enc [Rep X α] (as : List α) : (as.map (enc (X := X))).mapM dec = .some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

instance [Rep X α] : Rep X (List α) where
  enc as := .list (as.map enc)
  dec | .list vs => vs.mapM dec | _ => .none
  dec_enc as := mapM_enc as

/-- An entry of a map. The order of the list is the order in which Rust iterates. -/
instance : Rep X (String × String) :=
  ⟨fun p => .tup [.str p.1, .str p.2], fun | .tup [.str a, .str b] => .some (a, b) | _ => .none, fun _ => rfl⟩

def typeTag : Entry.RequestType → String
  | .forYou => "RequestType::ForYou"
  | .rankedFollowing => "RequestType::RankedFollowing"
  | .following => "RequestType::Following"
  | .scoredPosts => "RequestType::ScoredPosts"
  | .phoenixScores => "RequestType::PhoenixScores"

instance : Rep X Entry.RequestType where
  enc t := .tag (typeTag t)
  dec
    | .tag s => if s = "RequestType::ForYou" then .some .forYou
      else if s = "RequestType::RankedFollowing" then .some .rankedFollowing
      else if s = "RequestType::Following" then .some .following
      else if s = "RequestType::ScoredPosts" then .some .scoredPosts
      else if s = "RequestType::PhoenixScores" then .some .phoenixScores else .none
    | _ => .none
  dec_enc t := by cases t <;> rfl

/-- Read the next field, which must be `f`. -/
def pop [Rep X α] (f : String) : List (String × V X) → Option (α × List (String × V X))
  | (g, v) :: r => if g = f then (dec v).map (·, r) else .none
  | [] => .none

@[simp] theorem pop_enc [Rep X α] (f : String) (a : α) (r : List (String × V X)) :
    pop f ((f, enc a) :: r) = .some (a, r) := by simp [pop]

/-- A field that holds any value. -/
@[simp] theorem pop_any (f : String) (v : V X) (r : List (String × V X)) :
    pop f ((f, v) :: r) = .some (v, r) := by simp [pop, dec]

instance : Rep X Entry.DeviceState where
  enc d := .struct "DeviceState"
    [("battery_level", enc d.batteryLevel), ("is_charging", enc d.isCharging), ("brightness_level", enc d.brightnessLevel),
     ("video_muted", enc d.videoMuted), ("volume_level", enc d.volumeLevel), ("audio_route", enc d.audioRoute),
     ("curr_session_time", enc d.currSessionTime), ("curr_session_depth", enc d.currSessionDepth),
     ("prev_session_gap", enc d.prevSessionGap)]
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
      let (i, _) ← pop "prev_session_gap" fs
      return ⟨a, b, c, d, e, f, g, h, i⟩
    | _ => .none
  dec_enc d := by simp

/-- `FsRecipientInputs`, what the feature switches are asked with. -/
instance : Rep X Entry.SwitchInputs where
  enc i := .struct "FsRecipientInputs"
    [("user_id", enc i.userId), ("country_code", enc i.countryCode), ("language_code", enc i.languageCode),
     ("client_app_id", enc i.clientAppId), ("client_version", enc i.clientVersion), ("user_roles", enc i.userRoles),
     ("datacenter", enc i.datacenter), ("has_phone_number", enc i.hasPhoneNumber),
     ("subscription_level", enc i.subscriptionLevel), ("follower_count", enc i.followerCount),
     ("resurrection_time_ms", enc i.resurrectionTimeMs), ("product", enc i.product), ("now_ms", enc i.nowMs),
     ("fs_overrides", enc i.overrides)]
  dec
    | .struct _ fs => do
      let (a, fs) ← pop "user_id" fs
      let (b, fs) ← pop "country_code" fs
      let (c, fs) ← pop "language_code" fs
      let (d, fs) ← pop "client_app_id" fs
      let (e, fs) ← pop "client_version" fs
      let (f, fs) ← pop "user_roles" fs
      let (g, fs) ← pop "datacenter" fs
      let (h, fs) ← pop "has_phone_number" fs
      let (i, fs) ← pop "subscription_level" fs
      let (j, fs) ← pop "follower_count" fs
      let (k, fs) ← pop "resurrection_time_ms" fs
      let (l, fs) ← pop "product" fs
      let (m, fs) ← pop "now_ms" fs
      let (n, _) ← pop "fs_overrides" fs
      return ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
    | _ => .none
  dec_enc i := by simp

/-- `UserFeatures`. Only two fields are known when the query is built. -/
structure UserFeatures (X : Type) where
  mutedKeywords : List String
  blockedUserIds : V X
  mutedUserIds : V X
  followedUserIds : V X
  subscribedUserIds : V X
  followerCount : Option Int

instance : Rep X (UserFeatures X) where
  enc u := .struct "UserFeatures"
    [("muted_keywords", enc u.mutedKeywords), ("blocked_user_ids", u.blockedUserIds), ("muted_user_ids", u.mutedUserIds),
     ("followed_user_ids", u.followedUserIds), ("subscribed_user_ids", u.subscribedUserIds),
     ("follower_count", enc u.followerCount)]
  dec
    | .struct _ fs => do
      let (a, fs) ← pop "muted_keywords" fs
      let (b, fs) ← pop "blocked_user_ids" fs
      let (c, fs) ← pop "muted_user_ids" fs
      let (d, fs) ← pop "followed_user_ids" fs
      let (e, fs) ← pop "subscribed_user_ids" fs
      let (f, _) ← pop "follower_count" fs
      return ⟨a, b, c, d, e, f⟩
    | _ => .none
  dec_enc u := by simp

/-- `CursorType` is a newtype with constants. The text compares it with two of them. -/
def cursorTag : Entry.CursorType → String
  | .top => "CursorType::TOP" | .bottom => "CursorType::BOTTOM" | .gap => "CursorType::GAP" | .other => "CursorType::other"

instance : Rep X Entry.CursorType where
  enc t := .tag (cursorTag t)
  dec
    | .tag s => if s = "CursorType::TOP" then .some .top else if s = "CursorType::BOTTOM" then .some .bottom
      else if s = "CursorType::GAP" then .some .gap else if s = "CursorType::other" then .some .other else .none
    | _ => .none
  dec_enc t := by cases t <;> rfl

instance : Rep X Entry.Cursor where
  enc c := .struct "UrtOrderedCursor"
    [("initial_sort_index", enc c.initialSortIndex), ("id", enc c.id), ("cursor_type", enc c.cursorType),
     ("gap_boundary_id", enc c.gapBoundaryId)]
  dec
    | .struct _ fs => do
      let (a, fs) ← pop "initial_sort_index" fs
      let (b, fs) ← pop "id" fs
      let (c, fs) ← pop "cursor_type" fs
      let (d, _) ← pop "gap_boundary_id" fs
      return ⟨a, b, c, d⟩
    | _ => .none
  dec_enc c := by simp

end

/-! ## The query -/

/-- The fields of `ScoredPostsQuery` that the entry code leaves at an empty value and never reads. Hydrators fill them. -/
structure Hidden (X : Type) where
  bloomFilterEntries : V X
  crossAccountBloomFilterEntries : V X
  deviceAccountSeenMs : V X
  deviceAccountsRead : V X
  scoringSequence : V X
  columnarScoringSequence : V X
  historyTopics : V X
  statsHistoryTopics : V X
  recentViews : V X
  recentViewTopics : V X
  immersiveColumnarScoringSequence : V X
  retrievalSequence : V X
  columnarRetrievalSequence : V X
  followedUserIdsHydrated : V X
  cachedPosts : V X
  hasCachedPosts : V X
  rescoreCachedPosts : V X
  cachedCriticBlob : V X
  inNetworkReplies : V X
  viewerMinhash : V X
  userDemographics : V X
  ipLocation : V X
  userInferredGender : V X
  userInferredGenderScore : V X
  viewerNsfwConsumption : V X
  understoodLanguages : V X
  followedGrokTopics : V X
  followedStarterPacks : V X
  explicitEngagementSignals : V X
  implicitEngagementSignals : V X
  userInstalledApps : V X
  recentSearchQueries : V X
  servedHistory : V X
  frameDismissals : V X
  whoToFollowEligible : V X
  feedSurveyEligible : V X
  videoCarouselEligible : V X
  videoCarouselHidden : V X
  seenCarouselVideoIds : V X
  nonPollingTimestamps : V X
  impressedPostIds : V X
  followingPaginationMeta : V X
  adDrops : V X
  videoCarousel : V X
  videoCarouselCtrModel : V X
  servedPostScoreInfos : V X

/-- `ScoredPostsQuery`, with every field. The fields in `Hidden` hold any value. -/
structure Query (X : Type) where
  userId : Nat
  clientAppId : Int
  countryCode : String
  languageCode : String
  seenIds : List Nat
  servedIds : List Nat
  inNetworkOnly : Bool
  requestType : Entry.RequestType
  isBottomRequest : Bool
  isTopRequest : Bool
  userFeatures : UserFeatures X
  userRoles : List String
  params : P X
  decider : Option (P X)
  requestId : Nat
  predictionId : Nat
  requestTimeMs : Int
  returnBackboneScores : Bool
  isDebugRequest : Bool
  topicIds : List Int
  excludedTopicIds : List Int
  excludeVideos : Bool
  ipAddress : String
  userAgent : String
  timeZone : Nat
  timeZoneName : String
  deviceNetworkType : Nat
  clientVersion : String
  deviceId : String
  mobileDeviceId : String
  mobileDeviceAdId : String
  deviceState : Entry.DeviceState
  dspClientContext : Option Nat
  userAgeInYears : Option Int
  userCreatedAtMsec : Option Int
  resurrectionTimeMs : Option Int
  fsRecipientInputs : Option Entry.SwitchInputs
  subscriptionLevel : Option Nat
  isShadowTraffic : Bool
  isUnderTheHoodRequest : Bool
  underTheHoodSettingEnabled : Bool
  underTheHoodTraceLimited : Bool
  isPreview : Bool
  isPolling : Bool
  cursor : Option Entry.Cursor
  requestContext : String
  pushToHomePostId : Option Nat
  seedCandidatePostIds : List Nat
  hidden : Hidden X

/-- The fields in the order of the Rust declaration. -/
def Query.fields {X : Type} (q : Query X) : List (String × V X) :=
  [("user_id", enc q.userId),
   ("client_app_id", enc q.clientAppId),
   ("country_code", enc q.countryCode),
   ("language_code", enc q.languageCode),
   ("seen_ids", enc q.seenIds),
   ("served_ids", enc q.servedIds),
   ("in_network_only", enc q.inNetworkOnly),
   ("request_type", enc q.requestType),
   ("is_bottom_request", enc q.isBottomRequest),
   ("is_top_request", enc q.isTopRequest),
   ("bloom_filter_entries", q.hidden.bloomFilterEntries),
   ("cross_account_bloom_filter_entries", q.hidden.crossAccountBloomFilterEntries),
   ("device_account_seen_ms", q.hidden.deviceAccountSeenMs),
   ("device_accounts_read", q.hidden.deviceAccountsRead),
   ("scoring_sequence", q.hidden.scoringSequence),
   ("columnar_scoring_sequence", q.hidden.columnarScoringSequence),
   ("history_topics", q.hidden.historyTopics),
   ("stats_history_topics", q.hidden.statsHistoryTopics),
   ("recent_views", q.hidden.recentViews),
   ("recent_view_topics", q.hidden.recentViewTopics),
   ("immersive_columnar_scoring_sequence", q.hidden.immersiveColumnarScoringSequence),
   ("retrieval_sequence", q.hidden.retrievalSequence),
   ("columnar_retrieval_sequence", q.hidden.columnarRetrievalSequence),
   ("user_features", enc q.userFeatures),
   ("followed_user_ids_hydrated", q.hidden.followedUserIdsHydrated),
   ("user_roles", enc q.userRoles),
   ("params", enc q.params),
   ("decider", enc q.decider),
   ("request_id", enc q.requestId),
   ("prediction_id", enc q.predictionId),
   ("request_time_ms", enc q.requestTimeMs),
   ("cached_posts", q.hidden.cachedPosts),
   ("has_cached_posts", q.hidden.hasCachedPosts),
   ("rescore_cached_posts", q.hidden.rescoreCachedPosts),
   ("cached_critic_blob", q.hidden.cachedCriticBlob),
   ("return_backbone_scores", enc q.returnBackboneScores),
   ("is_debug_request", enc q.isDebugRequest),
   ("topic_ids", enc q.topicIds),
   ("excluded_topic_ids", enc q.excludedTopicIds),
   ("exclude_videos", enc q.excludeVideos),
   ("in_network_replies", q.hidden.inNetworkReplies),
   ("viewer_minhash", q.hidden.viewerMinhash),
   ("ip_address", enc q.ipAddress),
   ("user_agent", enc q.userAgent),
   ("time_zone", enc q.timeZone),
   ("time_zone_name", enc q.timeZoneName),
   ("device_network_type", enc q.deviceNetworkType),
   ("client_version", enc q.clientVersion),
   ("device_id", enc q.deviceId),
   ("mobile_device_id", enc q.mobileDeviceId),
   ("mobile_device_ad_id", enc q.mobileDeviceAdId),
   ("device_state", enc q.deviceState),
   ("dsp_client_context", enc q.dspClientContext),
   ("user_demographics", q.hidden.userDemographics),
   ("ip_location", q.hidden.ipLocation),
   ("user_age_in_years", enc q.userAgeInYears),
   ("user_created_at_msec", enc q.userCreatedAtMsec),
   ("resurrection_time_ms", enc q.resurrectionTimeMs),
   ("fs_recipient_inputs", enc q.fsRecipientInputs),
   ("user_inferred_gender", q.hidden.userInferredGender),
   ("user_inferred_gender_score", q.hidden.userInferredGenderScore),
   ("viewer_nsfw_consumption", q.hidden.viewerNsfwConsumption),
   ("understood_languages", q.hidden.understoodLanguages),
   ("followed_grok_topics", q.hidden.followedGrokTopics),
   ("followed_starter_packs", q.hidden.followedStarterPacks),
   ("explicit_engagement_signals", q.hidden.explicitEngagementSignals),
   ("implicit_engagement_signals", q.hidden.implicitEngagementSignals),
   ("user_installed_apps", q.hidden.userInstalledApps),
   ("recent_search_queries", q.hidden.recentSearchQueries),
   ("subscription_level", enc q.subscriptionLevel),
   ("is_shadow_traffic", enc q.isShadowTraffic),
   ("is_under_the_hood_request", enc q.isUnderTheHoodRequest),
   ("under_the_hood_setting_enabled", enc q.underTheHoodSettingEnabled),
   ("under_the_hood_trace_limited", enc q.underTheHoodTraceLimited),
   ("is_preview", enc q.isPreview),
   ("is_polling", enc q.isPolling),
   ("cursor", enc q.cursor),
   ("request_context", enc q.requestContext),
   ("served_history", q.hidden.servedHistory),
   ("frame_dismissals", q.hidden.frameDismissals),
   ("who_to_follow_eligible", q.hidden.whoToFollowEligible),
   ("feed_survey_eligible", q.hidden.feedSurveyEligible),
   ("video_carousel_eligible", q.hidden.videoCarouselEligible),
   ("video_carousel_hidden", q.hidden.videoCarouselHidden),
   ("seen_carousel_video_ids", q.hidden.seenCarouselVideoIds),
   ("non_polling_timestamps", q.hidden.nonPollingTimestamps),
   ("impressed_post_ids", q.hidden.impressedPostIds),
   ("push_to_home_post_id", enc q.pushToHomePostId),
   ("seed_candidate_post_ids", enc q.seedCandidatePostIds),
   ("following_pagination_meta", q.hidden.followingPaginationMeta),
   ("ad_drops", q.hidden.adDrops),
   ("video_carousel", q.hidden.videoCarousel),
   ("video_carousel_ctr_model", q.hidden.videoCarouselCtrModel),
   ("served_post_score_infos", q.hidden.servedPostScoreInfos)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Read a query back. Every field must be there, in order. -/
def asQuery {X : Type} : V X → Option (Query X)
  | .struct n fs => if n = "ScoredPostsQuery" then do
      let (userId, fs) ← pop "user_id" fs
      let (clientAppId, fs) ← pop "client_app_id" fs
      let (countryCode, fs) ← pop "country_code" fs
      let (languageCode, fs) ← pop "language_code" fs
      let (seenIds, fs) ← pop "seen_ids" fs
      let (servedIds, fs) ← pop "served_ids" fs
      let (inNetworkOnly, fs) ← pop "in_network_only" fs
      let (requestType, fs) ← pop "request_type" fs
      let (isBottomRequest, fs) ← pop "is_bottom_request" fs
      let (isTopRequest, fs) ← pop "is_top_request" fs
      let (bloomFilterEntries, fs) ← pop "bloom_filter_entries" fs
      let (crossAccountBloomFilterEntries, fs) ← pop "cross_account_bloom_filter_entries" fs
      let (deviceAccountSeenMs, fs) ← pop "device_account_seen_ms" fs
      let (deviceAccountsRead, fs) ← pop "device_accounts_read" fs
      let (scoringSequence, fs) ← pop "scoring_sequence" fs
      let (columnarScoringSequence, fs) ← pop "columnar_scoring_sequence" fs
      let (historyTopics, fs) ← pop "history_topics" fs
      let (statsHistoryTopics, fs) ← pop "stats_history_topics" fs
      let (recentViews, fs) ← pop "recent_views" fs
      let (recentViewTopics, fs) ← pop "recent_view_topics" fs
      let (immersiveColumnarScoringSequence, fs) ← pop "immersive_columnar_scoring_sequence" fs
      let (retrievalSequence, fs) ← pop "retrieval_sequence" fs
      let (columnarRetrievalSequence, fs) ← pop "columnar_retrieval_sequence" fs
      let (userFeatures, fs) ← pop "user_features" fs
      let (followedUserIdsHydrated, fs) ← pop "followed_user_ids_hydrated" fs
      let (userRoles, fs) ← pop "user_roles" fs
      let (params, fs) ← pop "params" fs
      let (decider, fs) ← pop "decider" fs
      let (requestId, fs) ← pop "request_id" fs
      let (predictionId, fs) ← pop "prediction_id" fs
      let (requestTimeMs, fs) ← pop "request_time_ms" fs
      let (cachedPosts, fs) ← pop "cached_posts" fs
      let (hasCachedPosts, fs) ← pop "has_cached_posts" fs
      let (rescoreCachedPosts, fs) ← pop "rescore_cached_posts" fs
      let (cachedCriticBlob, fs) ← pop "cached_critic_blob" fs
      let (returnBackboneScores, fs) ← pop "return_backbone_scores" fs
      let (isDebugRequest, fs) ← pop "is_debug_request" fs
      let (topicIds, fs) ← pop "topic_ids" fs
      let (excludedTopicIds, fs) ← pop "excluded_topic_ids" fs
      let (excludeVideos, fs) ← pop "exclude_videos" fs
      let (inNetworkReplies, fs) ← pop "in_network_replies" fs
      let (viewerMinhash, fs) ← pop "viewer_minhash" fs
      let (ipAddress, fs) ← pop "ip_address" fs
      let (userAgent, fs) ← pop "user_agent" fs
      let (timeZone, fs) ← pop "time_zone" fs
      let (timeZoneName, fs) ← pop "time_zone_name" fs
      let (deviceNetworkType, fs) ← pop "device_network_type" fs
      let (clientVersion, fs) ← pop "client_version" fs
      let (deviceId, fs) ← pop "device_id" fs
      let (mobileDeviceId, fs) ← pop "mobile_device_id" fs
      let (mobileDeviceAdId, fs) ← pop "mobile_device_ad_id" fs
      let (deviceState, fs) ← pop "device_state" fs
      let (dspClientContext, fs) ← pop "dsp_client_context" fs
      let (userDemographics, fs) ← pop "user_demographics" fs
      let (ipLocation, fs) ← pop "ip_location" fs
      let (userAgeInYears, fs) ← pop "user_age_in_years" fs
      let (userCreatedAtMsec, fs) ← pop "user_created_at_msec" fs
      let (resurrectionTimeMs, fs) ← pop "resurrection_time_ms" fs
      let (fsRecipientInputs, fs) ← pop "fs_recipient_inputs" fs
      let (userInferredGender, fs) ← pop "user_inferred_gender" fs
      let (userInferredGenderScore, fs) ← pop "user_inferred_gender_score" fs
      let (viewerNsfwConsumption, fs) ← pop "viewer_nsfw_consumption" fs
      let (understoodLanguages, fs) ← pop "understood_languages" fs
      let (followedGrokTopics, fs) ← pop "followed_grok_topics" fs
      let (followedStarterPacks, fs) ← pop "followed_starter_packs" fs
      let (explicitEngagementSignals, fs) ← pop "explicit_engagement_signals" fs
      let (implicitEngagementSignals, fs) ← pop "implicit_engagement_signals" fs
      let (userInstalledApps, fs) ← pop "user_installed_apps" fs
      let (recentSearchQueries, fs) ← pop "recent_search_queries" fs
      let (subscriptionLevel, fs) ← pop "subscription_level" fs
      let (isShadowTraffic, fs) ← pop "is_shadow_traffic" fs
      let (isUnderTheHoodRequest, fs) ← pop "is_under_the_hood_request" fs
      let (underTheHoodSettingEnabled, fs) ← pop "under_the_hood_setting_enabled" fs
      let (underTheHoodTraceLimited, fs) ← pop "under_the_hood_trace_limited" fs
      let (isPreview, fs) ← pop "is_preview" fs
      let (isPolling, fs) ← pop "is_polling" fs
      let (cursor, fs) ← pop "cursor" fs
      let (requestContext, fs) ← pop "request_context" fs
      let (servedHistory, fs) ← pop "served_history" fs
      let (frameDismissals, fs) ← pop "frame_dismissals" fs
      let (whoToFollowEligible, fs) ← pop "who_to_follow_eligible" fs
      let (feedSurveyEligible, fs) ← pop "feed_survey_eligible" fs
      let (videoCarouselEligible, fs) ← pop "video_carousel_eligible" fs
      let (videoCarouselHidden, fs) ← pop "video_carousel_hidden" fs
      let (seenCarouselVideoIds, fs) ← pop "seen_carousel_video_ids" fs
      let (nonPollingTimestamps, fs) ← pop "non_polling_timestamps" fs
      let (impressedPostIds, fs) ← pop "impressed_post_ids" fs
      let (pushToHomePostId, fs) ← pop "push_to_home_post_id" fs
      let (seedCandidatePostIds, fs) ← pop "seed_candidate_post_ids" fs
      let (followingPaginationMeta, fs) ← pop "following_pagination_meta" fs
      let (adDrops, fs) ← pop "ad_drops" fs
      let (videoCarousel, fs) ← pop "video_carousel" fs
      let (videoCarouselCtrModel, fs) ← pop "video_carousel_ctr_model" fs
      let (servedPostScoreInfos, fs) ← pop "served_post_score_infos" fs
      match fs with
      | [] => return { userId, clientAppId, countryCode, languageCode, seenIds, servedIds, inNetworkOnly, requestType, isBottomRequest, isTopRequest, userFeatures, userRoles, params, decider, requestId, predictionId, requestTimeMs, returnBackboneScores, isDebugRequest, topicIds, excludedTopicIds, excludeVideos, ipAddress, userAgent, timeZone, timeZoneName, deviceNetworkType, clientVersion, deviceId, mobileDeviceId, mobileDeviceAdId, deviceState, dspClientContext, userAgeInYears, userCreatedAtMsec, resurrectionTimeMs, fsRecipientInputs, subscriptionLevel, isShadowTraffic, isUnderTheHoodRequest, underTheHoodSettingEnabled, underTheHoodTraceLimited, isPreview, isPolling, cursor, requestContext, pushToHomePostId, seedCandidatePostIds, hidden := { bloomFilterEntries, crossAccountBloomFilterEntries, deviceAccountSeenMs, deviceAccountsRead, scoringSequence, columnarScoringSequence, historyTopics, statsHistoryTopics, recentViews, recentViewTopics, immersiveColumnarScoringSequence, retrievalSequence, columnarRetrievalSequence, followedUserIdsHydrated, cachedPosts, hasCachedPosts, rescoreCachedPosts, cachedCriticBlob, inNetworkReplies, viewerMinhash, userDemographics, ipLocation, userInferredGender, userInferredGenderScore, viewerNsfwConsumption, understoodLanguages, followedGrokTopics, followedStarterPacks, explicitEngagementSignals, implicitEngagementSignals, userInstalledApps, recentSearchQueries, servedHistory, frameDismissals, whoToFollowEligible, feedSurveyEligible, videoCarouselEligible, videoCarouselHidden, seenCarouselVideoIds, nonPollingTimestamps, impressedPostIds, followingPaginationMeta, adDrops, videoCarousel, videoCarouselCtrModel, servedPostScoreInfos } }
      | _ => .none
    else .none
  | _ => .none

/-- The query as the text sees it. -/
def queryV {X : Type} (q : Query X) : V X := .struct "ScoredPostsQuery" q.fields

theorem popped {X α β : Type} [Rep X α] {f : String} {a : α} {r : List (String × V X)}
    {g : α × List (String × V X) → Option β} {b : β} (k : g (a, r) = .some b) :
    (pop f ((f, enc a) :: r) >>= g) = .some b := by rw [pop_enc]; exact k

theorem popped_any {X β : Type} {f : String} {v : V X} {r : List (String × V X)}
    {g : V X × List (String × V X) → Option β} {b : β} (k : g (v, r) = .some b) :
    (pop f ((f, v) :: r) >>= g) = .some b := by rw [pop_any]; exact k

set_option maxRecDepth 8000 in
/-- The text can read back every query. -/
theorem asQuery_enc {X : Type} (q : Query X) : asQuery (queryV q) = .some q := by
  unfold asQuery queryV Query.fields
  dsimp only
  rw [ite_eq_left rfl]
  repeat first | refine popped ?_ | refine popped_any ?_
  rfl

end ServerProof
