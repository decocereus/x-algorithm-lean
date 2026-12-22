import ServerProof.Build

/-! `ScoredPostsQuery::new`, run from its text. -/
namespace ServerProof
open Bridge (Rs)
open ForYou
variable {X K : Type}
namespace Services
variable (S : Services X K)

/-! ## `ScoredPostsQuery::new` -/

/-- The arguments of `ScoredPostsQuery::new`, in order. -/
structure NewArgs (X : Type) where
  userId : Nat
  clientAppId : Int
  countryCode : String
  languageCode : String
  seenIds : List Nat
  servedIds : List Nat
  inNetworkOnly : Bool
  isBottomRequest : Bool
  params : P X
  decider : P X
  userRoles : List String
  mutedKeywords : List String
  followerCount : Option Int
  topicIds : List Int
  excludedTopicIds : List Int
  excludeVideos : Bool
  requestId : Nat
  predictionId : Nat
  ipAddress : String
  userAgent : String
  timeZone : Nat
  deviceNetworkType : Nat
  clientVersion : String
  deviceId : String
  mobileDeviceId : String
  mobileDeviceAdId : String
  subscriptionLevel : Option Nat
  isShadowTraffic : Bool
  isPreview : Bool
  ageInYears : Option Int
  createdAtMsec : Option Int
  pushToHomePostId : Option Nat

def NewArgs.values (a : NewArgs X) : List (V X) :=
  [enc a.userId, enc a.clientAppId, enc a.countryCode, enc a.languageCode, enc a.seenIds, enc a.servedIds, enc a.inNetworkOnly, enc a.isBottomRequest, enc a.params, enc a.decider, enc a.userRoles, enc a.mutedKeywords, enc a.followerCount, enc a.topicIds, enc a.excludedTopicIds, enc a.excludeVideos, enc a.requestId, enc a.predictionId, enc a.ipAddress, enc a.userAgent, enc a.timeZone, enc a.deviceNetworkType, enc a.clientVersion, enc a.deviceId, enc a.mobileDeviceId, enc a.mobileDeviceAdId, enc a.subscriptionLevel, enc a.isShadowTraffic, enc a.isPreview, enc a.ageInYears, enc a.createdAtMsec, enc a.pushToHomePostId]

/-- What `ScoredPostsQuery::new` puts in the fields that have no argument. -/
def emptyHidden : Hidden X where
  bloomFilterEntries := .list []
  crossAccountBloomFilterEntries := .list []
  deviceAccountSeenMs := .none
  deviceAccountsRead := .bool false
  scoringSequence := .none
  columnarScoringSequence := .none
  historyTopics := .none
  statsHistoryTopics := .none
  recentViews := .list []
  recentViewTopics := .list []
  immersiveColumnarScoringSequence := .none
  retrievalSequence := .none
  columnarRetrievalSequence := .none
  followedUserIdsHydrated := .bool false
  cachedPosts := .list []
  hasCachedPosts := .bool false
  rescoreCachedPosts := .bool false
  cachedCriticBlob := .none
  inNetworkReplies := .handle "in_network_replies"
  viewerMinhash := .none
  userDemographics := .none
  ipLocation := .none
  userInferredGender := .none
  userInferredGenderScore := .none
  viewerNsfwConsumption := .none
  understoodLanguages := .none
  followedGrokTopics := .none
  followedStarterPacks := .none
  explicitEngagementSignals := .none
  implicitEngagementSignals := .none
  userInstalledApps := .none
  recentSearchQueries := .none
  servedHistory := .list []
  frameDismissals := .none
  whoToFollowEligible := .bool false
  feedSurveyEligible := .bool false
  videoCarouselEligible := .bool false
  videoCarouselHidden := .bool false
  seenCarouselVideoIds := .list []
  nonPollingTimestamps := .none
  impressedPostIds := .list []
  followingPaginationMeta := .list []
  adDrops := .handle "Arc::default"
  videoCarousel := .list []
  videoCarouselCtrModel := .list []
  servedPostScoreInfos := .list []

/-- The query that `ScoredPostsQuery::new` makes at the time `now`. -/
def NewArgs.query (a : NewArgs X) (now : Int) : Query X where
  userId := a.userId
  clientAppId := a.clientAppId
  countryCode := a.countryCode
  languageCode := a.languageCode
  seenIds := a.seenIds
  servedIds := a.servedIds
  inNetworkOnly := a.inNetworkOnly
  requestType := .forYou
  isBottomRequest := a.isBottomRequest
  isTopRequest := false
  userFeatures := ⟨a.mutedKeywords, .list [], .list [], .list [], .list [], a.followerCount⟩
  userRoles := a.userRoles
  params := a.params
  decider := some a.decider
  requestId := a.requestId
  predictionId := a.predictionId
  requestTimeMs := now
  returnBackboneScores := false
  isDebugRequest := false
  topicIds := a.topicIds
  excludedTopicIds := a.excludedTopicIds
  excludeVideos := a.excludeVideos
  ipAddress := a.ipAddress
  userAgent := a.userAgent
  timeZone := a.timeZone
  timeZoneName := ""
  deviceNetworkType := a.deviceNetworkType
  clientVersion := a.clientVersion
  deviceId := a.deviceId
  mobileDeviceId := a.mobileDeviceId
  mobileDeviceAdId := a.mobileDeviceAdId
  deviceState := {}
  dspClientContext := none
  userAgeInYears := a.ageInYears
  userCreatedAtMsec := a.createdAtMsec
  resurrectionTimeMs := none
  fsRecipientInputs := none
  subscriptionLevel := a.subscriptionLevel
  isShadowTraffic := a.isShadowTraffic
  isUnderTheHoodRequest := false
  underTheHoodSettingEnabled := false
  underTheHoodTraceLimited := false
  isPreview := a.isPreview
  isPolling := false
  cursor := none
  requestContext := ""
  pushToHomePostId := a.pushToHomePostId
  seedCandidatePostIds := []
  hidden := emptyHidden

/-- The fields that `new` writes. -/
def newFields : Rs :=
  match Src.newQuery with
  | .fn _ _ _ (.blk (.cons (.struct _ fs _) .nil)) => fs
  | _ => .nil

def newParams : Rs :=
  match Src.newQuery with
  | .fn _ ps _ _ => ps
  | _ => .nil

/-- The variables of `new`. -/
def NewArgs.env (a : NewArgs X) : Env X := (ServerProof.params newParams a.values).getD []

/-- `current_time_ms()` where the text calls it. -/
theorem reach_now (n : Nat) : S.reach (n + 2) ⟨.unit, "current_time_ms", []⟩ = gives enc S.nowMs :=
  (S.reach_text _ _ _ _ Src.currentTimeMs rfl).trans (S.current_time_source n)

/-- **`ScoredPostsQuery::new`**: every field, from its text. -/
theorem new_source (n : Nat) (a : NewArgs X) :
    run (S.world (n + 2)) Src.newQuery a.values = gives queryV (a.query <$> S.nowMs) := by
  have text : ∃ m r, Src.newQuery = .fn m newParams r
      (.blk (.cons (.struct "Self" newFields .nil) .nil)) := ⟨_, _, rfl⟩
  have before (deep) : inits (S.world (n + 2)) deep (front 30 newFields) a.env = pure ((a.query 0).fields.take 30, a.env) := by computes
  have time (deep) : inits (S.world (n + 2)) deep (front 1 (back 30 newFields)) a.env =
      lift S.nowMs >>= fun t => pure ([("request_time_ms", .int t)], a.env) := by
    show inits _ deep (.cons (.init "request_time_ms" (.call (.var "current_time_ms") .nil)) .nil) a.env = _
    have hidden : (lookup "current_time_ms" a.env).isSome = false := rfl
    runs [hidden, S.reach_now, gives, pureCall]
  have after (deep) : inits (S.world (n + 2)) deep (back 1 (back 30 newFields)) a.env = pure ((a.query 0).fields.drop 31, a.env) := by computes
  have fields (deep) : inits (S.world (n + 2)) deep newFields a.env =
      lift S.nowMs >>= fun t => pure ((a.query t).fields, a.env) := by
    rw [inits_split _ deep 30 _ _ (by decide), before, pure_bind]
    simp only
    rw [inits_split _ deep 1 _ _ (by decide), time]
    simp only [bind_assoc, pure_bind, after]
    rfl
  obtain ⟨m, r, text⟩ := text
  have ps : ServerProof.params newParams a.values = .some a.env := by computes
  have none : mutParams newParams = [] := by computes
  rw [text]
  simp only [run, ps, none]
  simp only [world, base] at fields
  runs [fields, gives, map_eq_pure_bind, queryV]

end Services
end ServerProof
