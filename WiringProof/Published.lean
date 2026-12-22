import WiringProof.Runner

/-!
The six pipelines that X published, read from their text by the kernel.
-/
namespace WiringProof
open RouteProof
open Activation (Component)

/-- `params::X`, for a file that imports the module `params`. -/
def fromParams : List (String × Bridge.Rs) := config.map fun (n, e) => ("params::" ++ n, e)

def forYouText : Text := ⟨"ForYouCandidatePipeline", Src.forYouBuild, Src.forYouImpl, fromParams⟩
def phoenixText : Text := ⟨"PhoenixCandidatePipeline", Src.phoenixBuild, Src.phoenixImpl, fromParams⟩
def rankedFollowingText : Text :=
  ⟨"RankedFollowingCandidatePipeline", Src.rankedFollowingBuild, Src.rankedFollowingImpl, fromParams⟩
def followingText : Text := ⟨"FollowingCandidatePipeline", Src.followingBuild, Src.followingImpl, fromParams⟩
def reverseChronText : Text := ⟨"ReverseChronPostsPipeline", Src.reverseChronBuild, Src.reverseChronImpl,
  [("FOLLOWING_POST_FETCH_SIZE", Src.FOLLOWING_POST_FETCH_SIZE)]⟩
/-- This file defines a `RESULT_SIZE` of its own, which is not the one of `params`. -/
def phoenixScoresText : Text := ⟨"PhoenixScoresPipeline", Src.phoenixScoresBuild, Src.phoenixScoresImpl,
  [("RESULT_SIZE", Src.phoenixScoresSize)]⟩

/-- In the order of `Activation.wiring`. -/
def texts : List Text := [forYouText, phoenixText, rankedFollowingText, followingText, reverseChronText, phoenixScoresText]

wiring_of forYou forYouText
wiring_of phoenix phoenixText
wiring_of rankedFollowing rankedFollowingText
wiring_of following followingText
wiring_of reverseChron reverseChronText
wiring_of phoenixScores phoenixScoresText

def pipelines : List Wiring := [forYou, phoenix, rankedFollowing, following, reverseChron, phoenixScores]

/-- **Each of the six is what its text says.** -/
theorem read_from_text : texts.map wire = pipelines.map some := by
  simp only [texts, pipelines, List.map, forYou.read, phoenix.read, rankedFollowing.read, following.read, reverseChron.read,
    phoenixScores.read]

/-! ## The components, by type -/

/-- The stages, in the order in which `execute_stages` reaches them, under the names of the getters. -/
def Wiring.stages (w : Wiring) : List (String × List Built) := [
  ("query_hydrators", w.query), ("dependent_query_hydrators", w.dependent), ("sources", w.sources),
  ("hydrators", w.hydrators), ("filters", w.filters), ("scorers", w.scorers), ("selector", [w.selector]),
  ("post_selection_hydrators", w.post), ("post_selection_filters", w.postFilters), ("side_effects", w.effects)]

/-- The stages that have a component, with the types. -/
def Wiring.types (w : Wiring) : List (String × List String) :=
  (w.stages.filter (!·.2.isEmpty)).map fun s => (s.1, s.2.map (·.type))

/-- **For You**, the outer pipeline. -/
theorem for_you_lists : forYou.types = [
    ("query_hydrators", ["ServedHistoryQueryHydrator", "PastRequestTimestampsQueryHydrator", "FrameDismissalQueryHydrator",
      "UnderTheHoodSettingQueryHydrator", "AdsUserStateQueryHydrator"]),
    ("dependent_query_hydrators", ["VideoCarouselTapperQueryHydrator"]),
    ("sources", ["ScoredPostsSource", "AdsSource", "WhoToFollowSource", "PromptsSource", "PushToHomeSource",
      "JetfuelFrameSource", "JetfuelDirectFrameSource", "FeedSurveySource"]),
    ("filters", ["OrganicSameAuthorAdFilter", "PushToHomeDedupFilter"]),
    ("selector", ["BlenderSelector"]),
    ("post_selection_filters", ["AdAdjacentServedFilter"]),
    ("side_effects", ["AdsInjectionLoggingSideEffect", "FunnelTraceSideEffect", "ServedAdHistoryCacheSideEffect",
      "PublishSeenIdsToKafkaSideEffect", "ServedCandidatesKafkaSideEffect", "ClientEventsKafkaSideEffect",
      "ServedEventKafkaSideEffect", "VideoCarouselCandidatesKafkaSideEffect", "ResponseStatsSideEffect",
      "UpdatePastRequestTimestampsSideEffect", "UpdateServedHistorySideEffect", "TruncateServedHistorySideEffect",
      "ServedSlateCacheSideEffect", "FrameDismissalSideEffect"])] := by decide +kernel

/-- **Phoenix**, the inner pipeline. -/
theorem phoenix_lists : phoenix.types = [
    ("query_hydrators", ["ScoringSequenceQueryHydrator", "ImmersiveScoringSequenceQueryHydrator",
      "RetrievalSequenceQueryHydrator", "RecentViewsQueryHydrator", "BlockedUserIdsQueryHydrator",
      "MutedUserIdsQueryHydrator", "FollowedUserIdsQueryHydrator", "SubscribedUserIdsQueryHydrator",
      "CachedPostsQueryHydrator", "MutualFollowQueryHydrator", "UnderstoodLanguagesQueryHydrator",
      "UserDemographicsQueryHydrator", "FollowedGrokTopicsQueryHydrator", "FollowedStarterPacksQueryHydrator",
      "UserInstalledAppsQueryHydrator", "VideoCarouselCtrModelQueryHydrator", "RecentSearchQueriesQueryHydrator",
      "ExplicitEngagementSignalsQueryHydrator", "ImplicitEngagementSignalsQueryHydrator",
      "ImpressionBloomFilterQueryHydrator", "CrossAccountSeenQueryHydrator", "IpQueryHydrator",
      "VideoCarouselSeeLessOftenQueryHydrator", "VideoCarouselBackoffQueryHydrator",
      "VideoCarouselBackoffScheduleQueryHydrator", "VideoCarouselSeenQueryHydrator", "UserInferredGenderQueryHydrator",
      "UserNsfwConsumptionQueryHydrator"]),
    ("sources", ["ThunderSource", "PopularPostsSource", "TweetMixerSource", "SimclustersSource", "PhoenixSource",
      "PhoenixTopicsSource", "PhoenixMOESource", "PopularVideoSource", "SidSource", "CachedPostsSource"]),
    ("hydrators", ["QuoteHydrator", "CoreDataCandidateHydrator", "PhoenixReplyAncestorsHydrator",
      "BidirectionalFollowHydrator", "SubscriptionHydrator", "MediaInfoHydrator", "BlockedByHydrator",
      "FilteredTopicsHydrator", "GizmoduckCandidateHydrator", "LanguageCodeHydrator", "EngagementCountsHydrator",
      "AuthorEngagementCountsHydrator", "SemanticIdHydrator", "PostEngagersHydrator", "SoftNsfwLabelHydrator",
      "InNetworkCandidateHydrator"]),
    ("filters", ["DropDuplicatesFilter", "ZeroFavCodivertFilter", "CoreDataHydrationFilter", "NewUserSoftNsfwFilter",
      "NonNsfwConsumerSoftNsfwFilter", "AgeFilter", "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter",
      "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter", "PreviouslySeenPostsFilter",
      "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter", "AuthorSocialgraphFilter",
      "VideoFilter", "TopicIdsFilter", "NewUserMinEngagementFilter", "InventoryHoldoutFilter", "FavHoldoutFilter",
      "FairShareRankingFilter"]),
    ("scorers", ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]),
    ("selector", ["TopKScoreSelector"]),
    ("post_selection_hydrators", ["VFCandidateHydrator", "AdsBrandSafetyVfHydrator", "TweetTypeMetricsHydrator",
      "FollowingRepliedUsersHydrator", "MutualFollowJaccardHydrator", "TopicFeedbackContextHydrator",
      "AiTrendFeedbackContextHydrator", "VideoMediaHydrator", "VideoEmbeddingHydrator", "AncestorVideoHydrator",
      "ImmersiveAuthorEngagementCountsHydrator", "ImmersivePostEngagementCountsHydrator"]),
    ("post_selection_filters", ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter",
      "VideoCarouselFilter"]),
    ("side_effects", ["PhoenixExperimentsSideEffect", "RerankingKafkaSideEffect", "RetrievalCandidatesKafkaSideEffect",
      "RedisPostCandidateCacheSideEffect", "ScoredStatsSideEffect", "ResponseDiversityStatsSideEffect",
      "SerendipityStatsSideEffect", "AuthorServedMetricsSideEffect", "MutualFollowStatsSideEffect", "DebugSideEffect",
      "PhoenixRequestCacheSideEffect", "TeacherScoreSideEffect", "RecordDeviceAccountSideEffect"])] := by decide +kernel

/-- **The generated table is right.** `Activation.wiring` was written by a program outside Lean. For all six
pipelines, every component of the text has an entry there, and stage by stage the entries are those of the table, in
its order, with the text of `enable`. So the theorems about that table are about the wired pipelines. -/
theorem table_is_text : pipelines.map (fun w => (w.name, (w.stages.filter (!·.2.isEmpty)).map fun s => (s.1, s.2.map condition))) =
    Activation.wiring.map fun p => (p.1, p.2.map fun s => (s.1, s.2.map some)) := by decide +kernel

/-! ## The limits and hooks -/

/-- **How many candidates each pipeline returns at most.** The two that share the name `RESULT_SIZE` differ. -/
theorem limits : pipelines.map (fun w => (w.name, w.size)) = [
    ("ForYouCandidatePipeline", 48), ("PhoenixCandidatePipeline", 35), ("RankedFollowingCandidatePipeline", 38),
    ("FollowingCandidatePipeline", 112), ("ReverseChronPostsPipeline", 101), ("PhoenixScoresPipeline", 2800)] := by
  decide +kernel

/-- Only Phoenix drops the copy of the retrieved candidates, unless the request is a debug request. -/
theorem retained : pipelines.map (·.retain) = [.always, .field "is_debug_request", .always, .always, .always, .always] := by
  decide +kernel

/-- **Only Phoenix spawns its hydrators**, and what it spawns is the list that `hydrators()` returns. So
`RunnerProof.Team`, which knows only that one list, loses nothing. -/
theorem spawned_lists : pipelines.map (·.spawned) = [none, some phoenix.hydrators, none, none, none, none] := by
  decide +kernel

/-- The methods that each `impl` has besides those that the trait requires. All others are the defaults. None has
`finalize` or `result_size_for`. -/
theorem overrides : texts.map (fun t => match t.impl with
      | .struct _ fs _ => (fnNames fs).filter fun f => (fnNames defaults).contains f
      | _ => ["?"]) =
    [["dependent_query_hydrators"], ["spawned_hydrators", "retain_retrieved_candidates"], [], [], [], []] := by decide +kernel

/-! ## What is built and not used -/

/-- The variables that occur in an expression. -/
def mentions (e : Bridge.Rs) : List String := Bridge.gather (fun | .var x => [x] | _ => []) e

/-- The `let`s and arguments of a constructor that nothing after them mentions. -/
def idle : Bridge.Rs → List String
  | .fn _ ps _ (.blk b) => (Bridge.patVars ps).filter (fun x => !(mentions b).contains x) ++ go b
  | _ => ["?"]
where
  go : Bridge.Rs → List String
    | .cons (.letS (.var x) _ _ _) r => (if (mentions r).contains x then [] else [x]) ++ go r
    | _ => []

/-- **One component is built and never wired.** `build_with_clients` of Phoenix makes an `ImpressedPostsQueryHydrator`
and calls it `_impressed_posts_hydrator`. It is in no list, so it never runs. Everything else that a constructor
makes or receives is used. -/
theorem built_and_unused : texts.map (fun t => idle t.build) = [[], ["_impressed_posts_hydrator"], [], [], [], []] := by
  decide +kernel

/-- **The getters pass on every field.** Each field of a finished pipeline is what the getter of the same name
returns. So no component is stored and then left out. -/
theorem fields_returned : texts.all (fun t => match t.impl, construct t.name t.build with
      | .struct _ own _, some (.made n h fs) => (fs.list.getD []).all fun
        | .named f v => get own (.made n h fs) 2 f == some v
        | _ => false
      | _, _ => false) = true := by decide +kernel

/-! ## At the published defaults -/

/-- What is known of a query if every switch has its published default. -/
def defaultsKnown : Ask → Activation.Abs
  | .switch p => match Activation.published p with
    | some v => .one v
    | none => .top
  | _ => .top

/-- Every switch of every query has its published default. Nothing is said about the fields. -/
def Works.AtDefaults {Q C : Type} (W : Works Q C) : Prop := ∀ q p v, Activation.published p = some v → (W.store q).switch p = v

theorem defaults_decide : components.all (fun c => match c.state with
    | .on => decided defaultsKnown c == some true
    | .off => decided defaultsKnown c == some false
    | _ => true) = true := by decide +kernel

theorem condition_mem {k : Built} {c : Component} (h : condition k = some c) : c ∈ components :=
  List.mem_of_find?_eq_some h

/-- At the defaults the components that `Activation` calls `on` or `off` are so, on every query, whatever its fields
are and whatever else `enable` reads. -/
theorem at_defaults {Q C : Type} {W : Works Q C} (d : W.AtDefaults) {k : Built} {c : Component} (h : condition k = some c) (q : Q) :
    (c.state = .on → W.on k q = true) ∧ (c.state = .off → W.on k q = false) := by
  have m := List.all_eq_true.mp defaults_decide c (condition_mem h)
  have has : (W.store q).Has (W.other k q) defaultsKnown := by
    refine ⟨fun _ => trivial, fun p => ?_, fun _ => trivial⟩
    show Activation.Abs.has (match Activation.published p with | some v => .one v | none => .top) _
    cases e : Activation.published p with
    | none => trivial
    | some v => exact d q p v e
  constructor <;> intro s <;> rw [s] at m <;> exact W.on_text k c q _ h (decided_sound (by simpa using m) has)

/-! ## `on_text` says something -/

/-- What an oracle answers that says `b` to everything. -/
def allSame (b : Bool) : Store := ⟨fun _ => .ofBool b, fun _ => .ofBool b⟩

/-- On these two queries the text of every `enable` gives a Boolean, so `on` is not free there. -/
theorem conditions_decided : ([true, false].all fun b => components.all fun c =>
    ((allSame b).enabled (fun _ => .ofBool b) c).isSome) = true := by decide +kernel

end WiringProof
