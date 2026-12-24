import WiringProof.Published
import OuterFilters
import LateSelection
import FilterMissingProof.Lookup
import FilterMissingProof.Seen
import FilterMissingProof.Holdout
import FilterMissingProof.Retweets
import FilterMissingProof.Muted
import FilterMissingProof.Engagement
import FilterMissingProof.Defaults

/-!
# Every filter of the six pipelines, and what is proven about its missing data

The kernel reads the filters of the six published pipelines from the text of their constructors (`WiringProof`). `wired_entries` lists all 42 places. `facts` has one line for
each of the 35 types, and `every_filter_has_one_line` says that no wired filter is without a line and no line is without a wired filter.

**What is not checked.** Lean checks that each theorem named in `facts` exists. It does not check that the theorem says what the line says, or that `status` is right. That is for
a reader. So the counts are counts of these lines, and not a proof that this many filters are covered.
-/
namespace FilterMissing
open WiringProof (pipelines)

inductive Status where
  /-- The text of `filter` is run for all posts, under the conditions of the theorem, and a theorem says what a missing field does. -/
  | stated
  /-- The text of `filter` is run for all posts, and no field that can be missing decides who is kept. -/
  | nothingMissing
  /-- The text of `filter` is run, but no theorem says apart what a missing field does. -/
  | ran
  /-- Only helpers are run. -/
  | parts
  /-- Nothing is proven from the text about which posts are kept. -/
  | unproven
deriving DecidableEq, Repr

structure Fact where
  type : String
  status : Status
  /-- What a missing field does, in words. For `parts` and `unproven` this is by reading. -/
  missing : String
  theorems : List Lean.Name

def facts : List Fact := [
  -- Items of the feed
  ⟨"OrganicSameAuthorAdFilter", .stated, "An ad without an author stays. An answer whose ancestor_users is empty removes no ad of the accounts above it (one example).",
    [``OuterFilters.texts, ``OuterFilters.unknown_author, ``OuterFilters.answers_count_if_loaded]⟩,
  ⟨"PushToHomeDedupFilter", .ran, "A repost whose original is missing is compared by its own ID. No theorem says this apart.", [``OuterFilters.texts, ``OuterFilters.pushed_posts]⟩,
  ⟨"AdAdjacentServedFilter", .ran, "What missing brand-safety data do is a free function there.", [``OuterFilters.texts, ``OuterFilters.third]⟩,
  ⟨"InvalidConversationModuleFilter", .unproven, "Its rule is in select_conversation_modules, which no reader takes. Filters.lean has a model written by hand.", []⟩,
  -- Before the scorers
  ⟨"DropDuplicatesFilter", .nothingMissing, "It compares tweet_id, which each post has.", [``Bridge.dropDuplicates_source]⟩,
  ⟨"ZeroFavCodivertFilter", .parts, "A post without a served type is not zero-fav, and is kept by reading.", [``FilterMissing.zeroFav_eq, ``FilterMissing.no_served_type]⟩,
  ⟨"CoreDataHydrationFilter", .stated, "Author 0 is removed.", [``FilterMissing.coreData_missing]⟩,
  ⟨"NewUserSoftNsfwFilter", .stated, "Kept.", [``FilterMissing.softNsfw_missing]⟩,
  ⟨"NonNsfwConsumerSoftNsfwFilter", .stated, "Kept.", [``FilterMissing.softNsfw_missing]⟩,
  ⟨"AgeFilter", .stated, "Without a creation time it is removed.", [``FilterMissing.age_missing]⟩,
  ⟨"SelfTweetFilter", .stated, "Author 0 is kept, if the viewer is not 0.", [``FilterMissing.selfTweet_missing]⟩,
  ⟨"OONRetweetReplyFilter", .stated, "An answer without ancestors is removed. A post that is no answer and has no network is kept.", [``FilterMissing.oonRetweetReply_missing]⟩,
  ⟨"OONNsfwSimclustersFilter", .stated, "Kept.", [``FilterMissing.oonNsfw_missing]⟩,
  ⟨"RetweetDeduplicationFilter", .stated, "Without a repost ID it counts as an original.", [``FilterMissing.retweetDedup_missing]⟩,
  ⟨"IneligibleSubscriptionFilter", .stated, "Kept.", [``FilterMissing.subscription_missing]⟩,
  ⟨"PreviouslySeenPostsFilter", .stated, "Without a network there is no exemption. Without a repost ID only its own ID is looked up.",
    [``FilterMissing.previouslySeen_source, ``FilterMissing.no_network_no_exemption, ``FilterMissing.seen_by_own_id]⟩,
  ⟨"PreviouslySeenPostsBackupFilter", .stated, "Without the other two IDs only its own is compared.", [``FilterMissing.related_missing]⟩,
  ⟨"PreviouslyServedPostsFilter", .stated, "Without the other two IDs only its own is compared.", [``FilterMissing.related_missing]⟩,
  ⟨"ViewerMutedKeywordFilter", .stated, "Without keywords all are kept. An empty text is given to the matcher, whose answer is open.",
    [``FilterMissing.viewerMuted_source, ``FilterMissing.viewerMuted_none, ``FilterMissing.empty_text_may_go]⟩,
  ⟨"AuthorSocialgraphFilter", .stated, "Missing block flags and accounts remove nothing.", [``FilterMissing.socialgraph_missing]⟩,
  ⟨"VideoFilter", .stated, "Without durations it is kept.", [``FilterMissing.video_missing]⟩,
  ⟨"TopicIdsFilter", .unproven, "By reading: a post without filtered_topic_ids is removed if topics are excluded, and by a topic request that is not bulk. A bulk request alone keeps it.", []⟩,
  ⟨"NewUserMinEngagementFilter", .parts, "A condition holds for a missing count, and fails for a division by a count of zero. By reading, a post whose network is missing is kept.",
    [``FilterMissing.missing_count_passes, ``FilterMissing.missing_views_pass, ``FilterMissing.missing_favs_pass, ``FilterMissing.raw_missing]⟩,
  ⟨"InventoryHoldoutFilter", .stated, "Without a repost ID and an answered ID it counts as an original.", [``FilterMissing.inventoryHoldout_source, ``FilterMissing.no_ids_original]⟩,
  ⟨"FavHoldoutFilter", .stated, "Without a like count it is kept.", [``FilterMissing.favHoldout_source, ``FilterMissing.no_favs_kept]⟩,
  ⟨"FairShareRankingFilter", .stated, "Without a served type and a source it is in one group with the others like it.", [``Bridge.fairShareFilter_source, ``FilterMissing.fairShare_missing]⟩,
  -- After the selection
  ⟨"VFFilter", .stated, "Kept without an action. After a failed lookup the action from before decides.",
    [``FilterMissing.visibility_filters, ``FilterMissing.for_you_failed_lookup, ``FilterMissing.for_you_failed_and_empty_kept, ``FilterMissing.following_failed_lookup,
      ``FilterMissing.failed_through_stage]⟩,
  ⟨"AncillaryVFFilter", .stated, "Kept without a flag. After a failed lookup the flag from before decides.",
    [``FilterMissing.visibility_filters, ``FilterMissing.for_you_failed_lookup, ``FilterMissing.for_you_failed_and_empty_kept, ``FilterMissing.following_failed_lookup,
      ``FilterMissing.failed_through_stage]⟩,
  ⟨"AncestorVideoFilter", .stated, "Kept.", [``FilterMissing.ancestorVideo_missing]⟩,
  ⟨"DedupConversationFilter", .stated, "Without ancestors it is a conversation of its own. A missing score counts as 0.", [``FilterMissing.dedupConversation_missing]⟩,
  ⟨"VideoCarouselFilter", .ran, "select_videos is any function there. What it does without video data is not said.", [``LateSelection.carousel_filter, ``LateSelection.filters_that_run]⟩,
  ⟨"ResultSizeFilter", .nothingMissing, "It counts posts and reads none.", [``Bridge.resultSize_source]⟩,
  -- Following
  ⟨"FollowingRetweetDeduplicationFilter", .stated, "Without a repost ID it is kept.", [``FilterMissing.followingRetweets_source, ``FilterMissing.no_repost_id_kept]⟩,
  ⟨"FollowingViewerMutedKeywordFilter", .stated, "Missing and empty texts are not compared. Without any text it is kept.",
    [``FilterMissing.followingMuted_source, ``FilterMissing.followingMuted_none, ``FilterMissing.no_text_kept, ``FilterMissing.missing_texts_ignored]⟩,
  ⟨"SelfReplyChainFilter", .stated, "Kept.", [``FilterMissing.selfReplyChain_missing]⟩]

/-- The pipeline, the stage and the type of each filter, in the order in which each pipeline lists them. -/
def entries : List (String × String × String) := pipelines.flatMap fun w =>
  w.filters.map (fun f => (w.name, "filters", f.type)) ++ w.postFilters.map fun f => (w.name, "post_selection_filters", f.type)

/-- **All 42 places.** The left side comes from X's constructors. -/
theorem wired_entries : entries =
    (["OrganicSameAuthorAdFilter", "PushToHomeDedupFilter"].map fun t => ("ForYouCandidatePipeline", "filters", t)) ++
    [("ForYouCandidatePipeline", "post_selection_filters", "AdAdjacentServedFilter")] ++
    (["DropDuplicatesFilter", "ZeroFavCodivertFilter", "CoreDataHydrationFilter", "NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter", "AgeFilter", "SelfTweetFilter",
      "OONRetweetReplyFilter", "OONNsfwSimclustersFilter", "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter", "PreviouslySeenPostsFilter",
      "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter", "AuthorSocialgraphFilter", "VideoFilter", "TopicIdsFilter",
      "NewUserMinEngagementFilter", "InventoryHoldoutFilter", "FavHoldoutFilter", "FairShareRankingFilter"].map fun t => ("PhoenixCandidatePipeline", "filters", t)) ++
    (["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"].map fun t =>
      ("PhoenixCandidatePipeline", "post_selection_filters", t)) ++
    [("RankedFollowingCandidatePipeline", "filters", "OrganicSameAuthorAdFilter")] ++
    (["OrganicSameAuthorAdFilter", "InvalidConversationModuleFilter"].map fun t => ("FollowingCandidatePipeline", "filters", t)) ++
    (["FollowingRetweetDeduplicationFilter", "FollowingViewerMutedKeywordFilter", "SelfReplyChainFilter"].map fun t => ("ReverseChronPostsPipeline", "filters", t)) ++
    (["AuthorSocialgraphFilter", "VFFilter", "AncillaryVFFilter"].map fun t => ("ReverseChronPostsPipeline", "post_selection_filters", t)) ++
    (["CoreDataHydrationFilter", "FairShareRankingFilter"].map fun t => ("PhoenixScoresPipeline", "filters", t)) ++
    [("PhoenixScoresPipeline", "post_selection_filters", "ResultSizeFilter")] := by
  decide +kernel

/-- **Nothing is left out.** Each wired filter has exactly one line in `facts`, and each line is about a wired filter. -/
theorem every_filter_has_one_line : (entries.all fun e => (facts.filter (·.type == e.2.2)).length == 1) = true ∧
    (facts.all fun f => entries.any (·.2.2 == f.type)) = true := by
  decide +kernel

/-- A line names a theorem unless it is `unproven`, and then it names none. -/
theorem lines_name_theorems : (facts.all fun f => f.theorems.isEmpty == decide (f.status = .unproven)) = true := by decide +kernel

def lines (s : Status) : Nat := (facts.filter (·.status = s)).length
def places (s : Status) : Nat := (entries.filter fun e => facts.any fun f => f.type == e.2.2 && decide (f.status = s)).length

/-- **How many lines and places have each status**: `stated`, `nothingMissing`, `ran`, `parts`, `unproven`. The status is what the line says. -/
theorem counts : [Status.stated, .nothingMissing, .ran, .parts, .unproven].map (fun s => (lines s, places s)) = [(26, 33), (2, 2), (3, 3), (2, 2), (2, 2)] ∧
    facts.length = 35 ∧ entries.length = 42 := by
  decide +kernel

/-- **The filters whose whole text is not proven.** -/
theorem still_open : (facts.filter fun f => decide (f.status = .parts ∨ f.status = .unproven)).map (·.type) =
    ["InvalidConversationModuleFilter", "ZeroFavCodivertFilter", "TopicIdsFilter", "NewUserMinEngagementFilter"] := by decide +kernel

end FilterMissing
