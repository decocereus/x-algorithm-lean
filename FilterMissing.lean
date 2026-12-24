import FilterMissingProof.Table

/-!
# What the filters do with a post whose data are missing

A hydrator that fails leaves a field as it was. A filter then reads that field. This file says what follows for the posts, for as many of the wired filters as their text allows.

* **Visibility.** `for_you_failed_lookup`, `following_failed_lookup`: if the lookup for a post fails, both visibility filters decide by the action and the flag that the post had
  **before** the lookup. `for_you_failed_and_empty_kept`: it is kept if both were empty. Nothing in the hydrators makes them empty, so this is a condition. `old_values_decide` has
  the other cases, such as an old `Drop`, with which the post goes. `for_you_no_entry`: a reply without an entry for the post is no failure, and clears the action.
* **Through the stage.** `failed_through_stage`: the same after the whole parsed `hydrate_post_selection` of For You, if the other hydrators leave the two fields alone.
* **Six more filters from their text**: seen posts, the two holdouts, reposts in Following and the two for muted words.
* **The filters of `Bridge`**: what 17 of them do about missing fields, on top of what `Bridge` proves.
* **The list.** `wired_entries` and `every_filter_has_one_line`: all 42 places of the six pipelines are accounted for. `still_open` names the four filters whose whole text is not
  proven.

What is assumed. The two evaluators are written by hand. `Same` joins them: it says that the post that the filters get has the two values that the hydrator left. The visibility
client, the Bloom filter, the tokenizer and matcher for muted words, the hash of the holdouts and the decoder of post IDs are not published or not read, and are arbitrary
functions here. `notes/FilterMissing.md` has the limits.
-/
namespace FilterMissing.Results

/-! ## 1. Visibility -/

/-- `VFFilter` and `AncillaryVFFilter` from their text, one after the other: a post stays if it has no action that drops it and no flag `Some(true)`. -/
theorem visibility_filters : type_of% @FilterMissing.visibility_filters := @FilterMissing.visibility_filters
/-- For You: what the two fields hold after the lookup, for each reply and any earlier values. -/
theorem for_you_slot : type_of% @FilterMissing.for_you_slot := @FilterMissing.for_you_slot
/-- **For You: after a failed lookup the earlier values decide.** -/
theorem for_you_failed_lookup : type_of% @FilterMissing.for_you_failed_lookup := @FilterMissing.for_you_failed_lookup
/-- **For You: kept after a failed lookup, if both fields were empty.** -/
theorem for_you_failed_and_empty_kept : type_of% @FilterMissing.for_you_failed_and_empty_kept := @FilterMissing.for_you_failed_and_empty_kept
/-- For You: a reply without an entry clears the action. -/
theorem for_you_no_entry : type_of% @FilterMissing.for_you_no_entry := @FilterMissing.for_you_no_entry
/-- Following: what the two fields hold after the lookup. -/
theorem following_slot : type_of% @FilterMissing.following_slot := @FilterMissing.following_slot
/-- **Following: after a failed lookup the earlier values decide.** -/
theorem following_failed_lookup : type_of% @FilterMissing.following_failed_lookup := @FilterMissing.following_failed_lookup
/-- The decision for each reply and any earlier values. -/
theorem decision_table : type_of% @FilterMissing.decision_table := @FilterMissing.decision_table
/-- **Which earlier values keep a post, and which do not.** -/
theorem old_values_decide : type_of% @FilterMissing.old_values_decide := @FilterMissing.old_values_decide
/-- **For You: a failed lookup through the whole stage after the selection.** -/
theorem failed_through_stage : type_of% @FilterMissing.failed_through_stage := @FilterMissing.failed_through_stage
/-- And from the stage to the two filters. -/
theorem stage_decision : type_of% @FilterMissing.stage_decision := @FilterMissing.stage_decision
/-- Of the published hydrators, only the two visibility hydrators have a text that may write the two fields. -/
theorem only_visibility_writes : type_of% @FilterMissing.only_visibility_writes := @FilterMissing.only_visibility_writes
/-- The failures can happen in the model. -/
theorem lookups_can_fail : type_of% @FilterMissing.lookups_can_fail := @FilterMissing.lookups_can_fail

/-! ## 2. Six more filters from their text -/

theorem previously_seen : type_of% @FilterMissing.previouslySeen_source := @FilterMissing.previouslySeen_source
/-- Without a network a post has no exemption from the Bloom filters of other accounts. -/
theorem no_network_no_exemption : type_of% @FilterMissing.no_network_no_exemption := @FilterMissing.no_network_no_exemption
theorem seen_by_own_id : type_of% @FilterMissing.seen_by_own_id := @FilterMissing.seen_by_own_id
theorem fav_holdout : type_of% @FilterMissing.favHoldout_source := @FilterMissing.favHoldout_source
/-- **Kept without a like count.** -/
theorem no_favs_kept : type_of% @FilterMissing.no_favs_kept := @FilterMissing.no_favs_kept
theorem inventory_holdout : type_of% @FilterMissing.inventoryHoldout_source := @FilterMissing.inventoryHoldout_source
theorem no_ids_original : type_of% @FilterMissing.no_ids_original := @FilterMissing.no_ids_original
theorem following_reposts : type_of% @FilterMissing.followingRetweets_source := @FilterMissing.followingRetweets_source
/-- **Kept without a repost ID.** -/
theorem no_repost_id_kept : type_of% @FilterMissing.no_repost_id_kept := @FilterMissing.no_repost_id_kept
theorem viewer_muted : type_of% @FilterMissing.viewerMuted_source := @FilterMissing.viewerMuted_source
theorem viewer_muted_none : type_of% @FilterMissing.viewerMuted_none := @FilterMissing.viewerMuted_none
/-- Phoenix gives an empty text to the matcher, and Following does not. -/
theorem empty_text_may_go : type_of% @FilterMissing.empty_text_may_go := @FilterMissing.empty_text_may_go
theorem following_muted : type_of% @FilterMissing.followingMuted_source := @FilterMissing.followingMuted_source
theorem following_muted_none : type_of% @FilterMissing.followingMuted_none := @FilterMissing.followingMuted_none
theorem no_text_kept : type_of% @FilterMissing.no_text_kept := @FilterMissing.no_text_kept
theorem missing_texts_ignored : type_of% @FilterMissing.missing_texts_ignored := @FilterMissing.missing_texts_ignored

/-! ## 3. Helpers of two filters that are still open -/

/-- **A condition of `NewUserMinEngagementFilter` holds if its count is missing.** -/
theorem missing_count_passes : type_of% @FilterMissing.missing_count_passes := @FilterMissing.missing_count_passes
theorem missing_views_pass : type_of% @FilterMissing.missing_views_pass := @FilterMissing.missing_views_pass
/-- Zero is not missing: the condition fails. -/
theorem zero_views_fail : type_of% @FilterMissing.zero_views_fail := @FilterMissing.zero_views_fail
theorem missing_favs_pass : type_of% @FilterMissing.missing_favs_pass := @FilterMissing.missing_favs_pass
theorem no_favs_fail : type_of% @FilterMissing.no_favs_fail := @FilterMissing.no_favs_fail
theorem raw_missing : type_of% @FilterMissing.raw_missing := @FilterMissing.raw_missing
theorem zero_fav_only : type_of% @FilterMissing.zeroFav_eq := @FilterMissing.zeroFav_eq
theorem no_served_type : type_of% @FilterMissing.no_served_type := @FilterMissing.no_served_type

/-! ## 4. The filters of `Bridge` -/

/-- **Removed**: author 0. -/
theorem core_data : type_of% @FilterMissing.coreData_missing := @FilterMissing.coreData_missing
theorem self_tweet : type_of% @FilterMissing.selfTweet_missing := @FilterMissing.selfTweet_missing
/-- **Removed**: no creation time. -/
theorem age : type_of% @FilterMissing.age_missing := @FilterMissing.age_missing
theorem soft_nsfw : type_of% @FilterMissing.softNsfw_missing := @FilterMissing.softNsfw_missing
theorem oon_nsfw : type_of% @FilterMissing.oonNsfw_missing := @FilterMissing.oonNsfw_missing
theorem socialgraph : type_of% @FilterMissing.socialgraph_missing := @FilterMissing.socialgraph_missing
theorem subscription : type_of% @FilterMissing.subscription_missing := @FilterMissing.subscription_missing
theorem video : type_of% @FilterMissing.video_missing := @FilterMissing.video_missing
theorem ancestor_video : type_of% @FilterMissing.ancestorVideo_missing := @FilterMissing.ancestorVideo_missing
/-- **Removed**: an answer without ancestors. -/
theorem oon_retweet_reply : type_of% @FilterMissing.oonRetweetReply_missing := @FilterMissing.oonRetweetReply_missing
theorem served_and_seen_backup : type_of% @FilterMissing.related_missing := @FilterMissing.related_missing
theorem retweet_dedup : type_of% @FilterMissing.retweetDedup_missing := @FilterMissing.retweetDedup_missing
theorem self_reply_chain : type_of% @FilterMissing.selfReplyChain_missing := @FilterMissing.selfReplyChain_missing
theorem dedup_conversation : type_of% @FilterMissing.dedupConversation_missing := @FilterMissing.dedupConversation_missing
theorem fair_share : type_of% @FilterMissing.fairShare_missing := @FilterMissing.fairShare_missing

/-! ## 5. All filters -/

/-- **All 42 places in the six pipelines**, from X's constructors. -/
theorem wired_entries : type_of% @FilterMissing.wired_entries := @FilterMissing.wired_entries
/-- **Each wired filter has exactly one line in `facts`**, and each line is about a wired filter. Lean does not check what a line says. -/
theorem every_filter_has_one_line : type_of% @FilterMissing.every_filter_has_one_line := @FilterMissing.every_filter_has_one_line
theorem lines_name_theorems : type_of% @FilterMissing.lines_name_theorems := @FilterMissing.lines_name_theorems
theorem counts : type_of% @FilterMissing.counts := @FilterMissing.counts
/-- **The four filters whose whole text is not proven.** -/
theorem still_open : type_of% @FilterMissing.still_open := @FilterMissing.still_open

end FilterMissing.Results
