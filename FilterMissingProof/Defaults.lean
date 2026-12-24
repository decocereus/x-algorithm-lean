import Bridge.Quota
import Bridge.Dedup
import Bridge.Stateful

/-!
# Missing fields in the filters that `Bridge` already has

`Bridge` runs these filters from their exact text and gives the condition under which each keeps a post. Here each theorem repeats that result and adds what the condition is when
a field is missing. "Missing" is `None`, an empty list, or the author 0, whatever left it so. A hydrator that failed and one that found nothing look the same here.

**Removed for missing data:** a post without an author (`coreData_missing`), one whose ID gives no creation time (`age_missing`), and an answer without ancestors
(`oonRetweetReply_missing`). The other theorems do not say that a post is removed because a field is missing. Those about IDs, conversations, scores and groups say what is compared
instead, and the comparison can still remove the post: a missing score counts as 0, and can lose to another post of the conversation.
-/
namespace FilterMissing
open Bridge Bridge.Src
variable {F : Type}

/-- **`CoreDataHydrationFilter`** removes a post whose author is 0. -/
theorem coreData_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) coreDataFilter q cs = .some (keeps (fun c => c.author_id != 0) cs) ∧ ∀ c : Cand F, c.author_id = 0 → (c.author_id != 0) = false :=
  ⟨coreData_source fm q cs, fun c h => by simp [h]⟩

/-- **`SelfTweetFilter`** does not see that an author is missing. It keeps such a post, unless the viewer is 0 too. -/
theorem selfTweet_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) selfTweetFilter q cs = .some (keeps (fun c => c.author_id != q.user_id) cs) ∧
      ∀ c : Cand F, c.author_id = 0 → q.user_id ≠ 0 → (c.author_id != q.user_id) = true :=
  ⟨selfTweet_source fm q cs, fun c h n => by rw [h]; exact bne_iff_ne.mpr (Ne.symm n)⟩

/-- **`AgeFilter`** removes a post whose ID gives no creation time. `created` is any function, for the crate that decodes IDs. -/
theorem age_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) (now maxAge : Nat) (created : Nat → Option Nat) :
    run (ageCtx fm now created) ageFilter [.struct "AgeFilter" [("max_age", .int .u128 maxAge)], q.enc, .list (cs.map Cand.enc)] =
        .some (keeps (fun c => (created c.tweet_id).any fun t => decide (t ≤ now ∧ now - t ≤ maxAge)) cs) ∧
      ∀ c : Cand F, created c.tweet_id = .none → ((created c.tweet_id).any fun t => decide (t ≤ now ∧ now - t ≤ maxAge)) = false :=
  ⟨age_source fm q cs now maxAge created, fun c h => by simp [h]⟩

/-- **The two filters for sensitive posts** keep a post if it is not known to be out of network, or not known to be sensitive. -/
theorem softNsfw_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm) softNsfwFilter q cs = .some (keeps softSpec cs) ∧
      runFilter (pctx fm [("is_labeled_soft_nsfw_out_of_network", labeledFn fm)]) newUserSoftNsfwFilter q cs = .some (keeps softSpec cs) ∧
      ∀ c : Cand F, c.in_network = .none ∨ c.soft_nsfw = .none → softSpec c = true := by
  refine ⟨softNsfw_source fm q cs, newUserSoftNsfw_source fm q cs, fun c h => ?_⟩
  rcases h with h | h <;> simp [softSpec, h]

/-- **`OONNsfwSimclustersFilter`** needs all three facts to remove a post. -/
theorem oonNsfw_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let kept := fun c : Cand F => !(c.served_type == .some "ServedType::ForYouSimclusters" && c.in_network == .some false && c.nsfw_author == .some true)
    runFilter (pctx fm) oonNsfwFilter q cs = .some (keeps kept cs) ∧
      ∀ c : Cand F, c.served_type = .none ∨ c.in_network = .none ∨ c.nsfw_author = .none → kept c = true := by
  intro kept
  refine ⟨oonNsfw_source fm q cs, fun c h => ?_⟩
  rcases h with h | h | h <;> simp [kept, h]

/-- **`AuthorSocialgraphFilter`**: with the two block flags, the quoted author and the reposted author all missing, only the viewer's own lists and the author decide. So a block
of the viewer that was not looked up removes nothing. -/
theorem socialgraph_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let kept := fun c : Cand F => !(q.muted_user_ids.contains (asI64 c.author_id) || q.blocked_user_ids.contains (asI64 c.author_id) ||
      c.author_blocks_viewer.getD false || c.quoted_author_blocks_viewer.getD false ||
      c.quoted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u)) || c.retweeted_user_id.any (fun u => q.blocked_user_ids.contains (asI64 u)))
    runFilter (pctx fm) socialgraphFilter q cs = .some (keeps kept cs) ∧
      ∀ c : Cand F, c.author_blocks_viewer = .none → c.quoted_author_blocks_viewer = .none → c.quoted_user_id = .none → c.retweeted_user_id = .none →
        kept c = !(q.muted_user_ids.contains (asI64 c.author_id) || q.blocked_user_ids.contains (asI64 c.author_id)) := by
  intro kept
  refine ⟨socialgraph_source fm q cs, fun c h1 h2 h3 h4 => ?_⟩
  simp [kept, h1, h2, h3, h4]

/-- **`IneligibleSubscriptionFilter`** keeps a post without a subscription author, so also one for subscribers whose author was not loaded. -/
theorem subscription_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let kept := fun c : Cand F => c.subscription_author_id.all (q.subscribed_user_ids.map asU64).contains
    runFilter (pctx fm) subscriptionFilter q cs = .some (keeps kept cs) ∧ ∀ c : Cand F, c.subscription_author_id = .none → kept c = true := by
  intro kept
  refine ⟨subscription_source fm q cs, fun c h => ?_⟩
  simp [kept, h]

/-- **`VideoFilter`** keeps a post with neither duration, so also a video whose media were not loaded. -/
theorem video_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let kept := fun c : Cand F => c.min_video_duration_ms.isNone && c.quoted_max_video_duration_ms.isNone
    runFilter (pctx fm [("has_video", hasVideoFn fm)]) videoFilter q cs = .some (keeps kept cs) ∧
      ∀ c : Cand F, c.min_video_duration_ms = .none → c.quoted_max_video_duration_ms = .none → kept c = true := by
  intro kept
  refine ⟨video_source fm q cs, fun c h h' => ?_⟩
  simp [kept, h, h']

/-- **`AncestorVideoFilter`** keeps a post if it is not known whether an ancestor has a video. -/
theorem ancestorVideo_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let kept := fun c : Cand F => c.ancestor_has_video != .some true
    runFilter (pctx fm) ancestorVideoFilter q cs = .some (keeps kept cs) ∧ ∀ c : Cand F, c.ancestor_has_video = .none → kept c = true := by
  intro kept
  refine ⟨ancestorVideo_source fm q cs, fun c h => ?_⟩
  simp [kept, h]

/-- **`OONRetweetReplyFilter`**, for all settings of its two switches. It removes an answer without ancestors, also one from an account that the viewer follows. A post that is no
answer and whose network is missing is kept, because only `Some(false)` counts as out of network. -/
theorem oonRetweetReply_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) (allow rootOnly : Bool)
    (ha : assoc "EnablePhoenixOonReplies" q.params = .some (.bool allow)) (hr : assoc "PhoenixOonRepliesRootOnly" q.params = .some (.bool rootOnly)) :
    let kept := fun c : Cand F => ForYou.passesKind c.ctx (!c.ancestors.isEmpty) allow (phoenixHome c) rootOnly
      (c.conversation_id.isSome && c.in_reply_to_tweet_id == c.conversation_id)
    runFilter (pctx fm [("is_phoenix_home_retrieval", phoenixFn fm)]) oonRetweetReplyFilter q cs = .some (keeps kept cs) ∧
      (∀ c : Cand F, c.in_reply_to_tweet_id.isSome = true → c.ancestors = [] → kept c = false) ∧
      ∀ c : Cand F, c.in_reply_to_tweet_id = .none → c.in_network = .none → kept c = true := by
  intro kept
  refine ⟨oonRetweetReply_source fm q cs allow rootOnly ha hr, fun c h h' => ?_, fun c h h' => ?_⟩
  · simp [kept, ForYou.passesKind, Cand.ctx, h, h']
  · simp [kept, ForYou.passesKind, Cand.ctx, h, h']

/-- **The filters for served posts and for the seen posts of the backup** compare a post without a repost ID and an answered ID by its own ID alone. -/
theorem related_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("related_post_ids_iter", relatedFn fm)]) servedFilter q cs = .some (keeps (fun c => !(related c).any q.served_ids.contains) cs) ∧
      runFilter (pctx fm [("related_post_ids_iter", relatedFn fm)]) seenBackupFilter q cs = .some (keeps (fun c => !(related c).any q.impressed_post_ids.contains) cs) ∧
      ∀ c : Cand F, c.retweeted_tweet_id = .none → c.in_reply_to_tweet_id = .none → related c = [c.tweet_id] := by
  refine ⟨served_source fm q cs, seenBackup_source fm q cs, fun c h h' => ?_⟩
  simp [related, h, h']

/-- **`RetweetDeduplicationFilter`** takes a post without a repost ID for an original. -/
theorem retweetDedup_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    runFilter (pctx fm [("deduplicate", dedupFn fm)]) retweetDedupFilter q cs = .some (dedupResult originalId cs) ∧
      ∀ c : Cand F, c.retweeted_tweet_id = .none → originalId c = c.tweet_id := by
  refine ⟨retweetDedup_source fm q cs, fun c h => ?_⟩
  simp [originalId, h]

/-- **`SelfReplyChainFilter`** keeps a post if the ID that it answers, the accounts above it or its author are missing. -/
theorem selfReplyChain_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    let allowed := fun u => (q.followed_user_ids.map asU64).contains u || u == q.user_id
    runFilter (pctx fm [("should_keep", shouldKeepFn fm)]) selfReplyChainFilter q cs = .some (keeps (chainOk allowed) cs) ∧
      ∀ c : Cand F, c.in_reply_to_tweet_id = .none ∨ c.ancestor_users = [] ∨ c.author_id = 0 → chainOk allowed c = true := by
  intro allowed
  refine ⟨selfReplyChain_source fm q cs, fun c h => ?_⟩
  rcases h with h | h | h <;> simp [chainOk, h]

/-- **`DedupConversationFilter`**: a post without ancestors and without a repost ID is a conversation of its own, so an answer whose ancestors were not loaded is not compared with
the rest of its conversation. A missing score counts as 0. -/
theorem dedupConversation_missing (fm : FloatModel F) (q : Query F) (cs : List (Cand F)) :
    (runFilter (pctx fm [("get_conversation_id", convoFn fm)]) dedupConversationFilter q cs =
      let t := cs.foldl (convoStep fm) ([], [])
      .some (.struct "FilterResult" [("kept", .list (t.1.map Cand.enc)), ("removed", .list (t.2.map Cand.enc))])) ∧
      (∀ c : Cand F, c.ancestors = [] → c.retweeted_tweet_id = .none → convo c = c.tweet_id) ∧ ∀ c : Cand F, c.score = .none → scoreOf fm c = fm.lit 0 1 := by
  refine ⟨dedupConversation_source fm q cs, fun c h h' => ?_, fun c h => ?_⟩
  · simp [convo, h, h']
  · simp [scoreOf, h]

/-- **`FairShareRankingFilter`** puts the posts without a served type and without a retrieval source into one group of their own, which gets its share like the others. -/
theorem fairShare_missing (c d : Cand F) (h : c.served_type = .none) (h' : c.retrieval_sources = []) (k : d.served_type = .none) (k' : d.retrieval_sources = []) :
    servedKey c = .none ∧ servedKey c = servedKey d := by
  simp [servedKey, h, h', k, k']

end FilterMissing
