import ReplyFeedProof.Feed
import ReplyFeedProof.Rows
import ReplyFeedProof.Switches

/-!
# A reply or its parent in the feed: one prediction decides

A post and a reply to it are in one conversation, and `DedupConversationFilter` keeps the one with the better score. Here is one made-up request, from seven full posts through Phoenix to a For You feed,
in which **the prediction for the reply, or that for its parent, decides which of the two is an ordinary post of the feed.** A pair of controls changes that one number.

`ActivePhoenix` and `FullPostFeed` have such a request with two inputs that upstream cannot give: a query with `exclude_videos` for one filter and without it for another, and a reply of the ranker that
lacks a row. This one has neither.

* `one_field_decides_both`, `video_filters_agree`: both video filters read one field, so one query gives them one answer.
* `switches_from_one_query`: the example evaluates the filter and scorer switches and checks that both named sources are enabled.
* `defaults_kept`: the Boolean switches read by the filter and scorer enable conditions match the published defaults.
* `a_row_for_every_post`: the parsed ranker answers the request of the parsed `VMRanker` with one row for each post, in order. No row is written down.
* `one_like_decides`: with 0.0625 for the reply the response is 1, 2. **With 0.375 it is 3, 2.** With less for the parent it is 2, 3.
* `other_posts_in_the_feed`, `feeds_from_these_runs`: so are the ordinary posts of the feed, and they are from those runs.

**Supplied:** the posts, which source gives which, a like probability as the only prediction for each post, the verdict of the visibility service, the answers of the early filters that are read as partitions, and
the clients of For You. The example uses no ranker config and no DPP client. The release defaults disable both independently. X’s live settings are unknown.

An ordinary post of the feed is what `FullPostFeed` calls one. A post also carries the ids of its ancestors, and those are left out there. So a parent that is not in the list may still be shown above its
reply. Nothing here says how often a request looks like this, or what a creator gains from a reply. `notes/ReplyFeed.md` has the limits.

The texts are those of xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. This file and its folder add none.
-/
namespace ReplyFeed
open ReplyFeedProof
open ServerProof (tweets)
open WiringProof (phoenix)
open LateSelectionProof.Examples (V idOf)
open FullPostFeed (FromRun)
open FullPostFeed.Example (posts server)

/-! ## 1. One query -/

/-- **`VideoFilter` and `AncestorVideoFilter` cannot differ on one query.** If its `exclude_videos` is `b`, the published `enable` of each gives `b`, whatever else the query holds and whatever `other`
answers. -/
theorem one_field_decides_both {s : RouteProof.Store} {b : Bool} (h : s.field "exclude_videos" = .ofBool b) (other : List Nat → Activation.V) :
    s.enabled other Activation.Component.VideoFilter = some b ∧ s.enabled other Activation.Component.AncestorVideoFilter = some b := both_video h other

/-- The two filters of the parsed constructor for a query that does not exclude videos, and for one that does. -/
theorem video_filters_agree : videoFilters parentAhead.query = [("VideoFilter", false), ("AncestorVideoFilter", false)] ∧
    videoFilters withoutVideos.query = [("VideoFilter", true), ("AncestorVideoFilter", true)] := video_filters

/-- **What is on in the run.** 14 of the 22 early filters, two scorers and three of the five late filters, by `on`: the published `enable` of each on the one query. `ThunderSource` and `PhoenixSource`,
which give the posts, are on too. For the scorers and the late filters the run asks the evaluators of `FiveProof` and `LateSelectionProof`, and these say the same (`agrees`). -/
theorem switches_from_one_query :
    onIn phoenix.filters parentAhead.query = ["DropDuplicatesFilter", "CoreDataHydrationFilter", "AgeFilter", "SelfTweetFilter", "OONRetweetReplyFilter", "OONNsfwSimclustersFilter",
      "RetweetDeduplicationFilter", "IneligibleSubscriptionFilter", "PreviouslySeenPostsFilter", "PreviouslySeenPostsBackupFilter", "PreviouslyServedPostsFilter", "ViewerMutedKeywordFilter",
      "AuthorSocialgraphFilter", "FairShareRankingFilter"] ∧
    onIn phoenix.scorers parentAhead.query = ["PhoenixScorer", "VMRanker"] ∧
    onIn phoenix.postFilters parentAhead.query = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] ∧
    ["ThunderSource", "PhoenixSource"].all (onIn phoenix.sources parentAhead.query).contains = true ∧ agrees parentAhead = true :=
  ⟨early_on.1, scorers_on, late_on, sources_on, both_readings.1⟩

/-- **The Boolean switches in the listed enable conditions.** All filter and scorer switches match. Across the wider list below, which excludes side effects, only one differs.
`EnableViewerColdStart` is on in the release and off here. -/
theorem defaults_kept : changed parentAhead.query (phoenix.filters ++ phoenix.scorers ++ phoenix.postFilters) = [] ∧
    changed parentAhead.query (phoenix.query ++ phoenix.dependent ++ phoenix.sources ++ phoenix.hydrators ++ phoenix.filters ++ phoenix.scorers ++ [phoenix.selector] ++ phoenix.post ++
      phoenix.postFilters) = ["EnableViewerColdStart"] := ⟨ReplyFeedProof.defaults_kept, one_changed⟩

/-! ## 2. A whole reply -/

/-- **The ranker answers with one row for each of the four posts, in their order, and with the score that was sent.** No fallback is recorded, so no post lacks a row. The query and the posts are those of
the one call to `VMRanker` in the history of the run. The parsed `run` is applied to them once more, because the history does not keep the calls to services. `full` has the expected ids and scores, and
the last part says that it has four rows. -/
theorem a_row_for_every_post : trips parentAhead = some [some (parentAhead.full [2, 1, 3, 4])] ∧ trips replyMore = some [some (replyMore.full [2, 1, 3, 4])] ∧
    trips parentLess = some [some (parentLess.full [2, 1, 3, 4])] ∧
    ((parentAhead.full [2, 1, 3, 4]).answered.map (·.1), (replyMore.full [2, 1, 3, 4]).answered.map (·.1), (parentLess.full [2, 1, 3, 4]).answered.map (·.1)) =
      ([2, 1, 3, 4], [2, 1, 3, 4], [2, 1, 3, 4]) := ⟨parent_trip, reply_trip, less_trip, four_rows⟩

/-- **Without a config the ranker's value model computes nothing.** What the server here has for `value_model::compute` is what the parsed function gives then, for every request of the home mixer. -/
theorem no_config_no_scores (H : ScoringInputs.Host Float) (r : RoundTripProof.Message Float) (D : V) (on : Bool) :
    ScoringInputs.computeFn fm H [r.seen, .none, ScoringInputs.rulesV on, .bool true, D] = site.outside.compute [r.seen, .none, ScoringInputs.rulesV on, .bool true, D] := compute_is H r D on

/-! ## 3. Which of the two stays -/

/-- **One predicted like probability decides between a post and its reply in these examples.** Three runs of the parsed `execute_stages` on the same seven posts. In each, both scorers and the selector get 2, 1, 3 and 4, because the
early filters remove the second 1, then 5 and 30.
* 1 has the like 0.25 and its reply 3 has 0.0625: the response is 1, 2, and 3 is removed.
* **3 has 0.375 and nothing else changes: the response is 3, 2, and 1 is removed.**
* 1 has 0.03125 and nothing else changes from the first: the response is 2, 3, and 1 is removed.

4 has the best score each time, and the visibility service drops it. If the query excludes videos, the first run shows the same ids. -/
theorem one_like_decides :
    through parentAhead = some (same [2, 1, 3, 4], [1, 2], [1, 5, 30, 4, 3]) ∧ through replyMore = some (same [2, 1, 3, 4], [3, 2], [1, 5, 30, 4, 1]) ∧
    through parentLess = some (same [2, 1, 3, 4], [2, 3], [1, 5, 30, 4, 1]) ∧ through withoutVideos = through parentAhead :=
  ⟨parent_through, reply_through, less_through, videos_through⟩

/-- Each control changes just one predicted probability of a like. -/
theorem one_number_changed : replyMore = { parentAhead with likes := [(1, 0.25), (900, 0.125), (3, 0.375), (4, 0.5)] } ∧
    parentLess = { parentAhead with likes := [(1, 0.03125), (900, 0.125), (3, 0.0625), (4, 0.5)] } ∧ parentAhead.likes = [(1, 0.25), (900, 0.125), (3, 0.0625), (4, 0.5)] := ⟨rfl, rfl, rfl⟩

/-- **The scores behind it.** `PhoenixScorer` gets the posts without a prediction or a score, `VMRanker` gets them with their likes, and the selector gets them with the local score of the published
weights (`weight`). The posts of the response still have that score. The repost 2 has the like of 900, its original. -/
theorem scores_of_the_runs : report parentAhead = some (parentAhead.expected [1, 2] [1, 5, 30, 4, 3]) ∧ report replyMore = some (replyMore.expected [3, 2] [1, 5, 30, 4, 1]) ∧
    report parentLess = some (parentLess.expected [2, 3] [1, 5, 30, 4, 1]) := ⟨parent_report, reply_report, less_report⟩

/-! ## 4. The feed -/

/-- **The ordinary posts of the feed follow the like.** `get_for_you_feed` from its text, with each run as its Phoenix. -/
theorem other_posts_in_the_feed : posts (full parentAhead).stages 0 = some [1, 2] ∧ posts (full replyMore).stages 0 = some [3, 2] ∧ posts (full parentLess).stages 0 = some [2, 3] ∧
    posts (full withoutVideos).stages 0 = some [1, 2] := ⟨parent_feed, reply_feed, less_feed, videos_feed⟩

/-- What a feed and the run behind it have to do with each other: the request came back with the ordinary posts `ids`, they are from one finished run of the case, and that run shows `ps`. -/
def Shown (c : Case) (ids : List Nat) (ps : List (String × List Nat) × List Nat × List Nat) : Prop :=
  ∃ v outs t f, FullPostFeed.Example.answer (full c).stages 0 = .ok (v, outs) t ∧
    v = .ok (ServerProof.respondV (PathProof.Method.plain.header (server (full c).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
    tweets f.items = ids ∧ ∃ h t₁ q r₀ t₀, FromRun OuterComposition.Example.U (full c) (server (full c).stages) h t₁ f q r₀ ∧ ran_ c = .ok (StageProof.ResponseV r₀, []) t₀ ∧
      Report.ids ⟨turns t₀, r₀.selected.map see, r₀.filtered.map idOf⟩ = ps

/-- **Each feed is from the run of `one_like_decides`**, and not from another one with the same posts. -/
theorem feeds_from_these_runs : Shown parentAhead [1, 2] (same [2, 1, 3, 4], [1, 2], [1, 5, 30, 4, 3]) ∧ Shown replyMore [3, 2] (same [2, 1, 3, 4], [3, 2], [1, 5, 30, 4, 1]) ∧
    Shown parentLess [2, 3] (same [2, 1, 3, 4], [2, 3], [1, 5, 30, 4, 1]) :=
  ⟨behind _ (by decide) parent_feed parent_through, behind _ (by decide) reply_feed reply_through, behind _ (by decide) less_feed less_through⟩

end ReplyFeed
