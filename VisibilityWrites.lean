import VisibilityWritesProof.Example

/-!
# The seven two-phase hydrators, run from their text

`VisibilityStage` assumes for the eleven hydrators after `VFCandidateHydrator` that each does no more than its text may do (`Follows`), and proves it for four. The other seven have two
phases: `MutualFollowJaccardHydrator`, `TopicFeedbackContextHydrator`, `AiTrendFeedbackContextHydrator`, `VideoMediaHydrator`, `VideoEmbeddingHydrator`,
`ImmersiveAuthorEngagementCountsHydrator` and `ImmersivePostEngagementCountsHydrator`. Here their parsed `apply` is run, and the premise is proven for them.

* **The evaluator.** `VisibilityWrites.runApply` runs a parsed `apply` on posts and a fetched value. The post is a variable like any other, and any field can be written.
* **The premise, proven.** `computes_what_it_may`: what it computes from a text that `Fits` is among what `HydrationProof.Fields` lets the text do. `seven_fit`: all seven fit.
  `seven_follow`, `all_eleven_wired`: so `Follows` holds for the seven, and `Wired` for all eleven.
* **The stage.** `stage_returns` and `failed_lookup` are the theorems of `VisibilityStage` with that premise gone. Which of the eleven are on and what they fetch stays free.
* **It is not empty.** The `.._has_result` theorems: for posts with the fields that are written, and a fetched value of the shape of its Rust type, the evaluator has a result.
  The `.._run` theorems: the seven change posts. `following_writes_visibility`: a published text outside the eleven does write the three visibility fields, and the evaluator does so too.

What is assumed. None of the eleven that are on panics while it gets its data. Each post has a visibility reason, a readable action and a readable flag before the stage. The evaluators,
`Fields` and the conversion are written by hand. If the evaluator has no result, the posts count as unchanged. How a fetched value looks to the evaluator is an arbitrary function. Only
the action and the flag at each place are followed, and not the ID. `notes/VisibilityWrites.md` has the limits.

Upstream: xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. No text of it is copied here.
-/
namespace VisibilityWrites.Results

/-! ## 1. What a text computes, it may do -/

/-- **One statement or a whole loop body**, by induction on any covered text. -/
theorem statement_may : type_of% @VisibilityWrites.exec_may := @VisibilityWrites.exec_may
/-- **A whole `apply` that fits**, for any fetched value and any posts. -/
theorem computes_what_it_may : type_of% @VisibilityWrites.text_may := @VisibilityWrites.text_may
/-- **The seven published texts fit.** -/
theorem seven_fit : type_of% @VisibilityWrites.seven_fit := @VisibilityWrites.seven_fit
/-- For any text, the evaluator gives as many posts as before. -/
theorem no_post_lost : type_of% @VisibilityWrites.runApply_length := @VisibilityWrites.runApply_length

/-! ## 2. The premise of `VisibilityStage` -/

/-- **`Follows` for each of the seven**, whatever they fetch. -/
theorem seven_follow : type_of% @VisibilityWrites.seven_follow := @VisibilityWrites.seven_follow
/-- **The premise for all eleven**, in X's order. Four of them by the earlier theorem. -/
theorem all_eleven_wired : type_of% @VisibilityWrites.written_wired := @VisibilityWrites.written_wired
/-- So none of the eleven changes the action or the flag of a readable post. -/
theorem eleven_keep : type_of% @VisibilityWrites.written_keep := @VisibilityWrites.written_keep

/-! ## 3. The stage, without that premise -/

/-- **The stage returns, the conversion accepts every post, and both filters give this.** -/
theorem stage_returns : type_of% @VisibilityWrites.stage_returns := @VisibilityWrites.stage_returns
/-- **A failed lookup, from the stage to the decision.** -/
theorem failed_lookup : type_of% @VisibilityWrites.failed_lookup := @VisibilityWrites.failed_lookup

/-! ## 4. The evaluator has a result -/

/-- `MutualFollowJaccardHydrator` -/
theorem mutualFollowJaccard_has_result : type_of% @VisibilityWrites.mutualFollowJaccard_defined := @VisibilityWrites.mutualFollowJaccard_defined
/-- `TopicFeedbackContextHydrator` -/
theorem topicFeedbackContext_has_result : type_of% @VisibilityWrites.topicFeedbackContext_defined := @VisibilityWrites.topicFeedbackContext_defined
/-- `AiTrendFeedbackContextHydrator` -/
theorem aiTrendFeedbackContext_has_result : type_of% @VisibilityWrites.aiTrendFeedbackContext_defined := @VisibilityWrites.aiTrendFeedbackContext_defined
/-- `VideoMediaHydrator` -/
theorem videoMedia_has_result : type_of% @VisibilityWrites.videoMedia_defined := @VisibilityWrites.videoMedia_defined
/-- `VideoEmbeddingHydrator` -/
theorem videoEmbedding_has_result : type_of% @VisibilityWrites.videoEmbedding_defined := @VisibilityWrites.videoEmbedding_defined
/-- `ImmersiveAuthorEngagementCountsHydrator` -/
theorem immersiveAuthor_has_result : type_of% @VisibilityWrites.immersiveAuthor_defined := @VisibilityWrites.immersiveAuthor_defined
/-- `ImmersivePostEngagementCountsHydrator` -/
theorem immersivePost_has_result : type_of% @VisibilityWrites.immersivePost_defined := @VisibilityWrites.immersivePost_defined

/-! ## 5. The texts write -/

/-- One post gets a value. One without an answer and one after the last answer keep theirs. -/
theorem mutualFollowJaccard_run : type_of% @VisibilityWrites.mutualFollowJaccard_run := @VisibilityWrites.mutualFollowJaccard_run
/-- Two maps. A post without an entry loses its old value. -/
theorem topicFeedbackContext_run : type_of% @VisibilityWrites.topicFeedbackContext_run := @VisibilityWrites.topicFeedbackContext_run
/-- One map, by position. -/
theorem aiTrendFeedbackContext_run : type_of% @VisibilityWrites.aiTrendFeedbackContext_run := @VisibilityWrites.aiTrendFeedbackContext_run
/-- Three fields at once. -/
theorem videoMedia_run : type_of% @VisibilityWrites.videoMedia_run := @VisibilityWrites.videoMedia_run
/-- The answer `None` clears the old value. -/
theorem videoEmbedding_run : type_of% @VisibilityWrites.videoEmbedding_run := @VisibilityWrites.videoEmbedding_run
/-- The answer `Some(None)` clears the old value. -/
theorem immersiveAuthor_run : type_of% @VisibilityWrites.immersiveAuthor_run := @VisibilityWrites.immersiveAuthor_run
/-- The same for the counts of the post. -/
theorem immersivePost_run : type_of% @VisibilityWrites.immersivePost_run := @VisibilityWrites.immersivePost_run
/-- The control: another published text, which writes the action, the reason and the flag. -/
theorem vfFollowing_run : type_of% @VisibilityWrites.vfFollowing_run := @VisibilityWrites.vfFollowing_run
/-- **Fitting does not protect these fields.** The control fits as well, and `Fields` lists all three. -/
theorem following_writes_visibility : type_of% @VisibilityWrites.following_writes_visibility := @VisibilityWrites.following_writes_visibility
/-- **All eleven write**, one after another on one post, and its `Drop` stays. -/
theorem eleven_write : type_of% @VisibilityWrites.eleven_write := @VisibilityWrites.eleven_write
/-- **The premises can be met**, with all eleven run from their texts: two lookups fail, one post stays and one goes. -/
theorem stage_example : type_of% @VisibilityWrites.stage_example := @VisibilityWrites.stage_example

end VisibilityWrites.Results
