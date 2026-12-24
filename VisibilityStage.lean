import VisibilityStageProof.Example

/-!
# From the parsed stage after the selection to the two visibility filters

`VisibilityTransfer.stage_post` runs no stage. It assumes that the post after the stage has the old action and flag, and that it can be converted. Here the parsed `hydrate_post_selection`
runs, the conversion gets the posts that it returns, and both are proven.

* **Why the two fields are not enough.** `conversion_needs`: a post is accepted exactly if it is a `PostCandidate`, has a reason, and has an action and a flag that can be read.
  `two_fields_not_enough`: a stage that leaves both fields alone, returns, and whose post is refused.
* **X's list.** `hydrators_wired`: the kernel reads the twelve types from the text of Phoenix's constructor. `others_write_no_visibility`: none of the eleven texts after
  `VFCandidateHydrator` may write the action, the reason or the flag.
* **The stage.** `stage_returns`: if none of the eleven panics, the stage returns, the conversion accepts every post, and this is what `VFFilter` and `AncillaryVFFilter` leave and
  remove. `stage_panics`: if one panics, there is no list. `failed_lookup`: a post whose lookup failed goes through both filters by what it held before.
* **The premises can be met.** `kept_and_removed`: two failed lookups in one stage, one post kept and one removed.

What is assumed. Each input post has a visibility reason field, a readable action and a readable flag. The action and flag can be empty. Each of the eleven gives a `PostCandidate` for a `PostCandidate` and does no more than its text may
do (`Follows`). For four of them this is proven of their text, run by the evaluator (`plain_follows_text`). For the seven with two phases it is a premise. The evaluators and `convert`
are written by hand. The three later filters, Following and the rest of the feed are not covered. `notes/VisibilityStage.md` has the limits.

Upstream: xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. No text of it is copied here.
-/
namespace VisibilityStage.Results

/-! ## 1. What the conversion needs -/

/-- **A post is accepted exactly if it has the right type, a reason, and a readable action and flag.** -/
theorem conversion_needs : type_of% @VisibilityStage.accepts_exactly := @VisibilityStage.accepts_exactly
/-- A post with both fields and no reason is refused. -/
theorem reason_needed : type_of% @VisibilityStage.reason_needed := @VisibilityStage.reason_needed
/-- **A stage that keeps both fields, and a post that is refused.** -/
theorem two_fields_not_enough : type_of% @VisibilityStage.two_fields_not_enough := @VisibilityStage.two_fields_not_enough

/-! ## 2. The hydrators that X lists -/

/-- **The twelve types, in order**, from the text of the constructor. -/
theorem hydrators_wired : type_of% @VisibilityStage.wired_names := @VisibilityStage.wired_names
/-- The two visibility filters come first after them. -/
theorem filters_wired : type_of% @VisibilityStage.wired_filters := @VisibilityStage.wired_filters
/-- The outer pipeline has no hydrators after its selection. -/
theorem outer_has_none : type_of% @VisibilityStage.outer_has_none := @VisibilityStage.outer_has_none
/-- **None of the eleven others may write one of the three fields.** -/
theorem others_write_no_visibility : type_of% @VisibilityStage.others_spare := @VisibilityStage.others_spare
/-- The control: `VFCandidateHydrator` may write exactly these. -/
theorem visibility_writes : type_of% @VisibilityStage.visibility_writes := @VisibilityStage.visibility_writes
/-- **So they keep readable posts readable**, if they do no more than their texts may do. -/
theorem others_keep : type_of% @VisibilityStage.others_keep := @VisibilityStage.others_keep
/-- Four of the eleven only copy fields. -/
theorem four_copy : type_of% @VisibilityStage.four_copy := @VisibilityStage.four_copy
/-- **For these the premise is proven**, of the text as the evaluator runs it. -/
theorem plain_follows_text : type_of% @VisibilityStage.plain_follows := @VisibilityStage.plain_follows

/-! ## 3. The stage -/

/-- **The parsed stage runs its hydrators in order**, or panics. For any hydrators. -/
theorem stage_in_order : type_of% @VisibilityStage.post_in_order := @VisibilityStage.post_in_order
/-- It panics exactly if one of those that run panics. -/
theorem stage_panics_iff : type_of% @VisibilityStage.in_order_none := @VisibilityStage.in_order_none
/-- The visibility hydrator does not panic, in the model. -/
theorem visibility_returns : type_of% @VisibilityStage.visibility_returns := @VisibilityStage.visibility_returns
/-- **The stage returns, the conversion accepts, and both filters give this.** -/
theorem stage_returns : type_of% @VisibilityStage.stage_returns := @VisibilityStage.stage_returns
/-- **The stage panics, and no filter runs.** -/
theorem stage_panics : type_of% @VisibilityStage.stage_panics := @VisibilityStage.stage_panics
/-- **A failed lookup, from the stage to the decision.** -/
theorem failed_lookup : type_of% @VisibilityStage.failed_lookup := @VisibilityStage.failed_lookup

/-! ## 4. The premises can be met -/

/-- Eleven hydrators with X's texts. Four run them, and seven write nothing. -/
theorem others_possible : type_of% @VisibilityStage.company_wired := @VisibilityStage.company_wired
/-- Two lookups fail, and one is answered. -/
theorem lookups_differ : type_of% @VisibilityStage.page_replies := @VisibilityStage.page_replies
/-- **After a failed lookup one post stays, and one goes.** -/
theorem kept_and_removed : type_of% @VisibilityStage.kept_and_removed := @VisibilityStage.kept_and_removed
/-- The same stage, with a panic. -/
theorem one_panics : type_of% @VisibilityStage.one_panics := @VisibilityStage.one_panics
/-- One of the four does write its field. -/
theorem video_written : type_of% @VisibilityStage.video_written := @VisibilityStage.video_written

end VisibilityStage.Results
