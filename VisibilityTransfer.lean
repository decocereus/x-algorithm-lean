import VisibilityTransferProof.Example

/-!
# The step from the visibility lookup to the two filters, computed

`FilterMissing` proves what the two visibility hydrators leave in a post, and what `VFFilter` and `AncillaryVFFilter` do with a post. The hydrators and the filters run in two
evaluators, and `FilterMissing.Same`, a premise for each post, joined them. Here a function converts the posts, and `Same` is proven for what it gives.

* **The conversion.** `conversion_exact`, `conversion_refuses`, `conversion_preserves`: it accepts a PostCandidate with a reason field, a published action or none, and a flag or none.
  It copies the action and flag. Anything else is refused, and one refused post stops the list (`list_refused`).
* **The filters.** `filters_after_conversion`: for every list of such posts, which posts the two parsed filters leave and remove, in order.
* **The hydrators.** `for_you_to_filters`, `following_to_filters`: from the parsed lookup of each feed to that result, for any client, any posts and any earlier values.
  `after_failure`, `after_no_entry`, `after_answer`: what the three kinds of reply do to earlier values.

What is assumed. The two evaluators and `convert` are written by hand. `convert` is a model of the step from one evaluator to the other. In X's program there is no such step: the same
Rust value goes on. Only the visibility hydrator runs between the earlier values and the filters. Which earlier values occur, what other hydrators, filters and scorers do in between, and
what the clients answer is not covered. `notes/VisibilityTransfer.md` has the limits.

Upstream: xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. No text of it is copied here.
-/
namespace VisibilityTransfer.Results

/-! ## 1. The conversion -/

/-- **What the conversion accepts, and what it gives.** -/
theorem conversion_exact : type_of% @VisibilityTransfer.convert_exact := @VisibilityTransfer.convert_exact
/-- **Everything else is refused.** -/
theorem conversion_refuses : type_of% @VisibilityTransfer.refused_exact := @VisibilityTransfer.refused_exact
/-- **The action and the flag are preserved, and `Same` holds.** -/
theorem conversion_preserves : type_of% @VisibilityTransfer.convert_preserves := @VisibilityTransfer.convert_preserves
/-- `Same` follows from the conversion alone. -/
theorem conversion_same : type_of% @VisibilityTransfer.convert_same := @VisibilityTransfer.convert_same
/-- When the conversion of `checks/FilterMissingRust.py` is this one. Its two readers are premises. -/
theorem checker_agrees : type_of% @VisibilityTransfer.checker_agrees := @VisibilityTransfer.checker_agrees
/-- Examples of refused values, and a control. -/
theorem refuses_malformed : type_of% @VisibilityTransfer.refuses_malformed := @VisibilityTransfer.refuses_malformed

/-! ## 2. The filters -/

/-- **Every list of posts through the conversion and both parsed filters.** -/
theorem filters_after_conversion : type_of% @VisibilityTransfer.late_source := @VisibilityTransfer.late_source
/-- **One post that cannot be read stops the list.** -/
theorem list_refused : type_of% @VisibilityTransfer.late_refuses := @VisibilityTransfer.late_refuses

/-! ## 3. The hydrators -/

/-- **For You: from the lookup through both filters.** -/
theorem for_you_to_filters : type_of% @VisibilityTransfer.for_you_late := @VisibilityTransfer.for_you_late
/-- **Following: from the lookup through both filters.** -/
theorem following_to_filters : type_of% @VisibilityTransfer.following_late := @VisibilityTransfer.following_late
/-- What every place holds after the hydrator of For You. -/
theorem for_you_looks : type_of% @VisibilityTransfer.for_you_looks := @VisibilityTransfer.for_you_looks
/-- What every place holds after the hydrator of Following. -/
theorem following_looks : type_of% @VisibilityTransfer.following_looks := @VisibilityTransfer.following_looks
/-- For You, one post among any others. -/
theorem for_you_post : type_of% @VisibilityTransfer.for_you_post := @VisibilityTransfer.for_you_post
/-- For You, one post whose lookup failed. -/
theorem for_you_failed : type_of% @VisibilityTransfer.for_you_failed := @VisibilityTransfer.for_you_failed
/-- Following, one post among any others. -/
theorem following_post : type_of% @VisibilityTransfer.following_post := @VisibilityTransfer.following_post
/-- After the stage, assuming the action and flag are unchanged and the output post can be converted. -/
theorem stage_post : type_of% @VisibilityTransfer.stage_post := @VisibilityTransfer.stage_post
/-- **After an error, the earlier values stay.** -/
theorem after_failure : type_of% @VisibilityTransfer.settled_failed := @VisibilityTransfer.settled_failed
/-- **Without an entry, the action is cleared.** -/
theorem after_no_entry : type_of% @VisibilityTransfer.settled_absent := @VisibilityTransfer.settled_absent
/-- An answer replaces both. -/
theorem after_answer : type_of% @VisibilityTransfer.settled_answered := @VisibilityTransfer.settled_answered
/-- The premise on earlier values can be met with every action and flag. -/
theorem earlier_values_possible : type_of% @VisibilityTransfer.post_looks := @VisibilityTransfer.post_looks
/-- The three kinds of reply occur in the model. -/
theorem three_answers : type_of% @VisibilityTransfer.three_answers := @VisibilityTransfer.three_answers

end VisibilityTransfer.Results
