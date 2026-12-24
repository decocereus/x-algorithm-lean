# From the stage after the selection to the two filters

[VisibilityStage.lean](../VisibilityStage.lean), [VisibilityStageProof/](../VisibilityStageProof), [checks/VisibilityStage.py](../checks/VisibilityStage.py)

**Status: not accepted. The Kernel job failed, and the repair has not been compiled.** [Run 51516406069](https://github.com/decocereus/x-algorithm-lean/actions/runs/51516406069) on Linux checked commit `115c2e1d` with Lean 4.37.1 on 24 December 2026.

| Part | Result |
| --- | --- |
| `checks/VisibilityStage.py` | Passed. The 12 hydrators write by the texts of the table, and 24 altered tables are noticed |
| `Frame`, `Order`, `Published`, `Filters`, `Plain`, and the 61 project modules that they import | Compiled with warnings as errors, replayed by `leanchecker` and audited. No axioms besides `propext`, `Classical.choice` and `Quot.sound` |
| `Example` | Failed: a name that is a keyword of Lean, a timeout, and seven proofs checked before Lean knew their text. Repaired after the run. No statement changed except for the name of a helper |
| `VisibilityStage.lean` | Skipped, because it imports `Example`. It has never been compiled |

So 14 of the 22 public theorems have a proof that passed, but not under their public names, which are in `VisibilityStage.lean`. The other eight are proven in `Example`: `conversion_needs`, `reason_needed`, `two_fields_not_enough`, `others_possible`, `lookups_differ`, `kept_and_removed`, `one_panics` and `video_written`. Of these, Lean has never seen the proof of `two_fields_not_enough`, because its statement did not parse. "Proven" below means that a theorem and a proof are written down. It counts only once a run passes with all files.

An agent has read the statements, the check and the logs, and no person has. The job had 68 modules and 13 claim files, and did not read upstream (`--no-source`), so it gives no coverage result. Nothing here discharges a target.

## The missing step

`stage_post` of [VisibilityTransfer](VisibilityTransfer.md) is about the post after the stage, and runs no stage. It has two premises: the action and the flag are as before, and the post can be converted. `failed_through_stage` of [FilterMissing](FilterMissing.md) gives the first one, and nothing gave the second.

Here the parsed `hydrate_post_selection` runs. `toFilters` takes what it gives, converts each post, and runs the parsed `VFFilter` and `AncillaryVFFilter`. That the conversion succeeds is a conclusion.

## Why the two fields are not enough

`conversion_needs`: `convert` accepts a value if and only if

1. it is a `PostCandidate`,
2. it has a field `visibility_reason`, and
3. its action and its flag can be read.

The two fields are only the third part. `two_fields_not_enough` has a stage of two hydrators. The lookup failed, the other hydrator meets the premise of `failed_through_stage`, and the stage returns a post with the old action and flag. The conversion refuses it, because the other hydrator gave a value of another type. `reason_needed` has a post without a reason. Rust's types exclude both. The type of values in the model does not, so it has to be said.

What is needed instead is in `Follows`: a hydrator gives a `PostCandidate` for a `PostCandidate`, and does no more than its text may do.

## What is proven

**X's list** ([Published.lean](../VisibilityStageProof/Published.lean)). For You gets its posts from the Phoenix pipeline.

- `hydrators_wired`: the types of the twelve hydrators after the selection, in order. The kernel reads them from the text of the constructor. `VFCandidateHydrator` is the first.
- `filters_wired`: `VFFilter` and `AncillaryVFFilter` are the first two filters after them. `outer_has_none`: the outer pipeline has no hydrators after its selection.
- `others_write_no_visibility`: none of the other eleven texts may write the action, the reason or the flag. `visibility_writes` is the control.
- `others_keep`: so each of the eleven keeps every readable list readable, with the same actions and flags.
- `four_copy`, `plain_follows_text`: four of the eleven only copy fields. For these `Follows` is proven of their text, as the evaluator runs it.

**The stage** ([Order.lean](../VisibilityStageProof/Order.lean), [Filters.lean](../VisibilityStageProof/Filters.lean)), for any client, any posts, any earlier actions and flags, and any answers of the eleven:

- `stage_in_order`, `stage_panics_iff`: the parsed stage gives what its hydrators give one after another. It panics exactly if one of those that run panics.
- `visibility_returns`: `VFCandidateHydrator` never panics in the model.
- `stage_returns`: if none of the eleven that are on panics, the stage returns a list, the conversion accepts all of it, and the theorem lists what both filters leave and remove.
- `stage_panics`: if one of them panics, there is no list and no filter runs. What happens to the request then is not covered. A panic is not a failed lookup: after an error the stage goes on.
- `failed_lookup`: the lookup for one post failed. After the stage it holds the action and the flag from before, and both filters keep it if and only if these let it stay. A post that held nothing stays. One that still held a `Drop` goes, although its lookup failed.

**The premises can be met** ([Example.lean](../VisibilityStageProof/Example.lean)): `others_possible` has eleven hydrators that meet them. In `kept_and_removed` they run with `VFCandidateHydrator` on three posts (`lookups_differ`):

| Post | Before | The lookup | After | Both filters |
| --- | --- | --- | --- | --- |
| 1 | nothing | failed | nothing | keep it |
| 2 | `Drop` | failed | `Drop` | remove it |
| 3 | `Drop` | answered `Allow` | `Allow`, flag false | keep it |

`one_panics` is the same stage with a panic in the last hydrator. `video_written` shows that one of the four does write its field.

## What is still assumed

- **Seven hydrators by premise.** `MutualFollowJaccardHydrator`, `TopicFeedbackContextHydrator`, `AiTrendFeedbackContextHydrator`, `VideoMediaHydrator`, `VideoEmbeddingHydrator`, `ImmersiveAuthorEngagementCountsHydrator` and `ImmersivePostEngagementCountsHydrator` have two phases. That their `apply` does no more than its text may do, in the sense of `HydrationProof.Fields`, is assumed. Their texts are not run here. In the example they write nothing.
- **Which panics there are.** The model has a panic only while a hydrator gets its data (`hydrate`, or `fetch` with two phases). One in `enable`, `update` or `apply` cannot be expressed, so "none of the eleven panics" does not speak about it.
- **Only the action and the flag are followed.** The theorems give both for each place of the list. They do not say that the post at a place still has its ID, or what its other fields are.
- **A stuck run counts as no change.** `runText` leaves the post as it was if the evaluator has no result, such as for a post without the field that is written.
- **What `Fields` means** is a definition. It is not proven to match Rust.
- **Before the stage each post holds an action and a flag**, each of which may be empty, and a reason. In Rust the types guarantee it. Which earlier values occur in a real request is not known here.
- **A type and its text.** That the text next to a type in `others` is the one of that type is by hand. `checks/VisibilityStage.py` compares it with X's files.
- **`enable`** of the visibility hydrator is a parameter. If it is off, the earlier values stay for every post. The same is allowed for the eleven.
- **The conversion and the evaluators** are written by hand. X's program has no conversion: the same Rust value goes on.
- **The clients and answers** are arbitrary functions, and those of the examples are made up. Nothing is said about what X's services answer.

## Not covered

- The three filters after these two: `AncestorVideoFilter`, `DedupConversationFilter`, `VideoCarouselFilter`. A post that both visibility filters keep may still go there.
- Everything before this stage and after these filters, so this says nothing about the whole feed.
- `run_stages` around the stage: that these filters get the output of this stage is the definition of `toFilters` here.
- Following. Its stage has other hydrators: `FollowingBlockedByHydrator`, then `VFFollowingCandidateHydrator` with two phases, then two of the four plain ones. `AuthorSocialgraphFilter` runs before `VFFilter`. No theorem here is about it.
- X's running service.

## The check

`checks/VisibilityStage.py` compares text only. Each type must have one implementation as a `Hydrator` or a `TwoPhaseHydrator`, as the table says, and its `update` or `apply` must be the text next to it. Four of the two-phase types also implement `CachedFetch`. That trait gets data and writes no post, so the check leaves it out. Equal text says nothing about its meaning. No Rust was compiled, and nothing here was compared with compiled Rust.

Upstream is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0. None of its text is copied here.
