# Seven two-phase hydrators, run from their text

[VisibilityWrites.lean](../VisibilityWrites.lean), [VisibilityWritesProof/](../VisibilityWritesProof), [checks/VisibilityWrites.py](../checks/VisibilityWrites.py)

**Status: the proofs pass, and so does the check in its present form. This is a result about the model, and no person has reviewed it.** Two runs on Linux passed on 24 December 2026, with Lean 4.37.1 and Rust 1.97.1. Agents read the statements, the check and the logs. Nothing here discharges a target.

- **[Run 51528484312](https://github.com/decocereus/x-algorithm-lean/actions/runs/51528484312)**, on commit `5ed7bcf6`: the proofs, an earlier version of the check, and `checks/VisibilityStage.py`.
- **[Run 51530306877](https://github.com/decocereus/x-algorithm-lean/actions/runs/51530306877)**, on commit `3e94bcb1`: only `checks/VisibilityWrites.py`, made stricter. No Lean file differs between the two commits, so the proofs were not run again.

In detail:

- **Kernel job**, in the first run: 73 modules and 13 claim files, which are `VisibilityWrites.lean` and what it imports. Each module compiled with warnings as errors, was replayed by `leanchecker`, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. `VisibilityWrites.lean` states 27 theorems.
- **Check jobs:** `checks/VisibilityWrites.py` passed in both runs, and `checks/VisibilityStage.py` in the first. See [the check](#the-check).
- **Changed since the second run:** this note and the gaps of the two claims. No Lean file and no check.
- **Not run:** the whole repository, in either run. The kernel job did not read upstream (`--no-source`), so it gives no coverage result.

An earlier run, [51524309905](https://github.com/decocereus/x-algorithm-lean/actions/runs/51524309905) on commit `5e9c8af7`, failed in the proofs of `expr_keeps` and `rounds_may` in `Follow.lean`. The repair changed these two proofs and no statement.

## The missing step

[VisibilityStage](VisibilityStage.md) follows a post from the stage after the selection to the two visibility filters. For the eleven hydrators after `VFCandidateHydrator` it has a premise, `Follows`: a hydrator gives a `PostCandidate` for a `PostCandidate`, and does no more than its text may do, as `HydrationProof.Fields` reads it. For four plain hydrators that was proven. For seven with two phases it was assumed, and in the example they wrote nothing.

Here their parsed `apply` is run, and the premise is proven.

| Hydrator | Goes over the posts with | Writes |
| --- | --- | --- |
| `MutualFollowJaccardHydrator` | `zip`, `if let` | `mutual_follow_jaccard` |
| `TopicFeedbackContextHydrator` | `enumerate`, `remove` on two maps | `topic_feedback_topic`, `topic_feedback_topic_id`, `grok_topics` |
| `AiTrendFeedbackContextHydrator` | `enumerate`, `remove` on a map | `ai_trend_name`, `ai_trend_id` |
| `VideoMediaHydrator` | `zip`, `if let` | `video_aspect_ratio`, `video_media_id`, `video_md5_hashes` |
| `VideoEmbeddingHydrator` | `zip` | `video_embedding` |
| `ImmersiveAuthorEngagementCountsHydrator` | `zip`, `if let` | `immersive_author_engagement_counts` |
| `ImmersivePostEngagementCountsHydrator` | `zip`, `if let` | `immersive_post_counts` |

## The evaluator

`runApply` in [Run.lean](../VisibilityWritesProof/Run.lean) runs a parsed `apply` on a list of posts and a fetched value. The post is a variable like the others, and `c.f = e;` writes any field. No field is protected.

Supported:

- one loop over `candidates.iter_mut().zip(e)` or `candidates.iter_mut().enumerate()`. `zip` stops at the shorter side;
- `c.f = e;`, `let p = e;`, `if let p = e { .. } else { .. }` and blocks, with the scope of variables;
- variables, fields, `None`, `Some(e)`, tuples, `&e` and whole numbers;
- `m.remove(&k)`, which takes the entry out of the map, and `o.map_or(d, |p| e)`;
- the patterns `x`, `_`, tuples and `Some(p)`.

Anything else has no result: other methods and calls, operators, `return`, `continue`, `*c = e`, and a write to a field that the value lacks.

## What is proven

**What a text computes, it may do** ([Follow.lean](../VisibilityWritesProof/Follow.lean)).

- `statement_may`: by induction on the text, for every statement that `Fields` covers. The post is still a `PostCandidate`, and the change is one that `Fields` lets the statement make.
- `computes_what_it_may`: the same for a whole `apply` that `Fits`, for any fetched value and any posts. `Fits` looks at the tree only: it is one loop, and the loop uses the post only in `c.f = e;`.
- `seven_fit`: the seven published texts fit. The kernel checks this on the parsed trees.
- `no_post_lost`: for any text, the evaluator gives as many posts as before.

**The premise** ([Published.lean](../VisibilityWritesProof/Published.lean)).

- `seven_follow`: `Follows` for the seven. `Free` holds what stays arbitrary: when a hydrator is on, what it fetches, whether that panics, and how the query and the fetched value look to the evaluator.
- `all_eleven_wired`: the premise `Wired others` for all eleven, in X's order. The four plain ones run their `update` by the earlier theorem.
- `eleven_keep`: so none of the eleven changes the action or the flag of a readable post.

**The stage.** `stage_returns` and `failed_lookup` are the theorems of VisibilityStage for these eleven. Neither has `Follows` or `Wired` as a premise. Their conclusions are the same:

- if none of the eleven that are on panics while it gets its data, the stage returns, the conversion accepts every post, and the theorem lists what `VFFilter` and `AncillaryVFFilter` leave and remove;
- after a failed lookup, the post at that place holds the action and the flag from before, and both filters keep it if and only if these let it stay.

## Why this is not empty

A hydrator that writes nothing meets `Follows` too. So does a run without a result, because it counts as no change. Three things exclude that.

1. **There is a result** ([Defined.lean](../VisibilityWritesProof/Defined.lean)). It holds for lists of any length, if the posts have the fields that are written and the fetched value has the shape of its Rust type: `mutualFollowJaccard_has_result`, `topicFeedbackContext_has_result`, `aiTrendFeedbackContext_has_result`, `videoMedia_has_result`, `videoEmbedding_has_result`, `immersiveAuthor_has_result` and `immersivePost_has_result`.
2. **The seven write** ([Example.lean](../VisibilityWritesProof/Example.lean)). The kernel runs each on two or three posts: `mutualFollowJaccard_run`, `topicFeedbackContext_run`, `aiTrendFeedbackContext_run`, `videoMedia_run`, `videoEmbedding_run`, `immersiveAuthor_run` and `immersivePost_run`. Values are set, replaced and cleared, and some posts have no answer. In `eleven_write` all eleven run one after another, fetched and applied as the stage does it, on a post with the 18 fields that they write. Each field changes, and the post keeps its `Drop`. `stage_example` is the whole stage with the same eleven, where two lookups fail, one post stays and one goes. It states the actions, the flags and the result of the filters, and not the 18 fields.
3. **A control.** `VFFollowingCandidateHydrator` belongs to another feed. Its `apply` writes the action, the reason and the flag. In `vfFollowing_run` the evaluator writes all three. `following_writes_visibility`: this text fits as well, and `Fields` lists all three fields. So the seven keep the visibility fields because of what their texts say.

## What is still assumed

- **No panic while getting data**, for each of the eleven that is on. A panic in `enable`, `update` or `apply` cannot be expressed.
- **The evaluators and `Fields` are written by hand.** They are not proven to match Rust. X's compiled hydrators are not proven to be hydrators of this form.
- **A run without a result counts as no change.** The stage then goes on with the posts as they were. Rust has no such step. The theorems about the stage do not require a result, so they also hold where the evaluator has none. The `.._has_result` theorems are about each text alone, for posts with the fields that it writes and a fetched value of the right shape. No theorem says that all eleven have a result in every run of the stage. `eleven_write` shows it for one example.
- **A post is a value in the evaluator**, and a `&mut` in Rust. So `let d = c;` would copy it, and a later write to `d` would miss the post. `Fits` refuses such texts, and none of the seven is one.
- **`read` is arbitrary.** The stage and the evaluator have different types of values. How a fetched value of one looks in the other is any function. That covers every shape, and says nothing about which one X's services give.
- **Before the stage** each post holds an action, a reason and a flag, each of which may be empty.
- **Only the action and the flag at a place are followed**, and not the ID or other fields.
- **A type and its text.** The table that puts a text next to each type is by hand. `checks/VisibilityStage.py` compares it with X's files.
- **The conversion** to the values of the filters is written by hand and not a step of X's program.

## Not covered

- `fetch`, `fetch_cached` and `merge` of the seven.
- The three later filters, the rest of the feed, Following and Ranked Following.
- `run_stages`: that the filters get the output of this stage is a definition.
- X's running service.

## The check

`checks/VisibilityWrites.py` compares the evaluator with compiled Rust. It passed in both runs above, on 1840 calls with 4385 posts. The seed is fixed, so the second run used the same values and adds no new samples. It uses `Run.lean` and `HydrationProof.Fields`, and does not check the theorems.

- The eight embedded texts must equal upstream.
- rustc compiles the eight `apply` functions unchanged, with upstream's `PostCandidate`. They run on random posts and fetched values, with more and with fewer answers than posts. All fields of all posts must equal what `runApply` gives, and it must have a result every time.
- In Rust, the seven must keep the three visibility fields, and the control must change them. `Fields` must list none of the three for the seven, and all three for the control.
- 15 edited copies must change the compiled result, and the evaluator must give the same new result. Three of them write a visibility field. `Fields` must read each of the three, and must add exactly that field to what the published text writes.
- Eight texts with an unsupported operation must be read by the parser and then have no result, which the check calls `stuck`. A text that the parser does not read is `unread`. It would say nothing about the evaluator, so it fails the check. rustc does not compile these eight.
- The same template with a supported operation must have its result, so the eight are not stuck because of the template or the input. That result is written by hand, and rustc does not compile this text either.

**The first run.** Its version of the check accepted `unread` for the eight, and accepted a harmful edit that `Fields` could not read. An extra step of that run excluded both.

**The second run.** The check in its present form requires this itself, and it passed. The three harmful edits added exactly `drop_ancillary_posts`, `visibility_reason` and `visibility_action` to what the published texts write. `Fields` listed all three for the control, which `following_writes_visibility` also proves. The supported text had its result. All eight unsupported texts were `stuck`, and none was `unread`.

Random values are samples and no proof. Types from other crates are stand-ins with one number.

Upstream is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0. None of its text is copied here.
