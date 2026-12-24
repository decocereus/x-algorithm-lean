# Seven two-phase hydrators, run from their text

[VisibilityWrites.lean](../VisibilityWrites.lean), [VisibilityWritesProof/](../VisibilityWritesProof), [checks/VisibilityWrites.py](../checks/VisibilityWrites.py)

**Status: a draft. The comparison with Rust passes, and the proofs do not count yet.** This is about the model. Nothing here discharges a target.

In run [51524309905](https://github.com/decocereus/x-algorithm-lean/actions/runs/51524309905) on Linux, on snapshot `5e9c8af7` with Lean 4.37.1, both check jobs passed, this one and the one of VisibilityStage. The kernel job failed. It compiled, audited and replayed 68 of 73 modules, `Run.lean` among them. `Follow.lean` had two errors, in the proofs of `expr_keeps` and `rounds_may`. The four files that need it, `Published.lean`, `Defined.lean`, `Example.lean` and `VisibilityWrites.lean`, were skipped and have never been compiled.

Both proofs have been changed since, and no statement. The changed file has not been compiled. Count no theorem below before a run passes for all 73 modules.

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
- **A run without a result counts as no change.** The theorems about the stage do not require a result. For which values there is one is said above.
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

`checks/VisibilityWrites.py` compares the evaluator with compiled Rust. It passed in the run above, on 1840 calls with 4385 posts. It uses `Run.lean` and `HydrationProof.Fields`, and none of the files that failed or were skipped. So it says nothing about the theorems.

- The eight embedded texts must equal upstream.
- rustc compiles the eight `apply` functions unchanged, with upstream's `PostCandidate`. They run on random posts and fetched values, with more and with fewer answers than posts. All fields of all posts must equal what `runApply` gives, and it must have a result every time.
- In Rust, the seven must keep the three visibility fields, and the control must change them.
- 15 edited copies must change the compiled result, and the evaluator must give the same new result. Three of them write a visibility field, and `Fields` must say so.
- Eight texts with an unsupported operation must have no result.

Random values are samples and no proof. Types from other crates are stand-ins with one number.

Upstream is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0. None of its text is copied here.
