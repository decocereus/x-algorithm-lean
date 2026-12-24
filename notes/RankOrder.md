# In which order the ranker calls its stages

`rank` in [`vm-ranker/scoring/mod.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs) scores the posts of a request in several stages. It has one path with DPP, the step that reorders posts for variety, and one without. `RankOrder.lean` says in which order each path calls the stages. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

**Status: the proofs and the comparison passed. The target `ranker-1` stays open.** [Run 51508770659](https://github.com/decocereus/x-algorithm-lean/actions/runs/51508770659) on Linux tested commit `8a3e2dc7` with Lean 4.37.1 and Rust 1.97.1 on 24 December 2026.

| Part | Result |
| --- | --- |
| The 4 modules here and the 131 that they import | Compiled with warnings as errors, and passed the kernel again in leanchecker |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` |
| Comparison with rustc, with the exchange of content dedup and the critic on both paths | Passed on 285 requests and 22 edits, with the check as it is in the repository. See [The check](#the-check) |
| The claims of this file | Accepted at the levels that they state. None closes a target |

It was a run for these modules only, not `VerifyAll.py` on the whole repository. An agent other than the author has read the statements against the source. No person has.

## The target

> rank applies value model, negativity demotion, content dedup, critic and DPP in that order on both its DPP and non-DPP paths.

The sentence can be read in two ways. This proof answers both and does not choose.

| Reading | Answer |
| --- | --- |
| All five run on both paths | **False.** The path without DPP does not call it (`dpp_not_called`). `not_on_both` has two requests that get their rows although DPP would panic on any input: one to a server without DPP, and a topic request to a server with it |
| The first four run in this order on both paths, and DPP comes last where it runs | This is what `rank_order` says, if "applies" means that `rank` calls the stage. A stage that is switched off is called and does nothing |

Which one is meant is for the owner of the repository to record. Until then no claim here discharges the target.

## What `rank_order` says

| Step | With DPP | Without DPP |
| --- | --- | --- |
| 1 | The value model | The same |
| 2 | Negativity demotion | The same |
| 3 | Content dedup | The same |
| 4 | The critic | The same |
| 5 | DPP gets the scores after the critic, and its list is final | Each missing score becomes 0.0 |
| 6 | The rows | The same |

- **Which path.** The one with DPP is taken exactly if the server has DPP and `dpp_enabled` allows it. Without parameters it does. With them it needs `DppEnabled`, and for a topic request also `TopicDppEnabled`.
- **Not called.** `dpp_not_called` compares answers. The evaluator keeps no list of calls. It does pass on a panic from every call outside the blocking task, and the path without DPP has no such task. So a call to a DPP that panics would show there. This is an argument about the evaluator and not a theorem.
- **Order.** Each step gets the scores that the one before it gave. This holds for any functions as stages, so the order does not rest on what a certain stage does.
- **Optional stages.** Demotion and content dedup change nothing without parameters or with their switch off. The critic also needs a weight that is finite and not zero, a pool size that is not zero, and a list that is not empty.
- **Fallback.** If the value model gives no output, step 2 starts from the scores that were sent. In the source that happens if `rank` does not ask for one, or if there are no parameters. This was read and is not proved here.
- **Panic.** A step that panics ends the sequence. Making the rows is a step too: it panics if the value model has fewer weighted scores, or fewer lists of heads, than there are rows. Without DPP there is then no answer at all. With DPP the steps run in a blocking task, and `rank` returns an `Err`.
- **Dropped task.** If the runtime gives up that task, `rank` returns an `Err`, whatever the steps would have given.

## Order of the calls and order of the work

The theorem is about the calls in `rank`. It does not say in which order things happen inside a stage, or that nothing happens before the first one.

- **Before the value model**, on the path with DPP, `rank` already sets up DPP: its settings, the history of the window, and the semantic codes for it. Only the call that ranks comes last. A panic in that preparation is not covered.
- **Inside the value model** there are more steps, for example the author rules and the correction by debias. All of them are one step here. [ScoringInputs](ScoringInputs.md) has its text.
- **Inside the later stages.** Demotion, content dedup and the critic each sort or select the scores that they get. Those orders are not the order of the stages. [RankContentDedup](RankContentDedup.md) has the rule of content dedup.
- **Early returns.** The critic can also stop after its switches, for example with fewer than two eligible posts. That is part of its body, which is open here.

## What a change of order does

`order_matters` runs one request with three posts, whose value-model scores are 6, 8 and 3. Content dedup takes posts 1 and 2 for repeats and keeps the better one. The critic adds 3 to post 1 if it still has a score. The DPP of the example adds 100 to each score that it gets. These four are made up.

| Text | Post 1 | Post 2 | Post 3 |
| --- | ---: | ---: | ---: |
| Published, without DPP | 0 | 8 | 3 |
| Critic before content dedup, without DPP | 9 | 0 | 3 |
| Published, with DPP | 0 | 108 | 103 |
| Critic before content dedup, with DPP | 109 | 0 | 103 |

The other order keeps the other post. The edited texts are made in Lean from the published text by exchanging the two calls on one path, and they go through the same parser. Each edit leaves the other path as it was.

## Conditions

- `Holding`: the server has parameters exactly if it has a config, and the table has the 20 values that the texts read, each with its type.
- `ModelGives`: the value model gives an output, no output, or a panic. A value model that never answers is not covered.
- `Fits`, on the path with DPP only: the overrides in the request are 32-bit numbers, and `0.0 <= 1.0`, so that `clamp` does not panic.

`conditions_met` shows that they hold together on both paths, with content dedup and the critic on.

## What is assumed

- **The Rust meaning** in `ReplyPathProof/Semantics.lean` is written by hand. It is compared with rustc on samples and not proved. Functions are linked by name.
- **The runtime.** `spawn_blocking` is a model of tokio in a build that unwinds on a panic.
- **The bodies of the stages** after their switches are functions of the scores alone. The metrics that they write are not modelled.

All theorems follow from `rank_source`, `dpp_source` and `model_panics` in [RankReplyPath](RankReplyPath.md). Its other limits apply here too.

## The check

[`checks/RankReplyPath.py`](../checks/RankReplyPath.py) compares 285 requests and 22 edits. Two edits swap content deduplication and the critic, one on each ranking path. The last 32 requests are there for the swap with DPP: 16 with 14 posts and 16 with 32, all with DPP, content deduplication and the critic enabled. [The first successful run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51504590255) added them and the second swap in its workflow. Now they are in the checker, and the run above gave the same results.

| Content dedup and the critic swapped | Requests with another result, of 285 |
| --- | ---: |
| On the path without DPP | 2 |
| On the path with DPP | 6 |

Rustc and the evaluator agreed on all eight. These are made-up requests, so the numbers do not say how often the order matters for real ones.

- **Why more requests.** The stand-in for DPP returns eleven settings first and the scores after them, so only a longer list shows a score. In [an earlier run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51500757354) the swap with DPP changed none of the first 253 requests. Those are the same now, so the 6 are among the 32 new ones.
- **Why not all 32.** The switches are on in all of them, but the list from the stand-in has a random length and can be empty or end before the first score. Both orders can also give the same scores.
- **What is compared.** What the bodies of demotion, content dedup and the critic do is recorded from rustc and given to the evaluator. So the comparison is about the order and about which scores each stage gets, and not about those bodies. DPP itself is a stand-in on both sides.
- **What a later run repeats.** `VerifyAll.py` compiles the files here, checks their axioms and runs the check as it is in the repository. This includes both swaps.

## Files

| File | Content |
| --- | --- |
| `RankOrder.lean` | The statements |
| `RankOrderProof/Order.lean` | The sequence, and why both paths are this sequence |
| `RankOrderProof/Edited.lean` | The two edited texts |
| `RankOrderProof/Cases.lean` | The request with three posts, and its conditions |
