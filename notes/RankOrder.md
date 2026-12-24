# In which order the ranker calls its stages

`rank` in [`vm-ranker/scoring/mod.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs) scores the posts of a request in several stages. It has one path with DPP, the step that reorders posts for variety, and one without. `RankOrder.lean` says in which order each path calls the stages. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

**Status: draft. No Lean run has compiled these files yet, and nobody has reviewed them.** The target `ranker-1` stays open.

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
- **Order.** Each step gets the scores that the one before it gave. This holds for any functions as stages, so the order does not rest on what a certain stage does.
- **Optional stages.** Demotion and content dedup change nothing without parameters or with their switch off. The critic also needs a weight that is finite and not zero, a pool size that is not zero, and a list that is not empty.
- **Fallback.** If the value model gives no output, step 2 starts from the scores that were sent. In the source that happens if `rank` does not ask for one, or if there are no parameters. This was read and is not proved here.
- **Panic.** A step that panics ends the sequence. Without DPP there is then no answer at all. With DPP the steps run in a blocking task, and `rank` returns an `Err`.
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

There is no check of its own. [`checks/RankReplyPath.py`](../checks/RankReplyPath.py) compares the same parsed functions with rustc. One of its edits exchanges content dedup and the critic on the path without DPP. **The same edit on the path with DPP is run by Lean only.** `VerifyAll.py` compiles the files here and checks their axioms.

## Files

| File | Content |
| --- | --- |
| `RankOrder.lean` | The statements |
| `RankOrderProof/Order.lean` | The sequence, and why both paths are this sequence |
| `RankOrderProof/Edited.lean` | The two edited texts |
| `RankOrderProof/Cases.lean` | The request with three posts, and its conditions |
