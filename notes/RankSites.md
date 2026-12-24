# Which stages the ranker calls, and where

`rank` in [`vm-ranker/scoring/mod.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs) scores the posts of a request in several stages. [RankOrder](RankOrder.md) proves in which order the scores pass through them. It reads the order from the results. `RankSites.lean` adds the calls themselves: where they stand in the text, and which of them a run makes. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

**Status: a draft. Lean has not compiled it, and no check has run on it.** The proofs were written by reading the sources of Lean 4.37.1 and of the modules that they use. Until CI has passed, take every theorem below as a plan. The target `ranker-1` stays open.

## Why results are not enough

`rank` could call the value model twice and throw the second value away. No score would change, so no theorem about scores can rule it out. `RankOrder.dpp_not_called` has the same limit: it shows that the answer without DPP is the same for every DPP, and the evaluator keeps no list of calls.

## The calls in the text

`sites` goes through a whole syntax tree and lists each call by name, with what stands around it. It knows nothing about the ranker. A call whose value is thrown away is listed like any other. `text_calls` gives the list for `rank`:

| Where | Calls, in order |
| --- | --- |
| At the start | `resolve_params`, `dpp_enabled` |
| In the branch for DPP, before the task | `error!` in an `if`. `apply_dpp_overrides`, `window_history` and `HashMap::new`, each in a `match` arm. Then `spawn_blocking` |
| In the closure of `spawn_blocking` | **`value_model::compute`**, `served_pre_dpp_scores`, **`negativity_demotion::apply`**, **`content_dedup::apply`**, **`critic::apply`**, `EmbeddingMemo::default`, **`dpp_model::rank_with_memo`**, `ranked_candidates` |
| In the closure of `map_err` | `format!` |
| After the branch | **`value_model::compute`**, `served_pre_dpp_scores`, **`negativity_demotion::apply`**, **`content_dedup::apply`**, **`critic::apply`**, `ranked_candidates` |

The stages are in bold. There are nine such places. The names of the stages stand nowhere else in the text, so none is passed on, renamed or shadowed. Besides a panic there is one way out before the end, the `return` of the branch for DPP.

## The calls of a run

A place in the text is not a call that happens. `log` lists the calls that a run of the evaluator makes, with their arguments. It is one more definition, so `every_text` ties it to the text and to the results. This holds for every text and not only for `rank`:

- **Order.** The calls of a run are calls of the text, in the same order, each place at most once.
- **None is missing.** Put other functions behind the names. If they give the same answers to the logged calls, the result is the same. The functions in `loose` have to stay, because their calls are not logged. These are the ones called in a `for` or in the closure of a method, or passed on by name.
- **None is made up.** If a logged call outside a blocking task panics, the function panics.

For `rank` this gives:

| Theorem | Content |
| --- | --- |
| `plain_calls` | The calls without DPP with all arguments, next to the result from `rank_order`. If there are rows, these are all calls at the start and after the branch |
| `dpp_calls` | The same with DPP. If there are rows, all calls of the task were made |
| `plain_without_dpp` | Without DPP any function may stand behind `rank_with_memo`, or none. This follows from the calls |
| `still_called` | A stage that is switched off is called and does nothing |
| `cut_short` | If content dedup panics, the critic is not called. If the runtime drops the task, the log ends before it |

`plain_calls` and `dpp_calls` have the conditions of `rank_order`. `RankOrder.conditions_met` shows that these can hold on both paths.

## The target

> rank applies value model, negativity demotion, content dedup, critic and DPP in that order on both its DPP and non-DPP paths.

| Reading | Answer |
| --- | --- |
| All five are called on both paths | **False**, in the text and in a run (`not_all_on_both`). Outside the branch for DPP the text has no call of `rank_with_memo` |
| The first four are called in this order on both paths, and DPP after them where it runs | This is what `stages_by_path` says, for every request that `rank_order` speaks of |

Which one is meant is for the owner of the repository to record. Until then no claim here discharges the target.

## Edited texts

| Edit | Results | List of calls |
| --- | --- | --- |
| Content dedup and the critic swapped on one path | Another score for one small request (`RankOrder.order_matters`) | Swapped on that path, unchanged on the other (`swap_is_seen`) |
| A second `value_model::compute` after the critic on the path without DPP, its value thrown away | **The same for every request** that `rank_order` speaks of | Ten calls of a stage and not nine, in the text and in the run (`extra_call_is_seen`) |

The second edit is the case that only the structure shows. That its results are the same rests on the value model being a function here. In Rust a second call would take time, and it could write its metrics again.

## Limits

- **The evaluator** in `ReplyPathProof/Semantics.lean` is written by hand. It is compared with rustc on samples and not proved. `sites` and `log` are written by hand too, and no run of rustc is compared with them.
- **Names are strings.** That `critic::apply` is the function in `critic.rs`, and not one behind another import, is not part of the text of `rank`.
- **Calls that are not listed.** `sites` lists calls by name. Methods such as `l1_codes`, `get` and `clamp` are not among them, and neither are constructors. `RankingConfig::author_rules` is passed to `map` and called there. It is in `loose`.
- **Calls that are not logged.** The log leaves out those in the closure of a method and in the body of a `for`. The body of `rank` has no `for`, and only `format!` is called by name in such a closure. `error!`, `format!` and `spawn_blocking` are in the list of the text and not in the log.
- **Preparation of DPP.** `dpp_calls` says that these calls come from the four places in the table, in this order. It does not say which of them a request reaches. In this model they always give an answer. If one could panic, the stages would not be called.
- **A panic in the task** ends the task and not `rank`, so the third statement of `every_text` leaves these calls out.
- **A dropped task** has no calls in the log. In reality it may have come some way.
- **Inside a stage** nothing is said about what it calls.

## The check

There is no new check. [`checks/RankReplyPath.py`](../checks/RankReplyPath.py) compares the results of the evaluator with rustc on 285 requests and 22 edits, and two of these are the swaps above. It does not see calls, and it does not have the edit with the extra call. That text was not given to rustc.

## Files

| File | Content |
| --- | --- |
| `RankSites.lean` | The statements |
| `RankSitesProof/Sites.lean` | The list of calls in a text |
| `RankSitesProof/Log.lean` | The calls of a run, and what they have to do with the text and the result |
| `RankSitesProof/Runs.lean` | The calls of `rank` on both paths |
| `RankSitesProof/Edited.lean` | The edit with the extra call, and small requests |
