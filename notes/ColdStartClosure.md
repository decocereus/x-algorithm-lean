# Author cold start: ages from the call, and the rank that comes back

`ColdStartSelection.lean` proves that `apply_with_decisions` lifts at most one post, and only one that passes every gate. It says that the age came from the clock at *some* moment. `ColdStartClosure.lean` proves that this moment is inside the call, and follows the recorded rank to the posts that `VMRanker` returns. Both run the text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

**Status: `home-scoring-2` stays open, and the seven theorems are still drafts.** In the [second run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51504588455), `Ticks.lean`, `Run.lean` and `InCall.lean` passed the build, the audit and the kernel replay. `Rank.lean` failed at one step, because two imported tactics are called `steps` and Lean took the wrong one. So `ColdStartClosure.lean`, which states the theorems, has never been compiled. `Rank.lean` now names the right tactic, and that version has not been compiled either. Both checks against rustc passed in that run. If a new run passes, a reviewer still has to decide what "assigns the stated lift rank" means. See [Two readings of the rank](#two-readings-of-the-rank).

```sh
python3 -B checks/ColdStartSelection.py /path/to/x-algorithm
python3 -B checks/RankerOutcome.py /path/to/x-algorithm
```

There is no new check. The first one already compares the number of clock readings and draws between rustc and Lean, and each reading depends on how many came before. The second one runs the stage around `VMRanker`.

## Why the moment matters

The code reads the clock once for each post that gets as far as the age gate. In the evaluator a counter, the tick, goes up with each reading and each draw, and the clock may give another age at every tick.

The older contract allows an age from any tick, also one from before the call. It would accept a lift of a post that was young enough yesterday. The code does not do that. `in_call` says that a call from tick `t` to tick `t'` uses the age that the clock gives at a tick `u` with `t ≤ u < t'`, and `no_age_no_lift` shows the difference: if every age from `t` on is too old, nothing is lifted, whatever the clock gave before.

## Theorems

| Theorem | Statement |
| --- | --- |
| `in_call` | The parsed `apply_with_decisions` returns, at a tick that is not before its start. `InCall` holds: the whole of `ColdStartSelection.Contract`, and the lifted post passed every gate at an age of this call. If the code looked and lifted nothing, no post passed at the ages of this call. |
| `lifted_gates` | The gates of the lifted post one by one, with that age. |
| `no_age_no_lift` | No age that is young enough from the start on means no lift and no changed score. |
| `recorded_rank` | The parsed `lift_to_rank` gives the recorded rank for the lifted post and `None` for every other index. |
| `returned_rank` | The parsed `Scorer::run`, `VMRanker::score`, `update_all` and `update`. If the stage returns, at most one post has a `cold_start_lift_to_rank`. It is the post lifted by the call that starts when the stage starts, it passed every gate at an age of that call, and the number is the recorded rank. A recorded lift always arrives. |
| `later_updates_keep_rank` | The parsed `update` of the other four scorers leaves the field as it is. |
| `rank_is_not_a_place` | The post can end before the recorded rank, or after it. |

"At most one" is in the types and in a theorem. An `Outcome` has room for one lift, and `Contract.kept` says that no other score moved. For the returned posts it is `Ranked.one`. This is about one call. A lift is a record and may leave the score as it was, if the post already scored at least as high as the target.

## Two readings of the rank

| "Assigns the stated lift rank" as | Result |
| --- | --- |
| the number that the code records for the lifted post | Proved. It is in the drawn range, the score at that place was the target, and it comes back in `cold_start_lift_to_rank`. Not stated: that it equals the number that `random_range` gave. At the published defaults the range holds only 15. |
| the place where the post ends | False. `rank_is_not_a_place` has a post that records rank 15 and ends first, and a raised one that ends at index 16. |

The field is called `cold_start_lift_to_rank`, which fits the first reading. That is an argument and not a proof, so the choice is left to the review. What does hold of the order is `ColdStartSelection.order_after`: after a lift with rank `r`, at most `r` scores are higher. It needs finite scores and the order laws of `Numbers`, which the theorems here do not.

## Assumptions

They are hypotheses of the theorems, not axioms.

| Name | Content |
| --- | --- |
| `Laws` | `total_cmp` is a total order, `random_range(lo..hi)` stays in its range, and `as usize` fits in 64 bits. |
| `Table` | The switches that the code reads are in the table with their declared types, and the four `u32` ones that are cast fit in `u32`. |
| `Counts` | Follower counts fit in `i32`. |
| Equal lengths | As many scores as posts. `returned_rank` does not assume this, because `local_scores` makes one score for each post. |
| `RankerOutcome.Setting` | For `returned_rank`: the first three, and the same about the switches of the ranker. |

The clock, draws, Beta samples, author rules, value model and every service reply are arbitrary.

## Limits

- **The meaning of Rust is a definition.** It is compared with rustc on samples and not proved against it. The links between functions are written by hand in `ColdProof/Model.lean` and `OutcomeProof/Model.lean`.
- **A tick is an order and not a time.** Nothing says that an age is right, that ages grow, or how long a call takes. `duration_since_creation_opt` is not in the release and is a stand-in.
- **The tick is not tied to the reading.** Draws use ticks too. The theorems say that the post passes with what the clock gives at a tick of the call, and not that this tick was the reading for that post. The proof uses that reading, but the statement does not keep it.
- **The rank is not tied to the draw.** The proof uses the drawn number, but the statement keeps only its range and the target score.
- **No age for a post that failed before.** The code does not ask the clock about a reply, a repost, a large account or an author in the wrong group. For such a post `ClockIn` names an age from `t` on and no upper bound. No age could make it pass.
- **Draws have no ticks here.** `Draws` still says "at some tick". No gate depends on a draw, only the choice between posts that passed.
- **The stage may not return.** It can panic, or wait for a service for ever. Then no post comes back and nothing is said about ranks.
- **The rank is about the local scores.** If the ranker answers, its score replaces the local one, and the rank stays. So a returned post can have a rank and a score that never was the target.
- **One stage.** `returned_rank` starts and ends at `VMRanker`. `later_updates_keep_rank` is about single updates. The whole list of scorers, later filters and selectors, and the rank that is sent to the ranker are not joined here.
- **Live behaviour is not known.** X's switches, experiments and pools are not in the release.

## How it is built

`ColdStartSelection.Contract` is unchanged, because the closed target `home-scoring-3` relies on it. `InCall` holds it and adds the ticks.

1. `ColdStartClosureProof/Ticks.lean`: `filter` and `map` over a list, where each step may read the clock or draw. The tick does not go down, and each reading lies between the first and the last tick. Then `sample_reward` and `pick_thompson`.
2. `ColdStartClosureProof/Run.lean`: `apply_cold_start`, `decide` and `apply_with_decisions`.
3. `ColdStartClosureProof/InCall.lean`: `InCall`.
4. `ColdStartClosureProof/Rank.lean`: `local_scores`, `score` and the stage, for the one call that they make.

Many steps in 1, 2 and 4 repeat those of `ColdProof` and `OutcomeProof`, whose theorems hide the tick.
