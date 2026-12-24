# Author cold start: ages from the call, and the rank that comes back

`ColdStartSelection.lean` proves that `apply_with_decisions` lifts at most one post, and only one that passes every gate. It says that the age came from the clock at *some* moment. `ColdStartClosure.lean` proves that this moment is inside the call, and follows the recorded rank to the posts that `VMRanker` returns. Both run the text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

**Status: the seven theorems are checked. They do not close `home-scoring-2`, and [ColdStartTrace](ColdStartTrace.md#the-review) does, for the recorded rank.** In the [third run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51507695482), `ColdStartClosure.lean` and the 89 modules it needs passed the build, the axiom audit and the kernel replay, and both checks against rustc passed. The four claims reach every function they name on their own, without the claim that closes `home-scoring-3`. An independent reader then compared these statements with the target and did not close it with them. See [The review](#the-review).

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
| the number that the code records for the lifted post | Proved. It is in the drawn range, the score at that place was the target, and it comes back in `cold_start_lift_to_rank`. Not stated here: that it equals the number that `random_range` gave. `ColdStartTrace.cold_start_trace` states it. At the published defaults the range holds only 15, so there the two are equal. |
| the place where the post ends | False. `rank_is_not_a_place` has a post that records rank 15 and ends first, and a raised one that ends at index 16. |

The field is called `cold_start_lift_to_rank`, which fits the first reading. That is an argument and not a proof. [The review of ColdStartTrace](ColdStartTrace.md#the-review) adds how X uses the field, and closes the target for the first reading only. What does hold of the order is `ColdStartSelection.order_after`: after a lift with rank `r`, at most `r` scores are higher. It needs finite scores and the order laws of `Numbers`, which the theorems here do not.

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

## The review

The target is: "Author cold start selects at most one candidate, only one meeting every gate, and assigns the stated lift rank."

| Part | Verdict |
| --- | --- |
| at most one candidate | Holds for one call, and for the posts that come back from `VMRanker`. |
| only one meeting every gate | Holds for every gate but age as the code checks it. For age it holds with what the clock gives at some tick of the call. That this is the age that the code read for this post is not stated. If the age of a post does not change during the call, there is no difference. |
| assigns the stated lift rank | Holds for the recorded number: `lift_to_rank` and the returned post both have it. That it is the number that was drawn is stated only as far as the range goes. It is false for the final place. |

So these theorems do not close the target. Two stronger statements are missing here: the age is the one at the tick of this post's own reading, and the rank is what `random_range` gave at the first tick. The steps in `Ticks.lean` and `Run.lean` have both values and drop them from their results. [ColdStartTrace](ColdStartTrace.md) proves both. [Its review](ColdStartTrace.md#the-review) decided that "the stated lift rank" means the recorded number and closed the target, with its wording as it was. The final place stays refuted.

## Limits

- **The meaning of Rust is a definition.** It is compared with rustc on samples and not proved against it. The links between functions are written by hand in `ColdProof/Model.lean` and `OutcomeProof/Model.lean`.
- **A tick is an order and not a time.** Nothing says that an age is right, that ages grow, or how long a call takes. `duration_since_creation_opt` is not in the release and is a stand-in.
- **The tick is not tied to the reading.** Draws use ticks too. The rank is drawn at the first tick of the call, before any clock reading, and `t ≤ u` allows that tick. Tick `u` can also be the reading for another post. The theorems say that the post passes with what the clock gives at a tick of the call, and not that this tick was the reading for that post. The proof uses that reading, but the statement does not keep it.
- **The rank is not tied to the draw.** The proof uses the drawn number, but the statement keeps only its range and the target score.
- **No age for a post that failed before.** The code does not ask the clock about a reply, a repost, a large account or an author in the wrong group. For such a post `ClockIn` names an age from `t` on and no upper bound. No age could make it pass.
- **Draws have no ticks here.** `Draws` still says "at some tick". No gate depends on a draw, only the choice between posts that passed.
- **The stage may not return.** It can panic, or wait for a service for ever. Then no post comes back and nothing is said about ranks.
- **The rank is about the local scores.** If the ranker answers, its score replaces the local one, and the rank stays. So a returned post can have a rank and a score that never was the target.
- **One stage.** `returned_rank` starts and ends at `VMRanker`. It says nothing about a request for which `VMRanker` is switched off. `later_updates_keep_rank` is about single updates, one scorer at a time. In `phoenix_candidate_pipeline.rs` only `PageDecodeRerankScorer` and `PageRlExplorationScorer` come after `VMRanker`. `PhoenixScorer` and `ImmersiveVideoScorer` come before it. The two later ones can change `score`, and with it the order, while the rank stays. The whole list of scorers, later filters and selectors, and the rank that is sent to the ranker are not joined here.
- **Live behaviour is not known.** X's switches, experiments and pools are not in the release.

## How it is built

`ColdStartSelection.Contract` is unchanged, because the closed target `home-scoring-3` relies on it. `InCall` holds it and adds the ticks.

1. `ColdStartClosureProof/Ticks.lean`: `filter` and `map` over a list, where each step may read the clock or draw. The tick does not go down, and each reading lies between the first and the last tick. Then `sample_reward` and `pick_thompson`.
2. `ColdStartClosureProof/Run.lean`: `apply_cold_start`, `decide` and `apply_with_decisions`.
3. `ColdStartClosureProof/InCall.lean`: `InCall`.
4. `ColdStartClosureProof/Rank.lean`: `local_scores`, `score` and the stage, for the one call that they make.

Many steps in 1, 2 and 4 repeat those of `ColdProof` and `OutcomeProof`, whose theorems hide the tick.
