# Author cold start: the post's own reading, and the number that was drawn

`ColdStartClosure.lean` proves that `apply_with_decisions` lifts at most one post, that this post passed the age gate at *some* tick of the call, and that its rank is *in the range* of the draw. The code does more. `ColdStartTrace.lean` proves that the age is the one read for that post, and that the rank is the number that `random_range` gave. Both run the text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

**Status: the eight theorems are checked, and `home-scoring-2` is closed for the recorded rank.** The rank is the place of the score that the code aims at. **It is not the place where the post ends. `rank_is_not_a_place` refutes that reading both ways.** In the [second run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51517851740), `ColdStartTrace.lean` and the 95 modules it needs passed the build, the axiom audit and the kernel replay, and both checks against rustc passed. Each of the four claims reaches every function it names. A second reader then compared the statements with the target and found it met, if "the stated lift rank" means the number that the code records. The [review entry](../Inventory/reviewed.json) names that condition. See [The review](#the-review).

That run covered these modules, not the whole repository, and it came before the review entry. The counts of the last integrated run in [COVERAGE.md](../COVERAGE.md) are older and do not include this target. The readers were agents, and no person has reviewed the work.

```sh
python3 -B checks/ColdStartSelection.py /path/to/x-algorithm
python3 -B checks/RankerOutcome.py /path/to/x-algorithm
```

There is no new check. The first one compares the results, and the number of clock readings and draws, between rustc and Lean on samples. Each age there grows by 977 ns with every tick, and some ages lie that close to the limit, so a changed order can change a result. The table below is proved about the evaluator. The check does not compare it tick by tick.

## Which reading belongs to which post

A tick counts the clock readings and draws of the evaluator. A call from tick `t` that looks for a post uses them like this:

| Tick | What happens |
| --- | --- |
| `t` | `cold_start_target` draws the rank. |
| `t + 1` and on | One clock reading for each post that comes as far as the age gate, in the order of the list. |
| after that | The Beta samples of `pick_thompson`, if there are any. |

A reply, a repost, a post by a large or unknown account and a post by an author in the wrong group stop before the age gate. They read nothing and take no tick. So the turn of the post at place `i` is `t + 1` plus the number of earlier posts that came that far.

The link goes by place in the list and not by post ID, because a list may hold one ID twice. `one_reading_one_post` says that a tick belongs to one place only.

That the parsed code makes a reading is shown by an alarm. `AsksClock … t u id` says: if the answer of the clock at tick `u` for the ID `id` is replaced by a panic, the call from tick `t` panics. The parsed text stays the same, and with the clock as it is the call returns. `readings` says for which `u` and `id` this happens, and that it happens for no others.

## Theorems

| Theorem | Statement |
| --- | --- |
| `cold_start_trace` | The parsed `apply_with_decisions` returns, and `Traced` holds. At most one post is lifted, and `lift_to_rank` has a number for at most one place. The number is the draw at tick `t`. The lifted post passed every gate, with the age from its own reading. All other scores stay. If the code looked and lifted nothing, every post fails a gate at the age of its own turn. |
| `readings` | Exactly which readings of the clock the parsed code makes. |
| `one_reading_one_post` | Two readings at one tick are the same place in the list. |
| `first_draw` | `random_range(lo..hi)` at tick `t` gives `drawn`, and the parsed `cold_start_target` returns that number with the score at that place. |
| `returned_trace` | The parsed `Scorer::run`, `VMRanker::score`, `update_all` and `update`. At most one returned post has a `cold_start_lift_to_rank`. It is the number drawn at the tick at which the stage started, and the post passed every gate with the age from its own reading. |
| `own_reading_decides` | One post at two places, and a clock that is young at one tick only. The place whose turn that is gets lifted. The other one passes at some tick of the call and is not lifted. |
| `first_tick_decides` | Two target places. The same posts record rank 0 or 1, as the first tick draws it. |
| `rank_is_not_a_place` | The post can end before the recorded rank, or after it. |

`own_reading_decides` and `first_tick_decides` show that the new statements say more than the old ones: the post that was not lifted has the old property too, and both ranks are in the range.

## The review

The target is: "Author cold start selects at most one candidate, only one meeting every gate, and assigns the stated lift rank."

Two readers compared the statements with the target, the first before the proofs compiled and the second after the [run that passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51517851740). The first reader also repaired a syntax error in `Run.lean` and wrote out two types. The second changed nothing in the proofs.

| Part | What the statements say |
| --- | --- |
| at most one candidate | Holds for each call. `Traced.base` has room for one lift and keeps every other score. `Traced.one` says that `lift_to_rank` has a number for at most one place, also if an ID occurs twice. |
| only one meeting every gate | Holds. `Traced.own` has every gate for the lifted post, and the age is the one that the code read for its place. `readings` says that the code makes that reading, and `one_reading_one_post` that it belongs to no other place. `Traced.missed` rules out the empty answer: if the code looked and lifted nothing, no post passed. |
| assigns the stated lift rank | Holds for the recorded number. `Traced.answer` says that `lift_to_rank` gives the drawn number for the lifted post, and `Lifted.target` that `cold_start_target` drew it at the first tick. It is false for the final place, by `rank_is_not_a_place`. |

The two statements that the [last review](ColdStartClosure.md#the-review) missed are written here: the age is from the post's own reading, and the rank is what `random_range` gave at the first tick.

**The judgement in it.** "The stated lift rank" is read as the number that the code records. That is not a proof. Three things in the release support it. The field is called `cold_start_lift_to_rank`. `cold_start_target` draws that number and takes the score at that place as the target. And `apply_cold_start_decisions` in `xai-value-model/scoring.rs` uses the field as an index into the scores, sorted from high to low, and raises the post to the score it finds there. That function was read and is not part of the proof.

**The other reading is false.** If the rank meant the place where the post ends, the target would be refuted and not open. `rank_is_not_a_place` has two examples of 18 posts at the published defaults, and both record rank 15. The best post is picked and stays at index 0. The 17th post goes from 84 to 85 and ends at index 16, behind an equal score. A reader who takes the target to mean the final place should treat it as false.

The claim that closes the target is `lift-traced`, with all four of its theorems and `checks/ColdStartSelection.py`. `returned-trace` cannot do it alone. It speaks about posts that have a rank, and does not say that a recorded lift arrives. That is in `ColdStartClosure.returned_rank`. The target is about the cold start, so it does not need the stage around it.

So the statements meet the target as it is worded, for the recorded number and under the assumptions below. The entry in `Inventory/reviewed.json` requires all four theorems and every function that the claim names, also the three that pick the post.

**What stops a false closing.** The target opens again if one of the four theorems is gone, if the comparison fails, is missing or did not open the two files, or if a function is no longer cited. `Inventory/test_source_evidence.py` also puts a weaker theorem in the place of each of the four, such as `ColdStartClosure.in_call` for the reading and `ColdStartClosure.recorded_rank` for the draw, and lets every other cold-start claim try to close the target. None may.

## Assumptions

They are hypotheses of the theorems, not axioms.

| Name | Content |
| --- | --- |
| `Laws` | `total_cmp` is a total order, `random_range(lo..hi)` stays in its range, and `as usize` fits in 64 bits. |
| `Table` | The switches that the code reads are in the table with their declared types, and the four `u32` ones that are cast fit in `u32`. |
| `Counts` | Follower counts fit in `i32`. |
| Equal lengths | As many scores as posts. `returned_trace` does not assume this, because `local_scores` makes one score for each post. |
| `RankerOutcome.Setting` | For `returned_trace`: the first three, and the same about the switches of the ranker. |

The clock, draws, Beta samples, author rules, value model, switch values and every service reply are arbitrary. That the clock stands still is not assumed, and neither is the table of ticks above. It is proved.

## Limits

- **The meaning of Rust is a definition.** It is compared with rustc on samples and not proved against it. The links between functions are written by hand in `ColdProof/Model.lean` and `OutcomeProof/Model.lean`.
- **A second set of links.** `Alarm.lean` links the three outer functions again, with the clock as an argument. `coldStartWith_age` says that with the clock of the model this is `coldStartFn`, by definition.
- **A tick is an order and not a time.** Nothing says that an age is right, that ages grow, or how long a call takes. `duration_since_creation_opt` is not in the release and is a stand-in.
- **`drawn` is a value and not a distribution.** Nothing says how likely a number is.
- **A returned rank is not promised here.** `returned_trace` is about the posts that have one. That a recorded lift reaches its post is `ColdStartClosure.returned_rank`.
- **Beta samples have no stated ticks.** `Draws` still says "at some tick". No gate depends on a sample, only the choice between posts that passed.
- **The stage may not return.** It can panic, or wait for a service for ever. Then nothing is said about posts.
- **The rank is about the local scores.** If the ranker answers, its score replaces the local one, and the rank stays.
- **One stage.** `returned_trace` starts and ends at `VMRanker`. Other scorers, later filters and the rank that is sent to the ranker are not joined here.
- **The examples are made up.** Their clocks and draws are possible in the model and are not said to happen.
- **Live behaviour is not known.** X's switches, experiments and pools are not in the release.

## How it is built

No older file is changed.

1. `ColdStartTraceProof/Walk.lean`: which post reads at which tick when `filter` walks over a list, proved about the evaluator's own `filterF`.
2. `ColdStartTraceProof/Alarm.lean`: the clock with an alarm, and the parsed `apply_cold_start` with it.
3. `ColdStartTraceProof/Run.lean`: `decide`, `apply_with_decisions`, the list of readings and the draw.
4. `ColdStartTraceProof/Trace.lean`: `Lifted` and `Traced`.
5. `ColdStartTraceProof/Examples.lean`: the runs that tell the statements apart.

Many steps in 2 and 3 repeat those of `ColdStartClosureProof/Run.lean`, whose statement does not keep the tick of each reading.
