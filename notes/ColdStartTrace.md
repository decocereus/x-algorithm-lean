# Author cold start: the post's own reading, and the number that was drawn

`ColdStartClosure.lean` proves that `apply_with_decisions` lifts at most one post, that this post passed the age gate at *some* tick of the call, and that its rank is *in the range* of the draw. The code does more. `ColdStartTrace.lean` proves that the age is the one read for that post, and that the rank is the number that `random_range` gave. Both run the text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

**Status: not proved yet, and `home-scoring-2` stays open.** The [first run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51514130618) failed. `ColdStartTraceProof/Walk.lean`, `Alarm.lean` and the 90 older modules passed, and so did both checks against rustc. `Run.lean` had one syntax error, so `Trace.lean`, `Examples.lean` and `ColdStartTrace.lean` were skipped and have never compiled. That error is repaired, and so are a missing type in `returned_trace` and a step in `Trace.lean` that relied on a guess. The repaired text has not been compiled, and no claim here has source evidence. A reader has compared the statements with the target. See [The review](#the-review).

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

This compares the statements with the target. It counts only once `lift-traced` has compiled and passed the audit.

| Part | What the statements say |
| --- | --- |
| at most one candidate | Holds for each call. `Traced.base` has room for one lift and keeps every other score. `Traced.one` says that `lift_to_rank` has a number for at most one place, also if an ID occurs twice. |
| only one meeting every gate | Holds. `Traced.own` has every gate for the lifted post, and the age is the one that the code read for its place. `readings` says that the code makes that reading, and `one_reading_one_post` that it belongs to no other place. `Traced.missed` rules out the empty answer: if the code looked and lifted nothing, no post passed. |
| assigns the stated lift rank | Holds for the recorded number. `Traced.answer` says that `lift_to_rank` gives the drawn number for the lifted post, and `Lifted.target` that `cold_start_target` drew it at the first tick. It is false for the final place, by `rank_is_not_a_place`. |

The two statements that the [last review](ColdStartClosure.md#the-review) missed are written here: the age is from the post's own reading, and the rank is what `random_range` gave at the first tick.

One step is a judgement and not a proof: "the stated lift rank" is the number that the code records. Three things in the release support it. The field is called `cold_start_lift_to_rank`. `cold_start_target` draws that number and takes the score at that place as the target. And `apply_cold_start_decisions` in `xai-value-model/scoring.rs` reads the field back as a place in the sorted scores, and not as the place of the post. The code does not keep a promise about the final place, so that reading would make the target false and not open.

The claim to close the target with is `lift-traced`, with all four of its theorems and `checks/ColdStartSelection.py`. `returned-trace` cannot do it alone. It speaks about posts that have a rank, and does not say that a recorded lift arrives. That is in `ColdStartClosure.returned_rank`. The target is about the cold start, so it does not need the stage around it.

If all of this passes, the statements meet the target as it is worded, for the recorded number. Closing still takes a green run, an entry in `Inventory/reviewed.json` that names this judgement, `discharges` in the claim, the lines about the target in `COVERAGE.md` and the older notes, and a run with those files. None of that is done here.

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
