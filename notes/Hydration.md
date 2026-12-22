# Hydration: which length and order survive

Hydrators add data to candidates while a request is served. `Hydration.lean` proves what the stage in `candidate-pipeline` does when a hydrator returns too few answers, returns errors, panics or finishes out of order. It works on the text of the functions, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/Hydration.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library, and takes about 80 seconds. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

**Length is always kept.** `apply_output` receives `&mut [C]`, and a slice cannot grow or shrink.

**Order is not guaranteed by the interface, not even when an output has the wrong length or an error.** Two runs of the published stage show it, and both meet the condition of `framework-4`.

| Hydrator | Its output | IDs before | IDs after |
| --- | --- | --- | --- |
| `error_and_order_lost`: plain, default methods | an error for the first post, answers for the other two | 1, 2, 3 | 1, 3, 2 |
| `wrong_length_and_order_lost`: two-phase | one value for two posts | 1, 2 | 2, 1 |

In the first run every slot stays and two IDs are overwritten. In the second the candidates themselves move. `order_not_guaranteed` and `update_may_change_ids` return neither an error nor a wrong length, so they say nothing about `framework-4`.

**An output of which nothing can be used changes nothing** (`Failed.nothing`). That is a plain hydrator with the wrong number of answers or with errors only, or a two-phase hydrator whose fetch failed.

**Order is kept by every hydrator in the release**, for the reading of Rust given in `Fields.lean`. None of them writes the tweet ID or moves a candidate.

| | Length | IDs in order | Wrong number of answers | Error |
| --- | --- | --- | --- | --- |
| Any plain `Hydrator` | kept | only if `update` keeps the ID | nothing changes | that candidate is unchanged, the others are updated |
| Any `TwoPhaseHydrator` | kept | only if `apply` keeps it | **not checked**, up to its `apply` | nothing changes |
| `fetch_cached` | one entry for each candidate | – | the whole fetch is an error | – |
| The 33 published hydrators | kept | kept | as in the rows above | as in the rows above |

### ID order and storage positions

These are different claims, and the proof states both.

- `slot_provenance` is about positions. With plain hydrators, slot `i` of the result is candidate `i` of the input, updated by the `i`-th answer of each hydrator in declaration order.
- `order_kept` is about keys. If each hydrator keeps the key, the list of keys is the same before and after.
- `ids_kept_positions_moved` shows the gap. Two candidates share the ID 7. The IDs read 7, 7 before and after, and the two texts have changed places.
- `published_applies` fixes the tweet ID and the score at each position. Two candidates that agree in both could still change places. `published_keep_slots` closes that gap: every field that no published hydrator writes stays where it was, also a label that `PostCandidate` does not have.

Only the number of answers is checked. A hydrator that answers for the candidates in the wrong order writes data to the wrong posts, and nothing notices (`misordered_answers_undetected`).

## Theorems

| Theorem | Statement |
| --- | --- |
| `hydrate_stage` | The parsed `hydrate`, for any hydrators, finish order, cancelled tasks and panics, returns `after` or panics. |
| `length_kept` | `after` has as many candidates as the input. |
| `slots_after`, `slot_provenance`, `one_wrong_length`, `one_error`, `two_error` | What each slot holds, and what a failure leaves alone. |
| `Failed.nothing`, `all_failed` | An output of which nothing can be used changes nothing. |
| `error_and_order_lost`, `wrong_length_and_order_lost`, `broken_output_order_not_kept` | `framework-4` is false for each kind of hydrator. |
| `order_kept`, `one_keeps_iff` | Keys stay in order if every hydrator keeps them. For a plain hydrator this condition is exact. |
| `order_not_guaranteed`, `update_may_change_ids`, `short_fetch_is_applied`, `not_for_every_hydrator` | Counterexamples to stronger claims than `framework-4`. |
| `hydrators_in_order`, `kept_enabled`, `kept_sublist` | For any finish order, panics and cancelled tasks, the stage gives what the remaining hydrators give one after another. |
| `failed_left_out`, `failed_source_left_out`, `partly_failed_contributes` | Leaving out a failed component gives the same result. A partly failed hydrator does contribute. |
| `every_component` | A type that replaces the default methods behaves like some two-phase hydrator, so nothing is left out. |
| `hydrators_sequential` | Without panics and cancelled tasks, both ways to run the stage equal the ordered model of `Delivery.lean`. |
| `failed_contributes_nothing` | Removing a hydrator whose output changes nothing gives the same result. |
| `panic_stops_the_stage`, `cancelled_is_dropped`, `snapshot_not_chained` | Where the sequential model stops being right. |
| `sources_sequential`, `sources_in_order`, `query_hydrators_sequential` | The same for the other two concurrent stages. |
| `update_all_source`, `cached_apply_source` | The two loops over candidates and answers. |
| `cached_fetch`, `cached_wrong_length` | Which value `fetch_cached` gives to which candidate, for any cache and any client. |
| `published_applies`, `published_other_applies`, `published_updates`, `published_keep_ids` | The published hydrators keep the tweet ID and the score. |
| `published_keep_slots`, `written_fields`, `published_not_empty` | They keep the slots. The condition on them is not empty. |
| `only_core_data_writes_author` | One published hydrator writes the author ID. |

## Concurrency

`hydrators_in_order` needs no condition on the hydrators or the runtime. `framework-2` says more, and holds with four conditions.

- **"Sequential" means one snapshot.** All hydrators of a stage read the candidates as they were before the stage. Run on each other's results they can differ: two hydrators that each append a letter give `b`, not `ab`. `chained_eq_model` says when the two agree.
- **No panic.** A panic takes the stage down. It does not count as a failed component that contributes nothing.
- **No cancelled task.** `run_spawned_hydrators` drops a cancelled task with a warning. The stage then returns candidates without that hydrator's data and without an error. Only spawned hydrators can be cancelled, and the release never aborts one itself. `PhoenixCandidatePipeline` spawns its hydrators.
- **"Failed" means that nothing can be used.** A plain hydrator with an error for one of two posts still updates the other. X's own trace lists it among the failures (`1/2` in the check).

The finish order does not matter, because `run_spawned_hydrators` sorts the outputs by index. The proof covers every order. It uses only the documented contract of `sort_unstable_by_key`.

## Assumptions

**The meaning of Rust.** `HydrationProof/Eval.lean` defines it for the async functions, and `HydrationProof/Fields.lean` for the published ones. Neither is proved against rustc. Both are compared with it.

**The parser.** `HydrationProof.parseItem` adds `async`, `.await`, `while`, `format!`, `warn!` and `error!` to `Bridge/Syntax.lean`, and `Inventory/Audit.lean` lists it. The grammar alone (`readItem`) skips `Bridge.accepts`, and `eval` would misread some texts that it reads. So `parseItem` also applies `Rules.fits`. It refuses futures that nobody awaits, iterators that are not consumed at once, writes hidden in closures or struct fields, `collect` into another type than `Vec`, `resize_with`, and variables named like a library function. `HydrationProof/Refused.lean` shows a refused text for each rule. The rules cover the misreadings that were found. They are not proved to cover all. `f.reads` still exists for each function and follows from `f.parses`.

**The runtime.** `join_all` returns results in input order. `JoinSet` returns each task once, as a value, a panic or a cancellation. Nothing models time, so a hydrator that never finishes has no meaning here. `CallContext::scope` and `with_scoped_metric_labels` come from crates that are not published, and are taken to return their future's result. The functions of `pipeline_summary` were read and only trace, but they are not parsed.

**Components.** What a component computes is a parameter, and may be anything. It may not reach the candidates in some other way, such as interior mutability. `clone` copies. `enable`, `update` and `apply` do not panic.

**Sizes.** `fetch_cached` is proved for fewer than 2^64 candidates, and the source stage for fewer than 2^64 in total. On a 64-bit machine one list cannot be longer. Several lists together could be, but only for a candidate type of size zero.

## What the check does

- Compares the 81 embedded functions with upstream byte for byte. The `use` lines around them are not compared. 175 altered copies are rejected.
- Finds every implementor in the release: 7 `Hydrator`, 26 `TwoPhaseHydrator`, 14 `CachedFetch`, 35 `QueryHydrator`, 22 `Source`, 6 `CandidatePipeline`. None replaces a method that the proof reads, and no published hydrator is missing.
- Compiles the whole `candidate-pipeline` crate unchanged and runs its stages on 2,265 cases. The parsed functions run by Lean give the same results. The cases cover wrong lengths, errors, panics, permuting hydrators, cancelled tasks, random finish orders, and caches that hit, miss and forget.
- Confirms 15 statements of the theorems in compiled Rust, among them the two counterexamples to `framework-4` in both ways to run the stage.
- Asks X's own trace about a hydrator with one error for two posts. It is listed as failed, and its other answer is applied.
- Compiles five programs that the parser refuses. Each gives another result than `eval` would.
- Makes 14 edits to the Rust, such as a missing sort. Each changes the compiled result. Lean gives the same new result for the edited text, so the theorem about the original result is false for it.
- Compiles the 59 published functions unchanged with upstream's own `PostCandidate` and runs them on random data. The fields that change are exactly the fields that `Fields.lean` reads off.
- Gives the field check 21 harmful texts, such as `candidates.reverse()` or `std::mem::swap(candidate, ..)`. It refuses all of them.

The crates that `candidate-pipeline` needs are stand-ins from `checks/Delivery.py`. That includes tokio and futures. The stand-in for `JoinSet` picks the finish order and the cancelled tasks that the case asks for. The real tokio is not run.

## Not covered

- Whether each published `hydrate`, `fetch` or `fetch_values` returns its answers in the order of the candidates. The interface relies on it and does not check it.
- `CachedHydrator::hydrate_cached`. No published type implements that trait. The code around it is proved for any result.
- `legacy_hydrate` and the `hydrate` methods that call it. The stage does not use them.
- That a published `fetch_for_stage` calls `fetch_cached` and nothing else.
- The published `enable` methods. See `Activation.lean`.
- The order of the stages, which is `framework-1`.

## The obligations

No claim here closes one.

- **framework-4 is false as worded** for an arbitrary type that fits the interface, and `candidate-pipeline` is that interface. It is true in three narrower readings: for the length alone, for outputs of which nothing can be used, and for the 33 published hydrators.
- **framework-2 stays open.** The order part is proved for every finish order. The part "failed components contribute nothing" is false for a partly failed hydrator if "failed" means what X's trace means, and for a panic. If "failed" is defined as `Failed`, a source error or a cancelled task, `hydrators_in_order`, `failed_left_out`, `sources_in_order` and `failed_source_left_out` cover hydrators and sources that do not panic.

The author of the parser rules and of these last theorems is not an independent reviewer of them.
