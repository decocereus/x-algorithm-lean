# The order in which a request runs through the pipeline

`execute_stages` in `candidate-pipeline/candidate_pipeline.rs` is the body of every feed request. `Delivery.lean` has a model of it, `Delivery.Pipeline.execute`, written by hand. `StageRunner.lean` runs the published text and proves that it does what the model says, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/StageRunner.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute. No `sorry`, no `native_decide`, only Lean's three standard axioms.

**Status: order, sources, filters, scorers, selection, cutoff and `finalize` are proved from the text.** The theorems of this module assume what the four hydration stages return. [RunnerComposition](RunnerComposition.md) runs those from their text too and has no such assumption. framework-1 is closed there, not here. See [Obligation framework-1](#obligation-framework-1).

## The answer

The text makes seventeen calls, once each, in this order:

1. `Instant::now`
2. `hydrate_query`, then `hydrate_dependent_query` on its result
3. `fetch_candidates`, then `hydrate`
4. `retain_retrieved_candidates`, which decides whether the response lists the hydrated candidates
5. `filter`, `score`, `select`, each on what the one before it kept
6. `hydrate_post_selection`, `filter_post_selection`, on the selected candidates
7. `result_size_for`. The list is cut to that length
8. `finalize`, on the cut list
9. `stat_result_size`, `name`, `pipeline_summary::emit`
10. `run_side_effects`

Two consequences are easy to miss:

- **The size limit comes before `finalize`.** A pipeline whose `finalize` adds candidates can exceed the limit. No published pipeline replaces `finalize`.
- **What the limit cuts is not reported as filtered.** It goes to the side effects as `non_selected_candidates`, after what the selector left out.

| Theorem | Statement |
| --- | --- |
| `execute_order` | Any request that finishes made these calls in this order. If one panics or never returns, the calls stop there. |
| `execute_order_exact` | The same as an equation on the list of names, for stages that record no calls of their own. |
| `dispatch_last` | `run_side_effects` is the last call. It gets the query and the finished candidates of the response, and the two groups that were left out. |
| `response_size` | With the default `finalize`, the response is no longer than `result_size_for` said. |
| `execute_delivery` | If each called function returns what `Delivery` says for its stage, the text returns `Delivery.Pipeline.execute`. |
| `sources_calls` | `fetch_candidates` asks each source once whether it is on, and gives one `join_all` the calls of those that are, in list order. |
| `sources_in_order` | Whenever `fetch_candidates` comes back, the result is the lists of the enabled sources, in list order. A failed source adds nothing. |
| `linked_delivery` | The same as `execute_delivery` with `filter`, `filter_post_selection`, `run_filters`, `score`, `select` and `run_side_effects` also run from their text. The last call gives `tokio::spawn` one task that holds the response. |
| `sourced_delivery` | `linked_delivery` with `fetch_candidates` also run from its text, so nothing is assumed about that stage except its sources and `join_all`. |
| `side_effects_run` | If that task runs, it asks each side effect in list order whether it is on and passes those that are to one `join_all`. All get the same input. |
| `failed_request`, `failed_sourced` | A request that panics or never returns has either dispatched none of its side effects, or had its response complete. The second one runs `fetch_candidates` from its text. |
| `pipeline_runs`, `sourced_runs` | Every `Delivery` pipeline meets the assumptions of `linked_delivery` and `sourced_delivery`, so they are not empty. The second one runs its sources from first to last or from last to first. |
| `sources_example` | The kernel runs the text on five sources: one off, one that fails and one that finds nothing. |
| `default_hooks` | What the default `result_size_for`, `finalize` and `retain_retrieved_candidates` do. |

Underneath, `execute_stages_source` in `StageProof/Order.lean` states the whole behaviour as one equation, `fetch_source` in `StageProof/Fetch.lean` does so for `fetch_candidates`, and `execute_linked` in `StageProof/Parts.lean` for the linked program. `execute_sourced` says that putting the text of `fetch_candidates` into the linked program is the same as answering it with that equation. `Serves.fetch` does this for any program, so it can be combined with other linked stages.

## How a call is modelled

A call leaves the evaluator as an event: receiver, name and arguments. A parameter answers it. The answer may depend on every earlier call. It is a value, a panic, or no return. So clocks, remote state and random failures are included in `execute_order`, `dispatch_last`, `response_size`, `failed_request`, `failed_sourced` and the equations. `sources_in_order` allows any answer of a source, but fixes which sources are on. The `delivery` theorems are narrower: see below.

Calling an `async fn` records nothing. Only `.await` starts it.

## Assumptions

### The called functions

- `execute_order`, `dispatch_last` and `response_size` assume only that results have the Rust types.
- `execute_delivery`, `linked_delivery` and `sourced_delivery` compare with a model whose components are functions. So they assume that every call comes back, statistics included, and that each component's answer depends only on its arguments.
  X's query allows exceptions to the second part. It holds `OnceLock` cells, and components write to them through `&query`: `ThunderSource` sets `in_network_replies`, `ReverseChronPostsSource` sets `following_pagination_meta` and `VideoCarouselFilter` sets `video_carousel`. When enabled, `FollowingRepliedUsersHydrator` reads the first one after selection. Its switch defaults to off. `execute_stages` never reads a cell itself. In the equations the query stands for the object, and what its cells hold is part of the history. The `delivery` theorems say nothing about the cells, or about a component whose answer depends on one.
- All three assume that `hydrate_query`, `hydrate_dependent_query`, `hydrate` and `hydrate_post_selection` return what the ordered model gives. **That is not proved in this module.** `RunnerComposition.crew_models` proves it from the text of those stages, if no hydrator panics or hangs and no task is cancelled. The first two assume the same of `fetch_candidates`. `sourced_delivery` does not.
- `sourced_delivery` assumes that `Source::run` gives what `Delivery` says, with `none` for an `Err`.
- They also take from `Delivery` what `Filter::run`, `Selector::run`, `Scorer::run` and `Scorer::update_all` do. `Scorer::run` turns a reply of the wrong length into errors.
- The accessors, such as `filters()`, return the pipeline's lists. `clone` copies. `with_scoped_metric_labels` returns the future it was given.

### `join_all`

`KeepsOrder` states what the `futures` crate documents: one result per future, in the order of the futures, each from its own future. It says nothing about the order in which they run or finish. `inTurn_contract` shows that running them from first to last keeps it, and so does running them from last to first. `sourced_delivery` also assumes that `join_all` comes back. If a source panics or never finishes, so does the stage, and `failed_sourced` applies.

### Scheduling and time

- The order is the order in which calls start. The stages of one request do not overlap, because each `.await` ends before the next statement.
- What overlaps inside `join_all` or `JoinSet` is not modelled. For the sources only the contract above is used.
- `tokio::spawn` receives the task. Whether it runs, when, and whether it finishes before the process ends are not covered. Neither is how the side effects interleave.
- No theorem says how long anything takes.

### Failure

- A service failure that a stage handles is an ordinary answer.
- A source can run a whole pipeline of its own. `ScoredPostsSource` and `ReverseChronPostsSource` do. That pipeline dispatches its side effects when it finishes, even if the outer request then fails. `failed_request` and `failed_sourced` are about the outer request only, and assume that its stages record no such dispatch.
- A panic ends the request. Nothing catches it in this function. What Tonic or Tokio do with it is not covered.
- A deadline or a client that leaves drops the future at an `.await`. Here that is a call that never returns. Destructors that run then are not modelled.
- What a failed side effect does is not covered. The task ignores the results.

### The meaning of Rust

`StageProof/Semantics.lean` gives it by hand and is compared with `rustc` on samples, not proved. References and `Arc` are the values they point to. The text is assumed to have passed `rustc`, which excludes use after a move. Memory, integer width and the `tracing` attributes are left out. A `usize` that would go below zero is `stuck`. `fetch_source` rules that out for `total - collected.len()`.

`StageProof/Syntax.lean` extends `Bridge.step` by `async fn`, `async move` blocks and struct patterns. It refuses an iterator that is stored and consumed later, because the evaluator would run its closures too early. One whose closure only reads its argument, such as `!candidates.is_empty()`, is allowed. It also refuses `filter` after `filter`, and a closure that changes a variable. Anything else outside the fragment is refused or `stuck`. The theorems rule out `stuck`.

## What the check does

- **Source.** The eleven embedded functions equal upstream byte for byte. The `async` markers, signatures, imports and struct fields that the evaluator assumes occur once each. 76 altered copies are noticed.
- **Pipelines.** A text search finds all six implementors. None replaces a parsed stage, `finalize` or `result_size_for`. `PhoenixCandidatePipeline` replaces `retain_retrieved_candidates`.
- **Compiled comparison.** `rustc` compiles the unchanged `candidate_pipeline.rs` and the files beside it, with stand-ins for tracing, stats, futures and Tokio. A small pipeline writes down each call. The parsed text runs in Lean on the same 3,432 requests. Result, calls, order and arguments agree. 2,332 requests finish, 945 panic and 155 never return. Half of them run `fetch_candidates` and the unchanged `source.rs`, with sources that are off, fail or find nothing, and half of those run the sources from last to first. Each of the 29 kinds of call that the pipeline can see panics at least once, and each async one also fails to return.
- **Edits.** 23 edits of the runner, such as `finalize` before the cut, a missing `.min(..)` or the lists of the sources in reverse. Each changes compiled Rust, and Lean agrees with each edited program on 582 requests. The theorems fix one result per request, so they are false for every edited text.
- **Misleading text.** Thirteen texts, such as a missing `.await`, are refused, stuck, or read as Rust does.
- **Kernel replay.** A proof that altered text parses to the published tree is written without the kernel. `leanchecker` rejects it, and accepts the same proof about the real text.

The comparison does not see `Instant::now`, `StageStats`, `pipeline_summary::emit`, `run_filters` and `update_all` as calls, since a pipeline cannot. It replaces the four hydration stages by simple ones. The stand-in for `join_all` runs its futures one after another, in either direction. In the spawned task it compares which side effects start, not their order.

## Not covered

- `execute`, `execute_traced` and `execute_instrumented`, which call `execute_stages`.
- The bodies of the four hydration stages, `run_hydrators` and `run_spawned_hydrators`. [RunnerComposition](RunnerComposition.md) covers them.
- Every real component.
- The real Tokio runtime.
- Whether the six pipelines are built with the components that their lists suggest.

## Obligation framework-1

**Closed in [RunnerComposition](RunnerComposition.md#obligation-framework-1)**, which builds on this module. No claim here discharges it. The obligation reads: "execute_stages applies enabled stages in order: hydrated query, concatenated sources, hydrators, sequential filters, sequential scorers, selection, post-selection hydration and filters, truncation, finalize."

| Part | From the text, in this module |
| --- | --- |
| The order of all stages, truncation before `finalize` | yes, `execute_order` and `execute_stages_source` |
| Concatenated sources, enabled ones only | yes, `sources_in_order` and `sourced_delivery`, given the `join_all` contract |
| Sequential filters and scorers, selection, late filters, enabled ones only | yes, `linked_delivery` |
| Hydrated query, hydrators, post-selection hydration | only that they are called in the right place with the right input. That they apply the enabled hydrators is `RunnerComposition.composed_source` and `crew_models`. |

A review of the first version read `StageProof/Syntax.lean`, `StageProof/Semantics.lean`, `Serves`, `Leaves.world`, `Models` and `Stages.prepare` against the Rust. It found three things. None made a theorem false.

- The parser accepted `filter` after `filter`, where Rust alternates between the closures and the evaluator does not. The runner has none. It is now refused.
- The parser accepted a closure that changes a variable, and the evaluator dropped the change. The runner has none. It is now refused.
- This note said that all theorems hold for components with state. The `delivery` theorems do not, and the query of the published pipelines has shared cells.

The same review wrote `StageProof/Fetch.lean` and the theorems about sources. A second reviewer, who wrote none of them, read them against `fetch_candidates` and `source.rs` and found no error. `KeepsOrder` is what `join_all` documents, the second `sources` hides the first as in Rust, and the lazy `filter` has a closure that only reads.

`Inventory/Audit.lean` accepts `StageProof.parseItem`, so the claims are filed as `source`. None discharges an obligation.
