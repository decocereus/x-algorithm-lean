# The whole runner, with its hydration stages

[StageRunner](StageRunner.md) runs the published `execute_stages` and most stages it calls, but assumes what the four hydration stages return. [Hydration](Hydration.md) proves what those stages do, each on its own and in another evaluator. `RunnerComposition.lean` joins them: the text of `hydrate_query`, `hydrate_dependent_query`, `hydrate` and `hydrate_post_selection` runs inside `execute_stages`, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RunnerComposition.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: the four assumptions are gone.** `composed_delivery` is `StageRunner.sourced_delivery` without `ModelsRest.hydrateQuery`, `hydrateDependentQuery`, `hydrate` and `hydratePost`. What is left to assume is about components and the runtime, not about stages. An independent review [closed framework-1](#obligation-framework-1). It says nothing about framework-2 or framework-4.

## Theorems

| Theorem | Statement |
| --- | --- |
| `composed_source` | One equation for the whole text, for any components, finish order, cancelled task, panic and stage that never returns. |
| `composed_order` | A finished request made the seventeen calls of `StageRunner.order`, once each. A failed one stopped at one of them. Nothing is assumed about the hydration stages. |
| `crew_models` | The four assumptions, as a theorem. |
| `composed_delivery` | If every call comes back and no task is cancelled, the text returns `Delivery.Pipeline.execute`, and its last call spawns the side effects with that response. |
| `composed_finished` | Any component may panic or never return, and tasks may be cancelled. If there is a response all the same, it is the model's without the hydrators whose tasks were cancelled. Side effects are dispatched once, with that response. |
| `composed_exact` | The same without cancelled tasks: every response is that of the model. |
| `composed_flow` | For components with state: each stage of a finished request was given what the ones before it answered, and at which moment. The response is built from those answers. |
| `composed_failed` | A request that panics or never returns dispatched no side effect, or its response was already complete. |
| `composed_effects` | What the spawned task starts. |
| `composed_runs` | Every `Delivery` pipeline is an instance, spawned or not, for every finish order and both directions of `join_all`. So `composed_delivery` is not empty. |
| `example_runs`, `example_model` | The kernel runs the text on one request and compares it with the model. |
| `example_finished` | `composed_finished` applies to that pipeline with any hydrators, cancelled tasks and dropped stage. |

`example_runs` has four sources, six query hydrators in two lists, six hydrators, two filters, two scorers and three late hydrators. At least one component of each of these kinds is off. A source, a query hydrator and one answer of a hydrator fail, one hydrator returns the wrong length, and one that is off would panic. Plain, spawned, and with the tasks finishing in either order, the response and the order of the calls are the same.

## How the two evaluators are joined

`execute_stages` calls `self.hydrate(..)`, which `StageProof` turns into an event. `Crew.link` in `RunnerProof/Link.lean` answers it:

1. The arguments of the event become values of `HydrationProof`. Only a query and candidates can.
2. The parsed function runs on them.
3. Its future is awaited. A value goes back. A panic is raised.

Any other result is `stuck`, and `composed_serves` shows that this does not happen. `Serves.hydration` does this for any program, as `Serves.fetch` does for the sources.

**One pipeline for all four stages.** `Hydration.lean` gives each stage a context with one list of components, which answers whichever list the stage asks for. A `hydrate` that asked for `post_selection_hydrators()` would meet the same theorem there. In `RunnerProof/Team.lean` one pipeline holds all lists, with components of different kinds. `same_runs` proves that the results are those of the separate contexts.

## What happens when something goes wrong

| Event | Result | Where |
| --- | --- | --- |
| A hydrator is off | It is not run, and would not matter if it panicked | `example_runs` |
| A plain hydrator returns an error for one candidate | That candidate stays as it is. **The others keep their update** | `partial_in_runner` |
| A plain hydrator returns the wrong number of answers, or a two-phase fetch fails | It changes nothing | `partial_in_runner` for the first, `Hydration.two_error` for the second |
| A two-phase hydrator fetched too few values | Not checked. Its `apply` decides, and can change some candidates | `Hydration.short_fetch_is_applied` |
| An enabled hydrator panics | The request panics. No later stage starts | `panic_ends_request` |
| Its task was cancelled | Its update is missing. Nothing reports it to the caller | `cancelled_in_runner`, `composed_finished` |
| A hydrator never finishes, or the request is dropped | The call never returns. No later stage starts | `dropped_in_runner` |

**Nothing is rolled back.** A stage has no notion of a hydrator that failed as a whole. Whatever part of an output can be applied is applied, and the later stages work with the partial result. `composed_delivery` includes this, because `Delivery` applies the answers that arrived. It must not be read as "a failed hydrator contributes nothing". That holds only if no part of its output can be used (`Hydration.Failed`).

**One snapshot.** All hydrators of a stage read the query and the candidates as they were when the stage began. Each stage reads the result of the one before. Two hydrators that each append a letter to the text they read give `b`, not `ab` (`snapshot_in_runner`).

**The assumptions are needed.** With a component that keeps state, the same query can get another response later, and no `Delivery` pipeline gives both (`state_in_runner`). `Delivery.Pipeline.execute` always returns a response, so it cannot describe a request that panics or hangs. With a cancelled task the response differs from it. `PhoenixCandidatePipeline` always spawns its hydrators, so this case exists in the release, although the code never aborts a task itself.

## Assumptions

- **Components.** `composed_delivery` and `composed_finished` compare with a model whose components are functions. So a component's answer depends only on its arguments, and the pipeline has the same hydrators throughout. The query has shared `OnceLock` cells. For example, [ThunderSource](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L79) writes `in_network_replies`. A [later hydrator](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/following_replied_users_hydrator.rs#L41-L66) can read it after selection. Its [switch defaults to off](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L657-L662). Where an answer depends on a previous write, the stateless comparison needs a query model that includes that state. `composed_source`, `composed_order`, `composed_flow` and `composed_failed` do not need this. There the components may be others at every stage. Within one stage they are fixed, and each hydrator is asked once, so what it answered can always be written that way.
- **Other stages.** `ModelsOuter` is `ModelsRest` without the four fields. It still takes from `Delivery` what `Filter::run`, `Selector::run`, `Scorer::run`, `Scorer::update_all` and the hooks do. `Source::run` is a parameter. The check finds that no published component replaces these defaults, and the compiled comparison runs them. Their text is not proved.
- **The runtime.** `join_all` keeps the order of its futures. `JoinSet` returns each task once, as a value, a panic or a cancellation. `sort_unstable_by_key` sorts.
- **`spawned_hydrators`** returns `None` or the list `hydrators`. The check finds this in the release, and that `hydrators()` gives the same list there.
- **The meaning of Rust.** `StageProof/Semantics.lean` and `HydrationProof/Eval.lean` define it separately. Neither is proved against `rustc`. The translation between them is part of what has to be trusted, and it is a few lines.
- **Panics** in `enable`, `update` and `apply` of a hydrator are not modelled, and neither is one in an accessor such as `hydrators()`.

## What the check does

- Runs the text comparisons of the two other checks, and confirms that the new modules embed no text. No published pipeline replaces a parsed stage, and no component replaces a default named above. 49 altered copies are noticed: each function in both places, another list to spawn, and a replaced stage or default.
- Compiles X's `candidate_pipeline.rs` and the files beside it unchanged. A pipeline with components of all kinds handles 4,000 random requests through `execute_stages`. Lean runs `composed`, the term of the theorems. Response, visible calls and their order agree. 2,723 requests finish, 761 panic and 516 never return. Each hydration stage fails in both ways. Cancelled tasks change 178 responses.
- Makes 14 edits to the text. Each changes compiled Rust, and Lean agrees with each on 200 requests. Four of them make a stage ask for the wrong list.

The check proves nothing itself. It compiles the definitions without their proofs, because it only runs them. `VerifyAll.py` compiles the modules, replays them through the kernel and reads their axioms.

The stand-ins come from `checks/StageRunner.py`. `JoinSet` picks the finish order and the cancelled tasks that the request asks for. The real Tokio is not run.

## Not covered

- **Calls inside a hydration stage are not in the trace.** The order theorems place each stage as a whole. How its hydrators overlap is not described, and no theorem says which effects a hydrator has outside the pipeline.
- `composed_finished` takes the cancelled tasks from some moment of the request and does not name it. `composed_flow` with `hydrate_ok` does: it is the moment at which `hydrate` was called.
- A panic and a hydrator that never finishes, both in one stage. Lean allows either outcome. The check does not produce both at once.
- Destructors, timeouts, and tasks that keep running after the request is dropped.
- The wrappers `execute`, `execute_traced` and `execute_instrumented`, and the bodies of the real components.

## Obligation framework-1

**Closed after an independent review**, by the claim `composed-delivery`. The obligation reads: "execute_stages applies enabled stages in order: hydrated query, concatenated sources, hydrators, sequential filters, sequential scorers, selection, post-selection hydration and filters, truncation, finalize."

| Part | Theorem |
| --- | --- |
| The order of the stages, truncation before `finalize`, a prefix of it if the request fails | `composed_order`, for any components |
| What each stage does with its enabled components, and what it hands to the next | `composed_source`, for any components |
| The response is that of the ordered model | `composed_delivery`, for components without state that all come back |
| The assumptions can be met | `composed_runs`, for every `Delivery` pipeline |

**What the review read.** `fetch_source`, `Serves.fetch`, `encode`, `awaited`, `Crew.link`, `Team.pipeline`, `Staffed`, `Calm` and `ModelsOuter`, against the Rust. It compiled the modules again, read their axioms and replayed them through the kernel. It found no false theorem. It found:

- The note named two of the shared cells and missed the one that matters. A released hydrator reads what a released source wrote, so `composed_delivery` alone does not describe `PhoenixCandidatePipeline`. The closing rests on `composed_source` and `composed_order` for that pipeline.
- The check did not look whether a pipeline replaces `run_hydrators`, whether a component replaces `Filter::run`, `Scorer::run`, `Scorer::update_all` or `Selector::run`, or whether the spawned list is the one that `hydrators()` gives. None does. It looks now.
- The check had no altered copies of its own.

**How the review reads the obligation.** It is about stages. A cancelled hydrator is missing from the result of its stage, but the stage ran, in its place, and handed on its result. So cancellation does not reopen framework-1. A request that panics or never returns has no response, and ran the first stages of the order.

**What this does not close.**

- *framework-2*, that concurrent components give the sequential result and failed ones contribute nothing. The finish order is covered here, but a cancelled, panicking or partly failed hydrator is not a component that "contributes nothing". See [Hydration](Hydration.md#the-obligations).
- *framework-4*, which is false as worded.
- Tokio itself, the real components and the ranking they compute.

The review added `RunnerProof/Flow.lean`, `composed_flow` and `state_in_runner`. **Nobody else has reviewed those**, so they have their own claim and the closing does not use them.
