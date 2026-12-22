# From the published constructors to the runner

[RunnerComposition](RunnerComposition.md) runs X's parsed `execute_stages` for any component lists. `PipelineWiring.lean` supplies the published ones. Lean parses the constructor and the `impl CandidatePipeline` of all six pipelines in [home-mixer/candidate_pipeline/](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline), runs them, and puts the lists, the limit and the hooks that come out into that runner. Everything is at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/PipelineWiring.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about 35 seconds. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: reviewed. `pipeline-wiring-1` is discharged at level `source`. `pipeline-wiring-2` is open:** the rule for it is proved, but [no model of this repository is shown to follow it](#components-that-a-model-leaves-out). This is one step towards `end-to-end-1` and [does not close it](#what-this-does-not-show).

| Pipeline | Constructor | `impl` | Components | Limit |
| --- | --- | --- | --- | --- |
| For You | [`build`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs#L224) | [L393](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs#L393) | 32 | 48 |
| Phoenix | [`build_with_clients`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L257) | [L1211](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L1211) | 112 | 35 |
| Ranked Following | [`build`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/ranked_following_candidate_pipeline.rs#L121) | [L225](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/ranked_following_candidate_pipeline.rs#L225) | 18 | 38 |
| Following | [`build`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/following_candidate_pipeline.rs#L165) | [L279](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/following_candidate_pipeline.rs#L279) | 21 | 112 |
| Reverse chronological posts | [`build`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs#L131) | [L191](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs#L191) | 15 | 101 |
| Phoenix scores | [`build_with_clients`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs#L98) | [L417](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs#L417) | 24 | 2800 |

## Theorems

Names without a prefix are in `PipelineWiring`. `W.` stands for `WiringProof.` A claim can name only theorems of its own module, so the end of `PipelineWiring.lean` repeats those of `WiringProof/` that the claims need.

| Theorem | Statement |
| --- | --- |
| `W.read_from_text` | The parsed text of each pipeline evaluates to the wiring in the theorems. `W.for_you_lists` and `W.phoenix_lists` write the names out, stage by stage. |
| `W.table_is_text` | The component table of `Activation` has the same components, in the same stages and order. So `Inventory/pipelines.json` is no longer the source of that table. The constructors are. |
| `W.limits`, `W.retained`, `W.spawned_lists`, `W.overrides` | The result limits, the hooks, and which trait methods each `impl` replaces. |
| `wired_response` | **The main result.** Every request that comes back has the response of exactly those components, in that order, each under the condition in its own text, with that limit and those hooks. Components may panic or never return, and spawned hydrators may be cancelled. |
| `wired_exact` | The same, and no condition is free: if the fields and switches that Rust declares as `bool` hold Booleans, each component is on exactly when its own `enable` gives `true`, on every query. No component is there twice. |
| `wired_stateful` | The stages of a finished request for components that share state. At each stage exactly the components that are on ran, in order. `cell_runs` is such a run. |
| `typed_decides`, `needed_names` | Why no condition is free. The kernel finds the 6 fields and 29 switches that have to be Boolean. |
| `components_distinct` | No pipeline has a component twice. |
| `W.wired_delivery` | If every call comes back, the text returns that response. `W.wired_runs` gives such a run for every choice of components, so the assumptions can be met. |
| `W.models_response` | A smaller model is right about its fields if each component that it leaves out keeps them. |
| `defaults_pruned`, `published_off` | At the published defaults, 5 components of For You and 32 of Phoenix are off. Leaving them out changes no response. |
| `for_you_over_phoenix` | For You and Phoenix as one model, with Phoenix inside `ScoredPostsSource`. `W.nested_runs` shows that the assumptions can be met. |
| `wired_outer`, `wired_sources`, `wired_staff` | The same wiring for theorems about `Delivery.Pipeline`, such as those of `RunnerComposition`. |

## Which condition, on which query

**Conditions.** `conditions_known` finds the parsed `enable` of all 222 components. If the text decides a condition on a query, the component is on exactly then (`enable_text`).

The text always decides, once values have their declared types. `W.Works.Typed` says that 6 fields of the query (`who_to_follow_eligible`, `feed_survey_eligible`, `is_shadow_traffic`, `has_cached_posts`, `exclude_videos`, `video_carousel_eligible`), 29 switches and the hook's `is_debug_request` are Booleans. It does not say which. Then `W.Works.Typed.exact` gives the condition, and `W.Works.Typed.unique` shows that two choices with the same query and the same outside answers are equal. Without the types a condition can be open (`W.untyped_is_open`). The script finds each of the 36 declared as `bool`.

An `enable` may also read something outside of the query, such as a decider or a random number. That answer is an input, one for each component and query.

**The query changes on the way.** Both query stages run before the sources, and every later stage asks its components about the query that they produced. This matters in Phoenix. [CachedPostsQueryHydrator](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/cached_posts_query_hydrator.rs#L144-L146) sets `has_cached_posts`, and [ThunderSource](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L23-L24) is off when it is set. In `W.Example.phoenix_cached` cached posts are found and only `CachedPostsSource` runs. With the conditions read off the first query, three other sources would run instead.

**Shared state.** Six fields of the query are cells that components of one request share: `in_network_replies`, `following_pagination_meta`, `ad_drops`, `video_carousel`, `video_carousel_ctr_model` and `served_post_score_infos`. A component that reads one is no function of its arguments, and `W.Cell.cell_is_state` shows that for a small example. `wired_stateful` lets bodies depend on everything that happened before. It assumes that conditions do not, and the script finds no cell in any embedded condition or helper.

## Components that a model leaves out

`W.Models p m` says that `m` is a model of the pipeline `p` for one part of the query and one part of each candidate. Every component of `p` either has a partner in `m` that is on at the same time and does the same to that part, or it leaves the part as it is while it is on. It must be shown for each stage, **for every query and every list of candidates**. That is more than `pipeline-wiring-2` needs: a component that keeps the part only because of what an earlier stage did does not satisfy it. An assumption about a remote result goes into the query or the components as an input.

`W.Example.origins_response` uses it. A model with ten sources gives the origin of every post that Phoenix selects from its 112 components, **for filters that keep every post**. `W.Example.filters_matter` is the other side: For You without its filters is no model of For You if a filter removes something.

That model is an example, made for this purpose. **`pipeline-wiring-2` stays open** until `W.Models`, or a weaker form for the values that reach a component, is shown for the models that the repository uses, with the published bodies of the components they drop.

## What was found in the text

- Phoenix builds [`_impressed_posts_hydrator`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L397) and puts it in no list (`W.built_and_unused`).
- Phoenix is the only one that [spawns its hydrators](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L1227), and it always spawns the list that `hydrators` returns. It is also the only one that keeps retrieved posts [only for debug requests](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L1259).
- `RESULT_SIZE` is 35 in [params/config.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/config.rs#L20) and 2800 in [phoenix_scores_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs#L84). The evaluator keeps them apart, and so does `Inventory/pipelines.json`: `params::RESULT_SIZE = 35` for `PhoenixCandidatePipeline` and `RESULT_SIZE = 2800` for `PhoenixScoresPipeline`. It used to say 35 for both, see [Review](#review).

## Assumptions

- **What components do** is an input, `W.Works`: their bodies, their clients and all remote answers, as functions of their arguments. Only `enable` comes from the text. A component that reads a cell written by another one is not a function of its arguments. For it `wired_stateful` holds instead, which gives the stages of the run but no closed form of the response.
- **The meaning of the constructors.** `WiringProof/Eval.lean` is a hand-written reading of a small part of Rust. `Box`, `Arc`, `clone` and `await` change nothing in it. It refuses what it does not know, such as `if`, closures, `mut`, iterators and attributes. It is compared with `rustc`, not proved.
- **Types.** A query has the types that Rust declares (`W.Works.Typed`).
- **Checked by the script, not proved:** which file a name refers to, that its type has the parsed `enable` there or none and the default, the 36 `bool` declarations, that no condition names a shared cell, that the production entry points pass each client under the parameter it is for, and that [server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs#L940-L958) puts Phoenix inside For You.
- **For You over Phoenix.** `W.Inner.Answers` assumes that [ScoredPostsSource](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/scored_posts_source.rs#L18) skips, or runs Phoenix through [`run_pipeline`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L43) on the query it was given. When it skips, and how posts become feed items, are inputs. The feed items may depend on the query's cells, because the [video carousel](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/video_carousel_filter.rs#L80) is passed that way.
- **The runner.** Everything that [RunnerComposition](RunnerComposition.md#assumptions) assumes about the runtime and the default methods.

## What this does not show

- What any component computes. Ranking, filtering rules and remote calls are the subject of other modules, or open.
- What `ForYouServer` does before and after the pipeline. So `end-to-end-1` stays open.
- That the existing models of this repository satisfy `W.Models`. `W.models_response` says what has to be shown for each.
- Which components run in production. `defaults_pruned` is about switches at their published defaults, and X does not publish the deployed values. `published_off` lists only what `Activation` calls off. Four components that `Activation` calls off only if the Jetfuel frame catalog returns nothing are not in it.
- What side effects do. They start with the final response.

## What the check does

- Compares the embedded text with upstream, and looks for the facts that the script is trusted with. 98 altered copies are noticed, such as a component from another folder, a field or switch of another type, and a condition that reads a cell.
- Compiles the constructors and `impl`s unchanged, against X's own `candidate_pipeline.rs`, with generated stand-ins for the components, the clients, Tokio and `futures`. Rust and Lean list the same 222 components, made from the same clients, with the same limits and hooks.
- Compares `Inventory/pipelines.json` with Lean: the same components, stages, order and conditions. Each limit must have the name that the getter returns and a value that gives the compiled limit, which is also the one in `W.limits`: 48, 35, 38, 112, 101 and 2800. 23 altered copies are noticed. 18 of them have a wrong limit, such as 35 for Phoenix scores, 2800 for Phoenix, or the right number under a name with or without `params::`.
- Tests how `Inventory/inventory.py` finds a limit. In 13 variants of the declarations in `phoenix_scores_pipeline.rs`, such as a local constant, an import, a renamed import and `params::` next to a local constant, it must find the number that `rustc` finds. In 28 unclear cases it must refuse, such as only a glob import, a local constant and an import of the same name, a `cfg`, another module called `params`, or a getter that is not just the name of a constant.
- Sends 600 random requests through all six compiled pipelines. Response and started side effects equal those of Lean, which runs `W.Works.pipeline` with the conditions proved to be those of the text. The text decides all 44400 conditions. Lean computes them and the stand-ins obey: the real `enable` bodies are not compiled here. `checks/Activation.py` compiles some of them. In 35 requests a condition changes once cached posts are found, and all 35 would differ if conditions were read off the first query.
- Makes 24 edits that change the wiring, such as two sources in the other order, a missing or doubled filter, clients in the wrong order, another limit. Lean reads the same change as `rustc` each time. 3 edits change nothing in both.
- Makes 10 edits that Rust accepts and Lean must refuse, such as `filters.reverse()`, a condition around a list and an own `finalize`. All are refused.
- Forges compiled proofs that claim the published wiring for another constructor or another `impl`. The kernel rejects both and accepts the real one.

The kernel also decides 3 texts that must be read alike, 10 that must be read differently and 29 that must be refused (`WiringProof/Refused.lean`).

## Review

The review changed the following.

- The claims named theorems of `WiringProof/`, which `VerifyAll.py` does not accept, and a trait method without a body. They now name theorems of `PipelineWiring`, and items that a statement reaches.
- `wiring_of` left compiled code in `WiringProof/Eval.lean` that the audit forbids. It now runs without `unsafe`. What it adds is the same, and the kernel still checks it.
- `WiringProof/Decided.lean` and `WiringProof/Stateful.lean` are new. Before, a condition was free where its text gave no Boolean, and components with shared state were tied to the lists but not to their conditions.
- The script accepted a component from another folder if the file had the same name. It now reads the `enable` in the file that the import names.
- `Inventory/inventory.py` looked a limit up in `params/config.rs` first and in the pipeline's own file second, so `Inventory/pipelines.json` had `RESULT_SIZE = 35` for `PhoenixScoresPipeline`. It now follows the name as Rust does: a bare name is the one constant or import that the file declares, and `params::` leads to `params/config.rs`. It stops with an error where that is unclear. One line of `pipelines.json` changed, from 35 to 2800. The theorems and the compiled comparison had 2800 all along, but the script did not compare the limits in `pipelines.json`. It does now.
