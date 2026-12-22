# What a query hydrator writes, and what its failure leaves

query-hydration-1 asks: "Each hydrator writes only its own query fields, and its failure leaves the documented default." `QueryFields.lean` and `FieldProof/` answer it part by part, for all 35 query hydrators of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. They build on [NetworkFlag](NetworkFlag.md), which proved what each `update` does.

```sh
python3 -B checks/QueryFields.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about one minute. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: reviewed by an independent sub-agent, by no person. Three claims are at level `source`, and nothing is discharged.** query-hydration-1 stays open as it is written: it is ambiguous, and false for `served_ids` in the reading below. What the reviewer added has had no second review. See [The review](#the-review).

Two kinds of evidence are here:

- **Run.** Lean runs all 35 `update` texts, for any two queries, and five of the 35 `hydrate` texts, for every answer of their services. These are the claims at level `source`.
- **Read.** From the other `hydrate` texts Lean takes only the names of the fields that they fill and the kinds of `return`. That says nothing about values, so these claims are lower.

## The answer

The sentence leaves two things open. It does not say what "own" means, and the release documents no default for a failure. There is only the derived `Default` of the query.

| Reading | Holds? | Theorem |
| --- | --- | --- |
| `update` writes only the fields that the `hydrate` of the same hydrator names | **Yes**, for all 35. The two lists come from two separate texts. The one of `update` is also what it does (`write_sets`) | `own_fields` |
| Nobody else writes those fields | **No**, for three fields | `shared_fields` |
| A failure leaves the value from before | **Yes**, if no other writer of the field answered | `failure_keeps` |
| A failure leaves `Default::default()` | **For every field but `served_ids`**, under the same condition | `failure_leaves`, `request_left` |

## The counterexample

It needs no unusual switch. The client may send `served_ids`, a list of posts that it already showed. `ServedHistoryQueryHydrator` replaces the list with the stored history. The client sends `[1]`:

| The stored history | `served_ids` afterwards | Posts in the feed |
| --- | --- | --- |
| cannot be read | `[1]`, from the client | 102, 140, 150 |
| is empty | `[]` | **101**, 102, 140, 150 |
| holds post 2 | `[2]` | 101, 140, 150 |

Post 1 has the number 101 in the feed. `served_after_failure` is this run of `get_for_you_feed` in the kernel, with stand-ins for services, sources and the filter.

`served_decides` runs the published `hydrate`, `update` and `PreviouslyServedPostsFilter.filter` for For You and Ranked Following at the declared defaults. It takes the service replies and the result of the history helper as inputs.

- After an error the filter drops every post that the client listed, with its reposts and direct replies.
- After an answer it drops what `recently_served_ids` gives, and the client's list does not count.

Both gates are on by default, for all requests and not only for older posts. A history that is not empty but older than the ten minutes of `ExcludeServedTweetIdsDuration` acts like an empty one (`helper_models`).

The theorem is about this one filter. Other filters, the sources and the selection still decide whether a post is shown. Keeping the client's list may well be what the authors want. It is still not `Default::default()`.

## Who shares a field

| Field | Writers | After one of them fails |
| --- | --- | --- |
| `video_carousel_eligible` | In For You, `ServedHistory` assigns the value. `VideoCarouselTapper` then combines its answer with the existing value using OR. | If the first fails, the second can still set it. If the second fails, the first value remains (`eligible_value`). |
| `video_carousel_hidden` | `VideoCarouselSeeLessOften`, `VideoCarouselBackoff`, `VideoCarouselBackoffSchedule`, all in Phoenix, using OR | True if it was already true or any successful writer sets it (`hidden_value`). |
| `user_demographics` | `AdsUserState` in For You, `UserDemographics` in Phoenix | Phoenix keeps what For You found. An `Ok` with `None` removes it (`demographics_value`) |

At the published switches at most one writer of each is on, for any query (`shared_off`, `shared_on`).

One field is shared in another way. `video_carousel_ctr_model` is a cell behind an `Arc`, and the clone for Phoenix has the same cell. So Phoenix fills it in the query of For You too (`clone_shares`). A test of the release expects this.

## What each kind of failure leaves

| What happens | What is left | Evidence |
| --- | --- | --- |
| The hydrator is off, or returns an `Err` | The prior value | `no_answer`, `failure_keeps`, and compiled Rust |
| Its first call is too late, and it has a limit | An `Err`, so the same | `packs_runs` for one text. Compiled Rust for the eight with a limit |
| The future of a client never ends, and `hydrate` sets no limit | `hydrate` and the runner never end either. Neither text has a limit. [This is not a statement about X's servers](#time) | `demographics_runs` and `served_runs` for two texts. Compiled Rust for 22 hydrators, and for the second call of `UserInferredGender`, which only new users need |
| It panics | No query | `runner_panic`, and compiled Rust |
| An `Ok` with nothing in it | The defaults, **over** the prior value | `ok_default`. In a new query this differs from an `Err` only for the served history (`ok_default_fresh`) |
| Part of it fails and it returns an `Ok` all the same | What `hydrate` made of it. The runner cannot tell | `hood_setting` for the gate of `UnderTheHoodSetting`. The others below by reading |
| It fails in Phoenix, inside For You | What For You had left | `request_left`, `phoenix_value` |

Two flags tell an empty answer from a failure: `followed_user_ids_hydrated` (`followed_runs`), and `device_accounts_read`, by reading only. For most other fields an empty `Ok` and a failure look the same.

If the served history fails, `who_to_follow_eligible` and `feed_survey_eligible` keep their value (`served_lookup`), which is off in a new query. After an empty history they are on (`helper_models`). So a failure hides these modules.

### Time

The limits here are those in the text of `hydrate` and of the runner. The clients have their own. In the release the served history gives up after 300 ms, past request timestamps after 500 ms, and user history labels after 60 ms, for example. Many clients are not published. So "never ends" means a client whose future never ends, which a client with a limit should not have. Lean has no Tokio: a timeout is a comparison of two numbers there, and in compiled Rust a clock written for the check. Limits of gRPC and of X's deployment are not in the model.

### By reading only

No theorem states these:

- `VideoCarouselTapper` reads `served_history`. After a failure that is empty, which counts as "no carousel shown lately", so the tapper may switch the carousel on.
- These failures end in an `Ok`: the history of the other platform in `ServedHistory`, the filters of other accounts in `CrossAccountSeen`, the critic scores in `CachedPosts`, and the topics in `RecentViews`.

## Theorems

All are in namespace `QueryFields`.

| Theorem | Statement |
| --- | --- |
| `write_sets`, `leaves_complete` | What each `update` leaves in each of the 99 fields, for any two queries. There are no other fields. |
| `own_fields`, `shared_fields`, `shared_off`, `shared_on` | See above. |
| `ends_of_hydrate` | Two texts have no `Err`: `Ip` and `VideoCarouselCtrModel`. Three have an `Ok` without some of their fields. Eight limit the time of a call, which need not be their only one. |
| `no_answer`, `failure_keeps`, `field_value`, `eligible_value`, `hidden_value` | A field after both query stages, for each of the six pipelines and any query. |
| `runner_stage`, `runner_panic` | The text of the runner does this. |
| `received_fresh`, `failure_leaves` | The query before any hydrator, and after a failure, for all twelve methods of `server.rs`. |
| `request_left`, `parsed_left`, `served_kept` | The four For You methods, on to the query of Phoenix. |
| `phoenix_value`, `demographics_value`, `clone_shares`, `cell_value` | Phoenix inside another pipeline. |
| `chronological_clone` | The inner pipeline of Following has no query hydrators. |
| `ok_default`, `ok_default_fresh` | When an `Ok` with defaults is the same as an `Err`. |
| `packs_runs`, `demographics_runs`, `followed_runs`, `hood_setting`, `hood_gate` | Four `hydrate` texts, run on every answer of their services. |
| `served_runs`, `served_lookup`, `served_decides` | The text of the served history on every answer, what is left after both query stages, and what the filter then drops. |
| `decides_applies`, `helper_models` | The assumptions of `served_decides` can hold together. Models of `recently_served_ids` and `is_module_eligible`. |
| `served_after_failure`, `shared_after_failure`, `example_applies` | Kernel runs. Their server meets the assumptions of `request_left`. |
| `edited_own`, `edited_lookup` | Two edited texts break `own_fields`. A lookup edited to hide its error gives the `Ok` of an empty history. |

## What is assumed

- `Follows`: the `update` of each component does what its text does. `parsed_left` does not need it.
- `Faithful` and `Site.Sound`, for `request_left`, as in [NetworkFlag](NetworkFlag.md) and [ForYouPath](ForYouPath.md).
- `Says`, for `served_lookup` and `served_decides`: the hydrator returns what the run of its text gives.
- For the text of the served history, `starCalls` turns `a * b` into a call, because the evaluator has no `*`. What it calls is given to Lean: `recently_served_ids`, `is_module_eligible`, `other_platform_recent`, the platform and the timeline.
- What `hydrate` returns is an input, except in the five texts that Lean runs. `exits` lists all ends that the syntax allows, not which one is taken.
- `clone_shares` has a model by hand of one cell in memory. Everywhere else a query is copied by value. Four more fields are behind an `Arc`. No query hydrator writes them.

## The check

1. **Text.** All 35 `hydrate` texts equal upstream byte for byte. 42 altered copies are noticed.
2. **Defaults** of the 48 written fields, on upstream's struct in compiled Rust.
3. **Both pipelines in compiled Rust.** Upstream's runner, `hydrate` and `update` run for 30 of the 34 wired hydrators, and for the unwired one. In 2,677 requests hydrators are off, or their services answer, find nothing, fail, come late, or fail on one call only. Lean gets what each `hydrate` returned and gives the same 99 fields after each stage. It also gives the same cell of For You after Phoenix. 73 more have a service that hangs or panics.
4. **The five texts** that Lean runs, for 114 combinations of answers.
5. **The served history.** The models of `recently_served_ids` and `is_module_eligible` agree with compiled Rust for 1,500 made-up histories. Then ten requests go through upstream's runner for hydrators and for filters, with upstream's `enable`, `hydrate`, `update` and `filter` and the defaults of `param.rs`. They differ in the client's list, the answer of the lookup, the kind of request and the switch of the filter.
6. **Six edits** change compiled Rust: an `update` that writes one more field, one that replaces the shared cell, a `hydrate` without its flag, one without its limit, one that hides its error, and a runner that writes defaults after an `Err`. With each of the last two the post of the counterexample stays.
7. **A forged proof** about an altered `hydrate` is rejected by the kernel.

## What is not covered

- The `hydrate` of `ScoringSequence`, `ImmersiveScoringSequence`, `RetrievalSequence` and `RecentViews` is parsed but never run. It reads columnar data with libraries that are not in the release.
- Clients, their value types and some helpers are stand-ins in compiled Rust, and so are `tokio`, `join_all` and the clock. `enable` is an input there, except for the served history and its filter, whose `RequestContext` is a stand-in.
- Whether a value that a hydrator returns is right.
- What later stages do with a default, beyond the filter in the counterexample. `AdAdjacentServedFilter`, `PhoenixSource` and `TweetTypeMetricsHydrator` read `served_ids` too.
- Ranked Following from the request into Phoenix, and Following from the request into `ReverseChronPostsPipeline`. Following does not run Phoenix. `failure_leaves` covers the first pipeline of both, `phoenix_value` and `served_decides` the clone of Ranked Following, and `chronological_clone` that of Following. No theorem here joins them through the text of a source.
- The switches that X runs with. `shared_off` and the counterexample use the published defaults.

## The review

A second agent, not the author, read the statements against the release, rebuilt the modules, replayed them in the kernel and ran the check.

What held up: the 35 texts and their number, `own_fields` (its two lists come from different texts, so it could fail, and `edited_own` shows that it does for edited ones), the three shared fields, the counterexample and its gates, and the split of `ok_default_fresh`.

What was wrong or open:

- The notes had Following go into Phoenix. It goes into `ReverseChronPostsPipeline`, which has no query hydrators (`chronological_clone`).
- "No answer to the request at all" was said of X's servers. It is true of two published texts and a client whose future never ends. See [Time](#time).
- `own_fields` compares names, and the text did not keep that apart from what `update` does. They are two claims now. Only the second is at level `source`.
- `shared_off` is about labels in `Activation.lean`. `shared_on` is about whether the components run.
- The counterexample was one feed, with a made-up lookup and filter, and the check called the filter without its gate or the runner. `served_decides` and part 5 of the check replace that.
- What a failure does to the two module flags was by reading only. `served_lookup` is a theorem.
- The type of `inner` in `AdsUserStateQueryHydrator` was given to Lean by hand and not checked here.

Controls made for the review and not kept: with `≤` changed to `<` in the model of the window, or in the model of the fatigue time, the check fails.

## Source text

The texts in `FieldProof/Source.lean` are from xai-org/x-algorithm, Apache-2.0: the `hydrate` methods in `home-mixer/query_hydrators/*.rs`. `FieldProof/Example.lean` has edited copies of two methods and `FieldProof/Served.lean` one of the `hydrate` in `served_history_query_hydrator.rs`, marked as such. The text of the filter is in `Bridge/SourceFilters.lean`.
