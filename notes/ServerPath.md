# From the request to the response

`ServerPath.lean` and `ServerProof/` run the published Rust of the For You request path in Lean: the four gRPC methods, `QueryBuilder::build`, `ForYouFeedServer::get_for_you_feed` and what they call. Behind them runs the parsed pipeline runner of [RunnerComposition](RunnerComposition.md). Everything targets xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ServerPath.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute and a half. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

An independent review on 2026-12-22 accepted four claims as source evidence. This module supplies the four For You cases of [the twelve-handler proof](HandlerQueries.md#why-entry-1-is-closed).

- **entry-1 is closed in HandlerQueries.** `build_query` gives the query builder's result for every request type, including the override, 200 ms timeout and fallback. This module follows the four For You handlers through their changes after `build`. HandlerQueries covers the other eight and proves what each handler sends to its first pipeline.
- **entry-2: proved for everyone but two test users, and open.** Users 123 and 234 get an empty feed without a run of the pipeline. This needs an exception in the wording. It is no sign of lost or reordered items.
- **end-to-end-1: advanced and open.** The server and the runner are joined. The components of the pipeline are parameters.

## Theorems

All are in namespace `ServerProof`.

| Theorem | Statement |
| --- | --- |
| `build_query` | One equation for the text of `build`, for any request, history and services: result, query and calls. |
| `build_network` | The query flag `in_network_only` is set exactly if the request asks for it or the profile in use opts out. Which profile is in use, by the time of the answer. |
| `build_answers` | `build` comes back even if both profile services hang. |
| `feed_items` | What `get_for_you_feed` returns: nothing for the two test users, for all others the selected items in order plus heads cards and at most one trace frame, first and at position 0. |
| `feed_answers`, `feed_hangs` | When it returns, and that no feed comes back if the trace call hangs. The request then hangs, or ends with the panic of a card call beside it. |
| `on_runner_source` | The seam: the pipeline of the server is the parsed `execute_stages`. |
| `OnText.for_you`, `for_you_debug`, `for_you_urt`, `for_you_urt_debug` | From the gRPC message to the response, through the runner. |
| `OnText.posts` | For everyone but the test users, the posts of the response are the posts that the pipeline selected, all of them and in order. |
| `around_responds` | Every `Delivery` pipeline gives such a server, and it responds. So the theorems above are not empty. |
| `for_you_modelled` and three more | Every response of the text is one that the handwritten model in `Entry.lean` allows. Results about `Entry.Serves` hold for the text. |
| `Example.whole_request` | The kernel runs one request from the message to the response, with the parsed runner. |
| `Example.test_users_get_nothing`, `opt_out_by_time`, `trace_blocks` | The findings below, as runs of the text. |
| `Example.edits_show`, `card_edit`, `limit_matters` | Edited copies of the text give something else. |
| `Refused.parser_refuses`, `evaluator_refuses`, `patterns_refused` | Rust close to the fragment has no tree or no meaning, so no theorem speaks of it. |
| `Refused.for_request`, `patterns_read` | `TimelineType::for_request` of the release, for all five request types, and what other patterns give. |
| `Refused.fails_sound`, `arm_unread`, `if_let_unread` | An arm is left out only if the value certainly fails its pattern. Otherwise the run is `stuck`. |

## What we found

- **Two test users get an empty feed.** `TEST_USER_IDS` is `[123, 234]`. They get `Ok` with no items, and the pipeline is not asked. The obligation should say "for everyone else". Kernel run: the same pipeline would have selected four items for user 123.
- **An opt-out can fail to reach the query.** An explicit request for in-network posts always sets the flag on a successful build. Otherwise, the flag depends on the profile that the builder uses. If the profile lookup fails or times out, the builder uses `ViewerData::default()`. A stored opt-out can be lost if that default lacks the preference. X did not publish the default profile's definition.
- **The flag is not the feed.** No theorem here says that a feed with the flag has only followed accounts. In the release the flag switches retrieval sources off (Phoenix, topics, MoE, SimClusters, tweet mixer, popular posts and others). These run in the inner scored-posts pipeline. Ads, prompts, account suggestions and frames come from other sources that do not read it.
- **200 ms is not a strict limit in the model.** See "Time" below.
- **The trace frame has no timeout.** If Jetfuel never answers that call, no feed is sent, although it is ready. A deadline inside the Jetfuel client or in tonic would change this and is outside the text. The heads cards have a limit of 300 ms for all of them together. This only concerns viewers for whom the switches turn the frame on.

## How it is built

| File | Content |
| --- | --- |
| `Source.lean`, `Syntax.lean` | 28 items of upstream, byte for byte. The kernel checks that the parser of `Bridge` gives each tree. |
| `Semantics.lean` | What this Rust means. Everything outside the text is asked of a `World`. |
| `Values.lean`, `Services.lean` | Lean types for the query, items and replies, and the list of all outside calls (`Services`). |
| `Build`, `Switches`, `NewQuery`, `Query`, `Frames`, `Cards`, `Rows`, `AddCards`, `Feed`, `Handlers`, `Urt`, `UrtHandlers` | One equation for each function of the text. |
| `Placement.lean`, `Request.lean` | Where cards go, and what the equations imply. |
| `Model.lean` | The link to `Entry.lean`. |
| `Edited.lean`, `Example.lean`, `Refused.lean` | Altered copies, a server that the kernel can run, and what is refused. |

A service may answer with anything, after any time, never, or with a panic. Its answer may depend on everything that happened in the request before.

## Patterns

Until 2026-12-23, `matchPat` had one answer, `none`, for "does not match" and for "this file cannot read the pattern". A `match` then went on to `_`. `TimelineType::for_request` has the arms `RequestType::RankedFollowing`, `RequestType::Following` and `_`, and the evaluator gave `Home` for all of them. Compiled Rust gives `RankedFollowing` and `HomeLatest` for the first two. Literals as patterns had the same fault, and `E::a` with a small letter was read as a variable, which matches everything.

`matchPat` can now also be asked whether a value certainly fails a pattern (`.some .fails`). `match` and `if let` go on only then. Otherwise they are `stuck`.

- **Compared:** `None`, `Some`, `Ok`, `Err`, variants without data or with one payload, Booleans, unsigned literals, strings, tuples, structs with all fields, `|`, and these inside each other.
- **`stuck`:** constants, variants under an imported name, an alias or `Self` where the value has the full name, slices, variants with several payloads that could match, tuples and structs matched through `&mut`, and values that only other code can read. A path alone does not say whether it names a constant or a variant, so this file goes by the usual spelling: a name without a lower case letter may be a constant. That is a convention of this parser and evaluator, not a rule of Rust, which only warns about other spellings. So a variant such as `Kind::A` is `stuck` unless the value is that variant. A constant with a lower case letter in its name would be taken for a variant. A lone name with a small first letter is read as a variable.
- **No earlier theorem was wrong by this.** The 28 items here use `Some`, `Ok`, `Err` and `Item::Post` in a `match` or `if let`. All modules on this evaluator compile again without a change to their text.
- **The other evaluators that had this fault.** The `if let` of `FollowingProof/Semantics.lean` and `NetworkProof/Update.lean` now asks `.fails` too. `OutputProof/Semantics.lean` has a matcher of its own, which now has three answers: a match, a certain mismatch, and neither. See the notes on [Following](FollowingPath.md#the-check), [the network flag](NetworkFlag.md#the-check) and [timelines](TimelineOutput.md#patterns).

## What is assumed

- **The meaning of Rust** in `Semantics.lean` is written by hand. The check compares it with `rustc`. It is not proved.
- **Order.** `join!` and `join_all` run their futures one after another. The services may give any answers, so no combination of results is lost, but nothing is said about overlap. If the first branch of a `join!` hangs, the second still runs, and its panic ends the request. After a panic, calls of other branches are not recorded.
- **Time.** The model measures time from the start of a call. It uses a successful answer that arrives before the limit. At or after the limit, the input `late` determines whether the model accepts the answer. The proofs cover either choice. They do not establish when Tokio polls a task or cover a runtime dropping an answer that was ready before the limit.
- **Without effect:** logging, statistics, spans and `with_active`. The part of `pipeline_summary::scope` that adds a trace to an outer pipeline's trace belongs to this.
- **Overrides** are a list in the order in which the `HashMap` gives them.
- **Shared cells.** A fresh `OnceLock` or `Arc` in the query is an empty value. That clones of the query share it is not modelled.
- **Not parsed, and parameters here:** the switch library, deciders, ID generators, `is_shadow_traffic`, `timezone_string_to_enum`, `network_type_string_to_enum`, `RequestContext::parse`, the cursor decoder, `strato_context::parse`, trace headers, `heads_card::body`, `trace_json`, `pipeline_trace`, the Jetfuel view, `make_urt_timeline` and the Thrift encoder.
- **`Reading` and `Timelines`** say what the link to `Entry.lean` needs of these. The check proves `Reading` for the services that it runs.

## What is missing for end-to-end-1

- `OnText` takes the pipeline as `pipe`, a `Delivery.Pipeline` that holds the answers of all services for one request. The sources, hydrators, filters, scorers, selector and side effects of `ForYouCandidatePipeline` have to be derived from their text and put there.
- One of these sources runs a second pipeline, `PhoenixCandidatePipeline`. That one spawns its hydrators, so tasks can be cancelled there.
- `RunnerComposition` assumes that within a request a component's answer depends only on its arguments. `ThunderSource` and `FollowingRepliedUsersHydrator` share a cell and can break this when the second is on. It is off in the published defaults.
- `make_urt_timeline` for the two URT methods.

`OnText.exact` and `OnText.posts` need that no hydrator is spawned. The check confirms that `ForYouCandidatePipeline` does not replace `spawned_hydrators`, whose default is `None`.

## The check

1. The 28 items equal upstream byte for byte. The comparison notices each of the 27 edits below.
2. The fields of `ScoredPostsQuery` and `ForYouFeedOutput`, which functions are `async`, and that the For You pipeline replaces no stage or wrapper of the runner. Six altered copies are noticed.
3. **The server.** The pinned files are compiled with the stand-ins of `checks/Entry.py`. `execute_traced`, `execute_instrumented` and `scope` are upstream's. A stand-in replaces `execute_stages` and returns random items. 4,000 random requests go to the four methods, with clients that fail, hang, answer late or panic. Lean runs the parsed text on them in the world of the theorems. The query that the pipeline gets, the response and the calls agree. After a panic only the query and the panic are compared.
4. The same for 27 edits, 600 requests each. Every edit changes answers of compiled Rust, and Lean follows it.
5. **The server with the real runner.** All ten files of X's candidate-pipeline crate are compiled behind the same server, so `execute_stages` is upstream's. Only the path of `crate` changes, and the futures of `async_trait` are boxed without `Send`. The For You pipeline has made-up query hydrators, sources, filters, selector, late filter and side effect. It has no other kinds, like the published one. Lean runs `around`, the server for which `around_text` proves `OnText`. On 2,000 requests the query on entry, the response, the calls and the input of the side effects agree. The side effects run only after the response is there.
6. Nine edits of the joined program each change answers of compiled Rust. Lean follows the three in the server. The six in the runner are: no query hydration, no dependent hydration, no late filter, no cut to the result size, no record of the cut items, and no side effects.

7. **Patterns.** `for_request` in `Refused.lean` equals upstream. Compiled Rust returns what the theorem lists for each `RequestType`, and what `patterns_read` lists for each of its values. For nine of the patterns that are `stuck`, Rust takes the first arm, so going on to `_` would be wrong.

`execute` and `current_time_ms` have no edit, since For You does not call the first and the time is not printed.

## The review

The reviewer did not write the proofs. Results, on Lean 4.37.1:

- **One wrong meaning, fixed.** `join!` stopped at a first branch that hangs and never ran the second. Compiled Rust panics if a card call panics beside a hung trace call, and the old `feed_hangs` said that it hangs. `beside` in `Semantics.lean` now runs the second branch. `feed_hangs` and `Example.trace_blocks` say both outcomes. The old meaning fails step 3 on 26 of the 4,000 requests, once with the wrong outcome.
- **One overclaim, fixed.** The comments, this note and the claim said that the *feed* is limited to followed accounts. The theorem is about the query flag.
- **The missing comparison, added.** Steps 5 and 6 are new, and so are panics and the calls beside a hung call in step 3.
- **Not empty.** `build_query` is an equation without assumptions. `around_text`, `around_runs` and `around_responds` give a server with the parsed runner for any `Delivery` pipeline, and it responds. `feed_total` and `serve_total` show that no request ends in `stuck` if the runner does not.
- **The parser.** It adds to `Bridge.step` and gives each addition a name that other Rust cannot produce. `Refused.lean` tests its limits. All 28 trees are checked by the kernel. `Inventory/Audit.lean` now lists it, so the claims can be `source`.
- **Kernel replay** of `ServerPath` and all modules of `ServerProof/` passes. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Scope of the three obligations

- **entry-1** ends at the first pipeline call. The [handler table](HandlerQueries.md#what-happens-to-a-query) shows where Following and Ranked Following set `in_network_only` to true. Later calls from sources use a query that may already have changed.
- **entry-2:** the words "except for the two test users". Nothing else is missing for feeds that come back.
- **end-to-end-1:** the list in "What is missing" above.

The other proofs in the repository, `Inventory/claims` of other modules and a full `VerifyAll.py` run were not part of this review.
