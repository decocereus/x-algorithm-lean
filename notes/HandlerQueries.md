# The query that each pipeline receives

`HandlerQueries.lean` and `HandlerProof/` follow a request to each of the twelve gRPC methods of `home-mixer/server.rs` up to the call in which a pipeline receives its query. [ServerPath](ServerPath.md) did this for the four For You methods. Its theorems are used here. The other eight handlers and the methods of the four servers behind them are parsed here. Everything targets xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/HandlerQueries.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: reviewed independently on 2026-12-22. Three claims are source evidence. entry-1 is discharged, for the query that a server hands to its pipeline.** The queries of [pipelines inside pipelines](#what-is-not-covered) are not part of it. See [the review](#the-review).

## What happens to a query

`build` makes the query. This table is what each method changes before the pipeline gets it.

| Methods | Pipeline | `in_network_only` | Other changes |
| --- | --- | --- | --- |
| `get_scored_posts` | `PhoenixCandidatePipeline` | as built | none |
| `get_debug_scored_posts` | `PhoenixCandidatePipeline` | as built | `return_backbone_scores`, `is_debug_request` |
| `get_for_you_feed` | `ForYouCandidatePipeline` | as built | none |
| `get_debug_for_you_feed` | `ForYouCandidatePipeline` | as built | `return_backbone_scores` |
| `get_for_you_feed_urt` | `ForYouCandidatePipeline` | as built | context, polling, device IDs, cursor |
| `get_debug_for_you_feed_urt` | `ForYouCandidatePipeline` | as built | the same and `return_backbone_scores` |
| `get_ranked_following_feed_urt`, `get_following_feed_urt` | `RankedFollowing…`, `FollowingCandidatePipeline` | **true** | context, polling, device IDs, cursor |
| `get_debug_ranked_following_feed`, `get_debug_following_feed` | the same two | **true** | `return_backbone_scores` |
| `get_phoenix_scores`, `get_debug_phoenix_scores` | `PhoenixScoresPipeline` | as built | the posts to score |

"As built" is true if the request asks for it or the profile in use opts out. The six debug methods pass the overrides of the request to the switches. The others pass none.

## Theorems

The main ones are in namespace `HandlerQueries`.

| Theorem | Statement |
| --- | --- |
| `handed` | In a run of any method on any request, the first query that a pipeline receives is `Servers.sent`, at the pipeline of this method. Later ones are handed on by that pipeline while it runs. |
| `query_of_request` | What this query is, in one statement about the text: `build`, the profile by the time of its answer, the flag, and the changes of the method. |
| `always_ends` | The runs that `handed` speaks of are all runs, if each pipeline answers, panics or hangs. |
| `received` | With pipelines that ask no other pipeline, `sent` is the only query received. |
| `sent_none` | When no pipeline receives a query: missing query, viewer 0, a test user, or a profile client that panics in time. |
| `stopped`, `test_user` | What these requests get: a refusal without a call, a panic, or an empty message. |
| `received_fields`, `received_urt` | The flag, the debug fields, the posts to score, the request type and the user of the query. The context, polling, device IDs and cursor of the URT methods. |
| `profile_used`, `fallback_flag` | Which profile counts by the time of its answer, and what a failed lookup does to the flag. |
| `pipeline_decides` | If the pipeline hangs or panics after it received the query, so does the request. |
| `text_modelled`, `modelled` | `Entry.lean` allows the first query that a pipeline receives. |
| `Servers.request_eq` in `Received.lean` | One equation for all paths of all methods: result and calls. It has no assumptions. |
| `every_method`, `without_pipeline`, `opt_out_by_time`, `pipeline_faults` | One set of servers in the kernel, on all twelve methods. |
| `nested_pipeline` | A kernel run in which For You hands a changed query to the parsed `run_pipeline` of the scored posts. `received` does not apply to it, `handed` does. |
| `flag_edits`, `other_edits`, `test_user_edits` | Eleven runs of the text, nine of them of edited copies. The copies send something else. |
| `Refused.parser_refuses`, `evaluator_refuses` | Rust close to the fragment has no tree or no meaning. |

`Servers.path` is the right side of `request_eq`. The kernel examples about the published text go through it or through `sent`. Those about edited copies run the copies.

## What we found

- **A failed profile lookup can lose an opt-out, on eight of the twelve methods.** An account can opt out of recommendations. If the lookup gives an error or takes 200 ms, the query carries the flag of the request alone, unless `ViewerData::default()` opts out. That type is not in the release, so the text does not settle it. `fallback_flag` states both cases and `opt_out_by_time` runs both. The four methods of Following and Ranked Following set the flag themselves, so this does not touch them.
- **Test users.** Users 123 and 234 get an empty answer from every method, and no pipeline is asked.
- **A missing query is not always refused.** The two methods for scored posts and the two for Phoenix scores use an empty query instead. It has viewer 0, which `build` refuses. The message differs, and nobody gets an answer.
- **No limit around the pipeline.** In this text a pipeline that never answers takes the request with it.

## How it is built

| File | Content |
| --- | --- |
| `Source.lean`, `Syntax.lean` | 16 items of upstream, byte for byte, with the kernel's check of each tree. The parser is that of `ServerProof` with `info!(..)` and `e.0`. |
| `World.lean` | The five pipelines, the four new servers and what they call. `Servers` lists what has no text. |
| `Frames`, `Methods`, `Body`, `Posts`, `Urt` | The methods of the servers. |
| `Shape`, `Handlers`, `UrtHandlers` | The eight handlers. |
| `Endpoints.lean` | `Servers.handle` runs the text of any method. `handle_source` says what it does. |
| `Received.lean`, `Facts.lean` | Which query is received, and what follows. |
| `Edited`, `Example`, `Refused` | Altered copies, servers for the kernel, and what is refused. |

The evaluator, `build` and the four For You methods are those of `ServerProof`, unchanged.

## What is assumed

- **All that ServerPath assumes** about the meaning of Rust, order, time and effects. See its note.
- **Time is a model.** `late` says whether an answer after 200 ms is used. The proofs cover both values. Nothing is proved about Tokio, and the check runs a small executor with a test clock.
- **`Servers.Inner`**, for `received` alone: a pipeline answers, panics or hangs and hands no query on. `around_inner` proves it for the parsed runner while its components are black boxes. In the release it is false for For You, Ranked Following and Following. `handed` and `query_of_request` do not need it.
- **`Reading`**, for `modelled` alone. It takes `ViewerData::default()` to be empty, as `Entry.lean` does. The other theorems do not.
- **`OnceLock::set`** on the query that a pipeline returned has no effect. `run_pipeline` uses it for `served_post_score_infos`, whose value is not looked at here.
- **Parameters:** those of ServerPath, and `candidates_to_scored_posts`, `candidates_to_phoenix_scores`, `build_debug_json`, the `make_urt_timeline` of the Following feed, `FollowingPaginationMeta::default()` and the switch `EnablePageLogging`.

## What is not covered

- **The flag is not the feed.** Nothing here says which posts a pipeline returns for a query with `in_network_only`.
- **Pipelines inside pipelines.** `ScoredPostsSource` gives a copy of its hydrated query to `PhoenixCandidatePipeline`, inside For You and Ranked Following. `ReverseChronPostsSource` runs `ReverseChronPostsPipeline` inside Following. The theorems stop at the outer pipeline. They do cover `ScoredPostsServer::run_pipeline`, which the first of these calls, but not the query that it gets there. Most retrieval sources that read `in_network_only` are in the inner pipeline. In the text no other line than those of the four handlers assigns this field after `build`, but no theorem carries it through hydration.
- **Hydration.** The query on entry is described, not what the query hydrators make of it.
- Start-up, tonic, `#[receive_stats]`, cancelled requests and deadlines.

## The check

1. The 16 items equal upstream byte for byte, and so do the 28 of `ServerProof`. The comparison notices each edit below.
2. The bare `info!` is that of `tracing`. The functions that `World.lean` treats as futures are the `async` ones. `server.rs` has these twelve methods. None of the five pipelines replaces `execute`, `execute_traced`, `execute_instrumented` or `execute_stages`. Outside tests, only these methods and the two sources named above hand a query to a pipeline. Eleven altered copies are noticed.
3. The pinned servers are compiled with the stand-ins of `checks/Entry.py` and `checks/ServerPath.py`. A stand-in for `execute_stages` records the pipeline and the query, then answers, hangs or panics. Lean runs `Servers.handle` on the same 6,000 requests. The receiving pipelines, the query, the response and the calls agree. After a panic the calls are not compared. `ViewerData::default()` opts out in half of the requests. The check fails if some method misses one of the paths that it can take.
4. Seven programs with 30 edits, 1,200 requests each. Every edit changes answers of compiled Rust on each method that it names and on no other, and Lean follows. One edit drops the opt-out from `build`: the four following methods stay the same.

`execute` and `current_time_ms` have no edit, because the comparison cannot show one.

## The review

The reviewer did not write the proofs. Results, on Lean 4.37.1:

- **An assumption that the release breaks, removed.** `received` was the main theorem. It assumes that no pipeline hands a query on. That is false for eight of the twelve methods, so it said nothing about them as published. `handed` is new. It allows pipelines inside pipelines, and `nested_pipeline` is such a run.
- **Theorems that did not reach the text, joined to it.** `received_fields`, `profile_used`, `fallback_flag` and `modelled` speak of `Servers.sent`, which is a Lean function. `query_of_request` and `text_modelled` say the same of a run of the text.
- **Fields that only the comparison covered, stated.** `received_urt` is new.
- **Callers.** Nothing checked that no other code hands a query to a pipeline. Step 2 now does.
- **Read against the source.** Every assignment to the query after `build` in the twelve handlers is in `Servers.adapt`: eleven fields. The trace ID and `force_sample` do not go into the query.
- **More edits.** Eight edits of the reviewer's, with another seed and 3,000 requests, among them `build` without the request's own flag. Each changed compiled Rust on the methods expected and on no other, and Lean followed.
- **Kernel replay** of `HandlerQueries` and all modules of `HandlerProof/` passes. The axioms are `propext`, `Classical.choice` and `Quot.sound`. `Inventory/Audit.lean` lists `HandlerProof.parseItem` and finds all 44 texts in the statements of `handed` and `query_of_request`.

### Why entry-1 is closed

It reads: "QueryBuilder::build maps each request to the query the pipelines receive, including the in-network-only override, the 200 ms viewer-data timeout and its default fallback."

- **Each request, the pipelines.** The obligation belongs to the area `entry`: servers and query construction. Its [note](Entry.md) takes the pipelines as inputs. All five pipelines that a server asks are covered, on all twelve methods and all paths. A request that is refused, panics or comes from a test user reaches no pipeline.
- **Maps.** The query is that of `build` with the changes of the method. For ten of the twelve methods it is not the bare result of `build`. The theorem says which fields differ.
- **Override, 200 ms, fallback.** In `query_of_request`. The fallback is `ViewerData::default()`, whatever it holds.

**The judgement in this** is the word "pipelines". The query of an inner pipeline is hydrated, so `build` cannot be what makes it, and a source hands it over. It falls under sources-1, query-hydration-1 and end-to-end-1, which are open. A reader who counts it under entry-1 has to reopen it.
