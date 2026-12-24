# What the ranker answers

The home mixer asks a remote ranker for final scores. `RankReplyPath.lean` parses the text that makes the answer, `rank` in `vm-ranker/scoring/mod.rs`, with the functions around it and the gRPC method that calls it. It proves which rows the answer has. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankReplyPath.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use only Lean's three standard axioms.

**Status: reviewed once, and `home-scoring-1` stays open.** The review is of 2026-12-23. [It](#review) corrected statements and added theorems and controls. The additions have not been reviewed by anyone else. What is said about the parsed text of `rank`, its helpers and the gRPC method is at `source`. The switches of the later stages, the length of the DPP list and the way back to the home mixer are at `differential`, and the examples at `model`.

This is the server half of a gap in [LocalValue](LocalValue.md), which assumed the reply. The client half is in [RankRequestPath](RankRequestPath.md). The server proof here assumes the request contains the local pool. [RankRoundTrip](RankRoundTrip.md) derives that correspondence in a single run by passing the client's message directly to the server.

## The answer

**Without DPP the reply has one row for each post, in the order of the request.** DPP is the step that reorders posts for variety. Row `i` has the id of post `i`, its final score, and the value model's weighted score and heads for it if there are any (`answers_each`, `row_of_post`). This needs that the later stages end and keep the length of their slice, and that the value model has a number for each post.

| How the server runs | What it answers |
| --- | --- |
| No config, no DPP: the release default | The scores that were sent, and 0.0 for a post without one. No weighted scores and no heads, even if the request asks for the value model (`release_default`) |
| A config, no DPP | The value model's scores after demotion, content dedup and the critic, with its weighted scores (`rank_source`, `with_config`) |
| A config, no viewer in the request | The same path, with the anonymous parameters (`params_source`) |
| DPP on for the request | The list that DPP returns, one row for each of its scores (`dpp_source`, `dpp_answer`) |

"Release default" means the defaults of the two startup flags in `args.rs`. How X starts its server is not published. The parameters have their own switch for DPP, which is on. It has no effect in a server that was started without DPP.

## Things that are easy to miss

- **A missing score is not a missing row.** In the release default a post that was sent without a score gets a row with 0.0 (`unscored_row`). The home mixer takes that 0.0 in place of its local score. If a row is missing, it keeps the local score (`RankerOutcome.missing_keeps_local`). `VMRanker::score` itself sends a score for every post.
- **One row for each post is not one row for each id.** If a request has an id twice, so has the reply (`rows_by_id`). The home mixer's first filter removes repeats.
- **"No viewer context" is only a metric label.** An anonymous request to a server with a config has parameters and a value model.
- **Without parameters DPP is on.** `dpp_enabled` uses `is_none_or`. A server that has DPP but no config runs it for every request, topic requests too. With the published parameters it runs, except for topic requests (`dpp_switch`).
- **Too few final scores shorten the reply without an error.** `ranked_candidates` uses `zip`. There is one row for each post exactly if there are at least as many scores as posts (`one_row_each`). The pinned DPP model closes with one score for each post, so its own list is never too short (`dpp_closing`). That the code before this last expression ends is not proved.
- **Too few weighted scores or heads panic** (`rows_source`).
- **The same panic has two results.** Without DPP a panic in the value model, a later stage or the rows is no answer at all (`model_panics`, `plain_panics`). With DPP it is an `Err` (`model_panics`, `dpp_errors`), which the method sends as an internal error (`service_fails`). The history and the semantic codes are read before the blocking task, and nothing is said about a panic in them.
- **The reply waits for a log line.** The method sorts the rows only to log the best ones. If that sort panicked, the finished reply would not be sent (`service_fails`). See [the log sort](#the-log-sort) for what is known about that.
- **Overrides of 0 are ignored**, and all overrides are ignored if there are parameters (`dpp_source`).

## The log sort

Three things have to be kept apart.

- **Proved.** The closure in the text compares with `partial_cmp` and takes `Equal` for a NaN. With the usual meaning of these two, that is no order if there is a NaN (`log_sort_nan`).
- **Seen in the test harness.** Rust documents that `sort_by` may panic if the comparison is no order. The check makes up requests with NaN scores. On 2 of the 285 cases the sort panicked, with the rustc used here. The evaluator is given that result and does not predict it.
- **Not known.** Whether a NaN score can reach this sort on the real service. Nothing here shows that it does, and no reply is known to have been lost.

## The method around `rank`

| Case | Reply |
| --- | --- |
| No permit | `resource_exhausted`, and `rank` is not called (`service_refuses`) |
| `rank` returns an `Err` | An internal error (`service_fails`) |
| `rank` returns rows, and the sort for the log ends | The rows, unchanged and in the order of the request (`service_answers`, `service_default`) |
| `rank` panics, or that sort would | No reply (`service_source`, `service_fails`) |

## Back in the home mixer

- **No config (`off_round`, `off_stage`).** After the parsed answer the home mixer has the same posts, scores and order as after a failed call. `off_stage` runs `VMRanker::score` both ways. It needs distinct ids, no attached reply, and no use of the cached critic. `LocalValue.config_off` assumed this reply.
- **A config (`on_round`), on `f64`.** After an error the posts have the local scores. After the parsed answer they have those of the ranker's value model for the same pool. This has the conditions of `with_config` below, no DPP among them.
- **The order can differ (`orders_change`).** On three pools two posts change places between the two. The parameters are the published ones and the predictions are made up.

`round_example` shows that the conditions can hold together: at the published parameters they do for every pool of fewer than 16 posts without a NaN. Content dedup is on there, and is taken to find no repeat. The server is started without DPP.

## How the texts are linked

| Step | Text | Theorem |
| --- | --- | --- |
| Parameters | `resolve_params` | `params_source` |
| DPP switch and settings | `dpp_enabled`, `apply_dpp_overrides`, and the branch in `rank` | `dpp_switch`, `dpp_source` |
| Value model | `value_model::compute`, parsed in `ScoringInputs.lean`, and `author_rules` | `with_config` |
| Later stages | `apply` of demotion with its `from_params`, `apply` of content dedup and of the critic up to the end of their switches | `rank_source` |
| Rows | `ranked_candidates` | `rows_source` |
| Length of the DPP list | The closing expression of `rank_with_memo`, as an excerpt | `dpp_closing` |
| Method | `rank` in `ranker_service.rs` | `service_source` |
| Home mixer | `VMRanker::score`, parsed in `RankerOutcome.lean` | `off_stage`, `on_round` |

It reuses `ScoringInputs`, `LocalValue` and `RankerOutcome` without changing them.

## What is assumed

- **The Rust meaning.** `ReplyPathProof/Semantics.lean` is written by hand. It is compared with rustc on samples and not proved. Functions are linked by name.
- **The request holds the pool.** `with_config`, `off_round`, `off_stage` and `on_round` need it.
- **The stages after their switches.** This proof takes demotion, content deduplication and the critic as functions that preserve the number of scores. In Rust the stages get a slice, which cannot change its length. [RankContentDedup](RankContentDedup.md) separately proves the duplicate-content rule. Its `entry` theorem relates that rule to the function supplied here.
- **DPP.** Its closing expression is parsed as an excerpt, under a signature that is ours. Its scores, the history and the semantic codes are arbitrary. `spawn_blocking` is a model of tokio in a build that unwinds on a panic.
- **The value model.** `rank_source` and the theorems on DPP take its result as given. `model_panics` says what follows if it panics, and not when it does.
- **Conditions of `with_config`.** Those of `LocalValue.ranker_source`, no DPP, no debias, and later stages that change nothing. So it says nothing about a pool in which content dedup finds a repeat. Dedup is on by default, and serves such a post with 0.
- **Parameter values.** What `RankingConfig::resolve` returns is arbitrary, and so is how X starts the server.
- **Messages.** The schema is not in the release. The fields are those that the texts read, and the integers in `DppParams` are taken to be `u32`.

## Not covered

- The size limits of 20 MiB, compression, deadlines and the network. A reply can still be lost there.
- Debias: its stores are stand-ins. The subtraction `now_ms - created` in `recipient` could overflow in a build with overflow checks.
- The scores of DPP, whether its order is good, and whether it always ends.
- The rest of `home-scoring-1`: see [why it is open](LocalValue.md#why-the-target-is-open).

## The check

1. The eleven texts equal upstream byte for byte. The excerpt is the end of `rank_with_memo`, and no `return` or `?` comes before it. DPP and config sync are off by default. The 20 parameters that the texts read are declared.
2. The modules compile without warnings, use only standard axioms, and pass the kernel a second time in `leanchecker`.
3. The [expanded ranking comparison](https://github.com/decocereus/x-algorithm-lean/actions/runs/51504590255) checked 285 requests. The six results matched bit for bit for parameters, the DPP switch, `ranked_candidates` alone, `rank`, the service method and the closing expression of the DPP model. The run recorded 176 cases with a value model, 67 with heads, 109 copies, 25 internal errors and 33 refusals. Sorting the log panicked twice on synthetic NaN scores.
4. Each of 22 edits changed between 2 and 269 cases. Lean matched the sampled Rust outputs in 1,604 comparisons of edited versions. The [order tests](RankOrder.md#the-check) swap duplicate removal and the critic on each ranking path.

**Recorded, and so not compared:** what debias prepares, what the three later stages do after their switches, and the log sort if a score is NaN. These come from compiled Rust and are given to the evaluator. A stage must be asked for exactly the recorded scores. Without a NaN the check sorts the rows itself and must get the order of compiled Rust. For the panics of the log sort the two sides agree because one is told by the other.

Stand-ins replace the messages, feature switches, the rest of DPP, semantic ids, tokio, tonic, the debias stores, logs and metrics. The check says nothing about those.

`changed_texts` also proves in Lean that eight texts with one change give other results.

## Files

| File | Content |
| --- | --- |
| `RankReplyPath.lean` | The statements |
| `ReplyPathProof/Source.lean`, `Syntax.lean` | The eleven texts and their parser |
| `ReplyPathProof/Semantics.lean`, `Model.lean` | The evaluator, the records, and what is left open |
| `ReplyPathProof/Parts.lean`, `Rows.lean` | The small functions, the stages' switches, and the rows |
| `ReplyPathProof/Rank.lean`, `Dpp.lean`, `Results.lean` | `rank` without and with DPP, and what follows |
| `ReplyPathProof/Closing.lean` | The end of the DPP model |
| `ReplyPathProof/Handler.lean` | The gRPC method |
| `ReplyPathProof/Home.lean`, `Round.lean` | The value model, and the way back to the home mixer |
| `ReplyPathProof/Examples.lean`, `Edited.lean`, `Witness.lean` | Cases, edited texts, and a server that meets the conditions |

## Review

A second agent read the statements against the Rust on 2026-12-23 and changed these points. No person has reviewed them.

| Before | Now |
| --- | --- |
| "DPP never panics" was said of all of `rank` | `dpp_errors` is about the blocking task, and says what is read before it |
| A panic in the value model was one example | `model_panics`, for any request |
| One row for each post could be read as one for each id | `rows_by_id` |
| A missing score and a missing row were not told apart | `unscored_row` |
| The length of the DPP list was only read as text | `dpp_closing` runs the last expression. What comes before it stays open |
| `off_round` compared two explanations of a run | `off_stage` has the two runs |
| `on_round` needed a request without heads and did not say so | It holds with heads too |
| "A log line can lose a finished reply" | [What is proved, what the harness showed, and what is not known](#the-log-sort) |
| The recorded log sort counted as agreement | Without a NaN it is computed. With one it is listed as recorded |
| All claims at `differential`, with the later stages among their sources | The parsed texts at `source`. The switches of the stages have their own claim at `differential` |

The reviewer's own additions, `ReplyPathProof/Closing.lean` and the theorems named here, have been read by nobody else.
