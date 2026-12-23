# When the ranker answers, fails or stays silent

`VMRanker::score` in `home-mixer/scorers/vm_ranker.rs` computes local scores and merges a ranking reply by post ID. The reply can already be attached or come from a service call. Later scorers can still change scores. `RankerOutcome.lean` follows the published text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankerOutcome.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It took 50 seconds on a 12-core machine. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: `home-scoring-3` is closed.** An independent reader checked the statements, the parser and the source, and closed it. See [The review](#the-review). It is about this one scorer, not all five, and about the published text, not what X runs today.

## What it means for a feed

- **A post is never dropped here.** Whatever comes back, the list has the same posts in the same order, each with a score and a weighted score. A later stage sorts by score, and later filters may still drop posts.
- **If the ranker fails, the feed is ranked by local scores.** These are the value-model scores after author cold start.
- **If the ranker leaves a post out, only that post keeps its local score.** It then competes with posts that have a ranker score, although the two may be on different scales.
- **If a service never answers, or code panics, there is no list at all.** Nothing in this file limits the wait. See [Waiting](#waiting).
- **The scores are not checked.** Zero, infinity and NaN go through. The proofs do not say that the real ranker ever sends them.

## The cases

| What happens | Score of a post | Theorem |
| --- | --- | --- |
| The reply has one row for it | the row's | `last_row_wins` |
| The reply has several rows for it | the last row's | `last_row_wins` |
| The reply has no row for it | local | `missing_keeps_local` |
| An earlier post in the list has the same id | local, even with a row | `repeated_id` |
| The reply has rows for unknown ids | not changed by them | `strangers_ignored` |
| Every call fails | local, for all posts | `failure_keeps_local` |
| A cached weighted score, additive mode | the cached one is the local weighted score | `cached_score` |
| A cached weighted score, multiplicative mode | computed again | `multiplicative_rescores` |
| The cached critic gives a good answer | as for a reply. The ranker is not called | `cached_critic` |
| The cached critic fails, or has nothing to send | the ranker is called | `cached_critic` |
| Phoenix already attached a reply to the first post | as for a reply. Nobody is asked | `attached_reply` |

The weighted score is the row's if it has one, otherwise the local one.

## Which cases can happen

At the declared defaults most of these branches are closed. X can run other values.

| Case | At the declared defaults |
| --- | --- |
| A reply, missing rows, an error | Possible. `default_example` runs one request with any reply or any error |
| A second call by DNS after xDS fails | No. Needs `VMRankerEnableFallback` |
| The cached critic | No. Needs `EnableRankerVmRank`, `EnableCachedCritic` and `PageDecodeEta` above 0 |
| An attached reply | No. `PhoenixScorer` sets it only with `EnableRankerVmRank`. It is not stored with cached posts |
| Multiplicative mode | No. The default `ValueModelMode` is `weighted` |
| Two posts with one id | Not from the published pipeline. Its first filter, `DropDuplicatesFilter`, is always on and removes them |

`at_defaults` proves the second and third row: the critic is not tried, and the ranker is called once. `default_example` proves the first for its request. The other rows were read in the source. The check pins some of those lines, but no theorem uses them.

Several rows for one post, rows for unknown ids and non-finite scores depend on a service that is not published. Nobody here knows whether it sends them.

## Waiting

These limits were read, not proved.

| Call | Limit |
| --- | --- |
| Ranker by xDS | 1700 ms around the call, and a gRPC deadline of 400 ms |
| Ranker by DNS | 400 ms, given to a channel builder that is not published |
| Labels | 80 ms, then no labels |
| Phoenix, for the cached critic | none found. The client is not published |

A client that gives up returns an error, and `failure_keeps_local` covers that. Labels and topics fall back to an empty answer.

## Other theorems

| Theorem | Statement |
| --- | --- |
| `score_source` | The parsed `score` computes `OutcomeProof.scoreM`, for every answer, error, panic and silence. The other theorems rest on it. |
| `no_candidate_lost` | A run of `Scorer::run`, `score`, `update_all` and `update` that returns has every post, with its scores. |
| `reply_used` | The reply behind these scores is the attached one, or what the last service call of that run gave. After an error there is none. |
| `returns_if_answered` | It returns if every service answers, even with an error or nonsense. |
| `silence_is_not_loss` | Without xDS and the critic, a ranker that never answers means that the stage never returns. |
| `any_scorer` | `Scorer::run` and `update_all` keep every post for any scorer. A list of the wrong length is thrown away. |
| `updates_keep_id` | None of the five `update` texts writes `tweet_id`. |
| `stage_keeps_ids` | The parsed `score` stage of `StageRunner.lean` keeps ids and order, for scorers that write back as in `any_scorer`. |
| `setting_example`, `default_example` | There are requests that meet all assumptions. The second also has its result. |
| `examples`, `changed_texts` | The kernel runs the texts on made-up answers. With one edit, posts lose scores or ids. |

## What is assumed

- **The Rust meaning.** `OutcomeProof/Semantics.lean` is written by hand. It is stuck on what it does not know, and the theorems exclude `stuck`. It is compared with rustc and not proved.
- **These may answer anything, panic or stay silent:** the ranker, Phoenix, the xDS gate, `candidate_topics`, `post_labels`, `RequestShape::build` and `has_recent_served_response`.
- **These may answer anything, but always return:** `RequestShape::from_query`, the value model, `VideoQualityLabels::union`, `RankResponse::decode` and small helpers such as `VMRankerCluster::parse`. A panic inside them is assumed away. Reading the value model showed only float arithmetic on the request and one post.
- **Ranges and types.** Each switch is in the table with its declared type. Follower counts fit `i32`. `total_cmp` is a total order and `random_range` stays in its range.
- **Order.** The two blocks of `tokio::join!` run one after the other. Real ones may interleave.
- **Counters.** `+=` on a typed counter is not checked for overflow. In the text it counts posts of a slice.

## What is not covered

- The `score` bodies of the other four scorers. Only their `update` texts are parsed.
- What later stages do with a zero or NaN. The cache writer, for one, keeps only weighted scores above 0 ([PostCache](PostCache.md)).
- The tie between `StageRunner`'s abstract scorers and the real list of five. It is a hypothesis of `stage_keeps_ids`.

## The check

1. 27 texts equal upstream byte for byte, and the lines around them are pinned. 75 altered copies are noticed.
2. Upstream's `vm_ranker.rs`, `author_cold_start.rs`, `param.rs` and `scorer.rs` are compiled without edits, with stand-ins around them. 900 random requests end the same way in Rust and Lean, with the same posts, outside calls, arguments, clock readings and draws.
3. 18 requests of `OutcomeProof/Examples.lean` give the posts of the theorems in compiled Rust.
4. Eleven edits change compiled Rust, and Lean follows each.
5. The parser refuses nine texts and reads each of them without the refused form. The kernel rejects a forged parse.

The stand-ins replace the value model, labels, topics, request building and all clients. So the check says nothing about those.

## The review

The author wrote the proofs, the parser and the check. A second reader compared them with the upstream files, tried to break the parser, and closed the target.

**Why the target is met.** It names five cases and one promise.

| Part | Theorems |
| --- | --- |
| Success | `last_row_wins` |
| Missing candidates | `missing_keeps_local` |
| RPC failure | `failure_keeps_local`, `returns_if_answered` |
| Cached scores | `cached_score`, `multiplicative_rescores` |
| The cached critic | `cached_critic` |
| No candidate is lost | `no_candidate_lost`, `Kept.ids`, `Kept.scored`, on the text through `score_source` |

**The judgement in it.** "RPC failure" is read as an error that the client returns, also after its own timeout. If a service never answers or code panics, the caller gets no list, so no post survives. The target does not name those cases, and the theorems say plainly what happens. A reader who counts silence as an RPC failure should treat the target as open.

**What was wrong.**

- The parser accepted five forms that the evaluator then got wrong without getting stuck: a second name for a `&mut` parameter, the same through a `match`, the same in a loop over `iter_mut()`, `update` inside a closure, and a match guard that binds a name. Compiled Rust gave other values. None of them is in the embedded text, so no theorem was false. All five are refused now.
- The notes and claims said that a panic in `from_query`, the value model or `union` was allowed. The model assumes that they return.
- `no_candidate_lost` said that some reply explains the scores, not which one. `reply_used` ties it to the run.

**What the reviewer added:** the stricter parser, `OutcomeProof/Heard.lean`, `reply_used`, `default_example`, five of the refused texts, and nine pinned lines. Nobody else has read these, so the review entry does not require the two theorems. No earlier statement was changed.

**What stops a false closing.** The target opens again if one of the required theorems is gone, if the comparison fails, is missing or did not open `vm_ranker.rs`, or if `OutcomeProof.parseItem` leaves the parser registry. Each was tried.

`ranker-defaults` stays at `differential`. The release rules cannot tie a `param!` text to a theorem.

## Files

| File | Content |
| --- | --- |
| `OutcomeProof/Syntax.lean`, `Source.lean` | the parser, and the texts |
| `OutcomeProof/Semantics.lean`, `Model.lean` | the Rust meaning, the outside, and `scoreM` |
| `OutcomeProof/Laws.lean`, `Attr.lean`, `Parts.lean`, `Calls.lean`, `Score.lean` | the parsed text computes `scoreM` |
| `OutcomeProof/Facts.lean`, `Stage.lean`, `Results.lean`, `Critic.lean`, `Heard.lean` | what follows for the posts |
| `OutcomeProof/Examples.lean`, `Edited.lean`, `Changed.lean` | kernel runs, and edited texts |

The parser extends `PathProof.step`. The cold start is run by `ColdProof`, and the stage comes from `StageProof`. The Rust texts are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122).
