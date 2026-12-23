# The request that Home Mixer sends to the ranker

`VMRanker::score` asks a remote ranker for final scores. The request is made in `home-mixer/scorers/vm_ranker_request.rs`. `RankRequestPath.lean` parses that text and proves what is in the request, field by field. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankRequestPath.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use only Lean's three standard axioms.

**Status: reviewed once, and `home-scoring-1` stays open.** The review is of 2026-12-23. It corrected three statements and added theorems and the comparison of the whole `score`. Those additions have not been reviewed by anyone else. Eight parsed functions are at `source`, the other claims about code at `differential`, and the examples at `model`. This closes the client half of one gap in [LocalValue](LocalValue.md): that the rows at the ranker are those of the pool was a hypothesis there. The server half, from the message to `compute`, is not here. See [RankReplyPath](RankReplyPath.md) for that side.

## The answer

**The request has one row for each candidate, in the order of the candidates.** Nothing is dropped, added or moved (`score_request`).

`RequestShape::build` pairs candidates and local results with `zip`, and `zip` stops at the shorter list. A shorter local list would lose posts without an error (`short_local`). It cannot happen in `score`, which makes the local list from the same candidates, one result each.

`build` looks up topics and labels by place, and a missing one is no topic or no marks. So a post never drops out for want of a label. In `score` the list of labels is always as long as the list of posts. The list of topics is as long, or empty if the service fails or is too slow.

## What a row holds

| Field | Where it comes from |
| --- | --- |
| Post, author, network, reply, repost, video length, predictions | The candidate. An unknown network becomes out of network |
| `score`, `cold_start_lift_to_rank` | The local result, after author cold start |
| `weighted_score` | The **cached** score of the candidate. The local weighted score is not sent |
| Topic and engagement marks | The entry at the same place |
| Negative sentiment and video quality | The candidate or the label, whichever has the mark. A label can set a mark and cannot clear it |
| Content dedup inputs | The post's own media first, then the quoted post's |

`About` in `RequestPathProof/Score.lean` has this for every field of the row, and `Sent` for the rest of the request.

## A repost has two ids

| What | Id |
| --- | --- |
| Row in the request | The repost's own, with the original in `retweeted_tweet_id` |
| Row in the ranker's reply | The repost's own |
| Question for topics and labels | The original's |

`own_ids` proves the first row. The parsed `score` has the second. The third is in `candidate_topics` and `post_labels`, which are not parsed. The check runs one post as an original and as a repost, and the two requests differ in exactly three fields: the id, the original's id and the repost mark. A topic or label kept under the id of the repost is not found.

## When nothing is sent

- `EnableRanking` is off, so the stage does not run.
- A Phoenix reply is already attached to the first candidate. `score` uses it and calls nobody (`attached_sends_nothing`).
- The lookup of topics or labels panics.

A failed or slow lookup does not stop the request. It goes out without topics or labels. An empty list of candidates also sends a request, with no rows. The same request can go to two places: with the fallback on, to a second address of the ranker, and with a cached critic first to Phoenix and then to the ranker.

If every service answers, if only with an error, a request is sent (`request_sent`).

## Three modes

| Request | Debias inputs | Engagement labels | Cached weighted score |
| --- | --- | --- | --- |
| Cached posts, additive, no shown heads | Not sent | Not asked for | Sent |
| Fresh or rescored, or with shown heads, additive | If the switch is on | If the switch is on | Sent, if a candidate has one. A fresh or rescored post has none |
| Multiplicative | If the switch is on | If the switch is on | Never sent |

The theorems are `cached_additive`, `fresh_or_shown` and `multiplicative_all`. "Shown heads" means that the viewer gets to see why a post ranks where it does.

**Rescored posts have no old weighted score.** `build` would send it, if it got one (`rescored_keeps`). But `CachedPostsQueryHydrator` clears the field of every cached post when it asks for rescoring. If no candidate has a weighted score, no row has one (`unscored_rows`). [PostCache](PostCache.md) has the hydrator's text. That no stage between the two sets the field comes from a search of the upstream files, which the check repeats, and not from a theorem.

## Things that are easy to miss

- **The new-user weight is out of reach for these requests.** See below.
- **`build` ignores two marks in `labels[i]`.** It reads negative sentiment and video quality from the local result. `score` merges them first, so nothing is lost there. Another caller could lose them (`label_overridden`).
- **Media of a quoted post do not start a payload alone.** With dedup on and debias off, they are lost if the post has neither a quoted id nor media of its own (`quoted_media_alone`). Whether such a post exists is not known.
- **A payload can have no bytes.** The ranker cannot tell it from a missing one (`empty_payload`).
- **The mode is compared as text.** `Multiplicative` with a capital is additive (`mode_text`).

## The new-user weight

The ranker has a separate out-of-network weight for new users. `scoring_context` uses it if the account is young enough **and** the viewer follows at least five accounts. The count is in the field `viewer_following_count`, and `build` never sets it. A missing count is read as zero, so the condition fails for every message of `build`, whatever the age of the account and the parameters (`never_new_user`). No setting changes that, because five is a constant in the ranker. At the published defaults no account is young enough either: `NewUserAgeThresholdSecs` is 0. No Rust file of the release sets the field.

Three counts are easy to mix up:

| Count | Where it is used |
| --- | --- |
| Accounts that the viewer follows | The condition above. Never sent |
| Followers of the viewer | A local condition of the weight for video views (`vqv_eligible`). Not sent |
| Followers of the author | `author_followers_count` in the payload, if pacing inputs are on |

Two limits. The schema is not in the release, so the default of zero is an assumption. And Phoenix can call a ranker with a message that is not made in the release. The theorem says nothing about that one.

## How the texts are linked

| Step | Text | Theorem |
| --- | --- | --- |
| Shape, cached requests, head flags | `from_query`, `reuses_cached_scores`, `includes_top_heads`, `eligible`, `shows`, `shows_exact` | `shape_source` |
| Marks | `PostLabels::any`, `VideoQualityLabels::is_empty` | `labels_source` |
| Joining the video marks of candidate and label | `VideoQualityLabels::union` | `union_source` |
| Payload of a row | `candidate_payload` | `payload_source` |
| A row | `candidate`, `phoenix_scores_proto` | `candidate_source` |
| The request | `build`, `viewer_context_proto`, `is_topic_request` | `build_source` |
| Inside the stage | `VMRanker::score`, from `RankerOutcome.lean` | `score_request`, `request_sent` |
| The rows are those of the local pool | the same | `client_rows` |
| The ranker's `compute` on this message | from `ScoringInputs.lean` and `LocalValue.lean` | `ranker_reads` |
| From the candidates to `compute` in one statement | all of the above | `handoff` |

`every_pool` shows that the conditions can be met: on `f64`, for every list of posts, every value of the request's switches and services with any topics and labels (`every_answer`), there is a run that sends such a request.

## What is assumed

- **The Rust meaning.** The evaluators are written by hand and compared with rustc on samples. `build`, `candidate` and `PostLabels::any` go through a reader without a filter, so what rests on them stays at `differential`. `from_query` with the five functions behind it, `candidate_payload` and `union` go through the filter and are at `source`.
- **The links.** That `score` calls these functions follows their names. It is written by hand in `RequestPathProof/Link.lean`.
- **The messages.** Their schema is not in the release. Decoding is assumed to undo encoding, and a field with its default is assumed to take no bytes. Fields that upstream does not set have their default.
- **Left arbitrary.** The features of a post, the served history, the request types, the bytes of the request payload, the topics, the three engagement marks of a label, and the values of the switches.
- **The services.** They may answer, fail, panic or stay silent, and an answer has its Rust type.
- **No earlier reply.** `score_request` is about runs without an attached reply. `attached_sends_nothing` has the others.
- **The lookups.** In the theorems, the topic and the label at each place are whatever the services gave. Which posts are asked for, and under which id, is only compared with rustc.
- **`ranker_reads` and `handoff`** have every condition of `LocalValue.ranker_source`, such as `MultiplierPreOffset` off and author diversity on. `handoff` also takes the switches of both sides to be equal.

Not covered: the server between the message and `compute` (`resolve_params`, `ranked_candidates`, `rank`), the network, how feature switches get their values, and the values that X uses.

## The check

1. 17 texts equal upstream byte for byte, and the stand-in posts and queries have upstream's field types. A search of all Rust files outside of tests finds who sets `viewer_following_count`, who makes a request and who writes a weighted score.
2. The proofs compile without warnings, use only the standard axioms, and pass the kernel again in `leanchecker`.
3. The upstream files are compiled with stand-ins around them. 480 random requests give the same result in Rust and Lean in every field. Half of the lists of topics and labels, and some of the local lists, have another length than the candidates. Switches that are left out get upstream's defaults.
4. 26 edits, at least one for each text, change compiled Rust, and Lean follows each.
5. **The whole `VMRanker::score` runs, compiled from `vm_ranker.rs`,** with upstream's cold start, value model and lookups. In 400 random runs and 9 written ones, Rust and Lean agree on what is looked up, on every field of every request, and on the posts that come back. The services answer, fail, stay silent or panic.
6. 8 edits of `score` change its results, and Lean follows each. 5 edits of the lookups, such as asking for a repost under its own id, are noticed.

The stand-ins replace the messages and their encoding, the feature switches, post features, the kind of a served request, the clock, random draws and the clients of the services. The check says nothing about those. It does not run the ranker. `checks/LocalValue.py` does, on a shorter message.

`--built DIR` takes compiled proofs from `DIR` if their sources are the same. That saves the slow part.

## Files

| File | Content |
| --- | --- |
| `RankRequestPath.lean` | The statements and the examples |
| `RequestPathProof/Source.lean` | 15 texts. The other two are in `LocalValueProof/Source.lean` |
| `RequestPathProof/Model.lean`, `Facts.lean` | The request written out, and what follows from it |
| `RequestPathProof/Small.lean`, `Shape.lean`, `Payload.lean`, `Sheet.lean`, `Row.lean`, `Lists.lean`, `Build.lean` | The texts give those values |
| `RequestPathProof/Link.lean`, `Calls.lean`, `Score.lean`, `Pool.lean` | Inside `score` |
| `RequestPathProof/Context.lean`, `Ranker.lean`, `Compute.lean` | At the ranker |
| `RequestPathProof/Examples.lean` | Posts and queries for the examples |
