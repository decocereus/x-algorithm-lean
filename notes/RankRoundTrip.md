# From the home mixer to the ranker and back

`VMRanker::score` in the home mixer sends its posts to the ranker and merges the scores that come back. [RankRequestPath](RankRequestPath.md) says which request leaves. [RankReplyPath](RankReplyPath.md) says what the ranker answers, for a request that is assumed to hold the right posts. This part joins them. The network of the parsed `score` is the parsed gRPC method, so the request, its rows and the reply all come from one run, and none of them is assumed. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankRoundTrip.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use only Lean's three standard axioms.

**Status: not reviewed yet.** The claims are at `differential` and `model`, and none is at `source`. The Rust meaning is written by hand and compared with rustc on samples. This is no proof about compiled Rust.

## The result

**`there_and_back`** is about a server with no config and no DPP, the default of `args.rs`. Under the [conditions](#what-is-assumed) below:

- The stage returns, with the same posts in the same order.
- Each post has the score that the cold start of the home mixer gave it in this run.
- That score is from the row with the post's own id. A repost is not mixed up with its original.
- Every call to the ranker carried the same request, and no fallback is recorded.

So such a server changes no score. `failure_same` says it directly: after a failed call from the same past, each post has the same score and the same weighted score. Only the metrics differ.

**`with_config`** is about a server with a config, without DPP and debias. The final and the weighted score of each post are those of the ranker's value model, for the pool that the home mixer scored in the same run. That the request holds this pool was a hypothesis of `RankReplyPath.on_round`. Here it is proved.

**`any_service`** is the loop for any instance of the service that sends one row for each post. The two theorems above are cases of it. For DPP that condition is not proved here.

## Zero is not missing

These are small runs that the kernel computes. In all of them the posts have cached scores and the cold start is off.

| Run | Reply | Final scores | Fallback |
| --- | --- | --- | --- |
| A single repost, id 2 of post 1, with 3.5 | 2: 3.5 | 2: 3.5 | none |
| An ordinary post with 0 | 1: 0 | 1: 0 | none |
| Post 1 with 2 and its repost 2 with 3.5. The service clears the repost | 1: 2, 2: **0** | 1: 2, 2: **0** | none |
| The same, with a changed text that leaves out the last row | 1: 2 | 1: 2, 2: **3.5** | `missing_candidate` |
| Two posts with the same id 1, with 2 and 5 | 1: 2, 1: 5 | 5 and 5 | `missing_candidate` |

A row with zero is final. A missing row leaves the local score. The fifth run is why the theorems need different ids (`repeated_id`).

In the third run the value model gives nothing and content dedup is a stand-in. In the check, the compiled dedup does the same to such a pair.

`config_example` has a repost with 3.5 and an ordinary post with 3.3. The ranker gives the repost 2.625, because it is out of network, and the order turns.

## What is assumed

For every theorem on the whole run (`Client`):

- **No attached reply** on the first post, and the cached critic is not asked instead of the ranker.
- **No id twice** in the list.
- **The types of the schema.** Among them, follower counts fit in `i32`.
- **The other services answer**, if only with an error. A service that stays silent is not covered.
- The conditions of `RankerOutcome` on the cold start and the switches.

For the server without a config (`Plain`): it is reached, it has a permit, and the sort for its log line ends.

For the server with a config (`Valued`, `Steady`), also:

- No DPP and no debias.
- Demotion, content dedup and the critic change nothing in this pool. Dedup is on by default, so a pool in which it finds a repeat is not covered.
- The pre-offset is off, author diversity is on, no author has 128 posts, no NaN is sorted, and there are fewer than 2^32 posts.
- The parameters of the ranker hold the switches of the home mixer.

`every_pool` shows that the conditions without a config can be met, for any posts with different ids, any switches of the request and any topics, labels and marks. `config_example` is one run that meets those with a config.

## What links remain

- **The bytes.** `carried` hands the message over as it is. The schema is not in the release. A field that encoding or decoding loses would not be seen here.
- **The evaluators.** Three of them are written by hand. Functions are linked by name.
- **The network.** Timeouts, size limits and compression are not modeled. If the xDS route fails and the DNS route is tried, both get the same request. Which instance answers is left open.
- **The rest of the ranker.** DPP, debias, and the bodies of the three later stages are not parsed.
- **After the stage.** What the pipeline does with the scores later is not part of this.

## The check

1. The upstream files are the pinned ones. Each of the four edited texts is an item of upstream with one change.
2. The modules compile without warnings, use only standard axioms, and pass the kernel a second time in `leanchecker`.
3. **The loop on rustc.** The compiled `VMRanker::score` runs with a ranker that fails, and its request is captured. The compiled gRPC method with `rank` answers exactly this request. Then `score` runs again on the same input with that answer, and must send the same request again.
4. **The loop in Lean** gets the same input, but neither the request nor the answer. In 231 runs, 200 of them with a request, both sides agree on the lookups, every field of every request, every row of every answer, and the final posts.
5. The compiled programs do what `there_and_back` says in the 58 runs without a config that it is about. In 16 of these a post has zero. Of 48 runs with a config, 43 end with another score than after a failed call, and in 22 a row is cleared.
6. Seven small controls, among them a single repost, a post with zero, and two posts with one id.
7. Six edits of the request, the answer and the merge go through both sides. Lean follows each one:

| Edit | Runs changed, of 84 |
| --- | --- |
| The request has the id of the original | 56 |
| The request has the score from before the scorer | 70 |
| The reply has the id of the original | 35 |
| The reply leaves out the last row | 48 |
| A missing score is read as 1 | 10 |
| The merge looks for the author's id | 31 |

`edited_texts` proves in Lean what the first four do to a post and its repost.

**Recorded, and so not compared:** what the body of content dedup does to the scores. It comes from compiled Rust and is given to the evaluator.

**Not compared:** DPP, debias, a value model with reported heads, NaN and timeouts. Stand-ins replace the messages, clients, services, switches and logs. The check says nothing about those.

It takes its Rust stand-ins and drivers from `checks/RankRequestPath.py` and `checks/RankReplyPath.py`, and stops with an error if a piece that it changes is no longer there. `--built DIR` takes compiled proofs from `DIR` if their sources are the same.

## Files

| File | Content |
| --- | --- |
| `RankRoundTrip.lean` | The statements |
| `RoundTripProof/Message.lean`, `Method.lean` | The parsed `rank` and the gRPC method on the message of the home mixer |
| `RoundTripProof/Loop.lean` | The service as the network of `score` |
| `RoundTripProof/Run.lean` | `Client`, `Round`, and the loop for any service |
| `RoundTripProof/Copy.lean` | A server with no config and no DPP |
| `RoundTripProof/Configured.lean` | A server with a config |
| `RoundTripProof/Harness.lean`, `Examples.lean` | Small runs |
| `RoundTripProof/Edited.lean`, `Edits.lean` | Texts with one change, and what they do |
| `RoundTripProof/Witness.lean` | Runs that meet the conditions, and the comparison with a failed call |

`Edited.lean` has changed copies of upstream text, under Apache-2.0.
