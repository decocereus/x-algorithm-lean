# From the home mixer to the ranker and back

`VMRanker::score` in the home mixer sends its posts to the ranker and merges the scores that come back. [RankRequestPath](RankRequestPath.md) says which request leaves. [RankReplyPath](RankReplyPath.md) says what the ranker answers, for a request that is assumed to hold the right posts. This part joins them. The network of the parsed `score` is the parsed gRPC method, so the request, its rows and the reply all come from one run, and none of them is assumed. It follows [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankRoundTrip.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use only Lean's three standard axioms.

**Status: the check passes on Linux x86-64**, in [one run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51442258959) of commit `1e266e6b` with Lean 4.37.1 and Rust 1.97.1. The counts below are from that run. It has two jobs:

- **The comparison**, 32 min 23 s. The 158 modules compile without warnings. rustc and Lean agree on all 234 runs, and on all 85 runs of each of the seven edits. `leanchecker` accepts the 12 modules of this part again.
- **The kernel job.** It compiles the same 158 modules, replays every one of them, finds only Lean's three standard axioms, and finds the theorems that their 30 claim files name. It does not read X's source for this. The comparison job does that.

An [earlier run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51436087499) (`87cf8a7`) failed, because `RoundTripProof/Witness.lean` did not compile. The repair added three lemmas and changed no statement.

The [integrated Linux run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51449753784) for commit `0332a925` also passed with the pinned X source. This part has only run on x86-64. Agents reviewed the work. No person has reviewed it.

**What is proved and what is tested.** The 15 theorems of `RankRoundTrip.lean` are about the parsed texts under a hand-written meaning of Rust. 7 of them only say how given small runs end. That this meaning is the one of rustc is only tested, on the runs of the check. So the claims are at `differential` and `model`, and none is at `source`. This is no proof about compiled Rust.

## The result

**`there_and_back`** is about a server with no config and no DPP, the default of `args.rs`. Under the [conditions](#what-is-assumed) below:

- The stage returns, with the same posts in the same order.
- Each post has the score that the cold start of the home mixer gave it in this run.
- That score is from the row with the post's own id. A repost is not mixed up with its original.
- Every call to the ranker carried the same request, and no fallback is recorded.

So such a server changes no score. **`failure_same`** says more: if the call fails instead, from the same past, the stage returns the same list, with every field of every post. The posts do not tell which of the two happened. Two things can differ:

- The failed run records the fallback `rpc_error`. The other records none.
- The number of calls to the ranker. An error of xDS can lead to a second call through DNS.

"The same past" means the same posts, the same clock and the same cold-start draw. Two real requests do not share these.

**`with_config`** is about a server with a config, without DPP and debias. The final and the weighted score of each post are those of the ranker's value model, for the pool that the home mixer scored in the same run. That the request holds this pool was a hypothesis of `RankReplyPath.on_round`. Here it is proved.

**`any_service`** is the loop for any instance of the service that sends one row for each post. `there_and_back` and `with_config` are cases of it. For DPP that condition is not proved here.

## Zero is not missing

These are small runs that the kernel computes. In all of them the posts have cached scores and the cold start is off. No filter that is named here removes a post from these lists:

| Run | Reply | Final scores | Fallback |
| --- | --- | --- | --- |
| A repost alone, id 2 of post 1, with 3.5 | 2: 3.5 | 2: 3.5 | none |
| A post alone with 0 | 1: 0 | 1: 0 | none |
| The same, with a changed text that leaves out the row | no row | 1: 0 | `missing_candidate` |
| Two ordinary posts with 3.5 and 2. The service clears the second | 1: 3.5, 2: **0** | 1: 3.5, 2: **0** | none |
| The same, with a changed text that leaves out the last row | 1: 3.5 | 1: 3.5, 2: **2** | `missing_candidate` |

A row with zero is final. A missing row leaves the local score. For a post alone at zero the two end with the same score, and only the fallback tells them apart. The published service leaves out no row in such runs (`service_copies`), so every run with a missing row needs a changed text.

In the runs with the cleared post the value model gives nothing and content dedup is a stand-in. In the check, the compiled dedup clears the second of two ordinary posts with one picture.

**Lists that For You does not send.** `DropDuplicatesFilter` leaves one post with each id, and `RetweetDeduplicationFilter` leaves one post with each original. So a post and its repost do not get to this scorer together. Both filters are in the list of `phoenix_candidate_pipeline.rs`, which runs before the scorers. This is read from the source and not proved here. Two theorems are about such lists all the same, to show what the conditions and the texts are for:

- `repeated_id`: two posts with id 1, with 2 and 5. The first gets 5, and the second counts as missing. So the theorems need different ids.
- `edited_pair`: a post next to its repost. With the published texts each keeps its own score. With the id of the original in the request or in the reply, the original gets the score of the repost.

## The order can turn

`config_example` has two ordinary posts. The one from out of network has 3.5, and the one of a followed author has 3.3. The ranker gives the first 2.625, because it is out of network, and leaves the second at 3.3. So the order turns. The compiled programs give the same numbers for two posts with the same ids, authors, network marks and cached scores. Their input is not the same in full: there each post also has a like prediction, and the viewer, the clock and some switches of the request differ.

The first post is no repost, because `OONRetweetReplyFilter` drops a repost that is marked as out of network.

The run is made up. It has cached scores and the published default weights. Nothing here says that X runs a server with such a config, or how often this happens.

## What is assumed

For every theorem on the whole run (`Client`, `Reached`):

- **No attached reply** on the first post, and the cached critic is not asked instead of the ranker.
- **No id twice** in the list.
- **The types of the schema.** Among them, follower counts fit in `i32`.
- **The other services answer**, if only with an error. A service that stays silent is not covered.
- **A route is left.** DNS is up. xDS is up too, or `VMRankerEnableFallback` is on, so that DNS is tried after it.
- The conditions of `RankerOutcome` on the cold start and the switches.

For the server without a config (`Plain`), at each instance that is up: it has a permit, and the sort for its log line ends. `failure_same` also needs that a new post has no heads (`empty`), as `Vec::default()` gives.

For the server with a config (`Valued`, `Steady`), also:

- No DPP and no debias.
- **No perturbation of the weights** (`off`).
- Demotion, content dedup and the critic change nothing in this pool. Dedup is on by default, so a pool in which it finds a repeat is not covered.
- The pre-offset is off, author diversity is on, no author has 128 posts, no NaN is sorted, and there are fewer than 2^32 posts.
- The parameters of the ranker hold the switches of the home mixer. For a request without a viewer these are the anonymous parameters.

`every_pool` shows that the conditions without a config can be met, for any posts with different ids, any switches of the request and any topics, labels and marks. `config_example` is one run that meets those with a config.

## What links remain

- **The bytes.** `carried` hands the message over as it is. The schema is not in the release. A field that encoding or decoding loses would not be seen here.
- **The evaluators.** Three of them are written by hand. Functions are linked by name.
- **The network.** Timeouts, size limits and compression are not modeled. If the xDS route fails and the DNS route is tried, both get the same request (`second_route` is such a run). Which instance answers is left open.
- **The rest of the ranker.** This proof leaves DPP, debias and the bodies of the three later stages as inputs. [RankContentDedup](RankContentDedup.md) parses the duplicate check separately.
- **After the stage.** What the pipeline does with the scores later is not part of this.

## The check

1. The upstream files are the pinned ones. Each of the four edited texts is an item of upstream with one change.
2. The modules compile without warnings, use only standard axioms, and pass the kernel a second time in `leanchecker`.
3. **The loop on rustc.** The compiled `VMRanker::score` runs with a ranker that fails, and its request is captured. The compiled gRPC method with `rank` answers exactly this request. Then `score` runs again on the same input with that answer, and must send the same request again.
4. **The loop in Lean** gets the same input, but neither the request nor the answer. In 234 runs, 203 of them with a request, both sides must agree on the lookups, every field of every request, every row of every answer, the fallbacks of `score`, and the final posts.
5. **The theorems on the compiled programs.** Only some of the 203 runs meet the conditions of a theorem:

| | Without a config | With a config |
| --- | --- | --- |
| Meets the conditions of `there_and_back` or `with_config` | **46** | **7** |
| A route is down and none is left | 25 | 27 |
| The cached critic is wanted | 15 | 11 |
| One id twice | 10 | 18 |
| No permit | 3 | 6 |
| Other parameters than the ranker | | 30 |
| Content dedup finds a repeat | | 5 |

Each other run is counted once, under the first condition that fails. In the 46 runs each post has the score that was sent for it, all fields that the check shows are those after the failed call, and only the failed call counts a fallback. In 10 of them a post has zero, and in one xDS is down and DNS answers. In the 7 runs each post has the scores of its row, and all 7 end with another score than after a failed call.

6. **Ten small controls.** Seven are lists that can get to this scorer, among them two posts with the ids, authors, network marks and cached scores of `config_example`, two ordinary posts with one picture, and DNS after xDS. Three are lists that For You does not send: a post with its repost, without and with a config, and two posts with one id.
7. **Seven edits** of the request, the answer and the merge go through both sides. Each must change some run, and Lean must follow it on all 85:

| Edit | Runs changed, of 85 | Also a theorem on small lists |
| --- | --- | --- |
| The request has the id of the original | 54 | `edited_lone`, `edited_pair` |
| The request has the score from before the scorer | 71 | `edited_pair` |
| The reply has the id of the original | 33 | `edited_lone`, `edited_pair` |
| The reply leaves out the last row | 49 | `edited_pair`, `zero_and_missing` |
| A missing score is read as 1 | 9 | none |
| The merge looks for the author's id | 49 | none |
| One missing row is not counted | 10 | none |

The numbers are counts of the script, on made-up inputs. They do not say how often a fault like this would show at X. The last three edits are tested by the script only.

**Recorded, and so not compared:** what the body of content dedup does to the scores. It comes from compiled Rust and is given to the evaluator, in the 104 runs that have a config and a request.

**Not compared:** DPP, debias, a value model with reported heads, NaN, timeouts, and all metrics but the fallbacks of `score`. Requests with and without a viewer get the same parameters here. Stand-ins replace the messages, clients, services, switches and logs. The check says nothing about those.

It takes its Rust stand-ins and drivers from `checks/RankRequestPath.py` and `checks/RankReplyPath.py`, and stops with an error if a piece that it changes is no longer there. `--built DIR` takes compiled proofs from `DIR` if their sources are the same.

## Files

| File | Content |
| --- | --- |
| `RankRoundTrip.lean` | The statements |
| `RoundTripProof/Message.lean`, `Method.lean` | The parsed `rank` and the gRPC method on the message of the home mixer |
| `RoundTripProof/Loop.lean` | The service as the network of `score` |
| `RoundTripProof/Run.lean` | `Client`, `Reached`, `Round`, and the loop for any service |
| `RoundTripProof/Copy.lean` | A server with no config and no DPP |
| `RoundTripProof/Configured.lean` | A server with a config |
| `RoundTripProof/Harness.lean`, `Examples.lean` | Small runs |
| `RoundTripProof/Edited.lean`, `Edits.lean` | Texts with one change, and what they do |
| `RoundTripProof/Witness.lean` | Runs that meet the conditions, and the comparison with a failed call |

`Edited.lean` has changed copies of upstream text, under Apache-2.0.
