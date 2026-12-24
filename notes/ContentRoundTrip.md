# From the home mixer to the ranker and back, with content dedup

[RankRoundTrip](RankRoundTrip.md) joins the scorer of the home mixer with the ranker service. For a server with a config it assumes that content dedup changes nothing, and its check gives Lean the recorded result of that step. Here the gap is closed: the service runs the parsed `content_dedup::apply` on the request that `VMRanker::score` sent in the same run.

The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`: `score` in `home-mixer/scorers/vm_ranker.rs`, `from_query`, `build` and `candidate` in `vm_ranker_request.rs`, `candidate_payload` in `vm_ranker_debias_payload.rs`, and in `vm-ranker` the `rank` of `ranker_service.rs` and `scoring/mod.rs`, `compute` in `scoring/value_model.rs` and `apply` in `scoring/content_dedup.rs`.

```sh
python3 -B checks/ContentRoundTrip.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library.

**Status: the proofs and the check passed.** Both runs were in the night from 23 to 24 December 2026 (UTC), on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1. The six Lean files are the same in both.

- [Run 51474469098](https://github.com/decocereus/x-algorithm-lean/actions/runs/51474469098) ran the whole of `checks/ContentRoundTrip.py` on commit `2191962671e040eeafd8208b476494bbbed0ab2c`, and passed.
- [Run 51468401863](https://github.com/decocereus/x-algorithm-lean/actions/runs/51468401863) tested commit `b492417c830a7b5d93430f8dd7c4d199f1fdf4fb`. Its proof job passed for 179 modules with their 31 claim files. Its other job stopped in the last step of the check, by a mistake in that step.

| Part of the check | Result in run 51474469098 |
| --- | --- |
| Lean | 179 modules compiled without warnings. The theorems here use only the standard axioms, and the kernel accepted the 6 modules of this proof again |
| rustc and Lean on 173 inputs, 166 of them with a request | Equal |
| 13 inputs with a result by hand | As written |
| 10 edits, on 67 inputs | Each changed between 2 and 58 runs, and both sides agreed |
| `check_theorem`: `round` on the results of rustc | Holds in all 97 runs that meet its conditions. In 30 a post lost its score, in 6 of them with `VMRankerSendContentDedupInputs` off. In 45 the order is another one than after a failed call |

61 other runs with a config and a request do not meet the conditions of `round` as this step reads them: other parameters than the ranker (31), one id twice (15), a route that is down (10), the cached critic (3), no permit (2). `check_theorem` says nothing about them. The comparison of rustc and Lean covers them.

**The mistake in the first run.** For each run the check records what content dedup does to the scores of that run, and also to scores that the run never has: other orders of the stages, with demotion as if it was on. The last step compared the final scores with all of these records. It takes only the first now. That is the one of the run: `rank` calls demotion, content dedup and the critic in this order, and at the published values of the ranker, which all these runs have, demotion is off and the critic has the weight 0. So content dedup gets the scores of the value model, and nothing changes them after it. With demotion or a critic that acts, the first record would be the wrong one. The new step also asks for equal scores for all posts.

Two earlier runs stopped in the proofs: [51456621565](https://github.com/decocereus/x-algorithm-lean/actions/runs/51456621565) in `Trip.lean`, and [51462858143](https://github.com/decocereus/x-algorithm-lean/actions/runs/51462858143) in `Example.lean`, at the limit of heartbeats. Both repairs hold. No statement and no limit changed.

The claims are at `differential` and `model`. None is at `source`, and none discharges an assumption.

## The result

**`round`**: in one run each post comes back at its place, from the row with its own id.

| After the stage | Value |
| --- | --- |
| Final score, for a post that repeats a better one | 0 |
| Final score, for every other post | That of the ranker's value model |
| Weighted score, for both | That of the ranker's value model |

A post repeats a better one if its score is finite, and a post above it keeps its own score and shares a key with it. Above means a higher score of the value model, or the same score and an earlier place.

Nothing is assumed about repeats, and no result of content dedup is given. The service still has the parameter that `RankRoundTrip.lean` uses for it, and `nobody_says` shows that its value has no effect.

## Two quotes of one post

`two_quotes` is one run on `f64` at the published values. Posts 1 and 2 have different ids and authors, neither is a repost, and both quote post 99, which is not in the list. The request reuses cached scores.

| | Post 1, from out of network | Post 2, from a followed author |
| --- | --- | --- |
| Sent | 3.5 | 3.3 |
| Value model of the ranker | 2.625 | 3.3 |
| Final score, `VMRankerSendContentDedupInputs` on | 0 | 3.3 |
| Final score, `VMRankerSendContentDedupInputs` off | 2.625 | 3.3 |
| Weighted score, in both | 3.5 | 3.3 |

Post 1 is behind post 2 in both runs. The switch decides whether it has 2.625 or 0.

## What the switch does

**Turning off `VMRankerSendContentDedupInputs` does not always turn content dedup off.** `candidate_payload` writes the quoted id if that switch is on or if debias inputs are sent. The ranker reads the same field in both cases.

| Sent to the ranker | Switch on | Switch off, debias inputs sent | Switch off, no debias inputs |
| --- | --- | --- | --- |
| Id of the post and of its original | yes | yes | yes |
| Id of the quoted post | yes | **yes** | no |
| Media ids, digests, sources of the media | yes | no | no |

Debias inputs are sent by default (`VMRankerSendDebiasInputs`), but not for a request that reuses cached scores in additive mode and shows no heads. So with the switch off:

- **A fresh request:** one of two quotes with finite scores still ends with 0 (`one_quote_stays`). A shared picture does not count.
- **A request with cached scores, as in the example:** no post loses its score, if no two posts have one original (`switch_off`).

`which_repeat` says it for any request, in the fields of the candidates. It assumes that the media of a quoted post are given only with its id. Without that, `candidate` can leave the payload out for a post whose quoted media are known.

The ranker has its own switch, `ContentDedupEnabled`. It is on in all theorems here.

## 0 and a missing row

- **A row with 0 counts.** It sets the final score to 0 (`row_counts`).
- **A missing row does not.** The post keeps its local score, and `score` counts it as missing (`row_left_out`).

In the example that is a different order: with the row post 1 ends with 0, below post 2. Without it post 1 would keep 3.5, above post 2 (`zero_or_missing`). The published service sends one row for each post, so a missing row needs another service or a changed text. The check makes one.

A final score of 0 does not say why it is 0. It can also be a real score.

## What is assumed

- **The server** has a config, no DPP, no debias models and a permit. Demotion is off, the critic is idle, and content dedup is on. A config exists only with `--config-sync-enabled`, which is off by default. **Without a config content dedup does nothing**, so this is not a server with all defaults. What X deploys is not published.
- **The client side** is that of `RankRoundTrip.lean`: no attached reply, no use of the cached critic, no repeated id, the types of the schema, and a route to the ranker that is up.
- **Both programs have the same parameters** for the value model. `score` and the service each read their own copy, and nothing here shows that two running programs agree.
- **The numbers** are those of [LocalValue](LocalValue.md): no weight perturbation, no pre-offset, author diversity on, fewer than 128 posts of one author, and no NaN in the sorts. The sort for the log line of the service ends.
- **The meaning of Rust is written by hand** in several evaluators, and compared with rustc on samples. That is no proof about compiled Rust.
- **The bytes.** The message is handed over as it is, and `decode` gives back what `encode_to_vec` wrote.
- **The worked example is made up**: the server with its config and settings, the request, the two posts and their scores. No theorem leads from retrieval to these two posts.
- **Its cached request needs a larger cache.** `CachedPostsQueryHydrator` sets `has_cached_posts` only if the cache holds at least 500 posts that are not only for the carousel. It counts before any filter runs, and the filters can remove posts after that. The example starts at the scorer with two posts and that mark set. That filters leave just these two of 500 or more is not shown, and neither is that such a request occurs.
- **A fresh request** has no such threshold. If debias inputs alone send the quoted id, there is `one_quote_stays` but no worked example in Lean. The check has one.

**Not covered:** DPP, demotion, debias models and a critic that acts. The filters before the scorer and all stages after it, so nothing is said about the final feed or the reach of a post. How often two candidates share a key.

By reading, not by proof: `DropDuplicatesFilter` compares the ids of posts and `RetweetDeduplicationFilter` those of originals. No filter in `home-mixer/filters` was found that compares the quoted ids of two candidates. So two quotes of one post can probably reach this scorer together. For a request with cached scores the quoted id is still there: it is a field of the cached post, and `QuoteHydrator` does not run again.

## The check

1. The upstream files are the pinned ones, and both switches are declared as true.
2. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
3. The loop on rustc is that of `checks/RankRoundTrip.py`: `score`, the gRPC method on its request, and `score` again with that answer.
4. Lean runs the same 173 inputs in the network of the theorems. **It gets no result of rustc**: no request, no keys, no answer, and not what content dedup did. The parameter for content dedup stops the run if it is called. The lookups, the requests, the answers, the fallbacks and the posts at the end must be equal.
5. For 13 small inputs the result is written by hand. They are the two quotes with each switch, in two orders and with a fresh request, a shared picture, different quotes, and a post with its own quote in the list.
6. Ten edits go through both sides, and each must change a run. They are about when the quoted id is sent, the order, the keys of a repeat, the set for the quoted post, a missing call, 1 for a score that was taken, a dropped last row, and the lookup of a row.
7. In the runs that meet the conditions of `round`, each post must end with the score that rustc's value model gave it, or with 0 if rustc's content dedup took it.

What rustc says about the scores around content dedup is used for step 7 only. Lean does not get it.

**Not compared:** the real messages, `decode`, the feature switches, the metrics other than the fallbacks, and timeouts. They are stand-ins.

`--built DIR` takes compiled proofs from `DIR` if their sources are the same.

## Files

| File | Content |
| --- | --- |
| `ContentRoundTrip.lean` | The statements |
| `ContentRoundTripProof/Service.lean` | The service with the parsed content dedup, as the network of `score` |
| `ContentRoundTripProof/Trip.lean` | One run, single posts, and a missing row |
| `ContentRoundTripProof/Value.lean` | The run with the parsed value model |
| `ContentRoundTripProof/Keys.lean` | Keys in the fields of the candidates, and the switches |
| `ContentRoundTripProof/Example.lean` | The two quotes |

`closed` in `Trip.lean` repeats the proof of the theorem with that name in `RoundTripProof/Run.lean` for another network. `method_answers` in `Service.lean` repeats the one in `RoundTripProof/Method.lean`. The parsed texts are in `ReplyPathProof/Source.lean`, `RequestPathProof/Source.lean`, `LocalValueProof/Source.lean` and `OutcomeProof/Source.lean`, copies of upstream text under Apache-2.0. No text is copied anew, except for short fragments in the edits of the check.
