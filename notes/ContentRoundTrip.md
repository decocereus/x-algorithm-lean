# From the home mixer to the ranker and back, with content dedup

[RankRoundTrip](RankRoundTrip.md) joins the scorer of the home mixer with the ranker service. For a server with a config it assumes that content dedup changes nothing, and its check gives Lean the recorded result of that step. Here the gap is closed: the service runs the parsed `content_dedup::apply` on the request that `VMRanker::score` sent in the same run.

The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`: `score` in `home-mixer/scorers/vm_ranker.rs`, `from_query`, `build` and `candidate` in `vm_ranker_request.rs`, `candidate_payload` in `vm_ranker_debias_payload.rs`, and in `vm-ranker` the `rank` of `ranker_service.rs` and `scoring/mod.rs`, `compute` in `scoring/value_model.rs` and `apply` in `scoring/content_dedup.rs`.

```sh
python3 -B checks/ContentRoundTrip.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library.

**Status: not finished. The last two files have not compiled yet.** Both jobs of [run 51462858143](https://github.com/decocereus/x-algorithm-lean/actions/runs/51462858143) failed on 23 December 2026, on snapshot `a14fdb3c16e469f6bacfdb3b6e9e626cf8566ffa`, with the same error in `Example.lean`.

| Part | State after that run |
| --- | --- |
| `Service.lean`, `Trip.lean`, `Value.lean`, `Keys.lean` and all other imports, 177 of 179 modules | Passed: compilation, the audit of axioms and the kernel replay |
| `Example.lean` | Stopped at the limit of heartbeats in `quote_items`. Repaired here, and not compiled since |
| `ContentRoundTrip.lean`, with the 11 public theorems | Never compiled, because it imports `Example.lean` |
| The comparison with rustc: 173 inputs, 13 of them with a result by hand, and 10 edits | Never run |

Lean ran out of time while it compared two forms of the local score. The likely reason is that it ran the parsed weights on a query with a variable in it, where it keeps no intermediate results. The repair proves that step for any query first. No statement changed.

An earlier run, [51456621565](https://github.com/decocereus/x-algorithm-lean/actions/runs/51456621565), stopped in `Trip.lean`. That repair holds.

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
- **The worked example** has cached scores and only two posts. The home mixer reuses cached scores only if it finds at least 500 cached posts, and filters can remove some of them later. For a fresh request, where debias inputs alone send the quoted id, there is `one_quote_stays` but no worked example in Lean. The check has one.

**Not covered:** DPP, demotion, debias models and a critic that acts. The filters before the scorer and all stages after it, so nothing is said about the final feed or the reach of a post. How often two candidates share a key.

By reading, not by proof: `DropDuplicatesFilter` compares the ids of posts and `RetweetDeduplicationFilter` those of originals. No filter in `home-mixer/filters` was found that compares the quoted ids of two candidates. So two quotes of one post can probably reach this scorer together. For a request with cached scores the quoted id is still there: it is a field of the cached post, and `QuoteHydrator` does not run again.

## The check

1. The upstream files are the pinned ones, and both switches are declared as true.
2. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
3. The loop on rustc is that of `checks/RankRoundTrip.py`: `score`, the gRPC method on its request, and `score` again with that answer.
4. Lean runs the same 173 inputs in the network of the theorems. **It gets no result of rustc**: no request, no keys, no answer, and not what content dedup did. The parameter for content dedup stops the run if it is called. The lookups, the requests, the answers, the fallbacks and the posts at the end must be equal.
5. For 13 small inputs the result is written by hand. They are the two quotes with each switch, in two orders and with a fresh request, a shared picture, different quotes, and a post with its own quote in the list.
6. Ten edits go through both sides, and each must change a run. They are about when the quoted id is sent, the order, the keys of a repeat, the set for the quoted post, a missing call, 1 for a score that was taken, a dropped last row, and the lookup of a row.

What rustc says about the scores around content dedup is used only to count runs.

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
