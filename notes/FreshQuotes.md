# Two quotes of one post in a fresh request

[ContentRoundTrip](ContentRoundTrip.md) shows two posts that quote a third one, in a request that reuses cached scores. The home mixer reuses them only if the cache holds at least 500 usable posts, and that example has two. Here two such posts go through a **fresh** request, and no score is given: it is computed from the predictions in the same run.

The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0.

```sh
python3 -B checks/FreshQuotes.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. With `--text` it compiles nothing.

**The proofs and the comparison passed.** Both jobs of [run 51479239392](https://github.com/decocereus/x-algorithm-lean/actions/runs/51479239392) passed on 24 December 2026 (UTC), on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1. They tested commit `d657c6297042fa22addc4ce97b4801a83ae9991f`. Subsequent edits clarified this note, the claim limits and one comment about the cache. The proof statements and test code are unchanged. No person has reviewed this work.

- **Lean.** `FreshQuotes.lean` and all it imports, 286 modules, compiled without warnings, passed the audit of their axioms and passed the kernel again in `leanchecker`. The job read the 38 claim files of these modules. It did not read the upstream source, so it says nothing about coverage.
- **Rust.** rustc, Lean and the second model agreed on all 17 inputs and on the 5 edits. In the four settings the compiled programs gave the scores of `three_settings` bit for bit. The edits changed 4, 1, 8, 8 and 8 of the 17 runs, in the order below.

The comparison is about the run at the scorer. The route and the filters have only their proofs here. The claims are at `differential` and `model`, and none closes an obligation. The [first run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51472865569) had stopped at a deprecated lemma name in `Run.lean`.

## The result

Post 1 is from a followed author, with a predicted like of 0.45. Post 2 is from out of network, with 0.5. They have different ids and authors, neither is a repost or a reply, and both quote post 99, which is not in the list.

`three_settings` is one run of the parsed `VMRanker::score` with the parsed ranker service as its network, for each value of the two switches of the home mixer.

| `VMRankerSendContentDedupInputs` | `VMRankerSendDebiasInputs` | Quoted id in the message | Final score of post 1 | Final score of post 2 |
| --- | --- | --- | --- | --- |
| on (default) | on (default) | 99 | 0.3196 | **0** |
| on | off | 99 | 0.3196 | **0** |
| off | on | 99 | 0.3196 | **0** |
| off | off | none | 0.3196 | 0.26625 |

**Turning off only `VMRankerSendContentDedupInputs` changes nothing for these two posts.** A fresh request sends debias inputs, and the quoted id goes with them.

How the numbers come about:

| | Post 1 | Post 2 |
| --- | --- | --- |
| Predicted like | 0.45 | 0.5 |
| Score in the home mixer, and weighted score at the end | 0.3196 | 0.355 |
| Final score of the ranker's value model | 0.3196 | 0.26625 |

A like has the weight 0.708, and 0.001 is added. The value model multiplies post 2 by 0.75, because it is from out of network. So post 2 is behind post 1 in every setting. The switches decide whether it has a score or 0.

These are the exact numbers (`exact_numbers`). The theorem is about 64-bit floats, and `sizes` gives bounds for them.

In one run the theorem says:

- **One message.** `R` has a row for each post, with the score computed here. Every call to the ranker carried `R`.
- **One answer.** The parsed service, with the parsed `content_dedup::apply`, answered `R` with `rows`, one for each post.
- **The merge.** The posts at the end have the scores of these rows, and no fallback was recorded.

## Which switch is where

| Switch | Program | Here |
| --- | --- | --- |
| `VMRankerSendContentDedupInputs`, `VMRankerSendDebiasInputs` | Home mixer: what is sent | All four values |
| `ContentDedupEnabled`, `ContentDedupUseMd5` | Ranker: whether repeats lose their score | On in every setting, as published |
| `--config-sync-enabled` | Ranker: whether there is a config at all | **On. The default is off** |

"Both off" means the two switches of the home mixer. Content dedup still runs at the ranker, and finds nothing. Without a config it does not run, and both posts keep their scores. The check has that case.

## The way to the scorer

- **Retrieval.** `retrieved` runs the parsed runner of [RetrievalRoutes](RetrievalRoutes.md): `ThunderSource` returns post 1 and `PhoenixSource` post 2, with an empty cache and with one that holds only these two. The 500-post example uses the cache exclusively. Neither post appears because this particular cache contains other IDs.
- **Filters.** `two_pass`: both posts pass `DropDuplicatesFilter` and then `RetweetDeduplicationFilter`, for any query. The first compares ids and the second originals. `pass_duplicates` adds `OONRetweetReplyFilter`, and shows that of two *reposts* of post 99 one is removed.

**These are three results and not one run.** `same_posts` says that the posts at the filters and at the scorer agree in their ids, authors, network, quoted id and missing scores. The two models list the fields of a post in another order, so their values are not equal, and no theorem carries the posts from one stage to the next.

## What is not shown

- **Nothing about a live feed.** The posts, the predictions, what the sources return and the answers of all other services are made up. What X deploys is not published.
- **The other 19 filters** before the scorers do not run on these posts.
- **Other posts.** The request has only these two. In a larger one a third post can change which of them loses its score, or remove one before.
- **Later stages.** A post with 0 can still be selected. Nothing is said about that.
- **The server** has no DPP and no debias models, demotion is off and the critic is idle. Both programs have the same parameters for the value model.
- **The meaning of Rust** is written by hand and compared with rustc on samples. The bytes of the message are not modeled.

The constructor lists `QuoteHydrator` before the filters. A [failed lookup](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/quote_hydrator.rs#L209-L220) can leave the quoted ID empty. This example supplies the ID for both posts.

## The check

1. The upstream files are the pinned ones. The default without a config, the limit of 500 and the place of `QuoteHydrator` are read from them.
2. A second model of this small case, in Python, has only the published weights and the rule. It must give the results that are written by hand for 17 inputs and for 5 edits.
3. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
4. rustc and Lean run the same inputs. **Lean gets no result of rustc.** Requests, rows and posts must be equal, and equal to the second model.
5. In the four settings the compiled programs must give the numbers of the theorem bit for bit.

| Inputs where both posts must keep their scores | Why |
| --- | --- |
| Both switches off | No quoted id is sent |
| Different quotes, one quote, no quote | No key in common |
| A shared picture with debias inputs only | Media have only the first switch |
| Cached scores with debias inputs only | No debias inputs are sent with cached scores |
| No config | Content dedup does not run |

The edits: the quoted id follows only one of the two switches (one edit for each), the lowest score goes first, content dedup is not called, and a score that was taken is sent as 1.

The viewer and the time of these requests are not those of the theorem. The route and the filters are not compared here. `checks/RetrievalRoutes.py` and `checks/EarlySelection.py` are about their texts.

## Files

| File | Content |
| --- | --- |
| `FreshQuotes.lean` | The statements |
| `FreshQuotesProof/Run.lean` | The posts, the numbers, the message and the run |
| `FreshQuotesProof/Route.lean` | Retrieval |
| `FreshQuotesProof/Filters.lean` | The filters that remove copies |

The run is an instance of `content_round` in `ContentRoundTripProof/Value.lean`, and its steps follow `ContentRoundTripProof/Example.lean`, which is not imported. No upstream text is copied anew. The parsed texts are those of the imported modules, and the edits of the check are those of `checks/ContentRoundTrip.py`.
