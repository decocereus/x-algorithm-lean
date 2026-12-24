# Two quotes of one post, from retrieval to selection

[FreshQuotes](FreshQuotes.md) has three separate results about two posts that quote the same third post: how their ids are retrieved, that three filters keep them, and what the ranker does to their scores. Here one definition, `journey`, gives each step the value that the step before it returned.

The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0.

```sh
python3 -B checks/QuotePipeline.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. With `--text` it compiles nothing.

**The proofs and the comparison passed.** All three jobs of [run 51505392644](https://github.com/decocereus/x-algorithm-lean/actions/runs/51505392644) passed on 24 December 2026 (UTC), on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1. They tested commit `adb1381a31ed534032890e2cef106336105a2661`. Later edits changed only this note and the limits in the claim file. The Lean files and the check are unchanged. No person has reviewed this work.

- **Lean.** `QuotePipeline.lean` and all it imports, 282 modules, compiled without warnings, passed the audit of their axioms and passed the kernel again in `leanchecker`. The job read the 38 claim files of these modules. It did not read the upstream source, so it says nothing about coverage.
- **Lean and Rust.** In all 16 settings `journey` and the four compiled programs selected the same posts, in the same order and with the same bits, alone and beside the 49 others. Of the 26 inputs of the filters, 25 ran on the compiled filters and ended as written by hand. The input with a post of 49 hours did not run there. The three edits of the filters and the one of the selector ended as written by hand.
- **Rust without Lean.** A separate job compared the same four programs with the second model in Python, in the same 16 settings. It is no further evidence about Lean.

These are 16 settings of one made-up example and not 16 requests. The claims are at `differential` and `model`, and none closes an obligation. Two earlier builds had failed, at `QuotePipelineProof/Posts.lean` and at `QuotePipelineProof/Scorer.lean`, before any comparison with rustc.

## The result

Post 1 is from a followed author, with a predicted like of 0.45. Post 2 is from out of network, with 0.5. Both quote post 99, which is not in the list. `two_quotes` has a ranker with a config:

| Lookup of the quoted post | `VMRankerSendContentDedupInputs`, `VMRankerSendDebiasInputs` | Score of post 1 | Score of post 2 | Selected, in order |
| --- | --- | --- | --- | --- |
| Succeeded | One or both on (default: both) | 0.3196 | **0** | 1, 2 |
| Succeeded | Both off | 0.3196 | 0.26625 | 1, 2 |
| Failed | Any | 0.3196 | 0.26625 | 1, 2 |

`without_config` has a ranker without one, **which is the default of the release**: the scores are 0.3196 and 0.355 in every case, and post 2 is first.

**A score of 0 does not by itself keep a post out.** The selector takes the 50 highest scores and has no lower limit. `one_too_many` shows when it matters: with 49 other posts that have 0.1, there is one post too many. Post 2 is left out if it has 0, and selected if it kept its score. The 49 posts and their scores are given. They did not go through the filters or the scorer.

**Two quotes stay where two reposts do not** (`quotes_or_reposts`, `already_served`, `blocked_author`):

| | Two quotes of post 99 | Two reposts of post 99 |
| --- | --- | --- |
| Nothing else | Both stay | The second is removed, by `RetweetDeduplicationFilter` |
| Post 99 was served or seen before | Both stay | Both are removed |
| The author of post 99 is blocked | Both are removed | Not run |
| The author of post 99 is muted | Both stay | Not run |

## The steps

| Step | What runs | What is put in by hand |
| --- | --- | --- |
| Retrieval | The parsed `execute_stages` of [RetrievalRoutes](RetrievalRoutes.md), with an empty cache | What each source returns |
| Handoff | A lookup by id, written here | Every field of a post. That model has ids only |
| Filters | Twelve parsed filters, one after the other | The clock, the time in an id, and what the viewer did before |
| Predictions | A write of one field, written here | The two predictions. `PhoenixScorer` does not run |
| Scorer | The parsed `VMRanker::score`, the parsed ranker service as its network, and the parsed merge | The answers of all other services |
| Selector | The parsed `Selector::run` and `TopKScoreSelector::select` | Statistics, and the two library sorts, which keep their contracts |

`handed_over`, `filters_kept` and `ranker_input` say what goes from step to step. No theorem assumes that two outputs are equal: `ranker_input` is a run by the kernel.

### One encoding, and where the models do not fit

The models of the filters and the selector write `continuous_values` as a map, as upstream declares it. The request of the ranker is proved for a list. So **no post of `FiveProof/` meets the conditions of `RequestPathProof/` as it is**. This comes from reading the two definitions, and no theorem states it. Joining them would need a translation of that field, and a proof that the parsed scorer reads both forms alike.

The chain therefore uses one value from the filters to the selector: the candidate of the scorer, with the fields added that the others read. `one_encoding` says that each field name is in it once. `seat` in `QuotePipelineProof/Posts.lean` proves for this encoding what the theorems about the selector need. The posts here have no continuous values, so neither form has content that the other loses.

## The filters

The constructor lists 22. At the published defaults 13 are always on, 3 depend on the request and 6 are off.

| | Here |
| --- | --- |
| 11 of the 13 that are always on | Run |
| `PreviouslySeenPostsFilter`, `ViewerMutedKeywordFilter` | **Not run in Lean.** They call a Bloom filter and a tokenizer |
| `FairShareRankingFilter` | Runs. It is on in a fresh request with an action sequence, and its budget is 2800 posts |
| `VideoFilter`, `TopicIdsFilter` | Not run. They are for requests that exclude videos or name topics |
| The 6 that are off | Not run |

The functions `enable` are not run in this chain. Which filters are on comes from [Activation](../Activation.lean).

## What is not shown

- **Nothing about reach.** No theorem says how many people see a post, how often two quotes meet in one request, or what a viewer is shown in the end. What X deploys, and with which switches, is not published.
- **One request, written twice.** `RetrievalRoutes.lean` has its own model of a request, so retrieval runs on one value and the filters, the scorer and the selector on another. Both are set to a fresh request by hand. `FreshQuotes.lean` says that the flag of the second opens the fresh route, but `journey` does not pass a request from retrieval to the filters. No request with cached posts goes through the chain.
- **This is no run of the whole request.** `journey` is a chain that is written here. It is not the parsed `execute_stages`, which would also run the hydrators, `enable`, the other scorers, side effects and timeouts.
- **After the selector** nothing runs: not the visibility filters, not the removal of posts of one conversation, not the ads and not the page. A selected post can still be removed there.
- **The server.** It has no DPP and no debias models. With DPP the order could be another. A config needs `--config-sync-enabled`, which is off by default.
- **The lookup of the quoted post** is a parameter (`found`). `QuoteHydrator` does not run. If the lookup fails, the quoted author is unknown too, and blocking that author has no effect.
- **Other posts.** The filters and the scorer get only these two. A third post can take the place of one of them in content dedup.
- **The meaning of Rust** is written by hand and compared with rustc on samples.

## The check

1. The upstream files are the pinned ones. The order of the filters, the limits and the defaults are read from them.
2. **A second model, in Python**, has the rules of the filters, the scorer and the selector. It must give the results that are written by hand for 26 inputs of the filters, 3 edits of them and 16 settings of the chain. It is no Rust. The results that the theorems about filters state are read from `QuotePipeline.lean` and must be the same.
3. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
4. Upstream's 22 filters are compiled and run with their own `enable`, among them the two that Lean does not run.
5. Upstream's scorer and ranker get what those filters kept, and upstream's selector gets their scores.
6. Lean runs `journey`. **It gets no result of rustc.** Posts, order and scores must be equal bit for bit, in 16 settings, alone and beside the 49 others.
7. Four edits must end as written by hand: quotes of one post count as copies, the quoted post counts as related, the author of a quote is not checked, and the selector takes no post with 0.

Steps 4 and 5 use four programs: the filters, the home mixer's scorer, the ranker and the selector. The check carries ids and scores from the filters to the scorer and from there to the selector, and the request and the answer between the home mixer and the ranker. It writes the other fields of the posts again for each program. No Rust retrieves the posts: the first program gets both of them. The clients, the services, the clock, the time in an id and the Bloom filter are stand-ins. The viewer and the time of the request at the scorer are not those of the theorem. An id has another age there than in the theorem, so the post of 49 hours is not compared, and two others are run for the limit of 48 hours.

## Files

| File | Content |
| --- | --- |
| `QuotePipeline.lean` | The statements |
| `QuotePipelineProof/Posts.lean` | The posts, their encoding, the request and the numbers |
| `QuotePipelineProof/Filters.lean` | The handoff, the filters and the predictions |
| `QuotePipelineProof/Scorer.lean` | The scorer, with and without a config |
| `QuotePipelineProof/Select.lean` | The selector, and the 49 others |
| `QuotePipelineProof/Chain.lean` | `journey` |

The run of the scorer is an instance of `content_round` in `ContentRoundTripProof/Value.lean` and of `copy_round` in `RoundTripProof/Copy.lean`, and its steps follow `FreshQuotesProof/Run.lean`. The run of the selector uses `FiveProof/Select.lean`, `SelectorOrder.lean` and `TopKSelection.lean`. No upstream text is copied anew. `PhoenixSelection`, `ActivePhoenix` and `PhoenixToFeed` are not imported.
