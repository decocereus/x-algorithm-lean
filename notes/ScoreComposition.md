# From a pool to served scores

[`Scoring.lean`](../Scoring.lean) models each scoring function. `ScoreComposition.lean` joins them at the published settings: Home Mixer's request, the ranker without DPP, and the merge back into the feed. It then answers one question. When can a third post swap two others?

Source: xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ScoreComposition.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes 30 to 60 seconds.

## The bridge

`ranker_serves_value` says that the ranker returns `ForYou.value` for every candidate, followed by content dedup. It holds for any pool, predictions, cached scores, cold-start ranks, ineligible heads and debias values. It assumes:

- post IDs are distinct
- the request has no topic
- no author has an exploration bonus
- a mutual follow is also in network
- `powf` with a whole-number exponent is ordinary multiplication

`home_scores` adds the request and the merge. For a page of fresh posts with one post per author, no lift and no shared content, each served score is

    offset(plain + 0.000225 × (session time − pool mean)) × network

where `plain` is the rest of the weighted sum and `network` is 1 for an in-network original and 0.75 otherwise.

## When a third post swaps two others

Predicted session time is centered on the pool mean. The network discount comes after that. A change in the mean therefore moves an in-network original more than a discounted post.

| Result | Lean |
|---|---|
| Posts with the same network factor never swap when only the mean moves. | `same_network_keeps_order` |
| Two posts swap exactly when the lead is positive and below 0.000225 × (difference in network factor) × (change in mean). | `reversal_iff` |
| If the mean rises, only an in-network original can lose its lead, and only to a discounted post. The lead must be below 0.00005625 per second of change. | `reversal_shape` |
| Changing one prediction from x to y moves the mean by (y − x) / n. | `replace_shifts_mean` |
| Adding a post with prediction x moves the mean by (x − mean) / (n + 1). | `insert_shifts_mean` |
| The two facts above, joined on served scores. | `third_post_reverses_iff` |

Here n counts posts that have a session prediction. The exact condition assumes both weighted sums stay at or above zero. Below zero the offset changes scale and the condition is not stated.

**The effect is small.** If one prediction changes by 300 seconds, the lead must be below 0.0169 / n. That is about 0.000028 in a pool of 600. No estimate is given of how often real posts are that close.

### Example

| Post | Network | Weighted sum without session time | Session prediction |
|---|---|---|---|
| First | In network, original | 0.130176 | 0 s |
| Second | Out of network | 0.173904 | 0 s |
| Third | In network, original | 0.022740 | −150 s, then 150 s |
| Any others | In network, original | 0.022740 | 0 s |

`weak_post_reverses_top_two` proves that the first two swap for every pool of 3 to 1,500 posts. They are always the top two, so the third post never wins. The pinned Rust gives:

| Pool | Third at −150 s | Third at 150 s |
|---|---|---|
| 3 | 0.1424260 > 0.1396155 | 0.1199260 < 0.1227405 |
| 100 | 0.1315135 > 0.1314311 | 0.1308385 < 0.1309249 |
| 600 | 0.1312322 > 0.1312202 | 0.1311197 < 0.1311358 |
| 1,500 | 0.1311985 > 0.1311949 | 0.1311535 < 0.1311611 |

All probabilities in it are ordinary sizes, such as 0.06 for a like and 0.004 for a reply. The second post was tuned to nearly tie the first. The predictions are invented, not taken from X's model.

The older example, `third_post_flips_order`, also survives the full pass (`original_example_full_pass`). The scores go from 0.501, 0.49575 and 0.001 to 0.4785, 0.478875 and 0.046. Its retweet probabilities of 0.5 and 0.66 are not realistic.

## Which paths use session time

| Path | Used? | Why |
|---|---|---|
| Fresh page, ranker answers | Yes | [`value_model.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/value_model.rs#L264) centers the prediction because the default weight is 0.000225. |
| Fresh page, no session prediction | No | It is missing if the Phoenix call fails or is switched off, there is no scoring sequence, or the model returns nothing at that position. A post without one gets 0 for the term. If every post lacks one there is no mean. |
| Cached page (default) | Not again | Cached scores are reused as they are (`cached_page_ignores_predictions`). They already contain the term from the pool in which they were first scored. |
| Cached page with rescoring on | Yes | `RescoreCachedPostsAlways` clears the cached scores. It is off by default. |
| Ranker call fails | No | The local scorer sets the weight to 0 and never reads the prediction (`local_ignores_session_time`). If that page is cached, the local score is what gets stored. |
| Topic page | Yes | The term is computed, but the discount is 0.5. These theorems do not cover it. |

A cached page needs at least 500 stored posts, and the store lasts 180 seconds. On such a page all posts come from the cache.

The prediction is output 4 of the model times 300 seconds ([`phoenix_scorer.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/phoenix_scorer.rs#L321)). The published training configuration that includes it uses a linear output and a target relative to the request. The code puts **no limit** on its size and it can be negative. A range of about ±300 seconds follows from the five-minute label, not from any check. Whether the deployed model has this output is unknown.

## A partial reply cannot happen by default

Home Mixer keeps its own local score for any post missing from the ranker's reply. That branch is dead for the published ranker and default settings:

1. [`drop_duplicates_filter.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/drop_duplicates_filter.rs) is the first filter, is always on, and leaves distinct post IDs.
2. [`vm_ranker_request.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/vm_ranker_request.rs) sends one entry per post.
3. [`mod.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L167) returns one row per entry, with or without DPP.

`rank_answers_all` proves step 3 for the path without DPP, at any settings and inputs. `complete_reply_no_fallback` proves that no post then keeps its local score. Steps 1 and 2 are read from the source.

It could still happen with a different ranker, a truncated reply, or `EnableRankerVmRank` and the cached critic. Those two take the reply from the Phoenix engine and are off by default. A failed call is different: every post then keeps its local score, so scales are not mixed within the page.

The new-user discount is also out of reach. It needs a following count of at least 5, and Home Mixer never sends one (`home_requests_never_new_user`).

## Evidence

The check:

- compares all 26 ranker settings in `published` with `vm-ranker/params.rs`. `Scoring.lean`'s check covers the weights.
- runs 412 pages through the pinned Rust for local scores, request, `rank()` and merge, and compares them with `homeScores` in exact arithmetic. The largest error was 1.8e-16. Random pages mix replies, reposts, mutual follows, repeated authors, cached scores and unknown networks.
- builds 3,000 pairs of pools in which two posts nearly tie, scores both in Rust, and compares the outcome with `reversal_iff`. All 758 swaps and 2,242 non-swaps matched.
- confirms 27 source files by SHA-256 and looks for the lines behind the two sections above.

## Limits

- **Not a proof about Rust.** The model was written by hand. The link is reading plus finite tests.
- **Exact rationals.** Real scores are `f64`. No bound is proved for the whole calculation, so leads near rounding error are not covered.
- **DPP is excluded.** If the service runs it, a post it does not select gets 0. In default mode selected posts keep their scores, so two selected posts keep their order. A swap can still change which posts it selects.
- **Later stages are excluded.** That includes selection, visibility filtering, ads and conversation dedup.
- **Cold start.** The bridge covers any lift. The swap results assume none was drawn.
- **Debias.** The theorems allow any debias values. The whole-page tests run without a debias model.
- **Author repeats.** The swap results use one post per author.
- **Mutual follows.** Home Mixer fetches mutual and in-network status separately. The theorems assume they agree.
- **Partly run code.** Home Mixer's request and merge are run from extracted fragments, since the full file needs crates missing from the release.
- **Deployed settings** are unknown.
