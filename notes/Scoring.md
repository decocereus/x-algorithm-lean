# Value scoring: what is proved

`Scoring.lean` models how the published X code turns predictions into a post's score, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. It covers all of `xai-value-model`, the VM ranker's configuration and score adjustments, and the home-mixer fallback that scores locally.

```sh
python3 -B checks/Scoring.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 30 seconds.

Theorems are about a Lean model written by hand from the source. The same Lean definitions are also run against X's compiled Rust on random inputs. That is testing, not proof. Nothing here says which settings X runs in production.

## One model, three number types

Each formula is written once, in the order the Rust performs it, for any number type.

| Read as | Used for | Status |
|---|---|---|
| Exact rationals (`Rat`) | Most theorems | Proved |
| Rationals with every operation rounded (`Rd fl`) | The rounding bound | Proved for any rounding that meets the stated error rule |
| `Float` | Comparison with Rust | Tested only |

`powf`, `exp`, `ln` and `sqrt` are inputs. A theorem that needs a fact about them, such as "`exp` is increasing", states it as a hypothesis. `hypotheses_satisfiable` gives one set of functions that meets them all, so those theorems are not empty. That real libm functions meet them is assumed.

## Findings

These findings use the published parameter values unless a row says otherwise. The ranker's own value model needs config sync enabled. With the published startup flags it [returns the local scores](LocalValue.md#with-and-without-config-sync).

| Behaviour | Lean |
|---|---|
| **An unrelated post can swap two others.** Predicted session time is centered on the pool average before scoring, and the out-of-network discount comes after. A third post can move the average enough to reverse two unchanged posts. This needs freshly scored posts and a very small lead. [ScoreComposition.md](ScoreComposition.md) gives the exact condition. | `third_post_flips_order` |
| **Discounts reward negative scores.** Multiplying a negative score by a discount raises it. Scores are never negative when predictions are in range and the centered term is not negative. The centered term sits outside the normalizer, so a strongly negative one can break this. | `discount_raises_negative`, `default_score_nonneg`, `default_negative_reachable` |
| **A post with net predicted harm can beat a neutral one.** Discounts apply after the offset, so a neutral out-of-network post, second from its author, falls below an in-network post with a net score of -1. | `post_offset_sign_inversion` |
| **Fresh scores can change on fallback.** The local calculation omits the video-time, profile-visit and session-time terms, the out-of-network unexplored term, author diversity and the network discount. A [cached weighted score](LocalValue.md#the-answer) may already include the time terms. | `local_gap`, `rpc_error_reorders` |
| **A partial reply could mix the two scales.** A post missing from a configured ranker's reply keeps its local score and could beat an identical post that received a discounted score. The [default server path](RankReplyPath.md#the-answer) returns a row for every input post. | `missing_candidate_wins`, `duplicate_id_split` |
| **An unknown network is treated two ways.** The ranker request turns it into "out of network". The local scorer applies no network rule. | `unknown_network_translated` |
| **Cached scores ignore new settings.** In additive mode a cached score is used whatever the weights or predictions are now. User debiasing has no effect if every post is cached. | `cache_stale`, `debias_skipped_when_cached` |
| **Only the first cold-start lift is tried.** If its rank is outside the pool, a valid second lift is ignored. | `lift_blocked` |
| **A dropped duplicate can outrank a kept post.** Without the DPP stage it is returned with score 0, above any negative score. | `dropped_duplicate_outranks_negative` |
| **The reported weights are incomplete.** `applied_weights_map` leaves out five weights. Three have nonzero defaults. | `applied_weights_incomplete` |

`third_post_flips_order` checks the additive sum, offset and network factor by hand, with retweet probabilities of 0.5 and 0.66. `ScoreComposition.lean` repeats it through the whole default scoring pass and adds an example with ordinary probabilities. It also shows which paths can use session time and why a partial reply cannot happen.

These need settings that differ from the defaults. The code does not reject them.

| Setting | Effect | Lean |
|---|---|---|
| Weights with a negative total | Negative scores are ranked backwards | `negative_total_reverses` |
| Weights that sum to zero | All negative scores become 0 | `zero_total_collapses` |
| Author decay above 1 | Repeated authors are rewarded | `large_decay_rewards` |
| Demotion multiplier above 1 | Demotion promotes | `demotion_can_promote` |
| Engagement factor above the dwell-time factor | A better post can lose around the 0.001 threshold | `class_dip` |
| Multiplicative mode | Can reverse the additive order. The `not_dwelled` weight stops working and only its exponent matters. | `modes_disagree`, `not_dwelled_weight_dead` |

## Theorems

| Area | Result |
|---|---|
| Additive sum | Closed form for all 31 terms and any weights (`weighted_closed`). Each of 29 predictions has an exact slope (`head_gain`), with a test for when trading one for another pays (`head_tradeoff`). |
| Missing fields | A missing direct prediction counts as 0 (`missing_is_zero`). It does **not** for session time, video seconds or, in multiplicative mode, `not_dwelled` (`missing_future_differs`, `missing_video_secs_differs`, `missing_not_dwelled_differs`). |
| Offset | Strictly increasing, with an exact inverse and an exact condition for a nonnegative result, for any weights with a positive total and a nonnegative positive part (`offset_strict`, `unoffset_offset`, `offset_nonneg_iff`). |
| Multiplicative mode | More engagement or dwell never lowers a score (`multiplicative_monotone`). A likelier skip lowers it when the exponent is negative (`skip_penalises`). Below zero, skip and dwell are not read (`multiplicative_negative`). |
| Author diversity | A post's count is the number of the author's posts ranked above it (`pool_count`). Diversity never swaps two positive posts by one author in the same network class (`diversity_keeps_author_order`). |
| Network and class factors | Neutral factors equal the single factor for every post (`neutral_class_factors`). A higher score never loses if the dwell-time factor is at least the engagement factor (`class_monotone`). Published factors are "not set" (`default_context`). |
| Cold start and author bonus | A lift never lowers a score and reaches the drawn rank (`cold_start_never_lowers`, `cold_start_reaches`). A bonus raises a score exactly when it is positive (`bonus_sign`). |
| Debias | Results stay between 0 and 1 and keep the order of predictions for one viewer and head (`debiased_range`, `debiased_monotone`). |
| Demotion, dedup, critic | Demotion exempts in-network and nonpositive posts. Dedup only removes scores, keeps the first post scanned, and kept posts share no ID, media or hash (`kept_disjoint`). A score changed by the critic is at least 0.000001 (`critic_floor`). `critic_balanced` covers the critic's formula before that floor, not the whole function. |
| Viewer context | Account ages from post-2010 IDs, their rounding, and how unknown or future ages read (`age_days_floor`, `future_account_reads_old`). |

### Link to `Ranking.lean`

`value_agrees` proves that, in exact arithmetic with the published weights, `xai-value-model` returns `ForYou.value` for every post in any pool with distinct post IDs. `raw`, `base`, `offset` and `earlier` are matched too. The lift is supplied per post, as in `Ranking.lean`. The statement starts from finished predictions, so debias, which is on by default, comes before it. Demotion, dedup and the critic come after it. `ScoreComposition.lean` closes that gap at the published settings, except for DPP.

## Rounding

`rounding_bound` says the computed additive sum differs from the exact one by at most

    ((1 + u)^36 - 1) × (sum of the sizes of the terms)

for any rounding with relative error at most `u` per operation. For 64-bit floats `u` is 2^-53 and the factor is below 4e-15 (`binary64_factor`). If two exact sums are further apart than their combined bounds, rounding cannot swap them (`rounding_keeps_order`).

Limits of this result:

- It covers the **additive sum only**. The offset, multipliers, multiplicative mode, debias and critic have no proved bound.
- That IEEE arithmetic meets the error rule is assumed. It holds only without overflow or underflow.
- Weights and predictions are taken as exact. Rounding a decimal such as 0.708 to a float is a separate error.
- Scores closer than the bound can tie or swap.

For the full calculation there is test evidence only: over 250 random pools the largest gap between exact and computed scores was 3.6e-14, relative to the larger of 1 and the exact score's size.

## How it is tied to the source

The check requires 21 source files to match their SHA-256 hashes. It compares three record types, 31 term names, 47 default weights and 38 defaults shared by the ranker and home-mixer. It rejects compiler warnings, `sorry`, `native_decide` and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

It then compiles the pinned Rust files, runs X's 9 unit tests for `xai-value-model`, and compares results:

| Part | Cases | Numbers |
|---|---|---|
| [`xai-value-model`](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122/xai-value-model), additive and multiplicative | 1,500 pools | 140,442 |
| The same with NaN, infinities and signed zeros | 700 pools | 65,129 |
| VM ranker [`rank()`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L47): config, context, debias, demotion, dedup, critic | 1,500 requests | 32,901 |
| Home-mixer [local scores](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/value_model.rs) and [reply merging](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/vm_ranker.rs#L241) | 600 requests | 11,760 |
| Viewer context ([`recipient`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/ranking_config.rs#L70)) | 400 viewers | 783 |

Every number has the same bits, except that -0.0 and 0.0 count as equal. Rust leaves the sign of `max(-0.0, 0.0)` unspecified.

To check that the comparison can fail, 16 errors were planted in copies of the model with the proofs removed. 15 were caught: 14 by comparing outputs and 1 by the default-weight check. The other gave the local scorer a session-time weight. It cannot change a score, because the local code always passes `None` for that input. This was a one-off and is not part of the script.

The Rust files are unmodified, but they are built against small stand-ins for crates that are external or missing from the release. The ranker's protobuf types and the feature-switch library are among those missing. Their shape is inferred from how the code uses them.

## Not covered

- **Feature switches.** Rule matching and experiment buckets. Resolved settings are inputs.
- **Debias models.** Training, loading, choice of model, age limits and parsing of the settings text. The learned values are inputs.
- **DPP** diversity ranking, which runs last. Its setting is on by default, but the service must also be started with DPP enabled. The check runs the published path without it, and a stub stands in for its file.
- **Cold-start choice.** Which post gets a lift and which rank is drawn.
- **Service behaviour.** Network calls, timeouts, the cached-critic path, protobuf encoding and metrics.
- **MD5.** The sign used to perturb weights is an input to the model. The test computes it with Python's `hashlib`.
- **NaN in author ordering.** Rust gives no fixed order there, so it is not compared.
- **`debiased_dwell`.** Published in `xai-user-debias` but not called anywhere in the release.
- **Meaning of the Rust code.** No theorem is about the Rust itself. The link is reading plus the tests above.
