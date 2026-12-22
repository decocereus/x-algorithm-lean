# Labels, reputation and enforcement

`Labels.lean` models the public code that scores accounts, labels accounts and posts, and decides on enforcement. Visibility filtering and ranking are outside it. It has 149 theorems in the `Labels` namespace.

The definitions are transcriptions made by reading the source at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). They are not a proof that the Scala, Strato, Java, Rust or Python code behaves this way. Ten of the routines were also run against the original code on random inputs. Most of the files in these directories are not modelled at all. See [What is not covered](#what-is-not-covered).

## Run the check

```sh
python3 -B checks/Labels.py UPSTREAM_ROOT
```

It needs `lean`, `rustc` and Python 3, and takes about 11 seconds. It checks:

- SHA-256 digests of 54 upstream files, and that 76 cited line ranges contain the code they are cited for.
- The published constants used in theorems.
- That `Labels.lean` compiles without warnings and uses only `propext`, `Classical.choice` and `Quot.sound`.
- That the Lean definitions and the original code agree on the inputs below.

| Original routine | Cases |
| --- | ---: |
| BDSM `_decide_hard_enforcement` | 6,000 |
| BDSM `labels_to_vectors` | 500 |
| Grox `AdaptiveMinFav.threshold`, when it changes | 1,381 |
| Grox `CircuitBreaker`, one half-open trial | 1,500 |
| Grox `CoordinatedSpamScorer`, from parsed indexes to final posts | 4,000 |
| Adult-content `get_interval` | 1,500 |
| Enforcement `window_usage` and `rolling` | 1,500 |
| Ledger `budget` | 1,500 |
| Enforcement `is_duplicate` and `fences_write` | 1,500 |
| Enforcement `drop_carried` | 1,500 |

The functions are cut from the source unmodified. Clocks, stores, metrics, logging and the decoder for a displaced hold entry are stand-ins. In the adaptive-threshold cases, Python computes the scaled value and Lean checks the step and clamp. For BDSM, scores are hundredths, so the float comparisons match the rational ones.

Everything else in this file was compared with the source by reading only.

## What is proved

| Area | Results | Source |
| --- | --- | --- |
| Reputation, one PageRank step | Total mass after a step is 1 if all teleport weight is on graph nodes. Otherwise the shortfall is given exactly. Mass stays nonnegative. The graph as the source builds it meets the conditions, apart from the teleport weight. | [UserCredV2App.scala:287-390](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L287-L390) |
| Reputation, iteration | The loop stops within the iteration limit. Normalising a positive total gives 1. | [UserCredV2App.scala:246-285](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2App.scala#L246-L285) |
| Reputation, score and release gate | Scores are in 0 to 100 and rise with mass, given a monotone log. Without `skipGate`, publishing requires total mass inside the bounds. | [UserCredV2.scala:9-20](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/UserCredV2.scala#L9-L20), [SnapshotSafeguard.scala:44-89](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/user-cred-v2/SnapshotSafeguard.scala#L44-L89) |
| Post labels to account labels | A match needs the configured number of posts inside the window. Each output label comes from an enabled, matched, non-excluded rule. Output labels are distinct. At most 40 posts are read. | [postToUserLabelRules.strato:119-319](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/safety-label-user-agg/postToUserLabelRules.strato#L119-L319) |
| Enforcement ledger | A lookup returns only active, uncleared holds for the requested accounts. Active suspend holds are returned whatever labels were asked for. The time budget is bounded. | [sql.rs:3-7](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-ledger-service/src/sql.rs#L3-L7), [api.rs:81-86](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-ledger-service/src/api.rs#L81-L86) |
| Enforcement decision | An action needs every pre-check to pass and a matching rule. Errors never act. The first matching rule wins. | [rules.rs:308-390](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/rules.rs#L308-L390) |
| Duplicate and fencing rules | A stronger action is not a duplicate of a weaker one. A weaker write cannot replace a stronger recorded outcome. | [dedup_cache.rs:18-109](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/dedup_cache.rs#L18-L109) |
| Rate window | Use equals the rise since the oldest bucket and does not fall as the counter grows. | [sliding_window.rs:52-60](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/sliding_window.rs#L52-L60) |
| Overturn holds | Shadow mode never changes an action. A label is withheld only if the lookup returned a hold for it. Lookup errors follow the configured choice. The breaker opens at its threshold, and results from an older generation are ignored. | [overturn_hold.rs:929-946](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/overturn_hold.rs#L929-L946), [overturn_hold.rs:1316-1430](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/overturn_hold.rs#L1316-L1430), [overturn_hold.rs:1595-1840](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/overturn_hold.rs#L1595-L1840) |
| Action levels | A row acts only if all eight listed conditions hold. | [levels.rs:202-320](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/action_control/levels.rs#L202-L320) |
| Labels already on a post | A label is skipped only if the existing one lasts at least as long. Other actions are untouched. | [post_labels.rs:106-140](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-enforcement-service/service-lib/src/post_labels.rs#L106-L140) |
| BDSM decision | Enforcement needs the minimum action count. An account is never both enforced and skipped. The later review lanes do not run after enforcement or a cusp match. | [score_results_sink_focal.py:821-1127](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/bdsm/runtime/score_results_sink_focal.py#L821-L1127) |
| Agatha training labels | Smoothed rates are in 0 to 1, never fall as interactions grow and never rise as favourites grow. Negative and positive classes are disjoint. A rank gets at most one label. | [LabelUtil.scala:25-61](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/agatha/scalding/labels/LabelUtil.scala#L25-L61), [RateBasedLabels.scala:44-56](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/agatha/scalding/labels/rate_based_labels/RateBasedLabels.scala#L44-L56), [FeaturesToLabels.scala:32-41](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/agatha/scalding/util/FeaturesToLabels.scala#L32-L41) |
| Adult-content calibration | An interval exists only with a threshold on each side. Precision and recall are in 0 to 1. | [calibration.py:29-58](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/adult-content/calibration.py#L29-L58) |
| Takedowns | Redaction is idempotent and keeps country-specific legal takedowns. | [RedactUnenforcedTakedownsFilter.scala:26-81](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/takedowns/gizmoduck/RedactUnenforcedTakedownsFilter.scala#L26-L81) |
| Account reports | Listed post IDs come from the input and respect the limit. The share rule never hides takedown posts. Percentages round down. | [underTheHoodReport.User.strato:252-264](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/under-the-hood/strato/columns/underTheHoodReport.User.strato#L252-L264), [underTheHoodReport.User.strato:340-367](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/under-the-hood/strato/columns/underTheHoodReport.User.strato#L340-L367) |
| BotMaker evaluation | Batched `Or` gives the same answer as sequential `Or`, leaving out cancellation. Actions run only after a true condition. | [BatchedOr.java](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker/src/java/com/twitter/botmaker/function/logic/BatchedOr.java), [RuleEvaluator.scala:94-214](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker/src/scala/com/twitter/botmaker/rule/RuleEvaluator.scala#L94-L214) |
| Six Scarecrow rules and features | Follower count matters only when there is no reputation signal. Missing scores do not fire a rule. Recently cleared, badge-holding and skip-listed accounts are not labelled directly. | [IsHighPageRankUser.df](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/derived-feature/IsHighPageRankUser.df), [ApplyNsfwUserLabelOrCreateReport.df](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/botmaker-rules/scarecrow/derived-feature/ApplyNsfwUserLabelOrCreateReport.df) |
| Grox replies | The two reply classifiers split eligible replies without overlap. A surviving coordinated-spam result has at least two posts, all replies in the thread. A stored score never rises. | [classifier_coordinated_spam.py:43-171](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/grox/flows/reply_spam/classifier_coordinated_spam.py#L43-L171), [task_write.py:114-148](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/grox/flows/reply_spam/task_write.py#L114-L148) |
| Grox control flow | Cross-validation can clear a flag but not add one. A task after a skipped one does not run. The adaptive threshold stays between its floor and cap. | [plan.py:86-108](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/grox/core/plans/plan.py#L86-L108), [adaptive_min_fav.py:54-63](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/grox/flows/mm_emb/adaptive_min_fav.py#L54-L63) |
| Media proxy | For the NSFW and violence models, a translated category is always one the model supports. | [ModelDescriptor.scala:29-46](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/media-model-proxy/src/main/scala/com/twitter/media_understanding/model_proxy/model_descriptors/ModelDescriptor.scala#L29-L46) |
| SimClusters arithmetic | The merge loops compute the true sparse dot product and sum. For positive scores, the fuzzy Jaccard numerator is between 0 and the denominator. The top-K merge treats each key symmetrically, and its size is bounded when both sides are nonempty. | [CosineSimilarityUtil.scala:137-161](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/simclusters/simclusters_v2/common/CosineSimilarityUtil.scala#L137-L161), [SimClustersEmbedding.scala:180-223](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/simclusters/simclusters_v2/common/SimClustersEmbedding.scala#L180-L223), [Monoids.scala:340-406](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/simclusters/simclusters_v2/summingbird/common/Monoids.scala#L340-L406) |

## Edge cases found

These follow from the transcribed code. None is evidence of what happens in production, where configuration and data are unknown.

- **Reputation can lose mass.** Engagement weight is not limited to accounts in the graph. Weight on any other account is dropped, so the total falls below 1 (`step_leaks`). The release gate checks the total, so a loss that takes it out of bounds is stopped unless the gate is skipped (`leak_is_gated`).
- **One published account rule can never match.** The default `possibly_nsfw_account` rule reads 10 posts and needs 11. The numeric limits accept it because they check the two values separately (`published_default_inert`). [`AccountRules.lean`](AccountRules.md) covers full validation. The live rules come from a feature switch that is not published.
- **One invalid account rule turns off all of them** (`one_invalid_rule_disables_all`). This is an explicit all-or-nothing check.
- **An Agatha cutoff can select nobody.** The cutoff is rounded and then compared with unrounded scores. Ten users at 0.123456 give a cutoff of 0.12346, which none of them reaches (`rounding_can_empty_the_cutoff`).
- **Repeated positive training rows are kept** (`positive_multiplicity`).
- **Calibration has no interval at its ends.** `get_interval` fails for a score at or below the lowest threshold, or at or above the highest (`interval_needs_both_sides`).
- **The published BDSM policy does nothing.** Its thresholds are placeholders of 9.99 and its minimum action count is 999,999 (`released_policy_is_inert`). The real values are not published.
- **The BDSM reply branch does not use the account-age check** that covers the other branches (`reply_branch_ignores_age`).
- **Late results can end a Grox breaker trial.** Calls started before the breaker opened still count toward a later trial (`late_completions_decide_trial`). The enforcement service avoids this with a generation number (`stale_result_ignored`).
- **The SimClusters "zero" embedding can win a merge.** Adding zero on the right drops a record whose timestamp is missing or 0 (`stored_right_identity_fails`).
- **SimClusters skips its top-K limit** when one side of a merge is empty (`empty_side_skips_limit`).

## Limits of the models

- Doubles are exact rationals and 64-bit integers are unbounded. Rounding, overflow and NaN are not covered, except the explicit five-decimal rounding in Agatha.
- The reputation log is any monotone function. Its numeric values are not computed.
- Scalding joins, sums and sorts are list operations. Strato evaluation, Rust async code, Scala futures and Python's event loop are not modelled.
- Model scores, prompts, store contents, clocks, feature switches and account facts are inputs. Nothing here says a label is accurate or fair.
- The account-rule validator omits some checks, such as known label names and age limits. Those only reject more rules.
- The account-rule model gives each post, and the triggering event, one "recent" flag. The source applies each condition's and each rule's own age limit. The model therefore covers only configurations where those limits agree on every post. It also leaves out the fetch limit. [`AccountRules.lean`](AccountRules.md) has neither restriction.
- The overturn-hold breaker model leaves out backoff and the single trial slot.

## What is not covered

Counts are files the check reads out of all files in the directory. A file that is read is usually modelled only in part.

| Directory | Read | Not modelled |
| --- | ---: | --- |
| `user-cred-v2/` | 4 of 9 | Input readers, linked-account edge filter, previous-mass join, snapshot writes, log values. |
| `safety-label-user-agg/` | 1 of 3 | Separate age limits, full validation, configuration parsing, event trigger and column wiring, label expiry writes. [`AccountRules.lean`](AccountRules.md) covers the first three. |
| `abuse-ledger-service/` | 4 of 12 | Postgres pool, retries, request parsing, server. |
| `abuse-enforcement-service/` | 7 of 70 | The binomial confidence test, YAML rule files, CEL evaluation, dedup store protocol, action clients, rollout writes, backfill, server. |
| `takedowns/` | 1 of 4 | `TakedownReasonsTransform` and the read filters. |
| `bdsm/` | 4 of 46 | The network, features, loss, training, GPU scorer and most of the sink outside the decision lanes. |
| `agatha/` | 5 of 90 | Pointwise mutual information, feature hub, prediction jobs, data loaders and active-user selection. |
| `adult-content/` | 1 of 8 | Isotonic regression, training and dataset code. |
| `pnsfwmedia/` | 0 of 1 | The whole model. |
| `clip/` | 0 of 20 | The whole model and its data pipeline. |
| `media-model-proxy/` | 3 of 98 | Model clients, routing, feature stores, quotas and server. |
| `under-the-hood/` | 3 of 43 | Daily and monthly jobs, label naming, takedown label rows, publishing and most report text. |
| `botmaker/` | 4 of 492 | Parser, compiler, caches, rate limits, loaders, stores and almost all built-in functions. |
| `botmaker-rules/` | 7 of 73 | The remaining rules and derived features, including the other media, duplicate-text and pinned-post rules. |
| `grox/` | 7 of 209 | Prompts, language-model calls, the policy and post-safety flows, embeddings, media handling, queues and most tasks. |
| `simclusters/` | 3 of 232 | Community detection, interest and producer embeddings, offline jobs, nearest-neighbour serving, time decay, cosine norms and Twhin code. |

`scarecrow/` holds service wiring and store clients. None of it is modelled.
