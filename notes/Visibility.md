# Visibility filtering, takedowns and policy actions

`Visibility.lean` models the visibility filter that ranking calls: the rules of all 14 levels, how failed lookups change them, how they are combined into one verdict, retweets and quotes, takedowns, limited actions, what the service sends, and what its client gives to Home Mixer. It has 202 theorems in the `Visibility` namespace.

The definitions are transcriptions of the source at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). They are not a proof that the Rust or Scala code behaves this way. Agreement on random cases, or between tables, is evidence and not equivalence, and no visibility obligation in `Inventory/areas.json` is closed. The rule tables are printed from the Rust source by the check script. The rest is written by hand, and the parts in the table below were run against the original Rust. See [What is not covered](#what-is-not-covered).

## Run the check

```sh
python3 -B checks/Visibility.py UPSTREAM_ROOT
```

It needs `lean`, `leanc`, `rustc` and Python 3, and takes about 25 seconds. It checks:

- SHA-256 digests of 63 upstream files.
- That the generated blocks in `Visibility.lean` are what the script derives from the Rust source: every rule, rule list, level, requirement, failure tier, severity, compiled guard and name table.
- That `Visibility.lean` compiles without warnings, and that everything in it uses only `propext`, `Classical.choice` and `Quot.sound`.
- That X's own Rust code and the Lean definitions print the same lines for the same 2,000 random cases. The Rust code is cut out of the source and built with debug assertions on.
- That those cases make each of the 758 listed rules both true and false. Two are exempt: `FILTER_ALL_DROP` is always true, and a quoted-post rule reads a quote that a post context does not have.

| Original code | Compared on |
| --- | ---: |
| `fold_post`, with compiled guards, on each level | 28,000 evaluations |
| The same policies on an author alone | 28,000 evaluations |
| Notification rules by post kind, and for retweet sources | 10,000 evaluations |
| `evaluate_rule`: truth value, default and failed nodes of each listed rule | 1,516,000 conditions |
| `merge_source`, for retweets | 28,000 merges |
| `pass`, for quotes | 28,000 decisions |
| `proto_action`, then the client's `result_to_visibility` | 28,000 verdicts |
| The client's chunking and merging in `filter_tweets`, with failed chunks and missing or foreign IDs | 2,000 batches |
| `LimitedActionsPolicies::resolve`, then `limited_engagements` | 2,000 limits |
| `classify`, for each stake and answer | all 30 |
| `SafetyLevel::parse` and `notification_level`, on the levels that the published code names | all |
| `allows_country`, 12 region or country codes against each pair of letters | 8,112 |

The check would be weak if wrong code passed it. Twelve single changes to the Rust side, such as a severity, a region, a merge comparison or a default, were each caught by these cases. That was a one-off test and is not part of the script.

These crates are not published, so small stand-ins replace them: the Thrift and protobuf types with their numbers, the tokenizer, the string bundle, the feature-switch store, metrics and `ArcSwap`. The comparison says nothing about them.

## What is proved

"Plain level" means a level whose rules only drop, tombstone or blur. That is all of them except `TimelineHomeHydration`, `TimelineHomePromotedHydration` and `DesTweetDetail`. "Ranking levels" are `TimelineHome`, `TimelineHomeRecommendations` and `ImmersiveExpandedRecommendations`. Home Mixer asks for the first two, through `FilterTweets`. That call does not merge a retweet with its source and does not run the quote pass. The retweet and quote rows below describe other calls: `EvaluateTweets` and `FilterSearch` merge, and only `EvaluateTweets` has a quote pass.

| Area | Results | Source |
| --- | --- | --- |
| Conditions | A condition over failed lookups resolves as ordinary logic does over the defaults. If it comes out true or false, no value of the failed inputs would change it. | [`observed.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/rule_spec/observed.rs#L6-L57), [`rule_spec.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/rule_spec.rs#L538-L608) |
| Order | Rules run in a stable order by severity, and that order is unique. Author rules and then post rules, in two phases, equal one pass. | [`engine.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/engine.rs#L66-L100), [`engine.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/engine.rs#L510-L560) |
| Verdict | On a plain level a resolved post is withheld exactly when one of its drops or tombstones applies, so list order affects only the reason. On every level, an applicable drop keeps the post from being shown as ordinary content. | [`engine.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/engine.rs#L310-L435), [`action_kind.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/action_kind.rs#L25-L75) |
| Failures | Recorded defaults are lookups that did fail. Before any retweet merge, an evaluation is partial exactly when a must-have lookup failed. On a plain level, a verdict that rests on no default is the one that successful lookups would have given. | [`action_kind.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/action_kind.rs#L105-L139), [`predicates.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/rule_spec/predicates.rs) |
| Lookups | The table from stake and answer to effect. Only a resolved candidate can be shown. | [`inventory.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/hydration/inventory.rs#L51-L80), [`resolve.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/hydration/store/resolve.rs#L60-L90) |
| Compiled guards | Skipping rules by bit mask never changes the result, for all rules and contexts. | [`compiled.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/rule_spec/compiled.rs#L96-L240), [`compiled.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/rule_spec/compiled.rs#L444-L638) |
| Ranking levels | Recommendations run every home rule and then their own. On the same looked-up facts, whatever home withholds, they withhold, though the reason can differ. A post they show gets the same verdict on home. Two real calls read different lookups and can fail separately, so this does not compare live answers. | [`levels.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/levels.rs) |
| Takedowns | On each ranking level a takedown in the request country withholds the post from everyone but its author, whatever else is known. | [`tweet.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/models/tweet.rs#L105-L165), [`takedown.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/rules/golden_corpus/takedown.rs) |
| Takedown redaction | Redacting is idempotent, never creates a takedown, and leaves the local-laws rule unchanged. A post that already lists its reasons is not fetched again. | [`RedactUnenforcedTakedownsFilter.scala`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/takedowns/gizmoduck/RedactUnenforcedTakedownsFilter.scala#L26-L81), [`TakedownReasonsTransform.scala`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/takedowns/tweet-entity-service/TakedownReasonsTransform.scala) |
| Retweets | When both were evaluated in full, a retweet is withheld exactly when it or its source is. Otherwise it keeps its own verdict and is marked partial, so a missing or deleted source does not withhold it. The merge keeps the defaults of both. | [`retweet.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/post_evaluator/retweet.rs#L124-L210) |
| Quotes | A quoted post is replaced only if the quoting post is shown and its author was read in full and withheld for a listed reason. An author who could not be read changes nothing. | [`quote.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/quote.rs#L129-L200) |
| Limited actions | Each action type is listed once, with the prompt of the first reason that names it. Each reason brings all of its actions. Only the 26 known names are accepted. | [`limited_actions.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/params/limited_actions.rs#L121-L300), [`thrift.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/treatment/thrift.rs#L341-L364) |
| Service output | An unresolved post is sent as a drop. Given the same complete evaluation, `FilterTweets` sends a drop exactly when `EvaluateTweets` sends a filtered state. The two calls can reach different evaluations of a retweet. A missing post is a drop in the first and not found in the second. | [`rpc.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/treatment/rpc.rs#L19-L51), [`thrift.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering/treatment/thrift.rs#L30-L205) |
| Client | Each requested ID gets one entry and no other ID does. An ID reads as an error exactly when every chunk with it failed. A missing result is not evaluated. | [`vf_client.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering-client/vf_client.rs#L312-L370), [`vf_client.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/visibility-filtering-client/vf_client.rs#L587-L630) |

`ranking_end_to_end` joins these. On a ranking level, a post whose request returned is dropped by the caller exactly when it did not resolve, or one of the level's drop rules applies to it. "Applies" is judged on the values present, so a default can cause or prevent a drop. This holds for any batch, including repeated IDs and failures in other chunks, given that each ID has one evaluation whatever batch it is in. The model assumes that. If every chunk with the post failed, the theorem says nothing and Home Mixer keeps the post. The caller's last step is a copy of `should_drop_action` in [`vf_filter.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/vf_filter.rs#L22-L27). The filter stage itself is modelled elsewhere.

## When an answer is missing

These cases look alike but end differently. The last column describes the effect of the post's own answer at this filter. [VisibilityFlow](VisibilityFlow.md) connects both Home Mixer visibility hydrators to the client and filter models. It allows each call to fail independently, including calls with identical inputs. `FilterComposition.visibility_fails_open` and `XFilters.vf_absent_vs_unevaluated` cover the filter in isolation.

| Case | What the client returns | The post |
| --- | --- | --- |
| The post was not found, was deleted, or its existence lookup failed | Drop | Dropped |
| The post resolved, but another lookup failed | Whatever the defaults give, with no sign of the failure | Kept or dropped |
| The service answered but left the ID out | NotEvaluated | Dropped |
| The result has no action | NotEvaluated | Dropped |
| Every chunk with the ID failed | An error | Kept |
| The older Strato client cannot decode the action, or reads NotEvaluated | Allow | Kept |

A default can go either way. If the label lookup fails, label rules do not apply and the post may be allowed. If the follow lookup fails, a protected author's post is dropped even for a follower.

`VFFilter` and the check on ancestors, quotes and reposted originals use the same test, `should_drop_action`, so they agree on every action. They differ on errors:

- An error on an ancestor, quote or original is ignored.
- An error on the post itself discards its whole visibility update. The post is then kept even if its quote or original was answered with a drop.
- For a post in both of the For You hydrator's lists, the in-network answer replaces the other, even if it is an error.

## What the source does that may surprise

Each of these is a theorem or an example about the definitions. They are not claims that the behaviour is a mistake.

- `FilterTweets`, which ranking calls, does not say that an evaluation is partial. If a must-have lookup fails and the defaults leave the post visible, it sends `Allow`. `EvaluateTweets` reports a failure for the same evaluation (`partial_differs`).
- If the conversation-control lookup fails after a stale-tweet limit was already set, the limit is served without the conversation control, the evaluation is complete, and no default is recorded (`hidden_limit`). This is on `TimelineHomeHydration`, not on a ranking level.
- Visibility filtering enforces a DMCA reason or an unspecified reason for country `xy`. When its read gate is on, the user service removes both from accounts as not enforced. An account-level one therefore has an effect only while that gate is off (`copyright_disagreement`).
- The older Strato client allows a post when it cannot decode the action it was sent. The newer client reads a missing action as not evaluated, and the caller drops the post (`unknown_action`).
- When a retweet and its source are both blurred, only one of the two restrictions is served (`merge_takes_one_side`).

## What is not covered

- **Fetching.** Requests to other services, decoding, caches, repeated-key handling, timeouts and concurrency. The model starts from the looked-up values and the set of failed lookups.
- **Configuration.** Feature-switch matching, experiments and dark traffic. Switches and country lists are inputs, and the published defaults are used where the source has them.
- **Text.** The muted-keyword tokenizer is a supplied predicate. Translated copy, links and the string bundle are inputs.
- **Code that was only read.** `resolve`, the step from an unresolved post to an evaluation, `judge_quoted_author`, `filter_tweets_result`, `notification_result`, `search_result`, `decode_exact`, `to_proto_safety_level`, `to_visibility_reason` and `should_drop_action`. The Lean guards are proved equal to the plain loop but never run. The check compares X's compiled loop with the plain one.
- **Chunks with equal contents.** `Visibility.lean` assigns them the same result. [VisibilityFlow.lean](../VisibilityFlow.lean) relaxes this assumption. Its `batch_equals_single` theorem requires successful calls that agree on the facts.
- **Encoding.** Protobuf and Thrift bytes and field numbers. The Thrift result states and the Strato decoder are modelled, but were compared by reading only.
- **Scala.** The takedown filter and transform were compared by reading only. `userTakedownsToReasons` is not published, so it is a parameter, and `transform_legal` assumes that it returns the user's reasons unchanged. The published code does not show whether the read gate is on, and the theorems do not assume it.
- **Quotes.** Whether a post still links to the one it quoted (`is_unquoted`) is an input.
- **Other client calls.** This module checks response lengths for `evaluate_tweets`, search and notifications. [VisibilityFlow](VisibilityFlow.md) also covers chunk planning for `evaluate_tweets`.
- **Reporting.** Rule names in responses, explanations, metrics, and which error an invalid level gives.
- **Labels.** What the labels mean, and the classifiers that set them. A theorem here says what follows from a label, not that the label is right.

Numbers: IDs are natural numbers, not 64-bit integers. Label maps are lists, and the theorems do not depend on their order except where the source does.

Thirteen rules were compared condition by condition but never decided a verdict in these cases, because an earlier rule did: `NoConfirmedEmail`, `NoConfirmedPhone`, `NoNewUsers`, `SearchBlacklistHighRecallTweet`, `CommunityTweetViewerRemoved` and eight `SafeSearch` rules (`NsfwHighRecall`, `NsfwText`, `NsfwVideo`, `NsfwReportedHeuristics`, `GoreAndViolenceTopicHighRecall`, `GoreAndViolence`, `DownrankSpamReply` and `UntrustedUrl`).
