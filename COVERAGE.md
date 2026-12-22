# What the verification covers

[Pipeline.lean](Pipeline.lean) composes a model of one organic ranking path. [Ranking.lean](Ranking.lean) supplies the scoring and list functions. Both target [X’s December 18 release](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). There is no proof of equivalence between the complete implementation and this model.

## A repost can leave the original out

A viewer follows two accounts and has muted the second. The first account writes post 100. The second reposts it as 200. Both candidates are in-network. Assume both reach the relevant filters in the stated order and all intervening checks pass.

| Input | After collapsing reposts | After the mute check |
| --- | --- | --- |
| Original alone | Original | Original |
| Original, then repost | Original | Original |
| Repost, then original | Repost | Empty |

The [repost filter][retweet] groups by original ID. Its [helper][first] keeps the first payload and merges retrieval sources into it. The [social graph check][social] then removes the muted author. Neither filter restores the original. The [stage order][order] and [loop][loop] matter here.

- `firstOnly_subset` and `eligible_subset` show that the filters cannot introduce a missing item.
- `repost_order_matters` checks all three rows.
- `lost_before_scoring` proves the empty output for the last row for **any two sets of model predictions**.

This is an order-dependent loss of an otherwise eligible item. Whether real retrieval supplies that pair and order, how often it does, and whether X intends the behavior remain open. No conclusion about total impressions or accounts in general follows.

## When more slots remove a candidate

The [fair-share filter][fair] divides a pre-scoring budget across groups of candidates. It assigns whole shares first, then gives remaining slots to the largest fractional remainders. Each group keeps its first allocated items.

| Group sizes | Budget | Allocation |
| --- | ---: | --- |
| 6, 6, 2 | 10 | 4, 4, 2 |
| 6, 6, 2 | 11 | 5, 5, 1 |
| 1,200, 1,200, 430 | 2,800 | 1,187, 1,187, 426 |
| 1,200, 1,200, 430 | 2,801 | 1,188, 1,188, 425 |

For 10 slots the fractional remainders are 4/14, 4/14 and 6/14. The third group gets the last slot. For 11 they are 10/14, 10/14 and 8/14. The first two groups take both remaining slots. This is the Alabama paradox, a known tradeoff of the largest-remainder method. It contradicts the expectation that increasing the budget cannot hurt a group. It does not establish a violation of X’s specification.

The [published default][config] is 2,800. The adjacent budget and the pools are hypothetical. The filter has enablement conditions including no cached posts and a scoring sequence. Groups are served types, **not** follower tiers, individual creators or final feed positions.

- `allocation_fits` proves that a sufficient budget leaves all demands intact.
- `extra_slot_loss` and `published_budget_loss` check both pairs.
- `source_monotonicity_fails` uses a witness to disprove a universal claim about the allocation rule.

## What runs from input to output

`organic_contract` quantifies over every list of source lists and every query in the model. Every returned post came from a supplied source and passed the specified checks. Conversation keys are unique. The length is at most both the requested limit and 50. This is a safety property. It cannot establish that a worthy item will be returned, or that the order maximizes engagement.

| Stage | Executed by the model | Boundary |
| --- | --- | --- |
| Retrieval and hydration | Flatten ordered source lists | Source membership, order, metadata and learned predictions supplied. No proof of the neural models or remote services. |
| Early checks | First tweet ID, age, self, reply and repost eligibility | Known network flags, whole seconds and specified default branch. Additional checks are inputs. |
| Duplicate and viewer checks | First original ID, subscription, served IDs and muted author | Candidate fields must be consistent. Merged retrieval metadata and complete social, seen and keyword logic are abstracted. |
| Allocation | Optional served-type grouping, quota allocation, prefix selection | The group key and enabled budget are supplied. Exact natural numbers, no integer overflow. |
| Ranking | Weighted score or cache, supplied lift, author and network factors | Exact rationals with finite inputs. Training, user adjustments, candidate sampling and subsequent rerankers are outside the proof. |
| Selection | Rank, take 50, visibility flag, first per conversation, truncate | No carousel extras, order-changing post-selection work, advertising or final blending. |

## How to reproduce

Run `python3 -B check.py --rust`. The offline pass combines both Lean files and audits the axioms. The Rust checks verify SHA-256 digests before compiling source excerpts. [filter_checks.py](filter_checks.py) extracts the original partition, duplicate, repost, network, social and allocation routines into a temporary harness. Minimal record types, standard maps and explicit default parameters replace service dependencies. It tests the three repost orders, all four allocation rows and selection masks, then compares Lean and Rust on 18,954 small allocation cases. Those cover three demands from 0 through 8 and budgets 0 through 25. This is differential testing, not machine-checked translation.

Full production verification would need a precise behavioral specification, complete source including [omitted components][missing], model artifacts, deployment settings, service contracts, and proofs tying the executable languages and machine arithmetic to the specification. These tests do not supply those missing pieces.

[retweet]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/retweet_deduplication_filter.rs#L8-L18
[first]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/drop_duplicates_filter.rs#L19-L43
[social]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/author_socialgraph_filter.rs#L9-L50
[order]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L479-L504
[loop]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs#L473-L495
[fair]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/fair_share_ranking_filter.rs#L10-L101
[config]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1932-L1944
[missing]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/README.md#whats-not-in-this-repo
