# What the verification covers

**This is not a verification of the whole algorithm.** It covers selected parts of [X's December 18 release](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). Nothing proves that the complete published code equals these models, or that X runs this code with these settings.

[`VerifyAll.py`](VerifyAll.py) prints the current counts. [VERIFICATION.md](VERIFICATION.md) defines the evidence levels. The files in [Inventory/claims/](Inventory/claims) give the exact functions, theorems and gaps for each claim. A module with no file there adds no registered coverage.

## What the counterexamples show

The [review of 20 proposed guarantees](notes/Counterexamples.md) found 12 direct contradictions and four that depend on the interpretation. Three other examples require additional conditions and one remains unresolved. These are claims this project set out to test. A counterexample alone does not establish a production bug.

## Where to look

**Model** means a definition written by hand from the source. **Tested** means that parts of the model were also compared with the original code on finite inputs. **Parsed** means that theorems are about the exact upstream text, under a hand-written meaning of the language.

### One request

| Subject | Module | Evidence | Notes |
| --- | --- | --- | --- |
| Request in, response out | [Entry](Entry.lean) | Model, tested | [Entry](notes/Entry.md) |
| Order of calls, cutoff, finalization and dispatch | [StageRunner](StageRunner.lean), [StageProof/](StageProof) | Parsed, tested | [Runner contracts and limits](notes/StageRunner.md) |
| Adding data to candidates, including missing and misordered answers | [Hydration](Hydration.lean), [HydrationProof/](HydrationProof) | Parsed, tested | [Length, identity and order](notes/Hydration.md) |
| Which components run at published defaults | [Activation](Activation.lean) | Parsed, tested | [Verification](VERIFICATION.md#what-runs-in-order) |
| Finding candidates | [Retrieval](Retrieval.lean), [RetrievalSearch](RetrievalSearch.lean), [Thunder](Thunder.lean) | Model, tested | [Retrieval](notes/Retrieval.md), [search](notes/RetrievalSearch.md), [Thunder](notes/Thunder.md) |
| Filters and what happens between them | [Filters](Filters.lean), [FilterComposition](FilterComposition.lean) | Model, tested | [Filters](notes/Filters.md), [composition](notes/FilterComposition.md) |
| Predictions and the ranking server | [Phoenix](Phoenix.lean), [Serving](Serving.lean) | Model, tested | [Phoenix](notes/Phoenix.md), [serving](notes/Serving.md) |
| Value scores | [Scoring](Scoring.lean), [ScoreComposition](ScoreComposition.lean) | Model, tested | [Scoring](notes/Scoring.md), [composition](notes/ScoreComposition.md) |
| DPP, dedup, debias and cold start | [Reranking](Reranking.lean) | Model, tested | [Reranking](notes/Reranking.md) |
| Visibility | [Visibility](Visibility.lean), [VisibilityFlow](VisibilityFlow.lean) | Model, tested | [Rules](notes/Visibility.md), [flow](notes/VisibilityFlow.md) |
| Home and recommendation rules on the same facts | [TimelineRules](TimelineRules.lean), [TimelineProof/](TimelineProof) | Parsed rules, modeled engine, tested | [Visibility levels and their limits](notes/TimelineRules.md) |
| Selection, ads and feed modules | [Delivery](Delivery.lean) | Model, tested | [Delivery](notes/Delivery.md) |
| The parts above in one For You request | [RequestFlow](RequestFlow.lean), [FeedComposition](FeedComposition.lean) | Model, joins tested | [Request](notes/RequestFlow.md), [feed](notes/FeedComposition.md) |
| Cache and served history across requests | [SideEffects](SideEffects.lean) | Model, tested | [Two requests](notes/SideEffects.md) |

### Source text and arithmetic

| Subject | Module | Evidence | Notes |
| --- | --- | --- | --- |
| Rust filters and value scoring | [Bridge/](Bridge), [SourceBridge](SourceBridge.lean) | Parsed | [Bridge](Bridge/README.md), [audit](notes/SemanticsAudit.md) |
| Python scoring, calibration and CLIP functions | [PythonBridge](PythonBridge.lean), [PythonSource/](PythonSource) | Parsed, tested | [Python](notes/PythonBridge.md) |
| SimClusters in Scala | [SimClusters](SimClusters.lean), [ScalaSource/](ScalaSource) | Parsed | [SimClusters](notes/SimClusters.md) |
| Floats against exact numbers | [Numerics](Numerics.lean), [ScoreBounds](ScoreBounds.lean) | Model, tested | [Numerics](notes/Numerics.md), [bounds](notes/ScoreBounds.md) |
| The parsed Rust scorer on `f64` | [MachineBridge](MachineBridge.lean) | Parsed, tested | [Floating-point bounds and assumptions](notes/MachineBridge.md) |
| Ranker inputs, session average and value scores | [ScoringInputs](ScoringInputs.lean), [ScoringInputProof/](ScoringInputProof) | Parsed, tested | [Conditions for preserving score order](notes/ScoringInputs.md) |
| Selector sorting, input order on ties and NaN cases | [SelectorOrder](SelectorOrder.lean), [SelectorProof/](SelectorProof) | Parsed, tested | [Sorting assumptions and counterexamples](notes/SelectorOrder.md) |
| Top 50 and extra carousel videos | [TopKSelection](TopKSelection.lean), [TopKProof/](TopKProof) | Parsed, tested | [Selection and accounting](notes/TopKSelection.md) |

### Outside the request

| Subject | Module | Evidence | Notes |
| --- | --- | --- | --- |
| Account and post labels, enforcement | [Labels](Labels.lean) | Model, partly tested | [Labels](notes/Labels.md) |
| Post labels that become account labels | [AccountRules](AccountRules.lean), [AccountEvents](AccountEvents.lean) | Parsed | [Rules](notes/AccountRules.md), [events](notes/AccountEvents.md) |
| Media models | [MediaModels](MediaModels.lean) | Model, partly tested | [Media](notes/MediaModels.md) |
| Training | [Training](Training.lean) | Model, tested | [Training](notes/Training.md) |

The table describes how each module works. The [source evidence review](notes/SourceEvidence.md) explains which Python and Scala functions have proofs tied to their parsed text and why the account-label claims remain at model level.

## Limits

### Server flags

A switch that defaults to true does not mean that a ranker stage runs. The server also needs the matching startup flags, and [the published defaults leave them off](VERIFICATION.md#ranker-startup).

| Startup flags | What orders the posts |
| --- | --- |
| None | Home Mixer's local score and cold start. The ranker returns the scores it was sent. |
| DPP only | DPP reorders those local scores with its startup values. |
| Config sync | The ranker computes its own value model. Dedup is on by default. Debias also needs its file, and DPP its own flag. |

The local score has no author or network factor and leaves out the video-time, profile-visit and session-time terms. X's launch command and live switch values are not published.

### What a failed data lookup means

A hydrator adds information to a list of posts. [The hydration review](notes/Hydration.md) found that all 33 published candidate hydrators preserve post IDs and positions in the model. The interface alone permits implementations that change them, even after an error or an incomplete result.

A plain hydrator ignores a response of the wrong length. If the length is correct but one entry is an error, other posts can still receive updates. The trace can therefore report a failure even when some updates succeeded. The framework does not guarantee that a service sends its answers in the right order.

### Eligibility

"Every returned post passed the enabled filters" is narrower than it sounds.

- It covers filters that are on for that request, and the data they had. A block or mute list that fails to load removes nobody.
- A visibility failure can keep a post or drop it, depending on what failed. See [the cases](notes/Visibility.md#when-an-answer-is-missing).
- Passing early filters does not secure a place. The top-50 cut, visibility, conversation dedup and the 35-post cut follow.
- A post named by a push request skips the organic filters. It can also repeat as a carousel video, so "no repeats" holds for organic posts, not for the whole response.
- The rule about posts beside ads covers organic posts and four of the blenders, including the published default. It does not cover an ad beside a pushed post or a carousel.

### Positions

`RequestFlow.Connected` keeps the position numbers that the blender wrote. X's served-post filter can move or drop items, and it then writes new numbers. That filter is off by default.

`positions_do_not_connect` in [FeedComposition](FeedComposition.lean) gives an output that `Connected` excludes. `composed_connected` proves that positions are the only difference. Use `Composed` for a claim about positions. The timeline does not read them and is unaffected (`timeline_connected`).

These numbers are an item's place in one response. They are not a measure of reach.

### Everything else

- **Translation.** The language interpreters are trusted. The [Rust audit](notes/SemanticsAudit.md) found incorrect results for small programs outside the embedded X code. After repairs, those cases agree with the compiler or the interpreter declines to give a value. These tests cannot establish correctness for every accepted program.
- **Numbers.** Theorems about exact fractions do not cover rounding, overflow or NaN unless they say so.
- **Unpublished parts.** Trained weights, live data, remote services and [some source files][missing] are inputs or assumptions.
- **Behaviour.** No theorem says how often a case happens, whether X intended it or what readers will do.

## The original findings

[Pipeline.lean](Pipeline.lean) composes a small model of one organic ranking path. [Ranking.lean](Ranking.lean) supplies its scoring and list functions. The rest of this page describes those two files, with notes where later modules say more.

### A repost can leave the original out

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

This is an order-dependent loss of an item that these filters would otherwise keep. Whether real retrieval supplies that pair and order, how often it does, and whether X intends the behavior remain open. No conclusion about total impressions or accounts in general follows.

**Later work.** [FilterComposition](notes/FilterComposition.md) proves the loss for the post list shared by For You, Ranked Following and Scored Posts, whatever the scores and service answers (`muted_repost_lost_everywhere`). It needs a repost that is not known to be out of network. The Following feed keeps the original. If the original comes first it can still be dropped later, for example by visibility. A pushed copy is outside this result.

### When more slots remove a candidate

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

**Later work.** [Filters](notes/Filters.md) models the whole filter and proves the same example (`extra_slot_can_hurt`). It also proves that the allocation uses the full budget or all demand, whichever is smaller (`shares_sum`).

### What the original model runs

`organic_contract` quantifies over every list of source lists and every query in the model. Every returned post came from a supplied source and passed the specified checks. Conversation keys are unique. The length is at most both the requested limit and 50. This is a safety property. It cannot establish that a worthy item will be returned, or that the order maximizes engagement.

| Stage | Executed by the model | Boundary |
| --- | --- | --- |
| Retrieval and hydration | Flatten ordered source lists | Source membership, order, metadata and learned predictions supplied. No proof of the neural models or remote services. |
| Early checks | First tweet ID, age, self, reply and repost eligibility | Known network flags, whole seconds and specified default branch. Additional checks are inputs. |
| Duplicate and viewer checks | First original ID, subscription, served IDs and muted author | Candidate fields must be consistent. Merged retrieval metadata and complete social, seen and keyword logic are abstracted. |
| Allocation | Optional served-type grouping, quota allocation, prefix selection | The group key and enabled budget are supplied. Exact natural numbers, no integer overflow. |
| Ranking | Weighted score or cache, supplied lift, author and network factors | Exact rationals with finite inputs. Training, user adjustments, candidate sampling and subsequent rerankers are outside the proof. |
| Selection | Rank, take 50, visibility flag, first per conversation, truncate | No carousel extras, order-changing post-selection work, advertising or final blending. |

**Later work.** The limit of 50 is the cut before visibility. The published pipeline then keeps at most 35 organic posts. [FilterComposition](notes/FilterComposition.md), [RequestFlow](notes/RequestFlow.md) and [FeedComposition](notes/FeedComposition.md) model the wired path in more detail and are the ones to use for claims about it.

## How to reproduce

Run `python3 -B VerifyAll.py` for everything. It needs the tools listed in the [README](README.md#how-to-check-this-work).

For the original findings only, run `python3 -B check.py --rust`. The offline pass combines both Lean files and audits the axioms. The Rust checks verify SHA-256 digests before compiling source excerpts. [filter_checks.py](filter_checks.py) extracts the original partition, duplicate, repost, network, social and allocation routines into a temporary harness. Minimal record types, standard maps and explicit default parameters replace service dependencies. It tests the three repost orders, all four allocation rows and selection masks, then compares Lean and Rust on 18,954 small allocation cases. Those cover three demands from 0 through 8 and budgets 0 through 25. This is differential testing, not machine-checked translation.

Full production verification would need a precise behavioral specification, complete source including [omitted components][missing], model artifacts, deployment settings, service contracts, and proofs tying the executable languages and machine arithmetic to the specification. These tests do not supply those missing pieces.

[retweet]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/retweet_deduplication_filter.rs#L8-L18
[first]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/drop_duplicates_filter.rs#L19-L43
[social]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/author_socialgraph_filter.rs#L9-L50
[order]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L479-L504
[loop]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs#L473-L495
[fair]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/fair_share_ranking_filter.rs#L10-L101
[config]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1932-L1943
[missing]: https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/README.md#whats-not-in-this-repo
