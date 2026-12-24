# What the verification covers

**This is not a verification of the whole algorithm.** It covers selected parts of [X's December 18 release](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). Nothing proves that the complete published code equals these models, or that X runs this code with these settings.

[`VerifyAll.py`](VerifyAll.py) prints the current counts. [VERIFICATION.md](VERIFICATION.md) defines the evidence levels. The files in [Inventory/claims/](Inventory/claims) give the exact functions, theorems and gaps for each claim. A module with no file there adds no registered coverage.

The [integrated Linux run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51481821409) for [`2be94101`](https://github.com/decocereus/x-algorithm-lean/commit/2be94101c7388802818f4b156d309ed038c23bda) passed all 845 Lean modules and 76 comparisons. Lean checked 12,221 written public theorems, including examples and supporting lemmas. Of 84 verification targets, 8 were closed and 76 remained open. Of 2,166 code files in the pinned X release, 1,751 had no registered evidence.

Those counts are from that run and have not been updated. A later review closed a ninth target, [author cold start](notes/ColdStartTrace.md#the-review), after a [targeted run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51517851740) of 96 modules and two comparisons with Rust. That was not an integrated run. Agents reviewed the target, and no person has.

## Independently reviewed guarantees

These are individual claims about the pinned release under the assumptions in each review. The checker reports them separately from the number of Lean theorems.

| Claim | What the proof establishes | Limit |
| --- | --- | --- |
| [Request to first pipeline](notes/HandlerQueries.md#why-entry-1-is-closed) | For all twelve handlers, the proof identifies the first pipeline and its query, or explains why no pipeline runs. It covers the profile timeout, fallback and changes made after query construction. | The default profile is an input. Sources can pass a modified query to another pipeline. The first handoff alone does not determine which posts appear. |
| [Pipeline construction](notes/PipelineWiring.md#which-condition-on-which-query) | The six pipelines use the published order and evaluate each component's condition on the query at that stage. | The proof takes external decisions and component behavior as inputs. For components that share state it describes the stages that run, without predicting the final response. |
| [Stage order](notes/RunnerComposition.md#obligation-framework-1) | A completed request runs the stages in order, including hydration, source collection, selection and the final cut. | A cancelled task can leave its update out. The order alone does not determine the response. |
| [Sorting](notes/SelectorOrder.md#obligation-framework-3) | Both sorting branches preserve the relative input order of equal scores. | The descending-order guarantee requires scores without NaN. |
| [Visibility routing](notes/TimelineRules.md#obligations) | The For You hydrator sends IDs to the appropriate visibility levels. When both reply for an ID, the home entry wins. | The result assumes the calls finish. It does not establish that the service made the right decision. |
| [Visibility decisions](notes/VisibilityGuards.md#obligations) | For a loaded post with the same facts and lookup failures, Recommendations withholds every post that Home withholds. The reverse can fail. | Separate calls can see different facts. The proof excludes repost merging and separate checks on quoted posts. [Startup checks](GuardProof/Registration.lean) are transcribed by hand. |
| [Cached or fresh retrieval](notes/RetrievalRoutes.md#the-review) | A request cannot start both cached and fresh post sources in the inner Phoenix pipeline. | This says nothing about cache freshness or the separate sources of ads, prompts and pushed posts. |
| [Author cold start](notes/ColdStartTrace.md#the-review) | One scoring call lifts at most one post. That post passes every gate, with the age that the code read for its own place in the list. The recorded rank is the number drawn at the start of the call. | The rank says which score to aim at. It is not the final place, and [two examples](notes/ColdStartTrace.md#the-review) refute that reading. The lift may leave the score unchanged. The proof assumes [typed switches, a draw inside its range and one score per post](notes/ColdStartTrace.md#assumptions). |
| [Ranking replies and fallback](notes/RankerOutcome.md#the-review) | When the VMRanker scoring step returns, every candidate retains its ID and input position. A missing row leaves that candidate's local score in place. If every ranking call returns an error, all candidates keep their local scores. | This covers a returned error, including a client timeout reported as an error. A panic or a call that never answers may leave no result. Later stages can change the order or drop posts. |

## What the counterexamples show

The [review of 20 proposed guarantees](notes/Counterexamples.md) found 12 direct contradictions and four that depend on the interpretation. Three other examples require additional conditions and one remains unresolved. These are claims this project set out to test. A counterexample alone does not establish a production bug.

## Where to look

**Model** means a definition written by hand from the source. **Tested** means that parts of the model were also compared with the original code on finite inputs. **Parsed** means that theorems are about the exact upstream text, under a hand-written meaning of the language.

### One request

| Subject | Module | Evidence | Notes |
| --- | --- | --- | --- |
| Request in, response out | [Entry](Entry.lean) | Model, tested | [Entry](notes/Entry.md) |
| Four For You request handlers, query construction and the response around the pipeline runner | [ServerPath](ServerPath.lean), [ServerProof/](ServerProof) | Parsed and tested with service responses and pipeline components supplied as inputs | [Server proof and assumptions](notes/ServerPath.md) |
| The query each of the twelve Home Mixer handlers sends to its first pipeline | [HandlerQueries](HandlerQueries.lean), [HandlerProof/](HandlerProof) | Parsed and tested with a stand-in at the pipeline call | [Fields changed by each handler](notes/HandlerQueries.md#what-happens-to-a-query) |
| How For You calls Phoenix and collects its posts and optional video carousel | [ForYouPath](ForYouPath.lean), [PathProof/](PathProof) | Parsed and tested with component behavior, conversions and shared data supplied as inputs | [Nested pipelines and remaining assumptions](notes/ForYouPath.md) |
| How ranked candidates become posts and timeline entries | [TimelineOutput](TimelineOutput.lean), [OutputProof/](OutputProof) | Parsed and tested up to the input of the timeline encoder | [Order, identity and rounding](notes/TimelineOutput.md) |
| How the in-network setting reaches Phoenix retrieval | [NetworkFlag](NetworkFlag.lean), [NetworkProof/](NetworkProof) | Parsed query updates, tested with supplied source responses | [Profile fallback, caching and retrieval](notes/NetworkFlag.md) |
| Which query fields change when a lookup succeeds or fails | [QueryFields](QueryFields.lean), [FieldProof/](FieldProof) | Parsed field assignments and tests against Rust. Most lookup results are inputs to Lean. | [Field ownership and failures](notes/QueryFields.md) |
| How served history affects repeat posts, reposts and replies | [ServedHistory](ServedHistory.lean), [HistoryProof/](HistoryProof) | Parsed history helpers and filter, tested with supplied histories | [History window, ID limit and exceptions](notes/ServedHistory.md) |
| How Following calls the reverse chronological pipeline and builds pagination data | [FollowingPath](FollowingPath.lean), [FollowingProof/](FollowingProof) | Parsed and tested with supplied component behavior up to the timeline builder | [Order, scores and page boundaries](notes/FollowingPath.md) |
| How Phoenix collects reply authors for selected posts | [ReplyContext](ReplyContext.lean), [ReplyProof/](ReplyProof) | Parsed and tested with supplied replies | [Account selection and shared data](notes/ReplyContext.md) |
| How reply author IDs reach For You timeline entries | [SharedTimeline](SharedTimeline.lean), [SharedTimelineProof/](SharedTimelineProof) | Tested with the published reply and timeline code, assuming both components use the same reply data | [Reply IDs in the timeline](notes/SharedTimeline.md) |
| How the three outer For You filters handle ads, notification posts and position changes | [OuterFilters](OuterFilters.lean), [OuterFilterProof/](OuterFilterProof) | Parsed and tested with sources and selector supplied as inputs | [Outer filter rules and limits](notes/OuterFilters.md) |
| Which For You sources can supply ordinary posts | [OuterSources](OuterSources.lean), [OuterSourceProof/](OuterSourceProof) | Parsed and tested with supplied client replies | [The seven other sources](notes/OuterSources.md) |
| How the For You selector combines ranked posts, ads and modules | [BlenderPath](BlenderPath.lean), [BlenderProof/](BlenderProof) | Parsed and tested with inputs for ad load, frame placement and switches | [Ad placement and ordering](notes/BlenderPath.md) |
| How many posts ads displace under `slot_spread` | [SlotSpread](SlotSpread.lean), [SlotProof/](SlotProof) | Conditional proof for ordinary timelines under the stated spacing and ad-load settings | [Post counts and spacing](notes/SlotSpread.md) |
| How the declared ad settings and the last feed cut affect the count | [AdLoadPath](AdLoadPath.lean), [LoadProof/](LoadProof) | Parsed ad settings and conditional counts with supplied service responses | [Where the feed loses posts](notes/AdLoadPath.md) |
| How the For You sources, filters and selector work together | [OuterComposition](OuterComposition.lean), [OuterCompositionProof/](OuterCompositionProof) | Joined under explicit assumptions about which code the runner invokes. The Rust comparison covers the source results through the final cut. | [Combined request and response](notes/OuterComposition.md) |
| Where the 35-post and 48-item limits apply | [FeedLimit](FeedLimit.lean), [FeedLimitProof/](FeedLimitProof) | Conditional bounds and examples with supplied service replies | [Pipeline and server limits](notes/FeedLimit.md) |
| Where a notification item in the feed comes from | [PushOrigin](PushOrigin.lean), [PushProof/](PushProof) | Parsed selector with assumptions about external helpers and the server's calls | [Notification lookup and selection](notes/PushOrigin.md) |
| Order of calls, cutoff, finalization and dispatch | [StageRunner](StageRunner.lean), [StageProof/](StageProof) | Parsed, tested | [Runner contracts and limits](notes/StageRunner.md) |
| Adding data to candidates, including missing and misordered answers | [Hydration](Hydration.lean), [HydrationProof/](HydrationProof) | Parsed, tested | [Length, identity and order](notes/Hydration.md) |
| How missing data affects filters | [FilterMissing](FilterMissing.lean), [FilterMissingProof/](FilterMissingProof) | [Lean and Rust agreed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51512890207) on 545 lists containing 5,019 posts across six filters. | [Missing fields and assumptions](notes/FilterMissing.md) |
| From a visibility lookup to two filters | [VisibilityTransfer](VisibilityTransfer.lean), [VisibilityTransferProof/](VisibilityTransferProof) | The conversion preserves the visibility action and the flag for attached posts. | [Proof](notes/VisibilityTransfer.md) and [comparison with Rust](notes/FilterMissingRust.md) |
| For You visibility after selection | [VisibilityStage](VisibilityStage.lean), [VisibilityStageProof/](VisibilityStageProof) | [22 model theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51519017238). This proof assumes limits on which fields seven components write. | [Stage and limits](notes/VisibilityStage.md) |
| Can later updates override a visibility decision? | [VisibilityWrites](VisibilityWrites.lean), [VisibilityWritesProof/](VisibilityWritesProof) | [27 theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51528484312). The seven modeled updates preserve the visibility action and the flag for attached posts. | [Proof and limits](notes/VisibilityWrites.md) and [Rust comparison](https://github.com/decocereus/x-algorithm-lean/actions/runs/51530306877) |
| How the topic filter treats missing labels | [TopicFilter](TopicFilter.lean), [TopicFilterProof/](TopicFilterProof) | [12 theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51513593356). The Lean model and compiled Rust agreed on 309 synthetic requests and 11 changes to the filter. | [The topic cutoff and exclusions](notes/TopicFilter.md#the-answer) |
| How topic labels reach the filter | [TopicHydration](TopicHydration.lean), [TopicHydrationProof/](TopicHydrationProof) | [19 theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51525221189). A failed lookup leaves existing labels in place. An empty response clears them. The comparison with Rust covered 286 requests and 14 edits. | [Lookup cases](notes/TopicHydration.md) |
| Running all four hydration stages inside the pipeline | [RunnerComposition](RunnerComposition.lean), [RunnerProof/](RunnerProof) | Parsed, tested | [Stage order, partial failures and cancellations](notes/RunnerComposition.md) |
| Which components run at published defaults | [Activation](Activation.lean) | Parsed, tested | [Verification](VERIFICATION.md#what-runs-in-order) |
| How six pipelines assemble and order their 222 component entries | [PipelineWiring](PipelineWiring.lean), [WiringProof/](WiringProof) | Parsed and tested with component behavior supplied as an input | [Construction, conditions and limits](notes/PipelineWiring.md) |
| Finding candidates | [Retrieval](Retrieval.lean), [RetrievalSearch](RetrievalSearch.lean), [Thunder](Thunder.lean) | Model, tested | [Retrieval](notes/Retrieval.md), [search](notes/RetrievalSearch.md), [Thunder](notes/Thunder.md) |
| Filters and what happens between them | [Filters](Filters.lean), [FilterComposition](FilterComposition.lean) | Model, tested | [Filters](notes/Filters.md), [composition](notes/FilterComposition.md) |
| Post IDs and original IDs at scoring | [EarlySelection](EarlySelection.lean), [EarlySelectionProof/](EarlySelectionProof) | Lean checked the three filters that handle duplicate IDs, reposts and out-of-network replies. [Lean and Rust agreed on 416 requests](https://github.com/decocereus/x-algorithm-lean/actions/runs/51467132739/job/159046799553). | [Early filters and assumptions](notes/EarlySelection.md) |
| Do duplicates reach scoring after all 22 filters? | [PartitionFilters](PartitionFilters.lean), [PartitionFilterProof/](PartitionFilterProof) | [Lean verified uniqueness](https://github.com/decocereus/x-algorithm-lean/actions/runs/51467132739) for well-formed inputs in the model. The other 19 filters preserve the order of surviving posts. The model takes their keep or remove decisions as inputs. | [Order of kept and removed posts](notes/PartitionFilters.md) |
| Predictions and the ranking server | [Phoenix](Phoenix.lean), [Serving](Serving.lean) | Model, tested | [Phoenix](notes/Phoenix.md), [serving](notes/Serving.md) |
| How predictions reach posts and the ranking step | [PredictionAttach](PredictionAttach.lean), [AttachProof/](AttachProof) | Parsed scoring loop and prediction lookups. Ranking handoff tested with supplied replies. | [Prediction lookups and failures](notes/PredictionAttach.md) |
| Which candidates and fields go to the ranker | [RankRequestPath](RankRequestPath.lean), [RequestPathProof/](RequestPathProof) | Parsed request flags, payload and label merge. Compared the full scoring call, including topic and label lookups, against Rust. Message encoding is assumed. | [Ranker request](notes/RankRequestPath.md) |
| How the ranker builds its response | [RankReplyPath](RankReplyPath.lean), [ReplyPathProof/](ReplyPathProof) | Parsed ranking function, response rows and service handler. Later scoring results and DPP scores are inputs. | [Rows, scores and server settings](notes/RankReplyPath.md) |
| Which ranking stage runs first? | [RankOrder](RankOrder.lean), [RankOrderProof/](RankOrderProof) | [Lean checked the order](https://github.com/decocereus/x-algorithm-lean/actions/runs/51508770659) on both ranking paths. The internal behavior of later stages is supplied. | [Order and assumptions](notes/RankOrder.md) |
| One scoring request from Home Mixer to the ranker and back | [RankRoundTrip](RankRoundTrip.lean), [RoundTripProof/](RoundTripProof) | Tested the request, reply and score merge against Rust. Assumes the message arrives intact. | [Round trip and limits](notes/RankRoundTrip.md) |
| Value scores | [Scoring](Scoring.lean), [ScoreComposition](ScoreComposition.lean) | Model, tested | [Scoring](notes/Scoring.md), [composition](notes/ScoreComposition.md) |
| How Home Mixer merges the ranker's scores with local scores | [RankerOutcome](RankerOutcome.lean), [OutcomeProof/](OutcomeProof) | Parsed and tested with supplied service replies and value-model inputs | [Ranker outcomes and limits](notes/RankerOutcome.md) |
| When local scoring and the ranker's value model disagree | [LocalValue](LocalValue.lean), [LocalValueProof/](LocalValueProof) | Parsed local scorer and unconfigured score path. Comparison tested against Rust with supplied predictions and request data | [Score comparisons and assumptions](notes/LocalValue.md) |
| DPP, dedup, debias and cold start | [Reranking](Reranking.lean) | Model, tested | [Reranking](notes/Reranking.md) |
| Which posts lose their score when content overlaps | [RankContentDedup](RankContentDedup.lean), [ContentProof/](ContentProof) | Tested against compiled Rust on 362 synthetic requests. Covers the scores immediately after this step. | [Duplicate-content examples and limits](notes/RankContentDedup.md) |
| What the ranker returns after checking for duplicates | [ContentReply](ContentReply.lean), [ContentReplyProof/](ContentReplyProof) | Lean and Rust agreed on the IDs, scores and heads in all 196 synthetic messages. The main theorem applies to 160 of them. | [Returned scores and assumptions](notes/ContentReply.md) |
| How duplicate scores reach Home Mixer | [ContentRoundTrip](ContentRoundTrip.lean), [ContentRoundTripProof/](ContentRoundTripProof) | [Lean verified the round trip](https://github.com/decocereus/x-algorithm-lean/actions/runs/51468401863/job/159051083249) under the stated assumptions. All 173 synthetic comparisons matched. The [final-score check](https://github.com/decocereus/x-algorithm-lean/actions/runs/51474469098) passed in all 97 qualifying runs. | [Quote IDs, media and final scores](notes/ContentRoundTrip.md) |
| Two quotes scored from fresh predictions | [FreshQuotes](FreshQuotes.lean), [FreshQuotesProof/](FreshQuotesProof) | [Lean and Rust matched bit for bit](https://github.com/decocereus/x-algorithm-lean/actions/runs/51479239392) across four client settings with a configured ranker. Retrieval, filtering and scoring are separate examples. | [Fresh scores and assumptions](notes/FreshQuotes.md) |
| Can a quote with a score of zero still make the top 50? | [QuotePipeline](QuotePipeline.lean), [QuotePipelineProof/](QuotePipelineProof) | [Lean and four compiled Rust programs agreed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51505392644) on selection across 16 settings of one example. Lean runs 12 of the 14 active filters. | [Quote example and limits](notes/QuotePipeline.md) |
| Page decode, exploration and ties at selection | [PageRerank](PageRerank.lean), [PageProof/](PageProof) | Parsed scorer order, enable checks, scoring and selection. Decoder slots and random draws are inputs. | [Page reranking](notes/PageRerank.md) |
| Which of the five Phoenix scorers run and how their results reach the top-50 selector | [FiveScorers](FiveScorers.lean), [FiveProof/](FiveProof) | Parsed scoring loop, enable checks and selector with supplied predictions, ranking replies and switches. The selection guarantee excludes NaN scores. | [Scoring through selection](notes/FiveScorers.md) |
| From the first 50 places to the 35-post limit | [LateSelection](LateSelection.lean), [LateSelectionProof/](LateSelectionProof) | Lean and compiled Rust matched on 131 requests using the published code. Checks on 25 deliberate edits also passed. | [Late filters and unfilled places](notes/LateSelection.md) |
| Which videos make the carousel? | [CarouselSelection](CarouselSelection.lean), [CarouselSelectionProof/](CarouselSelectionProof) | [Lean and Rust picked the same videos in 1,561 test pools](https://github.com/decocereus/x-algorithm-lean/actions/runs/51495700790/job/159141971767) using supplied scores. [Lean checked all 21 theorems](https://github.com/decocereus/x-algorithm-lean/actions/runs/51495700790/job/159141972293). | [Carousel rules and limits](notes/CarouselSelection.md) |
| From hydrated posts to the Phoenix response in one request | [PhoenixSelection](PhoenixSelection.lean), [PhoenixSelectionProof/](PhoenixSelectionProof) | [Lean verified the connection](https://github.com/decocereus/x-algorithm-lean/actions/runs/51482257809/job/159097470782) through the enabled filters, scorers, selection and final cut. The first two examples start with supplied scores. | [One request and its assumptions](notes/PhoenixSelection.md) |
| How a request changes when two scorers run | [ActivePhoenix](ActivePhoenix.lean), [ActivePhoenixProof/](ActivePhoenixProof) | Lean verified an example with PhoenixScorer and VMRanker enabled. [Six cases and six deliberate edits passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51482257809/job/159097470349) using three Rust programs joined by Python. | [The six cases and their limits](notes/ActivePhoenix.md) |
| How selected posts reach the For You response | [PhoenixToFeed](PhoenixToFeed.lean), [PhoenixToFeedProof/](PhoenixToFeedProof) | [Seven conditional theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51504589305) about ordinary post IDs and counts. Agreement between the models remains unproved for a nonempty request using the published components. | [Assumptions and limits](notes/PhoenixToFeed.md#what-is-assumed) |
| Which post IDs reach the For You feed? | [FullPostFeed](FullPostFeed.lean), [FullPostFeedProof/](FullPostFeedProof) | [Nine model theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51509122135). The examples use a fixed query and pass post IDs to the server without scores. | [Full-post example and limits](notes/FullPostFeed.md) |
| Can changing only the viewer ID change the feed? | [ViewerToFeed](ViewerToFeed.lean), [ViewerToFeedProof/](ViewerToFeedProof) | Ten model theorems cover a simulated lookup of muted authors in four requests with the same candidates. | [Viewer lookup and examples](notes/ViewerToFeed.md) |
| Which post can receive a cold-start lift and what the recorded rank means | [ColdStartSelection](ColdStartSelection.lean), [ColdProof/](ColdProof) | Parsed, tested against Rust with supplied clock readings and random samples | [Eligibility, ties and limits](notes/ColdStartSelection.md) |
| What the cold-start rank records | [ColdStartClosure](ColdStartClosure.lean), [ColdStartClosureProof/](ColdStartClosureProof) | [Seven theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51507695482), including the distinction between the recorded target and finishing position. | [Clock, rank and assumptions](notes/ColdStartClosure.md) |
| Which clock reading and which draw a cold-start lift uses | [ColdStartTrace](ColdStartTrace.lean), [ColdStartTraceProof/](ColdStartTraceProof) | [Eight theorems passed](https://github.com/decocereus/x-algorithm-lean/actions/runs/51517851740), including the refutation of the rank as a finishing position. | [Own reading, drawn rank and assumptions](notes/ColdStartTrace.md) |
| Visibility | [Visibility](Visibility.lean), [VisibilityFlow](VisibilityFlow.lean) | Model, tested | [Rules](notes/Visibility.md), [flow](notes/VisibilityFlow.md) |
| Home and recommendation rules on the same facts | [TimelineRules](TimelineRules.lean), [TimelineProof/](TimelineProof) | Parsed rules, modeled engine, tested | [Visibility levels and their limits](notes/TimelineRules.md) |
| How the visibility engine combines drop and blur rules | [DecisionEngine](DecisionEngine.lean), [DecisionProof/](DecisionProof) | Parsed, conditional on guard and predicate behavior | [Decision engine assumptions](notes/DecisionEngine.md) |
| When the engine can skip a rule and how the two timelines compare | [VisibilityGuards](VisibilityGuards.lean), [GuardProof/](GuardProof) | Parsed, tested under explicit input conditions | [Compiled guards and limits](notes/VisibilityGuards.md) |
| Selection, ads and feed modules | [Delivery](Delivery.lean) | Model, tested | [Delivery](notes/Delivery.md) |
| The parts above in one For You request | [RequestFlow](RequestFlow.lean), [FeedComposition](FeedComposition.lean) | Model, joins tested | [Request](notes/RequestFlow.md), [feed](notes/FeedComposition.md) |
| Cache and served history across requests | [SideEffects](SideEffects.lean) | Model, tested | [Two requests](notes/SideEffects.md) |
| How Phoenix writes and reuses cached candidates | [PostCache](PostCache.lean), [CacheProof/](CacheProof) | Parsed and tested with a model of Redis and assumptions about serialization | [Cache contents, expiry and examples](notes/PostCache.md) |
| Choosing cached posts or fresh retrieval | [RetrievalRoutes](RetrievalRoutes.lean), [RouteProof/](RouteProof) | Parsed gates, modeled cache read, tested | [Route selection and limits](notes/RetrievalRoutes.md) |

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

Fresh local scores omit the author and network multipliers and the predicted time spent watching video, visiting a profile or continuing the session. In additive mode, [a cached weighted score](notes/LocalValue.md#the-answer) can carry time predictions from an earlier request into a fallback. X's launch command and live switch values are unknown.

### Can the same predictions put different posts first?

Yes. In a [two-post example](notes/LocalValue.md#orders-that-differ), the model predicts a 50% chance of a like for a post from a stranger and 45% for one from an account the viewer follows. Home Mixer gives the stranger's post the higher score, 0.355 against 0.3196. With config sync enabled and a network factor of 0.75, the ranker's value model reduces the first score to 0.26625. The followed account's post now leads with the same 0.3196.

In a second example, both authors are followed. The predicted like probabilities are still 50% and 45%. This time the model predicts 0 and 200 more seconds on X after each post. The ranker subtracts the 100-second average from each prediction, then multiplies by 0.000225. The first post loses 0.0225 and the second gains 0.0225. The second post wins by 0.0096. The prediction concerns time on X after the post, separate from time spent reading it.

Lean and compiled Rust agree on which post leads in [11 reversals](LocalValue.lean). These are synthetic examples with the ranker's value model enabled. Under the published startup defaults the ranker returns the local scores unchanged. Later steps can change the order, and these scores do not tell us how many impressions either post would get.

### Does the new-user weight penalize new authors?

This rule checks the **viewer**. It changes how the ranker scores posts from accounts the viewer does not follow. The [published rule](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/value_model.rs#L146-L169) requires a viewer younger than the configured account age limit who also follows at least five accounts. The [default age limit](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L295-L300) is zero seconds, so no account qualifies.

Even if the age limit increases, [Home Mixer's direct request](notes/RankRequestPath.md#the-new-user-weight) omits the number of accounts the viewer follows. If that missing field reads as zero, the request still fails the five-account check. The message schema is unpublished. This rule gives creators no reason to expect a reach boost from following five accounts.

### Can excluding a topic remove a post that never had that label?

Yes. In a [checked example](TopicHydration.lean#L183-L191), a viewer asks for topic 42. A post matches because the selected label list contains 42. Its unfiltered list contains only 44.

Now exclude topic 99. The lookup step switches to the unfiltered list, so the post no longer matches 42. Neither list contained 99. This is a consequence of [how the code chooses a label list](notes/TopicHydration.md#what-the-filter-then-does). The example does not establish how often those lists differ on X.

### Can a seventh requested topic let an unlabeled post through?

Yes. Take a post with no filtered topic labels. With six topics in the feed request and no exclusions, the [topic filter](notes/TopicFilter.md#the-answer) removes it. Add a seventh entry and the filter keeps it. Exclude even one topic and the filter removes it again. When both lists are empty, the filter is off.

The [proof](TopicFilter.lean#L90-L118) counts entries in the request, including duplicates. It says nothing about how many hashtags to put in a post. A post that passes this filter can still be removed later.

### Can two reposts both disappear before scoring?

Yes. Suppose two accounts repost the same post. A viewer has muted the first account. If the first account’s repost comes first in the candidate list, the duplicate filter keeps it and drops the second copy. The mute filter then removes the first one. Neither reaches scoring. Reverse the input order and the unmuted account’s repost survives those filters.

[Lean and compiled Rust agree on this example](notes/EarlySelection.md#a-muted-repost-can-take-another-one-with-it). The relevant order is the order in which the pipeline receives the candidates. Posting first does not guarantee the first slot.

The [combined proof](notes/PartitionFilters.md#the-result) covers a single completed request under the stated assumptions. The scorers receive at most one copy of each post ID and at most one copy of each original ID, even when the inputs contain duplicates. A separate Rust check found the same property in 160 synthetic requests through all 22 filters. This tells us nothing about how many different viewers see a repost.

### Does a repost inherit the original's score?

The repost shares the original's prediction lookup and gets its own ranking entry. The [duplicate filter](notes/PredictionAttach.md#a-repost-alone) keeps one copy per original before scoring. Suppose repost 9 survives and original 1 drops out. Phoenix looks up predictions for 1. Home Mixer sends 9 to the ranker, and the [published ranker returns 9](notes/PredictionAttach.md#which-ids-can-come-back). The two lookups use different IDs and both can succeed.

Phoenix can also supply a ranking directly. X has not published how that path chooses IDs, and its switch is off by default. In a test with just the repost, a reply containing only ID 1 left the local score of 7 in place. A reply containing ID 9 supplied the score of 6. The scores are synthetic. Neither the lookup rules nor this example establishes a general repost penalty.

### Can a post with the lowest ranker score come first?

In [a three-post example](FiveProof/Examples.lean), Phoenix supplies scores of 4, 1 and 2. The post scoring 1 is a repost. Phoenix picks its original first for the page. With page decoding off, the repost comes last. With decoding on, the repost receives the highest available score, 4, and comes first. The other two posts receive 2 and 1.

This example uses three scorers with page decoding on and two with it off. Phoenix supplies an attached ranking in both runs. Both page decoding and attached rankings are off at the published defaults.

### How many scoring steps run?

The pipeline lists five scorers. Under the published defaults, only Phoenix and VMRanker can run. Phoenix can also be skipped when scores are reused. X's live settings are unknown.

In [two examples with all five enabled](notes/FiveScorers.md#requests-that-the-kernel-runs), Phoenix supplies a page slot in one run and leaves the picks empty in the other. With a slot, the decoder assigns the scores and exploration makes no draw. Without a slot, exploration draws the order. Enabling both steps does not shuffle the posts twice.

The [Linux comparison](notes/FiveScorers.md#what-the-check-compares) ran the same 1,171 synthetic requests on x86-64 and ARM64. On each machine Rust ran all five scorers in 58 requests. That counts how often the test exercised all five, regardless of the outcome.

On each machine Lean matched Rust on 1,102 requests. For carousel scores that were NaN, Lean used the sign Rust recorded. In two requests the list of extra videos depended on that sign. In the remaining 69 requests an inconsistent sort comparison prevented an exact check, so they are excluded from the match count. These tests end at selection, before the later filters and feed limits.

### Can two quotes compete when the original is absent?

Yes, when the ranker has a configuration, content deduplication is enabled and the request includes the shared quote ID. In [one example](notes/RankContentDedup.md#small-requests), two posts quote the same original. Their scores are 5 and 3. The original is absent. The ranker visits 5 first, records the quoted ID and clears the score of 3 when it encounters that ID again.

Only posts that keep their score can block another post. Suppose A uses media ID 701, B uses 701 and 702, and C uses 702. If A scores 9, B scores 5 and C scores 3, A blocks B. Since B adds no IDs, C keeps its score. If B has the highest score, it blocks both A and C.

Config sync is off under the published startup defaults. The [comparison with Rust](https://github.com/decocereus/x-algorithm-lean/actions/runs/51442870817) checks this scoring step with supplied inputs. It cannot tell us how often X enables the rule or which posts a viewer sees.

### Can a post keep its weighted score and still get a zero?

Yes. In [a test with two posts quoting the same original](notes/ContentReply.md#small-messages), the first post has a weighted score of 3.5 and the second has 3.3. The first comes from outside the viewer’s network. The value model reduces its score to 2.625, so the second post wins the comparison. With duplicate checking active, the ranker returns final scores of 0 and 3.3. Both posts keep their weighted scores and their places in the reply.

This example uses a configured ranker with DPP and negativity demotion off and an idle critic. The [comparison with Rust](https://github.com/decocereus/x-algorithm-lean/actions/runs/51457117351) uses synthetic messages, including some that omit fields Home Mixer would supply. It cannot tell us whether these posts would reach a viewer together.

The [round-trip proof](notes/ContentRoundTrip.md#two-quotes-of-one-post) follows the zero back to Home Mixer. In this example, turning off the client’s duplicate inputs leaves the first post at 2.625, still behind the second at 3.3. The example starts with two cached scores. It leaves open how the request reached that state after the [cache check](notes/RetrievalRoutes.md#when-the-cache-is-used), which requires at least 500 usable posts before filtering.

### Can the ranker still recognize a shared quote when the client turns off duplicate inputs?

Yes. Home Mixer also [sends the quoted post’s ID with debias inputs](notes/ContentRoundTrip.md#what-the-switch-does). If that second route is active, the configured ranker can still spot two quotes of the same post. A shared media ID alone does not travel by that route.

In the 97 synthetic runs that met the theorem’s conditions, 30 included a score cleared by duplicate checking. Six of those had the client’s duplicate-input switch off. These counts describe the test cases. They give no estimate of how often this happens on X.

### Can the post with a higher predicted chance of a like still score lower?

Yes. In [a fresh request with two quotes](notes/FreshQuotes.md#the-result), the model predicts a 45% chance of a like for a post from a followed account and 50% for a post from an account the viewer does not follow. The second post starts ahead, 0.355 to 0.3196. Applying the out-of-network multiplier of 0.75 takes it down to 0.26625.

Both posts quote the same original. When Home Mixer sends the quoted ID, duplicate checking clears the second post’s score to zero. With both ways of sending the ID turned off, its score stays at 0.26625. **The second post ranks lower either way.** The network multiplier changed their relative scores before duplicate checking ran.

This example uses synthetic predictions and a ranker configuration that requires enabling config sync. The published startup default leaves it off. The example ends at scoring, so it cannot establish which post a viewer would see.

### Does a zero score rule out selection?

No. In [an example with two posts quoting the same original](notes/QuotePipeline.md#the-result), a configured ranker gives the second quote a zero after detecting the shared original. Both quotes still make the top 50. Add 49 posts scoring 0.1 each and the zero-scoring quote now finishes 51st. With the same competition, it makes the cut when it keeps its score of 0.26625.

The test supplies the 49 extra scores directly. It uses fresh retrieval and stops at selection. With the published startup defaults the ranker has no configuration, and the second quote ranks first in this example.

### Does a missing score turn into zero?

It depends on where the score is missing. With config sync and DPP off, the [ranker](notes/RankReplyPath.md#the-answer) returns one row per input post, in input order. It copies each supplied score. If a post arrives without a score, its row gets zero. The [ordinary Home Mixer request](notes/RankRequestPath.md#what-a-row-holds) already supplies a local score for each candidate.

If a whole row is missing from a reply, [Home Mixer keeps that post's local score](notes/RankerOutcome.md). If every ranking call returns an error, it keeps all the local scores. A row that explicitly returns zero replaces the local score. These rules explain how the client handles a reply. They give no evidence that X drops rows in production.

### Can you tell from the scores whether the ranker answered?

Under the published startup defaults, a successful reply and a failed call can leave [the same post IDs in the same order, with identical final and weighted scores](notes/RankRoundTrip.md). Home Mixer scores each post before the call. The default ranker returns those scores. If the call fails, Home Mixer keeps the scores it already had.

The proof compares the same posts, clock and cold-start draw, with distinct IDs, no attached ranking and no cached critic. It follows the request through the server and back to Home Mixer, assuming the message arrives intact. The modeled post fields agree even though a failed call records a fallback and can trigger a retry. A server with its own scoring configuration can change the scores. The proof ends before feed selection.

The [round-trip comparison](notes/RankRoundTrip.md#the-check) matched Rust on 234 synthetic runs. Of the 203 runs that sent a request, 46 met the default-path theorem's conditions and seven met the configured theorem's conditions. In the configured tests, the effect of content deduplication came from Rust. The [separate check](notes/RankContentDedup.md#the-check) tests that function independently.

### Can a boost leave a post in the same position?

Yes. In a [Lean example](ColdStartSelection.lean) with 18 posts, the 17th post scores 84 and the 16th scores 85. The cold-start step raises 84 to 85. The posts now tie. If the other post came first in the input, a stable sort leaves the boosted post in 17th place. Reversing their input order puts it in 16th.

The [published defaults](notes/ColdStartSelection.md#the-gates) let this step select at most one eligible post per scoring call. The recorded rank identifies the target score. Later ranking and filtering can still change what the viewer sees. X's live settings are unknown.

The [rank recorded during scoring](notes/ColdStartClosure.md#two-readings-of-the-rank) can survive even when another scorer replaces the score. A post already above the target can also receive the one available lift without moving at all. The proof covers one scoring call. It does not predict how many people will see the post.

### Can the decoder's first pick miss the top 50?

Yes. In [one example](PageProof/Cut.lean), 51 posts each score 1. The decoder picks post 51 first. The reranker gives it the highest available score, which is still 1. The selector resolves ties in input order and takes posts 1 through 50. The decoder's only pick misses the cut. The [combined theorem](FiveScorers.lean) `first_pick_left_out` follows that selection from Phoenix's supplied picks.

Even [a single tie at the cutoff](notes/PageRerank.md#who-is-selected) can change which posts advance. In the exploration example, post 51 is drawn for place 50. Post 50 has the same score and comes earlier in the input, so it takes that place. Lean and compiled Rust agree on all three 51-post examples.

Among posts competing for the main list, if no scores tie across the cutoff, the same top 50 advance. Both optional rerankers are off at the published defaults. Input order says nothing about who posted first. Five more filters, a limit of 35 posts and the For You mixer still stand between selection and the feed.

### Can a reply take the place of the post it answers?

Yes. In [one synthetic Phoenix request](notes/ActivePhoenix.md#the-request), seven candidates arrive without scores. The early filters remove three, including a duplicate and a second repost of the same original. PhoenixScorer and VMRanker process the four survivors. Here is what happens after scoring.

| Candidate | Score | Outcome |
| --- | ---: | --- |
| Reply | 0.875 | Kept first |
| Unrelated post | 0.75 | Removed by the visibility filter |
| Repost | 0.5 | Kept second |
| Parent of the reply | 0.25 | Removed because the higher-scoring reply represents the same conversation |

Change only the reply’s score to 0.125 and the repost comes first, followed by the parent. The reply drops out. In this example, raising the reply’s score changes which post represents the conversation.

The [test supplies the predictions, ranker replies and visibility decision](notes/ActivePhoenix.md#what-is-given-and-what-is-computed). It also uses a simplified local score, disables cold start and deliberately omits the parent’s ranker row to exercise fallback. The published ranker normally returns a row for every post it receives. The result concerns the Phoenix response, before the outer For You pipeline mixes in other items.

**Scope of this example.** The [test gives two video filters different settings](notes/ActivePhoenix.md#the-request), even though they read the same switch in the published code. This example alone cannot establish what happens in a live feed.

### Can post 51 move up if 19 selected posts are removed?

Once the selector has chosen 50 posts, Phoenix returns up to 35 of the survivors. It does not go back to position 51 if later filters leave fewer than 35. This guarantee assumes distinct post IDs and applies to a single request.

In the [original example](notes/LateSelection.md#two-tests-of-the-late-stage-only), posts 50 and 51 tie. Post 50 comes first in the input and gets the last place. The filters remove 19 posts. The Lean proof and the separate Rust test both give 31 posts, with post 51 still out. Two candidates repost the same original, so an earlier filter would remove one before scoring in For You.

The [second example](notes/LateSelection.md#nothing-fills-an-empty-place) uses 51 distinct originals with different scores. Both early duplicate filters keep all 51. The selector takes the top 50, and supplied visibility decisions remove 19. Lean and compiled Rust both return 31 posts, leaving post 51 out. The example starts at selection and tests the two earlier duplicate filters separately. It cannot tell us which posts reach a live feed.

What happens if we change only the selection cutoff? With 51 places, the same 19 posts drop out, leaving 32. Post 51 now gets through. The [Lean proof](https://github.com/decocereus/x-algorithm-lean/actions/runs/51450333632/job/158989886516) and the [corrected Rust comparison](https://github.com/decocereus/x-algorithm-lean/actions/runs/51458009505) agree. The published selector uses 50 places.

### Can adding a higher-scoring video leave the carousel empty?

Yes, in [a test with author deduplication enabled](notes/CarouselSelection.md#a-duplicate-can-empty-the-carousel). Start with three eligible videos from three authors. The picker keeps all three. Now add a fourth video that scores highest. It shares an author with one of the original videos and a media ID with another.

The [published picker](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/video_carousel.rs#L176-L258) takes the new video first. It skips both overlapping videos and keeps the one remaining original. Only two survive, below the minimum of three, so the picker returns an empty list. It never goes back to try the original combination.

The test supplies the scores. The published defaults turn on the author check and leave the carousel itself off. X’s live settings and how often this happens are unknown.

### Can two scores tie after ranking?

Yes. The server converts each score from 64 to 32 bits when it prepares posts for the response. In [one example](TimelineOutput.lean), the score 1 and the next representable 64-bit value both become 1. The post IDs stay in their original order. The rounded scores alone no longer tell you which post scored higher.

The [timeline conversion proof](notes/TimelineOutput.md) follows ordinary posts through both conversions. Their IDs and order survive. The broader claim about every kind of feed item remains open. For example, a carousel represents a repost using the original post, and a cover prompt becomes a separate instruction. The proof stops at the value handed to the encoder.

### What the combined For You proof covers

The [combined proof](notes/ForYouPath.md) follows the four For You request handlers into the outer pipeline. When it asks Phoenix for posts, Phoenix receives the query after both outer query stages. The outer pipeline collects the selected posts and optional video carousel before applying its own filters and selector.

The initial proof takes the behavior of 143 component entries as inputs. When components share data during a request, [the second theorem](notes/ForYouPath.md#components-that-share-state) establishes which stages ran, in what order and with which inputs. It leaves open whether a later component reads exactly what an earlier component wrote.

The [outer pipeline proof](notes/OuterComposition.md#where-each-post-is-from) connects the seven other sources, three filters and selector to the same request. Under its assumptions, every ordinary post in the response traces back to the Phoenix run that supplied that request. The response contains at most 35 ordinary posts. For each ID, the outer pipeline returns at most as many copies as Phoenix selected. This count excludes other item types, including ads, notification items and carousels. The proof leaves most of Phoenix's ranking behavior as an input.

### Can the same seven posts give two viewers different feeds?

Yes. In a [simulated For You request](notes/ViewerToFeed.md#the-result), the only change to the request is the viewer ID. The scores are fixed. The server uses that ID to look up muted authors.

- One viewer muted the author of post 6. Posts 1 and 2 survive.
- Another viewer muted the author of posts 1 and 2. Only post 6 survives.
- A viewer with no mutes gets posts 6, 1 and 2. A failed lookup gives the same list in this example. It tells us nothing about whom that viewer muted.

Lean checked these examples with a supplied lookup table and all scorers off. The check follows ordinary post IDs. It does not establish what appeared on anyone’s screen or how often lookups fail.

### Whose follower count matters for reply context?

The [reply context feature](notes/ReplyContext.md) checks whether the viewer has at least 1,000 followers. It runs after Phoenix selects posts. When enabled with a positive post limit, it can attach up to three eligible reply authors' IDs to a post with no parent ID, in ascending ID order. The published switch is off and the default post limit is zero. This check gives no evidence of a ranking boost for authors who cross 1,000 followers.

The proof assumes both stages use the same reply data. Tests with the Rust runner checked that assumption. In a [Lean example](notes/ReplyContext.md#examples-that-the-kernel-runs), a cached post already carries reply IDs. Turning off the feature leaves those IDs in place. The example does not establish whether a client displays them.

For a [fixed list of selected posts](notes/SharedTimeline.md), adding reply IDs can turn a standalone post into a conversation entry. The entry can gain reply author IDs and lose a topic or trend label. Its place in the list and sort index stay the same. This result concerns how the server formats the timeline. It cannot tell us whether replies affected the earlier selection of posts.

### Why a Following page can repeat

Following decides whether a page is full before it filters the posts. It chooses the lowest positive post ID for pagination after filtering. In a [tested example](notes/FollowingPath.md#a-page-with-nothing-left), the source returns 101 posts and the filters remove all of them. The page counts as full but has no post ID to advance past. A request for older posts can then repeat the same boundary. The cursor result comes from a Lean model and comparisons with compiled Rust. The proof of the server path stops at the call to the timeline builder.

### Which sources can supply posts when the in-network flag is set?

Under the [network flag proof's assumptions](notes/NetworkFlag.md#what-is-assumed), the query updates preserve the flag. When Phoenix reaches retrieval with the flag set, eight of its ten post sources are disabled. It requests cached posts if the query has them. Otherwise it asks Thunder.

The [feed theorem](NetworkFlag.lean) traces each ordinary post ID in the returned feed to Thunder or the cache. It assumes that conversion preserves post IDs, later stages introduce no new post IDs and no other For You source supplies ordinary posts. Ads, video carousels and posts opened from notifications have separate item types.

This does not establish that the viewer follows every author. Both cache calls pass the flag to the key function, but the release omits that function's implementation. The proof cannot determine whether flagged and unflagged requests use separate cache entries.

### Can a post keep an old follow status?

Yes, in the [two-request example](notes/PostCache.md#examples-that-the-kernel-runs). The viewer follows the author when Phoenix first labels the post. By the next request the viewer has unfollowed the author. Phoenix uses a cached list and skips the step that would have recomputed the label. The post still carries the old value. This does not establish that it appears on screen.

The [visibility check](CacheProof/Level.lean) still runs on cached posts. In the example, the old label sends a post to the Home rules. A fresh lookup sends the same post to the Recommendations rules. The proof identifies which rules are requested. Whether they give different answers depends on the post and viewer.

The cache requires at least 500 posts that are not reserved for the video carousel. The writer requests an expiry of 180 seconds from when the write lands. That timer starts after the follow list was read, so it cannot bound the age of the label by itself.

### How long can a previously served post affect a reply?

At the published defaults, a successful [history lookup](notes/ServedHistory.md) supplies records for one viewer, feed and platform. The filter uses up to 100 IDs, newest records first. A record exactly ten minutes old still qualifies. A newer record can push an older ID out before ten minutes pass. A stored ID records what the server logged alongside a response. It does not establish whether the item reached the viewer's device or whether the viewer read it.

If a post's ID is in the list, the filter removes that post, its reposts and direct replies to it. Quoting the post alone does not trigger this check.

A repost normally contributes two IDs in sequence, its own and the original's. In the [cutoff example](ServedHistory.lean), 99 IDs precede them. The repost takes slot 100. The original falls outside the list, so it can pass this filter along with its other reposts and direct replies, provided no other listed ID matches them.

### Does a failed visibility lookup let a post through?

It depends on the values already present. In [one modeled For You processing stage](notes/VisibilityStage.md#what-is-proven), two lookups fail. The first post has no earlier restriction and passes both visibility filters. The second already carries a `Drop` action and is removed. A third starts with `Drop`, gets a new `Allow` answer and passes.

A successful lookup with no entry for a post behaves differently. It clears the old action and recomputes the flag for attached posts. These examples supply the earlier values. They cannot tell us which values occur in a live request or whether the post reaches the screen.

In a [second example](notes/VisibilityWrites.md#why-this-is-not-empty), eleven updates change 18 fields on one post. Its earlier `Drop` decision survives. The proof assumes that the incoming visibility fields are readable and the enabled data fetches finish without a panic. It covers this stage alone.

### What a failed data lookup means

An empty history and a failed lookup can give different results. In a [served-history example](notes/QueryFields.md#the-counterexample), the client lists a post it already showed. A failed lookup leaves that ID in place, so the previously served posts filter removes the post, its reposts and direct replies to it. A successful lookup that returns an empty history clears the list, so the same post passes this filter. Other filters and ranking still determine whether it appears.

The [query builder](notes/ServerPath.md) asks for the viewer's profile with a 200 ms timeout. If the lookup fails or times out, it uses a default profile. The [four Following and Ranked Following handlers](notes/HandlerQueries.md#what-happens-to-a-query) always set the in-network flag before sending the query. The other eight keep the builder's flag. An explicit request for in-network posts still sets it. A preference stored only in the missing profile can be lost if the default profile lacks that preference. X did not publish the default profile's contents. This result describes the query sent to the first pipeline.

A hydrator adds information to a list of posts. [The hydration review](notes/Hydration.md) found that all 33 published candidate hydrators preserve post IDs and positions in the model. The interface alone permits implementations that change them, even after an error or an incomplete result.

A plain hydrator ignores a response of the wrong length. If the length is correct but one entry is an error, other posts can still receive updates. The trace can therefore report a failure even when some updates succeeded. The framework does not guarantee that a service sends its answers in the right order.

### Eligibility

"Every returned post passed the enabled filters" is narrower than it sounds.

- It covers filters that are on for that request, and the data they had. A block or mute list that fails to load removes nobody.
- A visibility failure can keep a post or drop it, depending on what failed. See [the cases](notes/Visibility.md#when-an-answer-is-missing).
- Passing early filters does not secure a place. The top-50 cut, visibility, conversation dedup and the 35-post cut follow.
- A post named by a push request skips the organic filters. It can also repeat as a carousel video, so "no repeats" holds for organic posts, not for the whole response.
- The rule about posts beside ads covers organic posts and four of the blenders, including the published default. It does not cover an ad beside a pushed post or a carousel.

### Can an organic post affect an ad from the same account?

Yes. At the published defaults, [the same-author filter](notes/OuterFilters.md) removes the ad if the advertiser's positive account ID matches an organic post's author, the author of a reposted original or an account listed among the post's ancestors. A reply counts for this purpose only if the matching ancestor ID was loaded. The filter runs before selection, so it can remove the ad even if the organic post later misses the final cut.

In a [35-post example](notes/OuterComposition.md), the filter removes an ad by the author of post 35. A different advertiser's ad then takes one of the 35 places available for posts and ads together. The result has 34 posts, and the first advertiser has neither the post nor the ad in that list. With the same single prompt and no second ad, all 35 posts remain. A separate example uses 14 prompts to push the last post past the outer pipeline's 48-item cut. The published code does not establish how many prompts the service sends in practice.

### What if a notification post fails to load?

The [notification source](notes/OuterSources.md) and [deduplication filter](notes/OuterFilters.md) both check whether the request names a post. If the lookup returns an error or finds nothing, the source supplies no notification item. The filter still removes ordinary copies of the post and plain reposts of it.

The [notification origin proof](notes/PushOrigin.md) traces each selected notification item back to a successful lookup of the requested post ID in that request. Under its assumptions, the selector cannot recreate a missing item. A successful lookup alone does not guarantee inclusion. For example, an ads-only request leaves the notification out.

In a [Lean example using the published selector](OuterComposition.lean), the same post appears as an ordinary post when the request names no notification, as a notification item when the lookup succeeds, and in neither form when the lookup fails. A reference to the post can still appear in a reply, a quote, a video carousel or an ad.

### Can an ad change the order of two ordinary posts?

Yes. In a [six-post example](notes/BlenderPath.md#one-feed) using the published `slot_spread` setting, an ad goes after post 1. Its placement rules prevent it from sitting beside post 2. The selector puts post 3 next to the ad and moves post 2 below post 3. Their relative order changes even though the selector received the posts in ranked order. The example uses supplied brand-safety labels. It does not measure how often this happens.

On a [full page of 35 posts](notes/BlenderPath.md#a-full-page), a swap can also determine which post drops out. In one test, only posts 1 and 35 can sit next to the ad. Post 35 swaps places with post 2. The ad takes one of the 35 places, leaving post 2 outside the cut. With the same posts and no ad, the selector keeps all 35 in order. Lean and compiled Rust agree on both runs.

### How many posts does ad placement remove?

Under the [conditions of the slot-spread proof](notes/SlotSpread.md), start with up to 35 ordinary posts and count only ads the selector actually includes. With 30 posts, five ads fit and a sixth displaces one post. With 35 posts, six ads displace six. Which posts fall outside the cut depends on the swaps.

The selector includes at most nine ads under these conditions. Looking only at posts and ads, each ad has a post on both sides and at least three posts separate consecutive ads. Neither neighbor can have the `HighRisk` label. The proof takes those labels as inputs.

This count applies at the selector. In a [paired example](notes/AdLoadPath.md#pages-run-by-the-kernel) with 35 posts and 12 ad candidates, the selector keeps 26 posts and nine ads. With 13 prompts the list fits exactly in 48 places. With 14 prompts the last post falls outside the cut, leaving 25 posts, nine ads and 14 prompts. The extra prompt accounts for the tenth missing post. The example uses chosen inputs. It does not measure which ads viewers see or how often the service supplies 14 prompts.

At the declared defaults, the ad-placement function returns the same settings for Premium and other viewers. The ad service can still supply different ads, and X's live switch values are unknown.

### Does a For You response stop at 48 items?

The pipeline selects at most 48 items, including at most 35 ordinary posts. An item can also be an ad, a prompt or another module. Under the published defaults, the server's extra explanation features are off and it returns that list unchanged.

In a [debug example](notes/FeedLimit.md#a-request-that-gets-84), the pipeline returns 35 posts and 13 prompts. With three nondefault switches enabled, the server adds a separate explanatory card below each post and a trace frame at the top. That makes 84 items, still just 35 ordinary posts. The example assumes that all 35 posts have ranking details for the cards and the card service responds in time.

The published [ranker startup configuration](VERIFICATION.md#ranker-startup) has configuration sync off. Without the ranking details, the server can add the trace frame alone, for a maximum of 49 items when tracing is enabled. X's deployed settings are unknown.

### Positions

`RequestFlow.Connected` keeps the position numbers that the blender wrote. X's served-post filter can move or drop items, and it then writes new numbers. That filter is off by default.

`positions_do_not_connect` in [FeedComposition](FeedComposition.lean) gives an output that `Connected` excludes. `composed_connected` proves that positions are the only difference. Use `Composed` for a claim about positions. The [timeline builder](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/mod.rs#L77-L154) passes positions to the entry builders, then assigns final sort indexes from the order of the entries. Renumbering alone leaves that order unchanged.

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
