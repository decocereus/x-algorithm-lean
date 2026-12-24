# Third-party code

This repository contains text copied from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), commit `706805eb64838b32149655d53aad106794f71122`. Upstream publishes it under the [Apache License 2.0](licenses/x-algorithm-LICENSE.txt). The copy of that license here is unchanged.

The Apache License applies to the upstream material below. This file does not grant a license for the rest of the repository, which has no license of its own yet. The project is not affiliated with or endorsed by X or xAI.

## What is copied

| File here | Upstream text |
| --- | --- |
| [AccountRules.lean](AccountRules.lean) | All of `safety-label-user-agg/postToUserLabelRules.strato` |
| [AccountEvents.lean](AccountEvents.lean) | All of `safetyLabelToUserLevelAggregationV2Processor.strato` and `safetyLabelToUserLevelAggregationV2Forwarder.strato` in `safety-label-user-agg/` |
| [Activation.lean](Activation.lean), between the `GENERATED` markers | `enable` methods, helpers and parameter declarations from `home-mixer/` and `candidate-pipeline/` |
| [ServerProof/Source.lean](ServerProof/Source.lean) | Request handlers, query construction, frames and pipeline wrappers from `home-mixer/{server,for_you_server,models/query,params/config,util/under_the_hood,util/heads_card}.rs` and `candidate-pipeline/{candidate_pipeline,pipeline_summary}.rs` |
| [ServerProof/Edited.lean](ServerProof/Edited.lean) | Deliberately modified variants of the server excerpts. Each `edited_item` declaration names its source and the replacement used to test that a behavior change is detected. |
| [ServerProof/Refused.lean](ServerProof/Refused.lean) | `TimelineType::for_request` from `home-mixer/clients/served_history_client.rs` and a modified version for testing Rust pattern matching |
| [HandlerProof/Source.lean](HandlerProof/Source.lean) | Request handlers and pipeline calls from `home-mixer/server.rs`, `home-mixer/{following_feed,ranked_following_feed,scored_posts,phoenix_scores}_server.rs` and `candidate-pipeline/candidate_pipeline.rs` |
| [HandlerProof/Edited.lean](HandlerProof/Edited.lean) | Deliberately modified variants of the handler excerpts. Each `edited_handler` names its source and the replacement used in the test. |
| [PathProof/Source.lean](PathProof/Source.lean) | Scored post retrieval and the default source runner from `home-mixer/sources/scored_posts_source.rs` and `candidate-pipeline/source.rs` |
| [PathProof/Edited.lean](PathProof/Edited.lean) | Deliberately modified variants of `home-mixer/sources/scored_posts_source.rs` used to test changes to the response |
| [OutputProof/SourcePosts.lean](OutputProof/SourcePosts.lean) | Post conversion and account names from `home-mixer/scored_posts_server.rs` and `home-mixer/models/candidate.rs` |
| [OutputProof/SourceTimeline.lean](OutputProof/SourceTimeline.lean) | Timeline and pagination logic from `home-mixer/util/urt/{mod,cursors}.rs` and `home-mixer/util/heads_card.rs` |
| [OutputProof/SourceItems.lean](OutputProof/SourceItems.lean) | Entry construction from `home-mixer/util/urt/{post,convo,frame,push_to_home}_marshaller.rs` |
| [OutputProof/SourceModules.lean](OutputProof/SourceModules.lean) | Module construction from `home-mixer/util/urt/{video_carousel,wtf,feed_survey}_marshaller.rs` |
| [OutputProof/SourceAds.lean](OutputProof/SourceAds.lean) and [SourcePrompts.lean](OutputProof/SourcePrompts.lean) | Ad and prompt handling from `home-mixer/util/urt/{ad,prompt}_marshaller.rs` |
| [OutputProof/Edited.lean](OutputProof/Edited.lean) | Test variants of these excerpts. Each `edited_output` declaration identifies the original and the replacement text. |
| [NetworkProof/Source.lean](NetworkProof/Source.lean) | Query updates from `home-mixer/query_hydrators/*.rs` and cache key calls from `home-mixer/query_hydrators/cached_posts_query_hydrator.rs` and `home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs` |
| [NetworkProof/Example.lean](NetworkProof/Example.lean) | A test variant of `home-mixer/query_hydrators/blocked_user_ids_query_hydrator.rs` with an extra assignment to `in_network_only` |
| [FieldProof/Source.lean](FieldProof/Source.lean) | The 35 `hydrate` methods from `home-mixer/query_hydrators/*.rs` |
| [FieldProof/Example.lean](FieldProof/Example.lean) | Test variants of the blocked-user update and followed-user lookup from `home-mixer/query_hydrators/{blocked_user_ids,followed_user_ids}_query_hydrator.rs` |
| [FieldProof/Served.lean](FieldProof/Served.lean) | A test variant of `hydrate` from `home-mixer/query_hydrators/served_history_query_hydrator.rs` that treats an error as an empty history |
| [HistoryProof/Source.lean](HistoryProof/Source.lean) | Served-history lookup, entry construction and configuration from `home-mixer/query_hydrators/served_history_query_hydrator.rs`, `home-mixer/clients/served_history_client.rs`, `home-mixer/side_effects/update_served_history_side_effect.rs` and `home-mixer/params/param.rs` |
| [HistoryProof/Facts.lean](HistoryProof/Facts.lean) | Test variant of `recently_served_ids` from `home-mixer/query_hydrators/served_history_query_hydrator.rs` with a strict time cutoff |
| [HistoryProof/Feed.lean](HistoryProof/Feed.lean) | Test variants of `TimelineType::for_request` from `home-mixer/clients/served_history_client.rs` with a changed match arm and an early wildcard |
| [CacheProof/Source.lean](CacheProof/Source.lean) | Cache writes, reads and network labels from `home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs`, `home-mixer/query_hydrators/cached_posts_query_hydrator.rs` and `home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs` |
| [CacheProof/Edited.lean](CacheProof/Edited.lean) | Test variants of the cache and network label excerpts with altered selection, thresholds, expiry and follow checks |
| [FollowingProof/Source.lean](FollowingProof/Source.lean) | Following source methods from `home-mixer/sources/{reverse_chron_posts,following_night_owl}_source.rs`, helpers from `home-mixer/models/{query,candidate}.rs`, limits from `home-mixer/params/config.rs` and methods from `home-mixer/query_hydrators/{served_history,past_request_timestamps,followed_user_ids}_query_hydrator.rs` |
| [FollowingProof/Edited.lean](FollowingProof/Edited.lean) | Deliberately altered versions of the eligibility check, retrieval and post conversion in `home-mixer/sources/reverse_chron_posts_source.rs` |
| [ReplyProof/Source.lean](ReplyProof/Source.lean) | Reply collection and selection from `home-mixer/sources/thunder_source.rs` and `home-mixer/candidate_hydrators/following_replied_users_hydrator.rs` |
| [ReplyProof/Edited.lean](ReplyProof/Edited.lean) | Test variants of the two reply components with changes to the shared data, account exclusions and output limit |
| [SharedTimelineProof/Edited.lean](SharedTimelineProof/Edited.lean) | Test variants of post conversion and reply context handling from `home-mixer/scored_posts_server.rs` and `home-mixer/util/urt/{mod,convo_marshaller}.rs` |
| [OuterFilterProof/Source.lean](OuterFilterProof/Source.lean) | Feed filters from `home-mixer/filters/{organic_same_author_ad,push_to_home_dedup,ad_adjacent_served}_filter.rs` |
| [OuterFilterProof/Edited.lean](OuterFilterProof/Edited.lean) | Deliberately altered variants of those three filters for comparison tests |
| [OuterSourceProof/Source.lean](OuterSourceProof/Source.lean) | Excerpts from `home-mixer/sources/{ads,who_to_follow,prompts,push_to_home,jetfuel_frame,jetfuel_direct_frame,feed_survey}_source.rs`, `home-mixer/frames/request.rs` and `home-mixer/params/config.rs` |
| [OuterSourceProof/Edited.lean](OuterSourceProof/Edited.lean) | Modified versions of the ad and notification sources used to test which items can enter the feed |
| [BlenderProof/SourceSelector.lean](BlenderProof/SourceSelector.lean) | Selector and module insertion code from `candidate-pipeline/selector.rs`, `home-mixer/selectors/{blender_selector,mod}.rs`, `home-mixer/ads/mod.rs` and `home-mixer/params/config.rs` |
| [BlenderProof/SourceSlots.lean](BlenderProof/SourceSlots.lean) and [SourceLeast.lean](BlenderProof/SourceLeast.lean) | Ad placement and load calculations from `home-mixer/ads/{slot_spread_blender,user_load,least_movement_blender}.rs` |
| [BlenderProof/SourceOthers.lean](BlenderProof/SourceOthers.lean) | Other ad placement rules from `home-mixer/ads/{partition_organic,safe_gap,multi_risk,time_gap}_blender.rs` |
| [BlenderProof/SourceUtil.lean](BlenderProof/SourceUtil.lean) | Helpers from `home-mixer/ads/{util,drops,neighbours}.rs` |
| [BlenderProof/Changed.lean](BlenderProof/Changed.lean) | Modified selector and insertion methods used to test changes in the feed |
| [OuterCompositionProof/Changed.lean](OuterCompositionProof/Changed.lean) | A modified version of `partition_feed_items` from `home-mixer/selectors/blender_selector.rs` for testing what happens when the selector ignores a notification |
| [PushProof/Changed.lean](PushProof/Changed.lean) | Test variants of `insert_feed_survey` and `pin_push_to_home` from `home-mixer/selectors/blender_selector.rs` and `select_ads_only` from `home-mixer/selectors/mod.rs` |
| [SlotProof/Changed.lean](SlotProof/Changed.lean) | Modified versions of `blend`, `spread_slots` and `assign` in `home-mixer/ads/slot_spread_blender.rs` for checking changes to placement and truncation |
| [LoadProof/Source.lean](LoadProof/Source.lean) | Ad load, query helpers and parameter declarations from `home-mixer/ads/user_load.rs`, `home-mixer/models/query.rs` and `home-mixer/params/param.rs`. The last four helpers are local models of library functions. |
| [WiringProof/Source.lean](WiringProof/Source.lean) | Constructors and trait implementations from `home-mixer/candidate_pipeline/*.rs`, default methods from `candidate-pipeline/candidate_pipeline.rs` and limits from `home-mixer/params/config.rs` |
| [Bridge/SourceFilters.lean](Bridge/SourceFilters.lean) | Filters and helpers from `home-mixer/` and `candidate-pipeline/` |
| [PartitionFilterProof/Source.lean](PartitionFilterProof/Source.lean) | 19 unmodified `impl Filter` blocks from `home-mixer/filters/*.rs`. Each block names its source file. |
| [FilterMissingProof/](FilterMissingProof/) | The five Source files contain 17 excerpts from home-mixer/filters in the pinned X source. Each excerpt names its Rust file. |
| [TopicFilterProof/Source.lean](TopicFilterProof/Source.lean) | Five Rust methods from `home-mixer/filters/topic_ids_filter.rs` and `home-mixer/models/query.rs` |
| [TopicHydrationProof/Source.lean](TopicHydrationProof/Source.lean) | Six Rust items from `home-mixer/candidate_hydrators/filtered_topics_hydrator.rs`, `home-mixer/models/candidate_features.rs` and `home-mixer/filters/topic_ids_filter.rs` |
| [TopicHierarchyProof/Source.lean](TopicHierarchyProof/Source.lean) | TopicIdExpansion constants and functions from `home-mixer/filters/topic_ids_filter.rs` |
| [CarouselSelectionProof/Source.lean](CarouselSelectionProof/Source.lean) | Carousel selection from `home-mixer/util/video_carousel.rs`, helpers from `home-mixer/models/candidate.rs` and two limits from `home-mixer/params/config.rs` |
| [StageProof/Source.lean](StageProof/Source.lean) | Pipeline execution methods from `candidate-pipeline/candidate_pipeline.rs` |
| [RouteProof/Wiring.lean](RouteProof/Wiring.lean) | Source construction in `home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs` and cached-post methods in `home-mixer/sources/cached_posts_source.rs` and `home-mixer/query_hydrators/cached_posts_query_hydrator.rs` |
| [HydrationProof/Source.lean](HydrationProof/Source.lean) and [HydrationProof/PublishedSource.lean](HydrationProof/PublishedSource.lean) | Source and hydration methods from `candidate-pipeline/` and field updates from `home-mixer/candidate_hydrators/` |
| [TimelineProof/Source.lean](TimelineProof/Source.lean) | Timeline rules from `visibility-filtering/rules/`, visibility hydrators from `home-mixer/candidate_hydrators/` and the action check in `home-mixer/filters/vf_filter.rs` |
| [DecisionProof/Source.lean](DecisionProof/Source.lean) and [DecisionProof/MustHave.lean](DecisionProof/MustHave.lean) | Rule evaluation, ordering, context and verdict excerpts from `visibility-filtering/rules/`, `visibility-filtering/hydration/{hydrator,inventory}.rs` and `visibility-filtering/models/verdict.rs` |
| [GuardProof/SourceModels.lean](GuardProof/SourceModels.lean), [SourceRules.lean](GuardProof/SourceRules.lean) and [SourceCompiled.lean](GuardProof/SourceCompiled.lean) | Excerpts from `visibility-filtering/hydration/hydrator.rs`, `visibility-filtering/models/`, `visibility-filtering/params.rs`, `visibility-filtering/rules/` and `visibility-filtering-client/search.rs` |
| [Bridge/SourceValue.lean](Bridge/SourceValue.lean) | Scoring code from `xai-value-model/` and `vm-ranker/scoring/value_model.rs` |
| [Bridge/SourceParams.lean](Bridge/SourceParams.lean) | Parameter declarations from `vm-ranker/params.rs` |
| [ColdProof/Source.lean](ColdProof/Source.lean) | Author cold-start selection, topic detection and defaults from `home-mixer/scorers/author_cold_start.rs`, `home-mixer/models/query.rs` and `home-mixer/params/param.rs` |
| [OutcomeProof/Source.lean](OutcomeProof/Source.lean) | Ranker calls and score updates from `home-mixer/scorers/{vm_ranker,vm_ranker_request,phoenix_scorer,immersive_video_scorer,page_decode_rerank_scorer,page_rl_exploration_scorer}.rs`, `home-mixer/models/query.rs`, `home-mixer/params/param.rs` and `candidate-pipeline/scorer.rs` |
| [OutcomeProof/Edited.lean](OutcomeProof/Edited.lean) | Modified versions of `home-mixer/scorers/vm_ranker.rs` used to test the response, retry and fallback rules |
| [AttachProof/Source.lean](AttachProof/Source.lean) | Prediction and video scoring, carousel eligibility, original post IDs and the scoring loop from `home-mixer/scorers/{phoenix_scorer,immersive_video_scorer}.rs`, `home-mixer/util/video_carousel.rs`, `home-mixer/models/candidate.rs` and `candidate-pipeline/candidate_pipeline.rs` |
| [AttachProof/Ids.lean](AttachProof/Ids.lean) | Request and response fields from `home-mixer/models/candidate.rs`, `home-mixer/scorers/vm_ranker_request.rs` and `vm-ranker/scoring/mod.rs` |
| [AttachProof/Edited.lean](AttachProof/Edited.lean) | Modified versions of the two prediction scorers, the pipeline scoring loop and `home-mixer/scorers/vm_ranker.rs` used to test how changes affect the results |
| [RequestPathProof/Source.lean](RequestPathProof/Source.lean) | Request construction, payloads, labels and flags from `home-mixer/scorers/{vm_ranker_request,vm_ranker_debias_payload,vm_ranker_engagement_labels}.rs`, `home-mixer/models/{candidate,query}.rs` and `home-mixer/util/{heads_card,under_the_hood}.rs` |
| [ReplyPathProof/Source.lean](ReplyPathProof/Source.lean) | Ranking, server settings, response construction and scoring stages from `vm-ranker/{ranking_config,ranker_service}.rs` and `vm-ranker/scoring/{mod,negativity_demotion,content_dedup,critic}.rs` |
| [ReplyPathProof/Edited.lean](ReplyPathProof/Edited.lean) | Modified excerpts of the ranker and service code used to test whether the proofs detect changes in behavior |
| [RankOrderProof/Edited.lean](RankOrderProof/Edited.lean) | Fragments of `vm-ranker/scoring/mod.rs` used to exchange the order of content deduplication and the critic in two modified copies of `rank` |
| [RankSitesProof/Edited.lean](RankSitesProof/Edited.lean) | Modified excerpt of `vm-ranker/scoring/mod.rs` for a test that discards a second value model result |
| [ReplyPathProof/Closing.lean](ReplyPathProof/Closing.lean) | The final expression of `rank_with_memo` from `vm-ranker/scoring/dpp_model.rs`. This project supplies the surrounding function signature. |
| [RoundTripProof/Edited.lean](RoundTripProof/Edited.lean) | Modified excerpts of `candidate` from `home-mixer/scorers/vm_ranker_request.rs` and `ranked_candidates` from `vm-ranker/scoring/mod.rs` for testing request and reply changes |
| [LocalValueProof/Source.lean](LocalValueProof/Source.lean) | Local weights, predictions, video eligibility and request fields from `home-mixer/scorers/value_model.rs`, `home-mixer/util/candidates_util.rs` and `home-mixer/scorers/vm_ranker_request.rs` |
| [PageProof/Source.lean](PageProof/Source.lean) | Page decode, exploration and parameter declarations from `home-mixer/scorers/page_decode_rerank_scorer.rs`, `home-mixer/scorers/page_rl_exploration_scorer.rs` and `home-mixer/params/param.rs` |
| [PageProof/Changed.lean](PageProof/Changed.lean) | Modified versions of functions from the two page scorers used to test whether Lean detects changes to the Rust code |
| [LateSelectionProof/Source.lean](LateSelectionProof/Source.lean) | Filter execution, video and carousel rules and result size from `candidate-pipeline/filter.rs`, `home-mixer/filters/{ancestor_video_filter,video_carousel_filter}.rs`, `home-mixer/util/video_carousel.rs` and `home-mixer/params/config.rs` |
| [ScoringInputProof/Source.lean](ScoringInputProof/Source.lean) | Request handling and input preparation from `vm-ranker/ranking_config.rs`, `vm-ranker/scoring/{value_model,mod}.rs` and `xai-value-model/{inputs,proto,scoring}.rs` |
| [SelectorProof/Source.lean](SelectorProof/Source.lean) | `sort` from `candidate-pipeline/selector.rs` and the identical `score` methods in `home-mixer/selectors/top_k_score_selector.rs` and `home-mixer/selectors/passthrough_selector.rs` |
| [TopKProof/Source.lean](TopKProof/Source.lean) | Selector methods and statistics from `candidate-pipeline/selector.rs`, and excerpts from `home-mixer/selectors/top_k_score_selector.rs`, `home-mixer/util/video_carousel.rs` and `home-mixer/sources/sid_source.rs` |
| [PythonSource/Text.lean](PythonSource/Text.lean) | All of `adult-content/calibration.py` and `clip/modules.py`. Parts of `clip/utils/model_utils.py`, `clip/utils/train_utils.py`, `pnsfwmedia/model_experimental.py` and `phoenix/xrex/models/page_rl.py` |
| [ScalaSource/Source.lean](ScalaSource/Source.lean) | Members of nine files in `simclusters/simclusters_v2/` and `simclusters/simclustersann/` |

The Lean files store excerpts as strings. The matching scripts in `checks/` compare the originals with upstream. The modified variants listed above are separate test inputs.

Smaller uses:

- Scripts in `checks/`, `check.py` and `filter_checks.py` quote short lines and signatures to find code in a checkout. They read the rest from the checkout when they run.
- The other Lean models restate upstream logic by hand. The blocks marked `GENERATED` in [Visibility.lean](Visibility.lean) are tables derived from the Rust rules.
- [Inventory/](Inventory) holds upstream paths, hashes, names and conditions.

## Upstream notices

`phoenix/xrex/models/page_rl.py` starts with this header, also recorded in the generated Lean module:

```text
SPDX-License-Identifier: Apache-2.0
Copyright 2026 X.AI Corp.
```

The other copied files have no copyright header upstream.

Upstream has no `NOTICE` at its root. Its nested notices cover code that is not copied here:

| Upstream file | Covers |
| --- | --- |
| [phoenix/NOTICE](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/NOTICE) and [THIRD_PARTY_NOTICES.md](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/THIRD_PARTY_NOTICES.md) | `xrex/cutedsl/` and `xrex/pallas/ranker_attention.py`, derived from flash-attention, CUTLASS, QuACK and jax-triton |
| [phoenix/xrex/cutedsl/quack/LICENSE](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/cutedsl/quack/LICENSE) | QuACK |
| [abuse-ledger-service/NOTICE](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/abuse-ledger-service/NOTICE) | `src/tls.rs`, derived from tokio-postgres-rustls |

If a later change copies any of those files, add the matching notice here.

## Additional attribution

X's `clip/modules.py` has no file-level notice identifying the origin of its `LayerNorm` and `PositionwiseFeedForward` classes. They resemble [The Annotated Transformer](https://nlp.seas.harvard.edu/annotated-transformer/). We include [Alexander Rush's MIT notice](licenses/annotated-transformer-LICENSE.txt) as a precaution, copied from [the reference repository](https://github.com/harvardnlp/annotated-transformer/blob/debc9fd747bb2123160a98046ad1c2d4da44a567/LICENSE). The upstream history does not establish that these classes came from that repository.
