import WiringProof.Syntax

/-!
The text of the six pipelines, the defaults of `CandidatePipeline` that they may override, and the constants that
limit a response. The attributes in front of an item are not part of it. `checks/PipelineWiring.py` compares each
text with upstream.
-/
-- Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
namespace WiringProof.Src
set_option maxRecDepth 100000

-- home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs
wiring_item forYouBuild r##"    fn build(
        scored_posts_server: Arc<ScoredPostsServer>,
        strato_client: Arc<dyn StratoClient + Send + Sync>,
        jetfuel_client: Arc<dyn JetfuelClient>,
        ad_index_client: Arc<dyn AdIndexClient + Send + Sync>,
        ads_injection_logging: AdsInjectionLoggingSideEffect,
        funnel_trace: FunnelTraceSideEffect,
        served_ad_history: ServedAdHistoryCacheSideEffect,
        publish_seen_ids: PublishSeenIdsToKafkaSideEffect,
        served_candidates: ServedCandidatesKafkaSideEffect,
        client_events: ClientEventsKafkaSideEffect,
        served_event: ServedEventKafkaSideEffect,
        video_carousel_candidates: VideoCarouselCandidatesKafkaSideEffect,
        served_history_client: Arc<dyn ServedHistoryClient>,
        who_to_follow_client: Arc<dyn WhoToFollowClient + Send + Sync>,
        prompts_client: Arc<dyn PromptsClient + Send + Sync>,
        past_request_timestamps_client: Arc<dyn PastRequestTimestampsClient>,
        tes_client: Arc<dyn TESClient + Send + Sync>,
        reply_mixer_client: Arc<dyn ReplyMixerClient>,
        served_slate_cache: ServedSlateCacheSideEffect,
        user_demographics_client: Arc<dyn UserDemographicsClient>,
        video_carousel_seen_redis_client: Arc<dyn RedisClient + Send + Sync>,
    ) -> Self {
        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![
            Box::new(ServedHistoryQueryHydrator::from_client(Arc::clone(
                &served_history_client,
            ))),
            Box::new(PastRequestTimestampsQueryHydrator::new(Arc::clone(
                &past_request_timestamps_client,
            ))),
            Box::new(FrameDismissalQueryHydrator {
                strato_client: Arc::clone(&strato_client),
            }),
            Box::new(UnderTheHoodSettingQueryHydrator {
                strato_client: Arc::clone(&strato_client),
            }),
            Box::new(AdsUserStateQueryHydrator {
                inner: UserDemographicsQueryHydrator {
                    client: user_demographics_client,
                },
            }),
        ];

        let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec![
            Box::new(ScoredPostsSource {
                scored_posts_server,
            }),
            Box::new(AdsSource { ad_index_client }),
            Box::new(WhoToFollowSource {
                who_to_follow_client,
            }),
            Box::new(PromptsSource { prompts_client }),
            Box::new(PushToHomeSource {
                tes_client,
                reply_mixer_client,
            }),
            Box::new(JetfuelFrameSource {
                strato_client: Arc::clone(&strato_client),
            }),
            Box::new(JetfuelDirectFrameSource { jetfuel_client }),
            Box::new(FeedSurveySource),
        ];

        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![
            Box::new(OrganicSameAuthorAdFilter),
            Box::new(PushToHomeDedupFilter),
        ];

        let selector = BlenderSelector::new();

        let side_effects: Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> =
            Arc::new(vec![
                Box::new(ads_injection_logging),
                Box::new(funnel_trace),
                Box::new(served_ad_history),
                Box::new(publish_seen_ids),
                Box::new(served_candidates),
                Box::new(client_events),
                Box::new(served_event),
                Box::new(video_carousel_candidates),
                Box::new(ResponseStatsSideEffect),
                Box::new(UpdatePastRequestTimestampsSideEffect::new(
                    past_request_timestamps_client,
                )),
                Box::new(UpdateServedHistorySideEffect::new(Arc::clone(
                    &served_history_client,
                ))),
                Box::new(TruncateServedHistorySideEffect::new(served_history_client)),
                Box::new(served_slate_cache),
                Box::new(FrameDismissalSideEffect { strato_client }),
            ]);

        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> =
            vec![Box::new(AdAdjacentServedFilter)];

        let dependent_query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> =
            vec![Box::new(VideoCarouselTapperQueryHydrator {
                redis_client: video_carousel_seen_redis_client,
            })];

        Self {
            query_hydrators,
            dependent_query_hydrators,
            sources,
            filters,
            selector,
            post_selection_filters,
            side_effects,
        }
    }"##

wiring_item forYouImpl r##"impl CandidatePipeline<ScoredPostsQuery, FeedItem> for ForYouCandidatePipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.query_hydrators
    }

    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.dependent_query_hydrators
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, FeedItem>>] {
        &self.sources
    }

    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, FeedItem> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        params::FOR_YOU_MAX_RESULT_SIZE
    }
}"##

-- home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs
wiring_item phoenixBuild r##"    pub(crate) async fn build_with_clients(
        user_action_aggregation_client: Arc<dyn UserActionAggregationClient + Send + Sync>,
        phoenix_client: Arc<dyn PhoenixPredictionClient + Send + Sync>,
        phoenix_retrieval_client: Arc<dyn PhoenixRetrievalClient + Send + Sync>,
        thunder_client: Arc<ThunderClient>,
        thunder_capi_client: Option<Arc<dyn ThunderCapiClient + Send + Sync>>,
        strato_client: Arc<dyn StratoClient + Send + Sync>,
        tweet_mixer_client: Arc<dyn TweetMixerClient>,
        simclusters_ann_client: Arc<dyn SimClustersAnnClient + Send + Sync>,
        simclusters_ann_cache_client: Arc<dyn SimClustersAnnCacheClient>,
        tes_client: Arc<dyn TESClient + Send + Sync>,
        media_info_cache_client: Arc<dyn MediaInfoCacheClient + Send + Sync>,
        gizmoduck_client: Arc<dyn GizmoduckClient + Send + Sync>,
        strato_vf_client: Arc<dyn VfClient + Send + Sync>,
        xai_vf_client: Arc<dyn VfClient + Send + Sync>,
        redis_client: Arc<dyn RedisClient + Send + Sync>,
        phoenix_kafka_client: Arc<dyn KafkaPublisherClient>,
        logged_scored_candidates_kafka_client: Arc<dyn KafkaPublisherClient>,
        reranking_kafka_client: Arc<dyn KafkaPublisherClient>,
        retrieval_candidates_kafka_client: Arc<dyn KafkaPublisherClient>,
        socialgraph_client: Arc<dyn SocialGraphClientOps>,
        vm_ranker_client: Arc<dyn VMRankerClient>,
        vf_safety_labels_client: Arc<dyn TweetSafetyLabelClient>,
        phoenix_request_cache_redis_atla_client: Arc<dyn RedisClient + Send + Sync>,
        phoenix_request_cache_redis_pdxa_client: Arc<dyn RedisClient + Send + Sync>,
        teacher_cache_redis_client: Arc<dyn RedisClient + Send + Sync>,
        impression_bloom_filter_client: Arc<dyn ImpressionBloomFilterClient>,
        ip_client: Arc<GeoIpLocationClient>,
        user_demographics_client: Arc<dyn UserDemographicsClient>,
        user_inferred_gender_store_client: Arc<dyn UserInferredGenderStoreClient>,
        user_inferred_gender_grpc_client: Arc<dyn GenderPredictionGrpcClient>,
        impressed_posts_client: Arc<dyn ImpressedPostsClient>,
        engagement_counts_client: Arc<dyn EngagementCountsClient>,
        author_engagement_counts_client: Arc<dyn AuthorEngagementCountsClient>,
        post_engagers_client: Arc<dyn PostEngagersClient>,
        followed_grok_topics_client: Arc<dyn FollowedGrokTopicsStoreClient>,
        followed_starter_packs_client: Arc<dyn FollowedStarterPacksStoreClient>,
        user_installed_apps_client: Arc<dyn UserInstalledAppsStoreClient>,
        recent_search_queries_client: Arc<dyn RecentSearchQueriesStoreClient>,
        engagement_signals_client: Arc<dyn EngagementSignalsClient>,
        feature_switches: Arc<FeatureSwitches>,
        vm_ranker_xds: &super::VmRankerXdsConfig,
        sid_client: Arc<dyn SidClient>,
        sid_retrieval_client: Arc<dyn SidRetrievalClient>,
        popular_authors: Arc<PopularAuthorsCache>,
        popular_posts: Arc<PopularPostsCache>,
        author_brand_safety_client: Arc<dyn AuthorBrandSafetyClient>,
        post_v8_search_embedding_client: Arc<dyn PostV8SearchEmbeddingClient>,
        video_carousel_seen_redis_client: Arc<dyn RedisClient + Send + Sync>,
        device_accounts_redis_client: Arc<dyn RedisClient + Send + Sync>,
        user_history_labels_client: Arc<dyn UserHistoryLabelsClient>,
    ) -> PhoenixCandidatePipeline {
        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![
            Box::new(ScoringSequenceQueryHydrator::new(
                user_action_aggregation_client.clone(),
            )),
            Box::new(ImmersiveScoringSequenceQueryHydrator::new(
                user_action_aggregation_client.clone(),
            )),
            Box::new(RetrievalSequenceQueryHydrator::new(
                user_action_aggregation_client.clone(),
            )),
            Box::new(RecentViewsQueryHydrator {
                user_action_aggregation_client: user_action_aggregation_client.clone(),
                strato_client: strato_client.clone(),
            }),
            Box::new(BlockedUserIdsQueryHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(MutedUserIdsQueryHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(FollowedUserIdsQueryHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(SubscribedUserIdsQueryHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(CachedPostsQueryHydrator {
                redis_client: redis_client.clone(),
            }),
            Box::new(MutualFollowQueryHydrator {
                strato_client: strato_client.clone(),
            }),
            Box::new(UnderstoodLanguagesQueryHydrator {
                strato_client: strato_client.clone(),
            }),
            Box::new(UserDemographicsQueryHydrator {
                client: user_demographics_client,
            }),
            Box::new(FollowedGrokTopicsQueryHydrator::new(
                followed_grok_topics_client,
            )),
            Box::new(FollowedStarterPacksQueryHydrator::new(
                followed_starter_packs_client,
            )),
            Box::new(UserInstalledAppsQueryHydrator::new(
                user_installed_apps_client,
            )),
            Box::new(VideoCarouselCtrModelQueryHydrator::new(
                vm_ranker_client.clone(),
            )),
            Box::new(RecentSearchQueriesQueryHydrator::new(
                recent_search_queries_client,
            )),
            Box::new(ExplicitEngagementSignalsQueryHydrator::new(
                engagement_signals_client.clone(),
            )),
            Box::new(ImplicitEngagementSignalsQueryHydrator::new(
                engagement_signals_client,
            )),
            Box::new(ImpressionBloomFilterQueryHydrator {
                client: impression_bloom_filter_client.clone(),
            }),
            Box::new(CrossAccountSeenQueryHydrator {
                redis_client: device_accounts_redis_client.clone(),
                bloom_filter_client: impression_bloom_filter_client,
            }),
            Box::new(IpQueryHydrator { client: ip_client }),
            Box::new(VideoCarouselSeeLessOftenQueryHydrator {
                redis_client: video_carousel_seen_redis_client.clone(),
            }),
            Box::new(VideoCarouselBackoffQueryHydrator {
                redis_client: video_carousel_seen_redis_client.clone(),
            }),
            Box::new(VideoCarouselBackoffScheduleQueryHydrator {
                redis_client: video_carousel_seen_redis_client.clone(),
            }),
            Box::new(VideoCarouselSeenQueryHydrator {
                redis_client: video_carousel_seen_redis_client,
            }),
            Box::new(UserInferredGenderQueryHydrator::new(
                user_inferred_gender_store_client,
                user_inferred_gender_grpc_client,
            )),
            Box::new(UserNsfwConsumptionQueryHydrator {
                client: user_history_labels_client,
            }),
        ];

        let _impressed_posts_hydrator = ImpressedPostsQueryHydrator {
            client: impressed_posts_client,
        };

        let phoenix_source = Box::new(PhoenixSource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let phoenix_topics_source = Box::new(PhoenixTopicsSource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let phoenix_moe_source = Box::new(PhoenixMOESource {
            phoenix_retrieval_client: phoenix_retrieval_client.clone(),
        });
        let popular_video_source = Box::new(PopularVideoSource {
            phoenix_retrieval_client,
        });
        let popular_posts_source = Box::new(PopularPostsSource { popular_posts });
        let thunder_source = Box::new(ThunderSource {
            thunder_client,
            thunder_capi_client,
        });
        let tweet_mixer_source = Box::new(TweetMixerSource { tweet_mixer_client });
        let core_data_hydrator = CoreDataCandidateHydrator::new(tes_client.clone()).await;
        let simclusters_source = Box::new(SimclustersSource::new(
            simclusters_ann_client,
            simclusters_ann_cache_client,
            core_data_hydrator.clone(),
        ));
        let sid_source = Box::new(SidSource::new(
            sid_retrieval_client,
            core_data_hydrator.clone(),
        ));
        let cached_posts_source = Box::new(CachedPostsSource);
        let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> = vec![
            thunder_source,
            popular_posts_source,
            tweet_mixer_source,
            simclusters_source,
            phoenix_source,
            phoenix_topics_source,
            phoenix_moe_source,
            popular_video_source,
            sid_source,
            cached_posts_source,
        ];

        let hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(
                QuoteHydrator::new(
                    tes_client.clone(),
                    socialgraph_client.clone(),
                    media_info_cache_client.clone(),
                )
                .await,
            ),
            Box::new(core_data_hydrator),
            Box::new(PhoenixReplyAncestorsHydrator {
                tes_client: tes_client.clone(),
            }),
            Box::new(BidirectionalFollowHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(SubscriptionHydrator::new(tes_client.clone()).await),
            Box::new(MediaInfoHydrator::new(media_info_cache_client.clone()).await),
            Box::new(BlockedByHydrator::new(socialgraph_client).await),
            Box::new(FilteredTopicsHydrator::new(strato_client.clone())),
            Box::new(GizmoduckCandidateHydrator::new(gizmoduck_client).await),
            Box::new(LanguageCodeHydrator::new(tes_client.clone()).await),
            Box::new(EngagementCountsHydrator::new(engagement_counts_client.clone()).await),
            Box::new(AuthorEngagementCountsHydrator::new(
                author_engagement_counts_client.clone(),
            )),
            Box::new(SemanticIdHydrator::new(sid_client.clone())),
            Box::new(PostEngagersHydrator::new(post_engagers_client)),
            Box::new(SoftNsfwLabelHydrator::new(vf_safety_labels_client.clone())),
            Box::new(InNetworkCandidateHydrator),
        ];

        let author_rules = Arc::new(xai_feature_switches::AuthorRulesEvaluator::new(
            feature_switches,
        ));

        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(DropDuplicatesFilter),
            Box::new(ZeroFavCodivertFilter {
                author_rules: author_rules.clone(),
            }),
            Box::new(CoreDataHydrationFilter),
            Box::new(NewUserSoftNsfwFilter),
            Box::new(NonNsfwConsumerSoftNsfwFilter),
            Box::new(AgeFilter::new(Duration::from_secs(params::MAX_POST_AGE))),
            Box::new(SelfTweetFilter),
            Box::new(OONRetweetReplyFilter),
            Box::new(OONNsfwSimclustersFilter),
            Box::new(RetweetDeduplicationFilter),
            Box::new(IneligibleSubscriptionFilter),
            Box::new(PreviouslySeenPostsFilter),
            Box::new(PreviouslySeenPostsBackupFilter),
            Box::new(PreviouslyServedPostsFilter),
            Box::new(ViewerMutedKeywordFilter::new()),
            Box::new(AuthorSocialgraphFilter),
            Box::new(VideoFilter),
            Box::new(TopicIdsFilter),
            Box::new(NewUserMinEngagementFilter),
            Box::new(InventoryHoldoutFilter),
            Box::new(FavHoldoutFilter),
            Box::new(FairShareRankingFilter),
        ];

        let phoenix_scorer = Box::new(PhoenixScorer {
            dispatch: crate::util::egress::PredictionDispatch {
                client: phoenix_client.clone(),
                max_retries_key: "rust_home_mixer_phoenix_xds_max_retries",
                uncompressed_clusters_key: "rust_home_mixer_phoenix_xds_uncompressed_clusters_list",
            },
        });
        let author_cold_start = crate::scorers::author_cold_start::AuthorColdStart { author_rules };

        let xds_vm_ranker_client = super::build_vm_ranker_xds_client(vm_ranker_xds).await;
        let vm_ranker = Box::new(VMRanker {
            client: vm_ranker_client,
            xds_client: xds_vm_ranker_client,
            phoenix_dispatch: Some(crate::util::egress::PredictionDispatch {
                client: phoenix_client.clone(),
                max_retries_key: "rust_home_mixer_phoenix_xds_max_retries",
                uncompressed_clusters_key: "rust_home_mixer_phoenix_xds_uncompressed_clusters_list",
            }),
            author_cold_start,
            strato_client: strato_client.clone(),
            safety_label_client: vf_safety_labels_client.clone(),
        });
        let immersive_video_scorer = Box::new(ImmersiveVideoScorer {
            dispatch: crate::util::egress::PredictionDispatch {
                client: phoenix_client.clone(),
                max_retries_key: "rust_home_mixer_phoenix_xds_max_retries",
                uncompressed_clusters_key: "rust_home_mixer_phoenix_xds_uncompressed_clusters_list",
            },
        });
        let scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>> = vec![
            phoenix_scorer,
            immersive_video_scorer,
            vm_ranker,
            Box::new(PageDecodeRerankScorer),
            Box::new(PageRlExplorationScorer),
        ];

        let selector = TopKScoreSelector;

        let post_selection_hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(
                VFCandidateHydrator::new(strato_vf_client.clone(), xai_vf_client.clone()).await,
            ),
            Box::new(AdsBrandSafetyVfHydrator {
                client: vf_safety_labels_client,
                author_client: Some(author_brand_safety_client),
            }),
            Box::new(TweetTypeMetricsHydrator::new()),
            Box::new(FollowingRepliedUsersHydrator),
            Box::new(MutualFollowJaccardHydrator {
                strato_client: strato_client.clone(),
            }),
            Box::new(TopicFeedbackContextHydrator {
                strato_client: strato_client.clone(),
            }),
            Box::new(AiTrendFeedbackContextHydrator::new(strato_client.clone())),
            Box::new(VideoMediaHydrator::new(tes_client.clone())),
            Box::new(VideoEmbeddingHydrator::new(post_v8_search_embedding_client)),
            Box::new(AncestorVideoHydrator {
                media_info_cache_client,
            }),
            Box::new(ImmersiveAuthorEngagementCountsHydrator::new(
                author_engagement_counts_client,
            )),
            Box::new(ImmersivePostEngagementCountsHydrator::new(
                engagement_counts_client,
            )),
        ];

        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(VFFilter),
            Box::new(AncillaryVFFilter),
            Box::new(AncestorVideoFilter),
            Box::new(DedupConversationFilter),
            Box::new(VideoCarouselFilter),
        ];

        let side_effects: Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> =
            Arc::new(vec![
                Box::new(PhoenixExperimentsSideEffect::new(
                    phoenix_client,
                    phoenix_kafka_client,
                    logged_scored_candidates_kafka_client,
                    redis_client.clone(),
                    user_action_aggregation_client,
                )),
                Box::new(RerankingKafkaSideEffect::new(reranking_kafka_client)),
                Box::new(RetrievalCandidatesKafkaSideEffect::new(
                    retrieval_candidates_kafka_client,
                )),
                Box::new(RedisPostCandidateCacheSideEffect::new(redis_client)),
                Box::new(ScoredStatsSideEffect),
                Box::new(ResponseDiversityStatsSideEffect { sid_client }),
                Box::new(SerendipityStatsSideEffect),
                Box::new(AuthorServedMetricsSideEffect { popular_authors }),
                Box::new(MutualFollowStatsSideEffect),
                Box::new(DebugSideEffect),
                Box::new(PhoenixRequestCacheSideEffect::new(
                    phoenix_request_cache_redis_atla_client,
                    phoenix_request_cache_redis_pdxa_client,
                )),
                Box::new(TeacherScoreSideEffect::new(teacher_cache_redis_client)),
                Box::new(RecordDeviceAccountSideEffect::new(
                    device_accounts_redis_client,
                )),
            ]);

        PhoenixCandidatePipeline {
            query_hydrators,
            hydrators: Arc::new(hydrators),
            filters,
            sources,
            scorers,
            selector,
            post_selection_hydrators,
            post_selection_filters,
            side_effects,
        }
    }"##

wiring_item phoenixImpl r##"impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for PhoenixCandidatePipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.query_hydrators
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] {
        &self.sources
    }
    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.hydrators
    }

    fn spawned_hydrators(
        &self,
        _query: &ScoredPostsQuery,
    ) -> Option<SharedHydrators<ScoredPostsQuery, PostCandidate>> {
        Some(Arc::clone(&self.hydrators))
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] {
        &self.scorers
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.post_selection_hydrators
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        params::RESULT_SIZE
    }

    fn retain_retrieved_candidates(&self, query: &ScoredPostsQuery) -> bool {
        query.is_debug_request
    }
}"##

-- home-mixer/candidate_pipeline/ranked_following_candidate_pipeline.rs
wiring_item rankedFollowingBuild r##"    fn build(
        scored_posts_server: Arc<ScoredPostsServer>,
        ad_index_client: Arc<dyn AdIndexClient + Send + Sync>,
        served_history_client: Arc<dyn ServedHistoryClient>,
        past_request_timestamps_client: Arc<dyn PastRequestTimestampsClient>,
        ads_injection_logging: AdsInjectionLoggingSideEffect,
        funnel_trace: FunnelTraceSideEffect,
        served_ad_history: ServedAdHistoryCacheSideEffect,
        publish_seen_ids: PublishSeenIdsToKafkaSideEffect,
        served_candidates: ServedCandidatesKafkaSideEffect,
        client_events: ClientEventsKafkaSideEffect,
        served_event: ServedEventKafkaSideEffect,
        served_slate_cache: ServedSlateCacheSideEffect,
    ) -> Self {
        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![
            Box::new(ServedHistoryQueryHydrator::from_client(Arc::clone(
                &served_history_client,
            ))),
            Box::new(PastRequestTimestampsQueryHydrator::new(Arc::clone(
                &past_request_timestamps_client,
            ))),
        ];

        let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec![
            Box::new(ScoredPostsSource {
                scored_posts_server,
            }),
            Box::new(AdsSource { ad_index_client }),
        ];

        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> =
            vec![Box::new(OrganicSameAuthorAdFilter)];

        let selector = BlenderSelector::new();

        let side_effects: Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> =
            Arc::new(vec![
                Box::new(ads_injection_logging),
                Box::new(funnel_trace),
                Box::new(served_ad_history),
                Box::new(publish_seen_ids),
                Box::new(served_candidates),
                Box::new(client_events),
                Box::new(served_event),
                Box::new(ResponseStatsSideEffect),
                Box::new(UpdatePastRequestTimestampsSideEffect::new(
                    past_request_timestamps_client,
                )),
                Box::new(UpdateServedHistorySideEffect::new(Arc::clone(
                    &served_history_client,
                ))),
                Box::new(TruncateServedHistorySideEffect::new(served_history_client)),
                Box::new(served_slate_cache),
            ]);

        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![];

        Self {
            query_hydrators,
            sources,
            filters,
            selector,
            post_selection_filters,
            side_effects,
        }
    }"##

wiring_item rankedFollowingImpl r##"impl CandidatePipeline<ScoredPostsQuery, FeedItem> for RankedFollowingCandidatePipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.query_hydrators
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, FeedItem>>] {
        &self.sources
    }

    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, FeedItem> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        params::RANKED_FOLLOWING_MAX_RESULT_SIZE
    }
}"##

-- home-mixer/candidate_pipeline/following_candidate_pipeline.rs
wiring_item followingBuild r##"    fn build(
        ad_index_client: Arc<dyn AdIndexClient + Send + Sync>,
        served_history_client: Arc<dyn ServedHistoryClient>,
        past_request_timestamps_client: Arc<dyn PastRequestTimestampsClient>,
        socialgraph_client: Arc<dyn SocialGraphClientOps>,
        reverse_chron_pipeline: Arc<ReverseChronPostsPipeline>,
        who_to_follow_client: Arc<dyn WhoToFollowClient + Send + Sync>,
        prompts_client: Arc<dyn PromptsClient + Send + Sync>,
        ads_injection_logging: AdsInjectionLoggingSideEffect,
        funnel_trace: FunnelTraceSideEffect,
        served_ad_history: ServedAdHistoryCacheSideEffect,
        publish_seen_ids: PublishSeenIdsToKafkaSideEffect,
        served_candidates: ServedCandidatesKafkaSideEffect,
        client_events: ClientEventsKafkaSideEffect,
        served_event: ServedEventKafkaSideEffect,
    ) -> Self {
        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![
            Box::new(ServedHistoryQueryHydrator::from_client(Arc::clone(
                &served_history_client,
            ))),
            Box::new(PastRequestTimestampsQueryHydrator::new(Arc::clone(
                &past_request_timestamps_client,
            ))),
            Box::new(FollowedUserIdsQueryHydrator { socialgraph_client }),
        ];

        let sources: Vec<Box<dyn Source<ScoredPostsQuery, FeedItem>>> = vec![
            Box::new(ReverseChronPostsSource::new(reverse_chron_pipeline)),
            Box::new(AdsSource { ad_index_client }),
            Box::new(WhoToFollowSource {
                who_to_follow_client,
            }),
            Box::new(PromptsSource { prompts_client }),
        ];

        let hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>> = vec![];
        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![
            Box::new(OrganicSameAuthorAdFilter),
            Box::new(InvalidConversationModuleFilter),
        ];
        let selector = FollowingBlenderSelector::new();

        let side_effects: Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> =
            Arc::new(vec![
                Box::new(ads_injection_logging),
                Box::new(funnel_trace),
                Box::new(served_ad_history),
                Box::new(publish_seen_ids),
                Box::new(served_candidates),
                Box::new(client_events),
                Box::new(served_event),
                Box::new(ResponseStatsSideEffect),
                Box::new(UpdatePastRequestTimestampsSideEffect::new(
                    past_request_timestamps_client,
                )),
                Box::new(UpdateServedHistorySideEffect::new(Arc::clone(
                    &served_history_client,
                ))),
                Box::new(TruncateServedHistorySideEffect::new(served_history_client)),
            ]);

        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, FeedItem>>> = vec![];

        Self {
            query_hydrators,
            sources,
            hydrators,
            filters,
            selector,
            post_selection_filters,
            side_effects,
        }
    }"##

wiring_item followingImpl r##"impl CandidatePipeline<ScoredPostsQuery, FeedItem> for FollowingCandidatePipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.query_hydrators
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, FeedItem>>] {
        &self.sources
    }

    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &self.hydrators
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, FeedItem> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, FeedItem>>] {
        &[]
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, FeedItem>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, FeedItem>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        params::FOLLOWING_PIPELINE_RESULT_SIZE
    }
}"##

-- home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs
wiring_item reverseChronBuild r##"    async fn build(
        night_owl_client: Arc<dyn NightOwlClient>,
        tes_client: Arc<dyn TESClient + Send + Sync>,
        strato_vf_client: Arc<dyn VfClient + Send + Sync>,
        xai_vf_client: Arc<dyn VfClient + Send + Sync>,
        vf_safety_labels_client: Arc<dyn TweetSafetyLabelClient>,
        socialgraph_client: Arc<dyn SocialGraphClientOps>,
        author_brand_safety_client: Arc<dyn AuthorBrandSafetyClient>,
    ) -> Self {
        let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> =
            vec![Box::new(FollowingNightOwlSource {
                client: night_owl_client,
            })];

        let hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(CoreDataCandidateHydrator::new(Arc::clone(&tes_client)).await),
            Box::new(ConversationGapAncestorHydrator::new(Arc::clone(
                &tes_client,
            ))),
            Box::new(QuotedPostTextHydrator::new(tes_client)),
        ];

        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(FollowingRetweetDeduplicationFilter),
            Box::new(FollowingViewerMutedKeywordFilter::new()),
            Box::new(SelfReplyChainFilter),
        ];

        let post_selection_hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(FollowingBlockedByHydrator::new(socialgraph_client).await),
            Box::new(VFFollowingCandidateHydrator::new(
                strato_vf_client,
                xai_vf_client,
            )),
            Box::new(AdsBrandSafetyVfHydrator {
                client: vf_safety_labels_client,
                author_client: Some(author_brand_safety_client),
            }),
            Box::new(TweetTypeMetricsHydrator::new()),
        ];

        let post_selection_filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(AuthorSocialgraphFilter),
            Box::new(VFFilter),
            Box::new(AncillaryVFFilter),
        ];

        Self {
            sources,
            hydrators,
            filters,
            post_selection_hydrators,
            post_selection_filters,
            selector: PassthroughSelector,
            side_effects: Arc::new(vec![]),
        }
    }"##

wiring_item reverseChronImpl r##"impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for ReverseChronPostsPipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &[]
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] {
        &self.sources
    }

    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.hydrators
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] {
        &[]
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.post_selection_hydrators
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        FOLLOWING_POST_FETCH_SIZE
    }
}"##

-- home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs
wiring_item phoenixScoresBuild r##"    pub(crate) async fn build_with_clients(
        user_action_aggregation_client: Arc<dyn UserActionAggregationClient + Send + Sync>,
        phoenix_client: Arc<dyn PhoenixPredictionClient + Send + Sync>,
        tes_client: Arc<dyn TESClient + Send + Sync>,
        media_info_cache_client: Arc<dyn MediaInfoCacheClient + Send + Sync>,
        gizmoduck_client: Arc<dyn GizmoduckClient + Send + Sync>,
        socialgraph_client: Arc<dyn SocialGraphClientOps>,
        ip_client: Arc<GeoIpLocationClient>,
        user_demographics_client: Arc<dyn UserDemographicsClient>,
        user_inferred_gender_store_client: Arc<dyn UserInferredGenderStoreClient>,
        user_inferred_gender_grpc_client: Arc<dyn GenderPredictionGrpcClient>,
        followed_grok_topics_client: Arc<dyn FollowedGrokTopicsStoreClient>,
        followed_starter_packs_client: Arc<dyn FollowedStarterPacksStoreClient>,
        user_installed_apps_client: Arc<dyn UserInstalledAppsStoreClient>,
        recent_search_queries_client: Arc<dyn RecentSearchQueriesStoreClient>,
        sid_client: Arc<dyn SidClient>,
    ) -> PhoenixScoresPipeline {
        let query_hydrators: Vec<Box<dyn QueryHydrator<ScoredPostsQuery>>> = vec![
            Box::new(ScoringSequenceQueryHydrator::new(
                user_action_aggregation_client,
            )),
            Box::new(FollowedUserIdsQueryHydrator {
                socialgraph_client: socialgraph_client.clone(),
            }),
            Box::new(UserDemographicsQueryHydrator {
                client: user_demographics_client,
            }),
            Box::new(UserInferredGenderQueryHydrator::new(
                user_inferred_gender_store_client,
                user_inferred_gender_grpc_client,
            )),
            Box::new(FollowedGrokTopicsQueryHydrator::new(
                followed_grok_topics_client,
            )),
            Box::new(FollowedStarterPacksQueryHydrator::new(
                followed_starter_packs_client,
            )),
            Box::new(UserInstalledAppsQueryHydrator::new(
                user_installed_apps_client,
            )),
            Box::new(RecentSearchQueriesQueryHydrator::new(
                recent_search_queries_client,
            )),
            Box::new(IpQueryHydrator { client: ip_client }),
        ];

        let sources: Vec<Box<dyn Source<ScoredPostsQuery, PostCandidate>>> =
            vec![Box::new(SeedCandidatesSource)];

        let hydrators: Vec<Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(CoreDataCandidateHydrator::new(tes_client.clone()).await),
            Box::new(InNetworkCandidateHydrator),
            Box::new(GizmoduckCandidateHydrator::new(gizmoduck_client).await),
            Box::new(MediaInfoHydrator::new(media_info_cache_client.clone()).await),
            Box::new(LanguageCodeHydrator::new(tes_client.clone()).await),
            Box::new(
                QuoteHydrator::new(tes_client, socialgraph_client, media_info_cache_client).await,
            ),
            Box::new(SemanticIdHydrator::new(sid_client)),
        ];

        let filters: Vec<Box<dyn Filter<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(CoreDataHydrationFilter),
            Box::new(FairShareRankingFilter),
        ];

        let scorers: Vec<Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>> = vec![
            Box::new(PhoenixScorer {
                dispatch: crate::util::egress::PredictionDispatch {
                    client: phoenix_client,
                    max_retries_key: "rust_home_mixer_phoenix_xds_max_retries",
                    uncompressed_clusters_key:
                        "rust_home_mixer_phoenix_xds_uncompressed_clusters_list",
                },
            }),
            Box::new(PhoenixScoresRankingScorer),
        ];

        let side_effects: Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> =
            Arc::new(vec![Box::new(ScoredStatsSideEffect)]);

        PhoenixScoresPipeline {
            query_hydrators,
            sources,
            hydrators,
            filters,
            scorers,
            selector: PassthroughSelector,
            post_selection_filters: vec![Box::new(ResultSizeFilter)],
            side_effects,
        }
    }"##

wiring_item phoenixScoresImpl r##"impl CandidatePipeline<ScoredPostsQuery, PostCandidate> for PhoenixScoresPipeline {
    fn query_hydrators(&self) -> &[Box<dyn QueryHydrator<ScoredPostsQuery>>] {
        &self.query_hydrators
    }

    fn sources(&self) -> &[Box<dyn Source<ScoredPostsQuery, PostCandidate>>] {
        &self.sources
    }

    fn hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &self.hydrators
    }

    fn filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.filters
    }

    fn scorers(&self) -> &[Box<dyn Scorer<ScoredPostsQuery, PostCandidate>>] {
        &self.scorers
    }

    fn selector(&self) -> &dyn Selector<ScoredPostsQuery, PostCandidate> {
        &self.selector
    }

    fn post_selection_hydrators(&self) -> &[Box<dyn Hydrator<ScoredPostsQuery, PostCandidate>>] {
        &[]
    }

    fn post_selection_filters(&self) -> &[Box<dyn Filter<ScoredPostsQuery, PostCandidate>>] {
        &self.post_selection_filters
    }

    fn side_effects(&self) -> Arc<Vec<Box<dyn SideEffect<ScoredPostsQuery, PostCandidate>>>> {
        Arc::clone(&self.side_effects)
    }

    fn result_size(&self) -> usize {
        RESULT_SIZE
    }
}"##

/-! ## The defaults -/

-- candidate-pipeline/candidate_pipeline.rs
wiring_item dependentDefault r##"    fn dependent_query_hydrators(&self) -> &[Box<dyn QueryHydrator<Q>>] {
        &[]
    }"##
wiring_item spawnedDefault r##"    fn spawned_hydrators(&self, _query: &Q) -> Option<SharedHydrators<Q, C>> {
        None
    }"##
wiring_item sizeForDefault r##"    fn result_size_for(&self, _query: &Q) -> usize {
        self.result_size()
    }"##
wiring_item finalizeDefault r##"    fn finalize(&self, _query: &Q, _candidates: &mut Vec<C>) {}"##
wiring_item retainDefault r##"    fn retain_retrieved_candidates(&self, _query: &Q) -> bool {
        true
    }"##

/-! ## The limits -/

-- home-mixer/params/config.rs
wiring_item RESULT_SIZE r##"pub const RESULT_SIZE: usize = 35;"##
wiring_item FEED_MODULE_SLOTS r##"pub const FEED_MODULE_SLOTS: usize = 5;"##
wiring_item MAX_JETFUEL_FRAMES_PER_RESPONSE r##"pub const MAX_JETFUEL_FRAMES_PER_RESPONSE: usize = 8;"##
wiring_item FOR_YOU_MAX_RESULT_SIZE r##"pub const FOR_YOU_MAX_RESULT_SIZE: usize =
    RESULT_SIZE + FEED_MODULE_SLOTS + MAX_JETFUEL_FRAMES_PER_RESPONSE;"##
wiring_item RANKED_FOLLOWING_MAX_RESULT_SIZE r##"pub const RANKED_FOLLOWING_MAX_RESULT_SIZE: usize = 38;"##
wiring_item FOLLOWING_MAX_RESULT_SIZE r##"pub const FOLLOWING_MAX_RESULT_SIZE: usize = 110;"##
wiring_item FOLLOWING_ADS_TOP_K r##"pub const FOLLOWING_ADS_TOP_K: usize = 9;"##
wiring_item FOLLOWING_POST_FETCH_SIZE r##"pub const FOLLOWING_POST_FETCH_SIZE: usize = FOLLOWING_MAX_RESULT_SIZE - FOLLOWING_ADS_TOP_K;"##
wiring_item FOLLOWING_PIPELINE_RESULT_SIZE r##"pub const FOLLOWING_PIPELINE_RESULT_SIZE: usize = FOLLOWING_MAX_RESULT_SIZE + 2;"##

-- home-mixer/candidate_pipeline/phoenix_scores_pipeline.rs, which has a constant of its own with this name
wiring_item phoenixScoresSize r##"const RESULT_SIZE: usize = 2800;"##

end WiringProof.Src
