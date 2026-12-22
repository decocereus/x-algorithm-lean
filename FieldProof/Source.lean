import FieldProof.Syntax

/-!
The `hydrate` of every query hydrator, exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122,
Apache-2.0. `checks/QueryFields.py` compares it with upstream byte for byte. `field_item` has the kernel parse each one.
The `update` texts are in `NetworkProof/Source.lean`.
-/
namespace FieldProof.Src
open Bridge (Rs)

-- home-mixer/query_hydrators/ads_user_state_query_hydrator.rs
field_item adsUserStateQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        self.inner.hydrate(query).await
    }"##

-- home-mixer/query_hydrators/blocked_user_ids_query_hydrator.rs
field_item blockedUserIdsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let blocked_user_ids = self
            .socialgraph_client
            .get_blocked_user_ids(query.user_id)
            .await
            .map_err(|e| e.to_string())?;

        Ok(ScoredPostsQuery {
            user_features: UserFeatures {
                blocked_user_ids,
                ..Default::default()
            },
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/cached_posts_query_hydrator.rs
field_item cachedPostsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let cache_key = redis_client::cached_posts_key(
            query.user_id,
            &query.topic_ids,
            query.in_network_only,
            query.exclude_videos,
        );

        let start = Instant::now();
        let rescore = query.params.get(RescoreCachedPostsAlways);
        let fetch_critic = query.params.get(EnableCachedCritic) && !rescore;
        let posts_fut =
            tokio::time::timeout(REDIS_GET_TIMEOUT, self.redis_client.get(cache_key.clone()));
        let critic_fut = async {
            if !fetch_critic {
                return None;
            }
            match tokio::time::timeout(
                REDIS_GET_TIMEOUT,
                self.redis_client.get(cached_critic_key(&cache_key)),
            )
            .await
            {
                Ok(Ok(bytes)) if !bytes.is_empty() => Some(bytes),
                _ => None,
            }
        };
        let (posts_res, cached_critic_raw) = tokio::join!(posts_fut, critic_fut);
        let payload = match posts_res {
            Ok(Ok(bytes)) => bytes,
            Ok(Err(err)) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    error = %err,
                    "CachedPostsQueryHydrator redis GET error"
                );
                return Err(err.to_string());
            }
            Err(_) => {
                warn!(
                    cache_key = %cache_key,
                    latency_ms = %start.elapsed().as_millis(),
                    timeout_ms = %REDIS_GET_TIMEOUT.as_millis(),
                    "CachedPostsQueryHydrator redis GET timed out"
                );
                return Err(format!(
                    "Redis GET timed out after {}ms",
                    REDIS_GET_TIMEOUT.as_millis()
                ));
            }
        };

        if payload.is_empty() {
            return Ok(ScoredPostsQuery::default());
        }

        let decompressed = zstd::decode_all(payload.as_slice()).map_err(|err| err.to_string())?;
        let mut cached_posts: Vec<PostCandidate> =
            serde_json::from_slice(&decompressed).map_err(|err| err.to_string())?;
        if rescore {
            for post in &mut cached_posts {
                post.weighted_score = None;
            }
        }

        let has_cached_posts = cached_posts
            .iter()
            .filter(|post| !post.carousel_only)
            .count()
            >= MIN_CACHED_POSTS_THRESHOLD;

        let posts_pid = cached_posts
            .iter()
            .filter(|post| !post.carousel_only)
            .find_map(|post| post.prediction_request_id);
        let cached_critic_blob = if has_cached_posts {
            match (cached_critic_raw, posts_pid) {
                (Some(raw), Some(expected_pid)) => match unpack_cached_critic_entry(&raw) {
                    Some((blob_pid, blob)) if blob_pid == expected_pid => Some(blob),
                    _ => {
                        record_ranker_vm_rank("cached_stale_pid");
                        None
                    }
                },
                (Some(_), None) => {
                    record_ranker_vm_rank("cached_stale_pid");
                    None
                }
                _ => None,
            }
        } else {
            None
        };

        Ok(ScoredPostsQuery {
            cached_posts,
            has_cached_posts,
            rescore_cached_posts: has_cached_posts && rescore,
            cached_critic_blob,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/cross_account_seen_query_hydrator.rs
field_item crossAccountSeenQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let Some(key) = device_accounts_key(query) else {
            return Ok(ScoredPostsQuery::default());
        };
        let rows = self
            .redis_client
            .zrevrangebyscore(
                key,
                query.request_time_ms - DEVICE_ACCOUNTS_WINDOW_MS,
                i64::MAX,
                u32::MAX,
            )
            .await
            .map_err(|err| err.to_string())?;
        let accounts: Vec<(i64, u64)> = rows
            .into_iter()
            .filter_map(|(seen_ms, member)| {
                Some((seen_ms, std::str::from_utf8(&member).ok()?.parse().ok()?))
            })
            .collect();
        let device_account_seen_ms = accounts
            .iter()
            .find(|&&(_, user_id)| user_id == query.user_id)
            .map(|&(seen_ms, _)| seen_ms);

        let other_user_ids: Vec<i64> = if query.params.get(EnableCrossAccountSeenFilter) {
            accounts
                .iter()
                .map(|&(_, user_id)| user_id)
                .filter(|&user_id| user_id != query.user_id)
                .take(MAX_OTHER_ACCOUNTS)
                .map(|user_id| user_id as i64)
                .collect()
        } else {
            Vec::new()
        };

        let filters = join_all(other_user_ids.into_iter().map(|user_id| {
            self.bloom_filter_client
                .get(user_id, SurfaceArea::HOME_TIMELINE)
        }))
        .await;
        let entries: Vec<ImpressionBloomFilterEntry> = filters
            .into_iter()
            .filter_map(|result| result.ok().flatten()?.entries)
            .flatten()
            .map(|entry| thrift_entry_to_proto(&entry))
            .collect();

        Ok(ScoredPostsQuery {
            cross_account_bloom_filter_entries: entries,
            device_account_seen_ms,
            device_accounts_read: true,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/explicit_engagement_signals_query_hydrator.rs
field_item explicitEngagementSignalsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let row = tokio::time::timeout(
            HYDRATE_TIMEOUT,
            self.client.fetch_engaged_tweets(query.user_id),
        )
        .await
        .map_err(|_| "ExplicitEngagementSignals MH get timed out".to_string())??;

        let max_per_type = query.params.get(EngagementSignalsMaxPerType);
        let row = row.unwrap_or_else(|| UserRecentEngagedTweets::new(vec![], None));
        let signals = split_by_type(row, query.user_id as i64, max_per_type);

        if let Some(receiver) = global_stats_receiver() {
            for (signal_type, signals) in &signals {
                receiver.incr(
                    SIGNALS_METRIC,
                    &[("type", signal_type.as_str())],
                    signals.len() as u64,
                );
            }
        }

        Ok(ScoredPostsQuery {
            explicit_engagement_signals: Some(signals),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/followed_grok_topics_query_hydrator.rs
field_item followedGrokTopicsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let ids = tokio::time::timeout(MH_GET_TIMEOUT, self.client.fetch(query.user_id))
            .await
            .map_err(|_| "FollowedGrokTopics MH get timed out".to_string())??;

        let topics = ids.map(|ids| ids_to_bool_array(&ids, &PARENT_TOPIC_IDS));

        Ok(ScoredPostsQuery {
            followed_grok_topics: topics,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/followed_starter_packs_query_hydrator.rs
field_item followedStarterPacksQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let ids = tokio::time::timeout(MH_GET_TIMEOUT, self.client.fetch(query.user_id))
            .await
            .map_err(|_| "FollowedStarterPacks MH get timed out".to_string())??;

        let packs = ids.map(|ids| ids_to_bool_array(&ids, &PACK_IDS));

        Ok(ScoredPostsQuery {
            followed_starter_packs: packs,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/followed_user_ids_query_hydrator.rs
field_item followedUserIdsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let followed_user_ids = self
            .socialgraph_client
            .get_followed_user_ids(query.user_id)
            .await
            .map_err(|e| e.to_string())?;

        Ok(ScoredPostsQuery {
            user_features: UserFeatures {
                followed_user_ids,
                ..Default::default()
            },
            followed_user_ids_hydrated: true,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/frame_dismissal_query_hydrator.rs
field_item frameDismissalQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let frame_dismissals = self
            .strato_client
            .get_user_frame_dismissals(query.user_id, &frames::fatigue_keys(query))
            .await
            .map_err(|e| e.to_string())?;
        Ok(ScoredPostsQuery {
            frame_dismissals: Some(frame_dismissals),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/immersive_scoring_sequence_query_hydrator.rs
field_item immersiveScoringSequenceQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let aggregation_type = UserActionAggregationType::from_str_name(
            &query.params.get(VideoCarouselImmersiveAggregationType),
        )
        .ok_or("unknown immersive aggregation type")?;
        let result = self
            .user_action_aggregation_client
            .fetch_aggregated_sequence(
                UserActionsCluster::parse(&query.params.get(UserActionsClusterId)),
                query.user_id,
                p::UAS_WINDOW_TIME_MS as u32,
                query.params.get(MaxSeqLengthScoring),
                aggregation_type,
                UserActionSequenceSourceDataType::from_str_name(
                    &query.params.get(UasSourceDataType),
                )
                .unwrap_or(UserActionSequenceSourceDataType::Arrow),
                ResponseFormat::Arrow,
                None,
                UaasModelType::Ranking,
            )
            .await
            .map_err(|e| format!("Aggregation service call failed: {}", e))?;

        Ok(ScoredPostsQuery {
            immersive_columnar_scoring_sequence: Some(
                result
                    .columnar_bytes
                    .ok_or("no columnar immersive sequence")?,
            ),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/implicit_engagement_signals_query_hydrator.rs
field_item implicitEngagementSignalsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let user_id = query.user_id;
        let (photo_expand, vqv, immersive_vqv) = tokio::time::timeout(HYDRATE_TIMEOUT, async {
            tokio::join!(
                self.client
                    .fetch_tweet_engagements(user_id, TwistlyEngagementType::PHOTO_EXPAND),
                self.client
                    .fetch_video_view_tweets(user_id, VideoViewEngagementType::VIDEO_QUALITY_VIEW),
                self.client.fetch_video_view_tweets(
                    user_id,
                    VideoViewEngagementType::IMMERSIVE_VIDEO_QUALITY_VIEW
                ),
            )
        })
        .await
        .map_err(|_| "ImplicitEngagementSignals MH gets timed out".to_string())?;

        let max_per_type = query.params.get(EngagementSignalsMaxPerType);
        let mut signals = EngagementSignalsByType::new();
        insert_tweet_engagements(
            &mut signals,
            EngagementSignalType::PhotoExpand,
            photo_expand?,
            max_per_type,
        );
        insert_video_views(
            &mut signals,
            EngagementSignalType::VideoQualityView,
            vqv?,
            max_per_type,
        );
        insert_video_views(
            &mut signals,
            EngagementSignalType::ImmersiveVideoQualityView,
            immersive_vqv?,
            max_per_type,
        );

        if let Some(receiver) = global_stats_receiver() {
            for (signal_type, signals) in &signals {
                receiver.incr(
                    SIGNALS_METRIC,
                    &[("type", signal_type.as_str())],
                    signals.len() as u64,
                );
            }
        }

        Ok(ScoredPostsQuery {
            implicit_engagement_signals: Some(signals),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/impressed_posts_query_hydrator.rs
field_item impressedPostsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let impressed_post_ids = self.client.get(query.user_id).await?;

        Ok(ScoredPostsQuery {
            impressed_post_ids,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/impression_bloom_filter_query_hydrator.rs
field_item impressionBloomFilterQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let user_id = query.user_id as i64;

        let bloom_filter_thrift = self
            .client
            .get(user_id, SurfaceArea::HOME_TIMELINE)
            .await
            .map_err(|e| e.to_string())?;

        let entries: Vec<ImpressionBloomFilterEntry> = bloom_filter_thrift
            .and_then(|s| s.entries)
            .unwrap_or_default()
            .iter()
            .map(|e| thrift_entry_to_proto(e))
            .collect();

        Ok(ScoredPostsQuery {
            bloom_filter_entries: entries,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/ip_query_hydrator.rs
field_item ipQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let result = self.client.fetch(&query.ip_address).await;

        Ok(ScoredPostsQuery {
            ip_location: result.location,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/muted_user_ids_query_hydrator.rs
field_item mutedUserIdsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let muted_user_ids = self
            .socialgraph_client
            .get_muted_user_ids(query.user_id)
            .await
            .map_err(|e| e.to_string())?;

        Ok(ScoredPostsQuery {
            user_features: UserFeatures {
                muted_user_ids,
                ..Default::default()
            },
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/mutual_follow_query_hydrator.rs
field_item mutualFollowQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let user_id = query.user_id as i64;
        let result = self
            .strato_client
            .get_minhash_with_count(user_id)
            .await
            .map_err(|e| e.to_string())?;

        let viewer_minhash = result.map(|(minhash, _count)| minhash);

        Ok(ScoredPostsQuery {
            viewer_minhash,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/past_request_timestamps_query_hydrator.rs
field_item pastRequestTimestampsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let non_polling_timestamps = self.client.get(query.user_id).await?;

        Ok(ScoredPostsQuery {
            non_polling_timestamps,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/recent_search_queries_query_hydrator.rs
field_item recentSearchQueriesQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let list = tokio::time::timeout(MH_GET_TIMEOUT, self.client.fetch(query.user_id))
            .await
            .map_err(|_| "RecentSearchQueries MH get timed out".to_string())??;
        Ok(ScoredPostsQuery {
            recent_search_queries: list.map(|l| select(l, query.request_time_ms)),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/recent_views_query_hydrator.rs
field_item recentViewsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let cluster = UserActionsCluster::parse(&query.params.get(UserActionsClusterId));
        let source_data_type =
            UserActionSequenceSourceDataType::from_str_name(&query.params.get(UasSourceDataType))
                .unwrap_or(UserActionSequenceSourceDataType::Arrow);
        let result = self
            .user_action_aggregation_client
            .fetch_aggregated_sequence(
                cluster,
                query.user_id,
                p::UAS_WINDOW_TIME_MS as u32,
                query.params.get(RecentViewsSequenceLength),
                UserActionAggregationType::DenseWithRecentImpressions,
                source_data_type,
                ResponseFormat::Arrow,
                None,
                UaasModelType::Ranking,
            )
            .await
            .map_err(|e| format!("Recent views fetch failed: {}", e))?;
        let recent_views = result
            .columnar_bytes
            .as_ref()
            .and_then(|bytes| newest_views(bytes, query.params.get(RecentViewsRows)))
            .unwrap_or_default();
        let post_ids: Vec<u64> = recent_views.iter().map(|v| v.post_id).collect();
        let recent_view_topics = fetch_post_topics(
            self.strato_client.as_ref(),
            &post_ids,
            Duration::from_millis(query.params.get(PostTopicsTimeoutMs)),
        )
        .await
        .unwrap_or_default();
        Ok(ScoredPostsQuery {
            recent_views,
            recent_view_topics,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/retrieval_sequence_query_hydrator.rs
field_item retrievalSequenceQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let cluster = UserActionsCluster::parse(&query.params.get(UserActionsClusterId));

        let source_data_type =
            UserActionSequenceSourceDataType::from_str_name(&query.params.get(UasSourceDataType))
                .unwrap_or(UserActionSequenceSourceDataType::Arrow);
        let result = self
            .user_action_aggregation_client
            .fetch_aggregated_sequence(
                cluster,
                query.user_id,
                p::UAS_WINDOW_TIME_MS as u32,
                query.params.get(MaxSeqLengthRetrieval),
                UserActionAggregationType::from_str_name(
                    &query.params.get(PhoenixRetrievalAggregationType),
                )
                .unwrap_or(UserActionAggregationType::DenseWithFavVqvCleaned),
                source_data_type,
                ResponseFormat::Arrow,
                None,
                UaasModelType::Retrieval,
            )
            .await
            .map_err(|e| format!("Aggregation service call failed: {}", e))?;

        Ok(ScoredPostsQuery {
            retrieval_sequence: Some(result.sequence),
            columnar_retrieval_sequence: result.columnar_bytes,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/scoring_sequence_query_hydrator.rs
field_item scoringSequenceQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let aggregation_type =
            UserActionAggregationType::from_str_name(&query.params.get(PhoenixAggregationType))
                .unwrap_or(UserActionAggregationType::DenseWithFavVqvCleaned);
        let request_id = (is_prod() && query.request_type != RequestType::PhoenixScores)
            .then_some(query.prediction_id as i64);
        let (scoring_sequence, columnar_scoring_sequence) = fetch_scoring_sequence(
            self.user_action_aggregation_client.as_ref(),
            query,
            aggregation_type,
            request_id,
        )
        .await?;
        let (history_topics, stats_history_topics) = if query.params.get(HistoryTopicsEnabled) {
            let topics_since = |days: i64| {
                columnar_scoring_sequence.as_ref().and_then(|sequence| {
                    engaged_history_topics(sequence, query.request_time_ms - days * MS_PER_DAY)
                })
            };
            let window_days = query.params.get(HistoryTopicsWindowDays);
            let history_topics = topics_since(window_days);
            let stats_history_topics = if window_days == STATS_HISTORY_WINDOW_DAYS {
                history_topics.clone()
            } else {
                topics_since(STATS_HISTORY_WINDOW_DAYS)
            };
            (history_topics, stats_history_topics)
        } else {
            (None, None)
        };

        Ok(ScoredPostsQuery {
            scoring_sequence,
            columnar_scoring_sequence,
            history_topics,
            stats_history_topics,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/served_history_query_hydrator.rs
field_item servedHistoryQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let platform = app_id_to_served_history_id(query.client_app_id);
        let timeline_type = TimelineType::for_request(query.request_type);
        let duration_minutes = query.params.get(ExcludeServedTweetIdsDuration);
        let (entries, other_platform_entries) = tokio::join!(
            self.client
                .get_recent(query.user_id, timeline_type, platform),
            self.other_platform_recent(query, timeline_type, platform, duration_minutes),
        );
        let entries = entries.map_err(|e| e.to_string())?;

        let who_to_follow_eligible = is_module_eligible(
            &entries,
            EntityIdType::WHO_TO_FOLLOW,
            query.params.get(WhoToFollowFatigueHours) as i64 * 3_600_000,
            query.request_time_ms,
        );

        let feed_survey_eligible = is_module_eligible(
            &entries,
            EntityIdType::ANNOTATION,
            query.params.get(FeedSurveyFatigueMinutes) as i64 * 60_000,
            query.request_time_ms,
        );

        let video_carousel_eligible = is_module_eligible(
            &entries,
            EntityIdType::VIDEO_CAROUSEL_MODULE,
            query.params.get(VideoCarouselFatigueMinutes) as i64 * 60_000,
            query.request_time_ms,
        );

        let served_ids = recently_served_ids(
            entries.iter().chain(&other_platform_entries),
            query.request_time_ms,
            duration_minutes,
            query.params.get(ExcludeServedTweetIdsNumber),
        );

        Ok(ScoredPostsQuery {
            served_history: entries,
            served_ids,
            who_to_follow_eligible,
            feed_survey_eligible,
            video_carousel_eligible,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/subscribed_user_ids_query_hydrator.rs
field_item subscribedUserIdsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let subscribed_user_ids = self
            .socialgraph_client
            .get_subscribed_user_ids(query.user_id)
            .await
            .map_err(|e| e.to_string())?;

        Ok(ScoredPostsQuery {
            user_features: UserFeatures {
                subscribed_user_ids,
                ..Default::default()
            },
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/under_the_hood_setting_query_hydrator.rs
field_item underTheHoodSettingQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        if is_prod() && query.params.get(EnableUnderTheHoodLimit) && may_show_trace_frame(query) {
            match self
                .strato_client
                .get_under_the_hood_trace_gate(query.user_id)
                .await
            {
                Ok((under_the_hood_setting_enabled, under_the_hood_trace_limited)) => {
                    return Ok(ScoredPostsQuery {
                        under_the_hood_setting_enabled,
                        under_the_hood_trace_limited,
                        ..Default::default()
                    });
                }
                Err(e) => warn!(
                    user_id = query.user_id,
                    error = %e,
                    "under-the-hood trace gate fetch failed; using the setting read"
                ),
            }
        }
        let under_the_hood_setting_enabled = self
            .strato_client
            .get_under_the_hood_home_enabled(query.user_id)
            .await
            .map_err(|e| e.to_string())?;
        Ok(ScoredPostsQuery {
            under_the_hood_setting_enabled,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/understood_languages_query_hydrator.rs
field_item understoodLanguagesQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let understood_languages = self
            .strato_client
            .get_understandable_languages(query.user_id)
            .await
            .map_err(|e| e.to_string())?;
        Ok(ScoredPostsQuery {
            understood_languages: Some(understood_languages),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/user_demographics_query_hydrator.rs
field_item userDemographicsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let demographics = self.client.fetch(query.user_id).await?;

        Ok(ScoredPostsQuery {
            user_demographics: demographics,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/user_inferred_gender_query_hydrator.rs
field_item userInferredGenderQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let mh_result = tokio::time::timeout(MH_GET_TIMEOUT, self.mh_client.fetch(query.user_id))
            .await
            .map_err(|_| "InferredGender MH get timed out".to_string())??;

        let result = match mh_result {
            Some(r) => Some(r),
            None if is_new_user(query.user_id) => self.grpc_client.predict(query.user_id).await?,
            None => None,
        };

        Ok(ScoredPostsQuery {
            user_inferred_gender: result
                .as_ref()
                .and_then(|r| InferredGenderLabel::try_from(r.gender_label).ok()),
            user_inferred_gender_score: result.and_then(|r| r.prediction_score),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/user_installed_apps_query_hydrator.rs
field_item userInstalledAppsQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let slugs = tokio::time::timeout(MH_GET_TIMEOUT, self.client.fetch(query.user_id))
            .await
            .map_err(|_| "UserInstalledApps MH get timed out".to_string())??;

        let installed_apps = slugs.as_ref().map(|s| {
            if query.params.get(EnableUserInstalledAppsV2) {
                InstalledApp::build_multi_hot(s, NUM_INSTALLED_APPS_128)
            } else {
                InstalledApp::build_multi_hot(s, NUM_INSTALLED_APPS)
            }
        });

        Ok(ScoredPostsQuery {
            user_installed_apps: installed_apps,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/user_nsfw_consumption_query_hydrator.rs
field_item userNsfwConsumptionQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        Ok(ScoredPostsQuery {
            viewer_nsfw_consumption: self.client.nsfw_consumption(query.user_id).await?,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_query_hydrator.rs
field_item videoCarouselBackoffQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let tapped_ms = self
            .redis_client
            .get_opt(format!("{TAP_KEY_PREFIX}{}", query.user_id))
            .await
            .map_err(|err| err.to_string())?
            .and_then(|value| std::str::from_utf8(&value).ok()?.parse::<i64>().ok());
        let since_ms = (query.request_time_ms - SEEN_WINDOW_MS)
            .max(tapped_ms.map_or(i64::MIN, |tapped_ms| tapped_ms + CAROUSEL_GAP_MS));
        let seen_ms: Vec<i64> = self
            .redis_client
            .zrevrangebyscore(
                format!("{SEEN_KEY_PREFIX}{}", query.user_id),
                since_ms,
                i64::MAX,
                MAX_VIEWS,
            )
            .await
            .map_err(|err| err.to_string())?
            .into_iter()
            .map(|(seen_ms, _)| seen_ms)
            .collect();
        let backoff_ms = query.params.get(VideoCarouselBackoffMinutes) as i64 * 60_000;
        let backed_off = carousels_seen(&seen_ms)
            >= query.params.get(VideoCarouselBackoffIgnoredCount) as usize
            && seen_ms
                .first()
                .is_some_and(|last_seen_ms| query.request_time_ms - last_seen_ms < backoff_ms);
        if backed_off && let Some(receiver) = global_stats_receiver() {
            receiver.incr(BACKED_OFF_METRIC, &[], 1);
        }
        Ok(ScoredPostsQuery {
            video_carousel_hidden: backed_off,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_backoff_schedule_query_hydrator.rs
field_item videoCarouselBackoffScheduleQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let state = self
            .redis_client
            .get_opt(format!("{BACKOFF_KEY_PREFIX}{}", query.user_id))
            .await
            .map_err(|err| err.to_string())?
            .and_then(|v| BackoffState::parse(&v))
            .unwrap_or_default();

        let schedule = query.params.get(VideoCarouselBackoffScheduleMinutes);
        let step = state.carousels.min(schedule.len());
        let backed_off = step.checked_sub(1).is_some_and(|index| {
            query.request_time_ms - state.last_view_seen_ms < schedule[index] as i64 * 60_000
        });
        if backed_off && let Some(receiver) = global_stats_receiver() {
            receiver.incr(BACKED_OFF_METRIC, &[("step", step.to_string().as_str())], 1);
        }
        Ok(ScoredPostsQuery {
            video_carousel_hidden: backed_off,
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_ctr_model_query_hydrator.rs
field_item videoCarouselCtrModelQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let name = query.params.get(VideoCarouselCtrModelName);
        let cached = if name.is_empty() {
            None
        } else {
            self.cached_or_refresh(&name)
        };
        let (model, outcome) = match cached {
            Some(model) if model.embedding == query.params.get(VideoCarouselEmbeddingVersion) => {
                (Some(model), "model")
            }
            Some(_) => (None, "embedding_mismatch"),
            None => (None, "fallback"),
        };
        video_carousel_ctr_model::record_request(outcome);
        Ok(ScoredPostsQuery {
            video_carousel_ctr_model: Arc::new(model.map(OnceLock::from).unwrap_or_default()),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_see_less_often_query_hydrator.rs
field_item videoCarouselSeeLessOftenQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let tapped_ms = self
            .redis_client
            .get_opt(format!("{KEY_PREFIX}{}", query.user_id))
            .await
            .map_err(|err| err.to_string())?
            .and_then(|value| std::str::from_utf8(&value).ok()?.parse::<i64>().ok());
        let hide_ms = query.params.get(VideoCarouselSeeLessOftenHideHours) as i64 * 3_600_000;
        Ok(ScoredPostsQuery {
            video_carousel_hidden: tapped_ms
                .is_some_and(|tapped_ms| query.request_time_ms - tapped_ms < hide_ms),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_seen_query_hydrator.rs
field_item videoCarouselSeenQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let rows = self
            .redis_client
            .zrevrangebyscore(
                format!("{KEY_PREFIX}{}", query.user_id),
                query.request_time_ms - SEEN_WINDOW_MS,
                i64::MAX,
                MAX_IDS,
            )
            .await
            .map_err(|err| err.to_string())?;
        Ok(ScoredPostsQuery {
            seen_carousel_video_ids: rows
                .into_iter()
                .filter_map(|(_, member)| std::str::from_utf8(&member).ok()?.parse().ok())
                .collect(),
            ..Default::default()
        })
    }"##

-- home-mixer/query_hydrators/video_carousel_tapper_query_hydrator.rs
field_item videoCarouselTapperQueryHydrator r##"    async fn hydrate(&self, query: &ScoredPostsQuery) -> Result<ScoredPostsQuery, String> {
        let tapped_ms = self
            .redis_client
            .get_opt(format!("{TAP_KEY_PREFIX}{}", query.user_id))
            .await
            .map_err(|err| err.to_string())?
            .and_then(|value| std::str::from_utf8(&value).ok()?.parse::<i64>().ok());
        let mut eligible = false;
        if let Some(tapped_ms) = tapped_ms {
            let seen_since_tap = self
                .redis_client
                .zrevrangebyscore(
                    format!("{SEEN_KEY_PREFIX}{}", query.user_id),
                    tapped_ms + CAROUSEL_GAP_MS,
                    i64::MAX,
                    1,
                )
                .await
                .map_err(|err| err.to_string())?;
            eligible = seen_since_tap.is_empty()
                && is_module_eligible(
                    &query.served_history,
                    EntityIdType::VIDEO_CAROUSEL_MODULE,
                    query.params.get(VideoCarouselTapperFatigueMinutes) as i64 * 60_000,
                    query.request_time_ms,
                );
        }
        if eligible && let Some(receiver) = global_stats_receiver() {
            receiver.incr(SHOWN_EARLY_METRIC, &[], 1);
        }
        Ok(ScoredPostsQuery {
            video_carousel_eligible: eligible,
            ..Default::default()
        })
    }"##

/-- The `hydrate` of each hydrator, by its type. -/
def hydrates : List (String × Rs) := [
  ("AdsUserStateQueryHydrator", adsUserStateQueryHydrator),
  ("BlockedUserIdsQueryHydrator", blockedUserIdsQueryHydrator),
  ("CachedPostsQueryHydrator", cachedPostsQueryHydrator),
  ("CrossAccountSeenQueryHydrator", crossAccountSeenQueryHydrator),
  ("ExplicitEngagementSignalsQueryHydrator", explicitEngagementSignalsQueryHydrator),
  ("FollowedGrokTopicsQueryHydrator", followedGrokTopicsQueryHydrator),
  ("FollowedStarterPacksQueryHydrator", followedStarterPacksQueryHydrator),
  ("FollowedUserIdsQueryHydrator", followedUserIdsQueryHydrator),
  ("FrameDismissalQueryHydrator", frameDismissalQueryHydrator),
  ("ImmersiveScoringSequenceQueryHydrator", immersiveScoringSequenceQueryHydrator),
  ("ImplicitEngagementSignalsQueryHydrator", implicitEngagementSignalsQueryHydrator),
  ("ImpressedPostsQueryHydrator", impressedPostsQueryHydrator),
  ("ImpressionBloomFilterQueryHydrator", impressionBloomFilterQueryHydrator),
  ("IpQueryHydrator", ipQueryHydrator),
  ("MutedUserIdsQueryHydrator", mutedUserIdsQueryHydrator),
  ("MutualFollowQueryHydrator", mutualFollowQueryHydrator),
  ("PastRequestTimestampsQueryHydrator", pastRequestTimestampsQueryHydrator),
  ("RecentSearchQueriesQueryHydrator", recentSearchQueriesQueryHydrator),
  ("RecentViewsQueryHydrator", recentViewsQueryHydrator),
  ("RetrievalSequenceQueryHydrator", retrievalSequenceQueryHydrator),
  ("ScoringSequenceQueryHydrator", scoringSequenceQueryHydrator),
  ("ServedHistoryQueryHydrator", servedHistoryQueryHydrator),
  ("SubscribedUserIdsQueryHydrator", subscribedUserIdsQueryHydrator),
  ("UnderTheHoodSettingQueryHydrator", underTheHoodSettingQueryHydrator),
  ("UnderstoodLanguagesQueryHydrator", understoodLanguagesQueryHydrator),
  ("UserDemographicsQueryHydrator", userDemographicsQueryHydrator),
  ("UserInferredGenderQueryHydrator", userInferredGenderQueryHydrator),
  ("UserInstalledAppsQueryHydrator", userInstalledAppsQueryHydrator),
  ("UserNsfwConsumptionQueryHydrator", userNsfwConsumptionQueryHydrator),
  ("VideoCarouselBackoffQueryHydrator", videoCarouselBackoffQueryHydrator),
  ("VideoCarouselBackoffScheduleQueryHydrator", videoCarouselBackoffScheduleQueryHydrator),
  ("VideoCarouselCtrModelQueryHydrator", videoCarouselCtrModelQueryHydrator),
  ("VideoCarouselSeeLessOftenQueryHydrator", videoCarouselSeeLessOftenQueryHydrator),
  ("VideoCarouselSeenQueryHydrator", videoCarouselSeenQueryHydrator),
  ("VideoCarouselTapperQueryHydrator", videoCarouselTapperQueryHydrator)]

end FieldProof.Src
