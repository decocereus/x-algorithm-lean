import HandlerProof.Syntax

/-! The eight request handlers of Home Mixer that `ServerProof/Source.lean` does not have, and what they call up to
the pipelines, at xai-org/x-algorithm `706805e`, byte for byte. `checks/HandlerQueries.py` compares each text with
upstream. Attributes are not included: `#[xai_stats_macro::receive_stats]` measures. -/
namespace HandlerProof.Src

-- home-mixer/server.rs
handler_item scoredPostsHandler r##"    async fn get_scored_posts(
        &self,
        request: Request<pb::ScoredPostsQuery>,
    ) -> Result<Response<ScoredPostsResponse>, Status> {
        let b3_info = extract_b3_info(request.metadata());
        let ctx = self
            .query_builder
            .build(
                b3_info,
                request.into_inner(),
                Default::default(),
                "scored_posts",
                RequestType::ScoredPosts,
            )
            .await?;
        let RequestContext {
            b3_info,
            query,
            root_span,
        } = ctx;
        let output = self.run_pipeline(query).instrument(root_span).await?;

        let mut response = Response::new(ScoredPostsResponse {
            scored_posts: output.scored_posts,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item debugScoredPostsHandler r##"    async fn get_debug_scored_posts(
        &self,
        request: Request<pb::DebugScoredPostsQuery>,
    ) -> Result<Response<DebugScoredPostsResponse>, Status> {
        let mut b3_info = extract_b3_info(request.metadata());
        b3_info.force_sample();

        let debug_query = request.into_inner();
        let fs_overrides = debug_query.feature_switch_overrides;
        let proto_query = debug_query.query.unwrap_or_default();

        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                fs_overrides,
                "debug_scored_posts",
                RequestType::ScoredPosts,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.return_backbone_scores = true;
        query.is_debug_request = true;
        let output = self.run_pipeline(query).instrument(root_span).await?;

        let debug_json = build_debug_json(&output.pipeline_result);

        let mut response = Response::new(DebugScoredPostsResponse {
            scored_posts: output.scored_posts,
            debug_json,
            pipeline_trace: output.pipeline_trace,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item rankedUrtHandler r##"    async fn get_ranked_following_feed_urt(
        &self,
        request: Request<pb::RankedFollowingFeedQuery>,
    ) -> Result<Response<RankedFollowingFeedUrtResponse>, Status> {
        let strato_ctx = strato_context::parse(request.metadata()).unwrap_or_default();
        let b3_info = extract_b3_info(request.metadata());
        let feed_query = request.into_inner();
        let proto_query = feed_query
            .query
            .ok_or_else(|| Status::invalid_argument("query must be specified"))?;
        let cursor_str = proto_query.cursor.clone();
        let request_context = proto_query.request_context.clone();
        let is_polling = strato_ctx.is_polling || proto_query.is_polling;
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                Default::default(),
                "ranked_following_feed_urt",
                RequestType::RankedFollowing,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;

        query.in_network_only = true;
        query.request_context = request_context;
        query.is_polling = is_polling;
        query.mobile_device_id = strato_ctx.mobile_device_id;
        query.mobile_device_ad_id = strato_ctx.ad_id;
        if !cursor_str.is_empty() {
            match cursor_utils::decode_ordered_cursor(&cursor_str) {
                Ok(Some(c)) => {
                    query.is_bottom_request = c.cursor_type == Some(CursorType::BOTTOM);
                    query.is_top_request = c.cursor_type == Some(CursorType::TOP);
                    query.cursor = Some(c);
                }
                Ok(None) => {}
                Err(e) => {
                    tracing::warn!(cursor_str, error = %e, "failed to decode URT cursor, ignoring");
                }
            }
        }
        let urt = self
            .get_ranked_following_feed_urt(query)
            .instrument(root_span)
            .await?;

        let mut response = Response::new(RankedFollowingFeedUrtResponse { urt: urt.into() });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item debugRankedHandler r##"    async fn get_debug_ranked_following_feed(
        &self,
        request: Request<pb::DebugRankedFollowingFeedQuery>,
    ) -> Result<Response<RankedFollowingFeedResponse>, Status> {
        let mut b3_info = extract_b3_info(request.metadata());
        b3_info.force_sample();

        let debug_query = request.into_inner();
        let fs_overrides = debug_query.feature_switch_overrides;
        let proto_query = debug_query
            .query
            .ok_or_else(|| Status::invalid_argument("query must be specified"))?;
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                fs_overrides,
                "debug_ranked_following_feed",
                RequestType::RankedFollowing,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.return_backbone_scores = true;
        query.in_network_only = true;
        let output = self
            .get_ranked_following_feed(query)
            .instrument(root_span)
            .await?;

        let mut response = Response::new(RankedFollowingFeedResponse {
            items: output.items,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item followingUrtHandler r##"    async fn get_following_feed_urt(
        &self,
        request: Request<pb::FollowingFeedQuery>,
    ) -> Result<Response<FollowingFeedUrtResponse>, Status> {
        let strato_ctx = strato_context::parse(request.metadata()).unwrap_or_default();
        let b3_info = extract_b3_info(request.metadata());
        let feed_query = request.into_inner();
        let proto_query = feed_query
            .query
            .ok_or_else(|| Status::invalid_argument("query must be specified"))?;
        let cursor_str = proto_query.cursor.clone();
        let request_context = proto_query.request_context.clone();
        let is_polling = strato_ctx.is_polling || proto_query.is_polling;
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                Default::default(),
                "following_feed_urt",
                RequestType::Following,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;

        query.in_network_only = true;
        query.request_context = request_context;
        query.is_polling = is_polling;
        query.mobile_device_id = strato_ctx.mobile_device_id;
        query.mobile_device_ad_id = strato_ctx.ad_id;
        if !cursor_str.is_empty() {
            match cursor_utils::decode_ordered_cursor(&cursor_str) {
                Ok(Some(c)) => {
                    query.is_bottom_request = c.cursor_type == Some(CursorType::BOTTOM);
                    query.is_top_request = c.cursor_type == Some(CursorType::TOP);
                    query.cursor = Some(c);
                }
                Ok(None) => {}
                Err(e) => {
                    tracing::warn!(cursor_str, error = %e, "failed to decode URT cursor, ignoring");
                }
            }
        }
        let urt = self
            .get_following_feed_urt(query)
            .instrument(root_span)
            .await?;

        let mut response = Response::new(FollowingFeedUrtResponse { urt: urt.into() });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item debugFollowingHandler r##"    async fn get_debug_following_feed(
        &self,
        request: Request<pb::DebugFollowingFeedQuery>,
    ) -> Result<Response<FollowingFeedResponse>, Status> {
        let mut b3_info = extract_b3_info(request.metadata());
        b3_info.force_sample();

        let debug_query = request.into_inner();
        let fs_overrides = debug_query.feature_switch_overrides;
        let proto_query = debug_query
            .query
            .ok_or_else(|| Status::invalid_argument("query must be specified"))?;
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                fs_overrides,
                "debug_following_feed",
                RequestType::Following,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.return_backbone_scores = true;
        query.in_network_only = true;
        let output = self.get_following_feed(query).instrument(root_span).await?;

        let mut response = Response::new(FollowingFeedResponse {
            items: output.items,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item phoenixScoresHandler r##"    async fn get_phoenix_scores(
        &self,
        request: Request<pb::PhoenixScoresQuery>,
    ) -> Result<Response<PhoenixScoresResponse>, Status> {
        let b3_info = extract_b3_info(request.metadata());
        let phoenix_scores_query = request.into_inner();
        let candidate_tweet_ids = phoenix_scores_query.candidate_tweet_ids.clone();
        let proto_query = build_query_builder_input(phoenix_scores_query);
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                Default::default(),
                "phoenix_scores",
                RequestType::PhoenixScores,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.seed_candidate_post_ids = candidate_tweet_ids;

        let output = self.run_pipeline(query).instrument(root_span).await?;

        let mut response = Response::new(PhoenixScoresResponse {
            scores: output.scores,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
handler_item debugPhoenixScoresHandler r##"    async fn get_debug_phoenix_scores(
        &self,
        request: Request<pb::DebugPhoenixScoresQuery>,
    ) -> Result<Response<DebugPhoenixScoresResponse>, Status> {
        let mut b3_info = extract_b3_info(request.metadata());
        b3_info.force_sample();

        let debug_query = request.into_inner();
        let fs_overrides = debug_query.feature_switch_overrides;
        let phoenix_scores_query = debug_query.query.unwrap_or_default();
        let candidate_tweet_ids = phoenix_scores_query.candidate_tweet_ids.clone();
        let proto_query = build_query_builder_input(phoenix_scores_query);

        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                fs_overrides,
                "debug_phoenix_scores",
                RequestType::PhoenixScores,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.seed_candidate_post_ids = candidate_tweet_ids;

        let output = self.run_pipeline(query).instrument(root_span).await?;

        let debug_json = build_debug_json(&output.pipeline_result);

        let mut response = Response::new(DebugPhoenixScoresResponse {
            scores: output.scores,
            debug_json,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/scored_posts_server.rs
handler_item runScoredPosts r##"    pub(crate) async fn run_pipeline(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<PipelineOutput, Status> {
        if params::TEST_USER_IDS.contains(&query.user_id) {
            return Ok(PipelineOutput {
                scored_posts: vec![],
                video_carousel: None,
                pipeline_result: PipelineResult::empty(),
                pipeline_trace: None,
            });
        }

        log_request_info(&query);

        let start = Instant::now();

        let (pipeline_result, pipeline_trace) =
            self.phoenix_candidate_pipeline.execute_traced(query).await;

        info!(
            "Scored Posts response - request_id {} - {} posts ({} ms)",
            pipeline_result.query.request_id,
            pipeline_result.selected_candidates.len(),
            start.elapsed().as_millis()
        );

        log_response_stats(&pipeline_result);

        let scored_posts = candidates_to_scored_posts(
            &pipeline_result.query,
            &pipeline_result.selected_candidates,
        );
        if pipeline_result.query.params.get(params::EnablePageLogging) {
            let _ = pipeline_result
                .query
                .served_post_score_infos
                .set(served_post_score_infos(
                    &pipeline_result.query,
                    &pipeline_result.selected_candidates,
                ));
        }
        let video_carousel = pipeline_result
            .query
            .video_carousel
            .get()
            .filter(|videos| !videos.is_empty())
            .map(|videos| VideoCarouselModule {
                videos: candidates_to_scored_posts(&pipeline_result.query, videos),
            });
        Ok(PipelineOutput {
            scored_posts,
            video_carousel,
            pipeline_trace: pipeline_trace
                .filter(|_| pipeline_result.query.is_under_the_hood_request)
                .map(|trace| under_the_hood::pipeline_trace(&trace)),
            pipeline_result,
        })
    }"##

-- home-mixer/ranked_following_feed_server.rs
handler_item getRankedFeed r##"    pub(crate) async fn get_ranked_following_feed(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<RankedFollowingFeedOutput, Status> {
        if params::TEST_USER_IDS.contains(&query.user_id) {
            return Ok(RankedFollowingFeedOutput { items: vec![] });
        }

        let result = self.pipeline.execute(query).await;
        feed_log::log_feed_response(&result);

        Ok(RankedFollowingFeedOutput {
            items: result.selected_candidates,
        })
    }"##

-- home-mixer/ranked_following_feed_server.rs
handler_item getRankedFeedUrt r##"    pub(crate) async fn get_ranked_following_feed_urt(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<Vec<u8>, Status> {
        feed_log::log_feed_request(&query);

        let cursor = query.cursor.clone();
        let request_context = query.request_context.clone();
        let client_app_id = query.client_app_id;
        let viewer_id = query.user_id;
        let language_code = query.language_code.clone();
        let country_code = query.country_code.clone();
        let request_type = query.request_type;
        let request_id = query.request_id;

        let output = self.get_ranked_following_feed(query).await?;

        let timeline_response = urt::make_urt_timeline(
            &output.items,
            cursor.as_ref(),
            &request_context,
            client_app_id,
            viewer_id,
            &language_code,
            if country_code.is_empty() {
                None
            } else {
                Some(&country_code)
            },
            None,
            request_type,
            request_id,
            false,
            false,
        );

        xai_urt_thrift::serialize_binary(&timeline_response)
            .map_err(|e| Status::internal(format!("failed to serialize URT: {e}")))
    }"##

-- home-mixer/following_feed_server.rs
handler_item getFollowingFeed r##"    pub(crate) async fn get_following_feed(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<FollowingFeedOutput, Status> {
        if params::TEST_USER_IDS.contains(&query.user_id) {
            return Ok(FollowingFeedOutput {
                items: vec![],
                pagination_meta: FollowingPaginationMeta::default(),
            });
        }

        let result = self.pipeline.execute(query).await;
        feed_log::log_feed_response(&result);

        let pagination_meta = result
            .query
            .following_pagination_meta
            .get()
            .cloned()
            .unwrap_or_default();

        Ok(FollowingFeedOutput {
            items: result.selected_candidates,
            pagination_meta,
        })
    }"##

-- home-mixer/following_feed_server.rs
handler_item getFollowingFeedUrt r##"    pub(crate) async fn get_following_feed_urt(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<Vec<u8>, Status> {
        feed_log::log_feed_request(&query);

        let cursor = query.cursor.clone();
        let request_context = query.request_context.clone();
        let client_app_id = query.client_app_id;
        let viewer_id = query.user_id;
        let language_code = query.language_code.clone();
        let country_code = query.country_code.clone();

        let output = self.get_following_feed(query).await?;

        let timeline_response = make_urt_timeline(
            &output.items,
            cursor.as_ref(),
            &request_context,
            client_app_id,
            viewer_id,
            &language_code,
            if country_code.is_empty() {
                None
            } else {
                Some(&country_code)
            },
            &output.pagination_meta,
        );

        xai_urt_thrift::serialize_binary(&timeline_response)
            .map_err(|e| Status::internal(format!("failed to serialize URT: {e}")))
    }"##

-- home-mixer/phoenix_scores_server.rs
handler_item runPhoenixScores r##"    pub(crate) async fn run_pipeline(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<PhoenixScoresOutput, Status> {
        if params::TEST_USER_IDS.contains(&query.user_id) {
            return Ok(PhoenixScoresOutput {
                scores: vec![],
                pipeline_result: PipelineResult::empty(),
            });
        }

        let start = Instant::now();

        let pipeline_result = self.phoenix_scores_pipeline.execute(query).await;

        info!(
            "Phoenix Scores response - request_id {} - {} posts ({} ms)",
            pipeline_result.query.request_id,
            pipeline_result.selected_candidates.len(),
            start.elapsed().as_millis()
        );

        let scores = candidates_to_phoenix_scores(&pipeline_result.selected_candidates);

        Ok(PhoenixScoresOutput {
            scores,
            pipeline_result,
        })
    }"##

-- home-mixer/phoenix_scores_server.rs
handler_item builderInput r##"pub(crate) fn build_query_builder_input(
    proto_query: xai_home_mixer_proto::PhoenixScoresQuery,
) -> xai_home_mixer_proto::ScoredPostsQuery {
    proto_query.query.unwrap_or_default()
}"##

-- candidate-pipeline/candidate_pipeline.rs
handler_item execute r##"    async fn execute(&self, query: Q) -> PipelineResult<Q, C> {
        self.execute_traced(query).await.0
    }"##

end HandlerProof.Src
