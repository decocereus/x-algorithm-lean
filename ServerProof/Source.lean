import ServerProof.Syntax

/-! The request path of Home Mixer at xai-org/x-algorithm `706805e`, byte for byte. `checks/ServerPath.py`
compares each text with upstream. Attributes are not included: `#[xai_stats_macro::receive_stats]` measures. -/
namespace ServerProof.Src

-- home-mixer/server.rs
server_item viewerTimeout r##"const VIEWER_ROLES_TIMEOUT_MS: u64 = 200;"##

-- home-mixer/params/config.rs
server_item traceUsers r##"pub const TRACE_USER_IDS: &[u64] = &[];"##

-- home-mixer/params/config.rs
server_item testUsers r##"pub const TEST_USER_IDS: &[u64] = &[123, 234];"##

-- home-mixer/server.rs
server_item build r##"    pub async fn build(
        &self,
        mut b3_info: B3RequestInfo,
        proto_query: pb::ScoredPostsQuery,
        fs_overrides: std::collections::HashMap<String, String>,
        span_name: &'static str,
        request_type: RequestType,
    ) -> Result<RequestContext, Status> {
        if proto_query.viewer_id == 0 {
            return Err(Status::invalid_argument("viewer_id must be specified"));
        }
        if params::TRACE_USER_IDS.contains(&proto_query.viewer_id) {
            b3_info.force_sample();
        }

        let (viewer_data, resurrection_time_ms) = tokio::join!(
            self.fetch_viewer_data(proto_query.viewer_id),
            self.fetch_resurrection_time(proto_query.viewer_id),
        );

        let in_network_only =
            proto_query.in_network_only || viewer_data.allow_for_you_recommendations == Some(false);

        let fs_recipient_inputs = FsRecipientInputs {
            user_id: proto_query.viewer_id,
            country_code: proto_query.country_code.clone(),
            language_code: proto_query.language_code.clone(),
            client_app_id: proto_query.client_app_id as i64,
            client_version: proto_query
                .device_status
                .as_ref()
                .map(|d| d.client_version.clone()),
            user_roles: viewer_data.roles.clone(),
            datacenter: self.datacenter.clone(),
            has_phone_number: viewer_data.has_phone_number,
            subscription_level: viewer_data.subscription_level,
            follower_count: viewer_data.follower_count,
            resurrection_time_ms,
            product: request_type.to_string(),
            now_ms: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_millis() as i64,
            fs_overrides,
        };
        let params = self.evaluate_feature_switches(&fs_recipient_inputs);

        let push_to_home_post_id = non_zero(proto_query.push_to_home_post_id);
        let device_status = proto_query.device_status.unwrap_or_default();
        let time_zone_name = device_status.time_zone;
        let device_state = crate::models::query::DeviceState {
            battery_level: device_status.battery_level,
            is_charging: device_status.is_charging,
            brightness_level: device_status.brightness_level,
            video_muted: device_status.video_muted,
            volume_level: device_status.volume_level,
            audio_route: device_status.audio_route.clone(),
            curr_session_time: device_status.curr_session_time,
            curr_session_depth: device_status.curr_session_depth,
            prev_session_gap: device_status.prev_session_gap,
        };
        let prediction_id = generate_request_id();
        let request_id = resolve_request_id(proto_query.request_id);
        let is_shadow_traffic = crate::util::shadow::is_shadow_traffic(&params, prediction_id);
        let mut query = ScoredPostsQuery::new(
            proto_query.viewer_id,
            proto_query.client_app_id,
            proto_query.country_code,
            proto_query.language_code,
            proto_query.seen_ids,
            proto_query.served_ids,
            in_network_only,
            proto_query.is_bottom_request,
            params,
            self.decider.with_recipient(proto_query.viewer_id),
            viewer_data.roles,
            viewer_data.muted_keywords,
            viewer_data.follower_count,
            proto_query.topic_ids,
            proto_query.excluded_topic_ids,
            proto_query.exclude_videos,
            request_id,
            prediction_id,
            device_status.ip_address,
            device_status.user_agent,
            timezone_string_to_enum(time_zone_name.as_ref()),
            network_type_string_to_enum(device_status.device_network_type.as_ref()),
            device_status.client_version,
            device_status.device_id,
            device_status.mobile_device_id,
            device_status.mobile_device_ad_id,
            viewer_data.subscription_level,
            is_shadow_traffic,
            proto_query.is_preview,
            viewer_data.age_in_years,
            viewer_data.created_at_msec,
            push_to_home_post_id,
        );
        query.time_zone_name = time_zone_name;
        query.request_type = request_type;
        query.device_state = device_state;
        query.resurrection_time_ms = resurrection_time_ms;
        query.fs_recipient_inputs = Some(fs_recipient_inputs);
        query.is_under_the_hood_request =
            proto_query.is_under_the_hood_request && query.params.get(params::EnableUnderTheHood);

        query.dsp_client_context = proto_query.dsp_client_context;

        let root_span = b3_info.root_span(info_span!(
            "request",
            endpoint = span_name,
            trace = %b3_info.trace_id_str,
            user = %query.user_id,
            b3 = %b3_info.b3_sampled,
        ));

        Ok(RequestContext {
            b3_info,
            query,
            root_span,
        })
    }"##

-- home-mixer/server.rs
server_item evaluateFeatureSwitches r##"    fn evaluate_feature_switches(
        &self,
        inputs: &FsRecipientInputs,
    ) -> xai_feature_switches::Params {
        let mut results = self.feature_switches.match_recipient(&inputs.recipient());

        if !inputs.fs_overrides.is_empty() {
            for (key, value) in &inputs.fs_overrides {
                results.override_fs(key.clone(), value);
            }
            tracing::info!(
                "Applied {} FS overrides: {:?}",
                inputs.fs_overrides.len(),
                inputs.fs_overrides.keys().collect::<Vec<_>>()
            );
        }

        results.into()
    }"##

-- home-mixer/server.rs
server_item fetchViewerData r##"    async fn fetch_viewer_data(&self, viewer_id: u64) -> ViewerData {
        match tokio::time::timeout(
            std::time::Duration::from_millis(VIEWER_ROLES_TIMEOUT_MS),
            self.gizmoduck_client.get_viewer_data_with_fields(
                viewer_id,
                &[
                    QueryFields::ROLES,
                    QueryFields::MUTE_SETTINGS,
                    QueryFields::COUNTS,
                    QueryFields::SAFETY,
                    QueryFields::EXTENDED_PROFILE,
                    QueryFields::ACCOUNT,
                    QueryFields::DEVICES,
                    QueryFields::EXTENDED_ACCOUNT,
                ],
            ),
        )
        .await
        {
            Ok(Ok(data)) => data,
            Ok(Err(_)) | Err(_) => ViewerData::default(),
        }
    }"##

-- home-mixer/server.rs
server_item fetchResurrectionTime r##"    async fn fetch_resurrection_time(&self, user_id: u64) -> Option<i64> {
        match tokio::time::timeout(
            std::time::Duration::from_millis(VIEWER_ROLES_TIMEOUT_MS),
            self.resurrection_date_client.fetch(user_id),
        )
        .await
        {
            Ok(Ok(ts)) => ts,
            Ok(Err(e)) => {
                tracing::warn!(user_id, error = %e, "failed to fetch resurrection date");
                None
            }
            Err(_) => {
                tracing::warn!(user_id, "resurrection date fetch timed out");
                None
            }
        }
    }"##

-- home-mixer/models/query.rs
server_item newQuery r##"    pub fn new(
        user_id: u64,
        client_app_id: i32,
        country_code: String,
        language_code: String,
        seen_ids: Vec<u64>,
        served_ids: Vec<u64>,
        in_network_only: bool,
        is_bottom_request: bool,
        params: Params,
        decider: Decider,
        user_roles: Vec<String>,
        muted_keywords: Vec<String>,
        follower_count: Option<i64>,
        topic_ids: Vec<i64>,
        excluded_topic_ids: Vec<i64>,
        exclude_videos: bool,
        request_id: u64,
        prediction_id: u64,
        ip_address: String,
        user_agent: String,
        time_zone: Timezone,
        device_network_type: DeviceNetworkType,
        client_version: String,
        device_id: String,
        mobile_device_id: String,
        mobile_device_ad_id: String,
        subscription_level: Option<SubscriptionLevel>,
        is_shadow_traffic: bool,
        is_preview: bool,
        age_in_years: Option<i32>,
        created_at_msec: Option<i64>,
        push_to_home_post_id: Option<u64>,
    ) -> Self {
        Self {
            user_id,
            client_app_id,
            country_code,
            language_code,
            seen_ids,
            served_ids,
            in_network_only,
            request_type: RequestType::ForYou,
            is_bottom_request,
            is_top_request: false,
            bloom_filter_entries: vec![],
            cross_account_bloom_filter_entries: vec![],
            device_account_seen_ms: None,
            device_accounts_read: false,
            scoring_sequence: None,
            columnar_scoring_sequence: None,
            history_topics: None,
            stats_history_topics: None,
            recent_views: Vec::new(),
            recent_view_topics: std::collections::HashMap::new(),
            immersive_columnar_scoring_sequence: None,
            retrieval_sequence: None,
            columnar_retrieval_sequence: None,
            user_features: UserFeatures {
                muted_keywords,
                follower_count,
                ..Default::default()
            },
            followed_user_ids_hydrated: false,
            user_roles,
            params,
            decider: Some(decider),
            request_id,
            prediction_id,
            request_time_ms: current_time_ms(),
            cached_posts: vec![],
            has_cached_posts: false,
            rescore_cached_posts: false,
            cached_critic_blob: None,
            return_backbone_scores: false,
            is_debug_request: false,
            topic_ids,
            excluded_topic_ids,
            exclude_videos,
            in_network_replies: Default::default(),
            viewer_minhash: None,
            ip_address,
            user_agent,
            time_zone,
            time_zone_name: String::new(),
            device_network_type,
            client_version,
            device_id,
            mobile_device_id,
            mobile_device_ad_id,
            device_state: DeviceState::default(),
            dsp_client_context: None,
            user_demographics: None,
            ip_location: None,
            user_age_in_years: age_in_years,
            user_created_at_msec: created_at_msec,
            resurrection_time_ms: None,
            fs_recipient_inputs: None,
            user_inferred_gender: None,
            user_inferred_gender_score: None,
            viewer_nsfw_consumption: None,
            understood_languages: None,
            followed_grok_topics: None,
            followed_starter_packs: None,
            explicit_engagement_signals: None,
            implicit_engagement_signals: None,
            user_installed_apps: None,
            recent_search_queries: None,
            subscription_level,
            is_shadow_traffic,
            is_under_the_hood_request: false,
            under_the_hood_setting_enabled: false,
            under_the_hood_trace_limited: false,
            is_preview,
            is_polling: false,
            cursor: None,
            request_context: String::new(),
            served_history: vec![],
            frame_dismissals: None,
            who_to_follow_eligible: false,
            feed_survey_eligible: false,
            video_carousel_eligible: false,
            video_carousel_hidden: false,
            seen_carousel_video_ids: HashSet::new(),
            non_polling_timestamps: None,
            impressed_post_ids: Vec::new(),
            push_to_home_post_id,
            seed_candidate_post_ids: Vec::new(),
            following_pagination_meta: Arc::new(OnceLock::new()),
            ad_drops: Arc::default(),
            video_carousel: Arc::new(OnceLock::new()),
            video_carousel_ctr_model: Arc::new(OnceLock::new()),
            served_post_score_infos: Arc::new(OnceLock::new()),
        }
    }"##

-- home-mixer/models/query.rs
server_item currentTimeMs r##"pub fn current_time_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis() as i64
}"##

-- home-mixer/server.rs
server_item forYouHandler r##"    async fn get_for_you_feed(
        &self,
        request: Request<pb::ForYouFeedQuery>,
    ) -> Result<Response<ForYouFeedResponse>, Status> {
        let b3_info = extract_b3_info(request.metadata());
        let feed_query = request.into_inner();
        let proto_query = feed_query
            .query
            .ok_or_else(|| Status::invalid_argument("query must be specified"))?;
        let ctx = self
            .query_builder
            .build(
                b3_info,
                proto_query,
                Default::default(),
                "for_you_feed",
                RequestType::ForYou,
            )
            .await?;
        let RequestContext {
            b3_info,
            query,
            root_span,
        } = ctx;
        let output = self.get_for_you_feed(query).instrument(root_span).await?;

        let mut response = Response::new(ForYouFeedResponse {
            items: output.items,
            pipeline_trace: output.pipeline_trace,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
server_item debugForYouHandler r##"    async fn get_debug_for_you_feed(
        &self,
        request: Request<pb::DebugForYouFeedQuery>,
    ) -> Result<Response<ForYouFeedResponse>, Status> {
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
                "debug_for_you_feed",
                RequestType::ForYou,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;
        query.return_backbone_scores = true;
        let output = self.get_for_you_feed(query).instrument(root_span).await?;

        let mut response = Response::new(ForYouFeedResponse {
            items: output.items,
            pipeline_trace: output.pipeline_trace,
        });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
server_item forYouUrtHandler r##"    async fn get_for_you_feed_urt(
        &self,
        request: Request<pb::ForYouFeedQuery>,
    ) -> Result<Response<ForYouFeedUrtResponse>, Status> {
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
                "for_you_feed_urt",
                RequestType::ForYou,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;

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
            .get_for_you_feed_urt(query)
            .instrument(root_span)
            .await?;

        let mut response = Response::new(ForYouFeedUrtResponse { urt: urt.into() });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/server.rs
server_item debugForYouUrtHandler r##"    async fn get_debug_for_you_feed_urt(
        &self,
        request: Request<pb::DebugForYouFeedQuery>,
    ) -> Result<Response<ForYouFeedUrtResponse>, Status> {
        let strato_ctx = strato_context::parse(request.metadata()).unwrap_or_default();
        let mut b3_info = extract_b3_info(request.metadata());
        b3_info.force_sample();

        let debug_query = request.into_inner();
        let fs_overrides = debug_query.feature_switch_overrides;
        let proto_query = debug_query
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
                fs_overrides,
                "debug_for_you_feed_urt",
                RequestType::ForYou,
            )
            .await?;
        let RequestContext {
            b3_info,
            mut query,
            root_span,
        } = ctx;

        query.return_backbone_scores = true;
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
            .get_for_you_feed_urt(query)
            .instrument(root_span)
            .await?;

        let mut response = Response::new(ForYouFeedUrtResponse { urt: urt.into() });
        b3_info.inject_trace_response_header(&mut response);
        Ok(response)
    }"##

-- home-mixer/for_you_server.rs
server_item getForYouFeed r##"    pub(crate) async fn get_for_you_feed(
        &self,
        query: ScoredPostsQuery,
    ) -> Result<ForYouFeedOutput, Status> {
        if params::TEST_USER_IDS.contains(&query.user_id) {
            return Ok(ForYouFeedOutput {
                items: vec![],
                pipeline_trace: None,
            });
        }

        let (result, trace) = self.pipeline.execute_traced(query).await;
        feed_log::log_feed_response(&result);

        let show_frame = result.query.params.get(params::EnableUnderTheHoodFrame)
            && result.query.params.get(params::EnableUnderTheHood)
            && (!result.query.params.get(params::EnableUnderTheHoodSetting)
                || result.query.under_the_hood_setting_enabled)
            && !result.query.under_the_hood_trace_limited
            && under_the_hood::is_viewer_visible_request(&result.query);
        let rendered = if show_frame || result.query.is_under_the_hood_request {
            trace.as_ref().map(under_the_hood::pipeline_trace)
        } else {
            None
        };
        let mut items = result.selected_candidates;
        let trace_frame = async {
            let trace = rendered.as_ref().filter(|_| show_frame)?;
            under_the_hood::trace_frame(self.jetfuel_client.as_ref(), &result.query, trace).await
        };
        let heads_cards = async {
            if heads_card::shows(&result.query) {
                heads_card::add_cards(self.jetfuel_client.as_ref(), &result.query, &mut items)
                    .await;
            }
        };
        let (trace_frame, ()) = tokio::join!(trace_frame, heads_cards);
        if let Some(frame) = trace_frame {
            items.insert(
                0,
                FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Frame(frame)),
                },
            );
        }

        Ok(ForYouFeedOutput {
            pipeline_trace: rendered.filter(|_| result.query.is_under_the_hood_request),
            items,
        })
    }"##

-- home-mixer/for_you_server.rs
server_item getForYouFeedUrt r##"    pub(crate) async fn get_for_you_feed_urt(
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
        let entry_id_nonce = query
            .params
            .get(params::EnableEntryIdRandomHash)
            .then_some(query.request_id);
        let video_carousel_header_icon = query.params.get(params::EnableVideoCarouselHeaderIcon);
        let video_carousel_see_less_often =
            query.params.get(params::EnableVideoCarouselSeeLessOften);

        let output = self.get_for_you_feed(query).await?;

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
            entry_id_nonce,
            request_type,
            request_id,
            video_carousel_header_icon,
            video_carousel_see_less_often,
        );

        xai_urt_thrift::serialize_binary(&timeline_response)
            .map_err(|e| Status::internal(format!("failed to serialize URT: {e}")))
    }"##

-- home-mixer/util/under_the_hood.rs
server_item isViewerVisible r##"pub fn is_viewer_visible_request(query: &ScoredPostsQuery) -> bool {
    !query.is_polling
        && RequestContext::parse(&query.request_context) != RequestContext::BackgroundFetch
}"##

-- home-mixer/util/under_the_hood.rs
server_item traceRoute r##"pub const TRACE_FRAME_ROUTE: &str = "/cards/under_the_hood/trace";"##

-- home-mixer/util/under_the_hood.rs
server_item traceFrame r##"pub async fn trace_frame(
    jetfuel_client: &dyn JetfuelClient,
    query: &ScoredPostsQuery,
    trace: &pb::PipelineTrace,
) -> Option<pb::Frame> {
    let view = jetfuel_direct_frame_source::view(query);
    let body = trace_json(trace).to_string();
    let payload = match jetfuel_client
        .post_frame(TRACE_FRAME_ROUTE, &body, &view)
        .await
    {
        Ok(Some(payload)) => payload,
        Ok(None) => return None,
        Err(e) => {
            tracing::warn!(
                request_id = query.request_id,
                error = %e,
                "under-the-hood trace frame fetch failed"
            );
            return None;
        }
    };
    Some(pb::Frame {
        payload,
        height: 0,
        is_dismissible: false,
        placement_id: 0,
        route: TRACE_FRAME_ROUTE.to_string(),
        occurrence: 0,
        fetch_route: TRACE_FRAME_ROUTE.to_string(),
    })
}"##

-- home-mixer/util/heads_card.rs
server_item cardRoute r##"pub const HEADS_CARD_ROUTE: &str = "/cards/under_the_hood/heads";"##

-- home-mixer/util/heads_card.rs
server_item budget r##"const BUDGET: Duration = Duration::from_millis(300);"##

-- home-mixer/util/heads_card.rs
server_item eligible r##"pub fn eligible(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && !query.is_under_the_hood_request
        && query.user_id != 0
        && query.params.get(EnableUnderTheHood)
        && query.params.get(EnableUnderTheHoodFrame)
        && query.params.get(EnablePostHeadsCard)
        && query.params.get(EnableRanking)
}"##

-- home-mixer/util/heads_card.rs
server_item shows r##"pub fn shows(query: &ScoredPostsQuery) -> bool {
    eligible(query)
        && (!query.params.get(EnableUnderTheHoodSetting) || query.under_the_hood_setting_enabled)
}"##

-- home-mixer/util/heads_card.rs
server_item addCards r##"pub async fn add_cards(
    jetfuel_client: &dyn JetfuelClient,
    query: &ScoredPostsQuery,
    items: &mut Vec<pb::FeedItem>,
) {
    let exact = query.params.get(EnableExactPostHeads);
    let supplementary = query.params.get(EnablePostHeadsSupplementaryFrame);
    let placement = if supplementary { "post" } else { "row" };
    let (mut bodies, mut no_heads) = (Vec::new(), 0);
    for (i, item) in items.iter().enumerate() {
        if let Some(pb::feed_item::Item::Post(post)) = &item.item {
            match body(post, exact, placement) {
                Some(body) => bodies.push((i, body)),
                None => no_heads += 1,
            }
        }
    }
    record("no_heads", no_heads);
    if bodies.is_empty() {
        return;
    }

    let view = jetfuel_direct_frame_source::view(query);
    let start = Instant::now();
    let results = join_all(bodies.iter().map(|(_, body)| {
        tokio::time::timeout_at(
            start + BUDGET,
            jetfuel_client.post_frame(HEADS_CARD_ROUTE, body, &view),
        )
    }))
    .await;
    let mut cards = Vec::with_capacity(bodies.len());
    let (mut empty, mut errors, mut timeouts, mut first_error) = (0, 0, 0, None);
    for ((i, _), result) in bodies.into_iter().zip(results) {
        match result {
            Ok(Ok(Some(payload))) => cards.push((i, payload)),
            Ok(Ok(None)) => empty += 1,
            Ok(Err(e)) => {
                errors += 1;
                first_error.get_or_insert(e);
            }
            Err(_) => timeouts += 1,
        }
    }
    record("rendered", cards.len());
    record("empty", empty);
    record("error", errors);
    record("timeout", timeouts);
    if let Some(receiver) = global_stats_receiver() {
        receiver.observe_expo(LATENCY_METRIC, &[], start.elapsed().as_secs_f64());
    }
    if let Some(e) = first_error {
        tracing::warn!(
            request_id = query.request_id,
            error_count = errors,
            error = %e,
            "under-the-hood heads card fetch failed"
        );
    }

    if supplementary {
        for (i, payload) in cards {
            if let Some(pb::feed_item::Item::Post(post)) = &mut items[i].item {
                post.supplementary_frame = Some(card_frame(payload, 0));
            }
        }
        return;
    }

    let mut rows = Vec::with_capacity(items.len() + cards.len());
    let mut cards = cards.into_iter().peekable();
    let mut occurrence = 0;
    for (i, item) in std::mem::take(items).into_iter().enumerate() {
        let position = item.position;
        rows.push(item);
        if let Some((_, payload)) = cards.next_if(|&(j, _)| j == i) {
            rows.push(pb::FeedItem {
                position,
                item: Some(pb::feed_item::Item::Frame(card_frame(payload, occurrence))),
            });
            occurrence += 1;
        }
    }
    *items = rows;
}"##

-- home-mixer/util/heads_card.rs
server_item cardFrame r##"fn card_frame(payload: String, occurrence: u32) -> pb::Frame {
    pb::Frame {
        payload,
        height: 0,
        is_dismissible: false,
        placement_id: 0,
        route: HEADS_CARD_ROUTE.to_string(),
        occurrence,
        fetch_route: HEADS_CARD_ROUTE.to_string(),
    }
}"##

-- candidate-pipeline/candidate_pipeline.rs
server_item execute r##"    async fn execute(&self, query: Q) -> PipelineResult<Q, C> {
        self.execute_traced(query).await.0
    }"##

-- candidate-pipeline/candidate_pipeline.rs
server_item executeTraced r##"    async fn execute_traced(&self, query: Q) -> (PipelineResult<Q, C>, Option<PipelineTrace>) {
        xai_stats_receiver::with_scoped_metric_labels(
            vec![("pipeline".to_string(), self.name().to_string())],
            pipeline_summary::scope(
                self.name(),
                type_name_of_val(self),
                self.execute_instrumented(query),
            ),
        )
        .await
    }"##

-- candidate-pipeline/candidate_pipeline.rs
server_item executeInstrumented r##"    async fn execute_instrumented(&self, query: Q) -> PipelineResult<Q, C> {
        self.execute_stages(query).await
    }"##

-- candidate-pipeline/pipeline_summary.rs
server_item scope r##"pub async fn scope<F: Future>(
    pipeline: &'static str,
    type_name: &'static str,
    fut: F,
) -> (F::Output, Option<PipelineTrace>) {
    let nested = ACTIVE.try_with(|_| ()).is_ok();
    let (output, trace) = ACTIVE
        .scope(
            RefCell::new(Some(PipelineSummary::new(pipeline, type_name))),
            async {
                let output = fut.await;
                let summary = ACTIVE.with(|summary| summary.borrow_mut().take());
                (output, summary.map(PipelineSummary::finish))
            },
        )
        .await;
    if nested {
        with_active(|parent| {
            if let Some(stage) = parent.trace.stages.last_mut() {
                stage.nested.extend(trace.clone());
            }
        });
    }
    (output, trace)
}"##

end ServerProof.Src
