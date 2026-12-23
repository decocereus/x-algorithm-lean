import OuterSourceProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/OuterSources.py` compares it with upstream byte
for byte. The `enable` methods are already in `Activation.Src`, and the default method `Source::run` is `PathProof.Src.sourceRun`.
-/
namespace OuterSource.Src

-- home-mixer/sources/ads_source.rs
source_item adsSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let request = build_ad_index_request(query);
        let sr_router_enabled = query
            .decider
            .as_ref()
            .is_some_and(|d| d.enabled(SR_ROUTER_DECIDER));

        let response = self
            .ad_index_client
            .get_eligible_ads(request, sr_router_enabled)
            .await
            .map_err(|e| format!("AdsSource: {e}"))?;

        let feed_items = response
            .ad_info
            .into_iter()
            .map(|ad| FeedItem {
                position: 0,
                item: Some(feed_item::Item::Ad(ad)),
            })
            .collect();
        Ok(feed_items)
    }"##

source_item adsRequest r##"fn build_ad_index_request(query: &ScoredPostsQuery) -> AdIndexRequest {
    let product_surface = match query.request_type {
        RequestType::RankedFollowing => ProductSurface::HomeTimelineRankedFollowing,
        RequestType::Following => ProductSurface::HomeTimelineLatest,
        _ => ProductSurface::HomeTimelineRanking,
    };

    let dsp_client_context = query.dsp_client_context.clone().filter(|dcc| {
        dcc.google_sdk.as_ref().is_some_and(|g| {
            !g.gsig_native.is_empty() || g.gsigs_native.iter().any(|s| !s.is_empty())
        })
    });

    AdIndexRequest {
        user_id: query.user_id as i64,
        product_surface: product_surface as i32,
        dsp_client_context,
        client_seen_post_ids: query.seen_ids.iter().map(|&id| id as i64).collect(),
        feed_request_context: FeedRequestContext::from(RequestContext::parse(
            &query.request_context,
        )) as i32,
        feed_cursor_direction: feed_cursor_direction(query.cursor.as_ref()) as i32,
        client_context: Some(ClientContext {
            user_id: query.user_id as i64,
            app_id: query.client_app_id as i64,
            country_code: query.country_code.clone(),
            language_code: query.language_code.clone(),
            ip_address: query.ip_address.clone(),
            user_agent: query.user_agent.clone(),
            user_roles: query.user_roles.clone(),
            device_id: query.device_id.clone(),
            mobile_device_id: query.mobile_device_id.clone(),
            mobile_device_ad_id: query.mobile_device_ad_id.clone(),
            client_version: query.client_version.clone(),
            time_zone: query.time_zone_name.clone(),
            ..Default::default()
        }),
        ..Default::default()
    }
}"##

-- home-mixer/sources/who_to_follow_source.rs
source_item maxWhoToFollow r##"const MAX_WHO_TO_FOLLOW_USERS: usize = 3;"##

source_item excludedLimit r##"const EXCLUDED_USER_IDS_LIMIT: usize = 200;"##

source_item whoSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let request = build_wtf_request(query);

        let mut response = self
            .who_to_follow_client
            .get_wtf_recommendations(request)
            .await
            .map_err(|e| format!("WhoToFollowSource: {e}"))?;

        if response.user_recommendations.is_empty() {
            return Ok(vec![]);
        }

        response
            .user_recommendations
            .truncate(MAX_WHO_TO_FOLLOW_USERS);

        let module = WhoToFollowModule {
            who_to_follow_response: Some(response),
        };

        Ok(vec![FeedItem {
            position: 0,
            item: Some(feed_item::Item::WhoToFollow(module)),
        }])
    }"##

source_item whoRequest r##"fn build_wtf_request(query: &ScoredPostsQuery) -> AccountRecommendationsMixerRequest {
    let excluded_user_ids = get_excluded_user_ids(query);
    let reactive = WhoToFollowReactiveContext {
        excluded_user_ids,
        followed_user_id: None,
        dismissed_user_id: None,
    };

    let (product, product_context) = match query.request_type {
        RequestType::Following => (
            Product::HomeReverseChronWhoToFollow,
            ProductContext {
                context: Some(
                    product_context::Context::HomeReverseChronWhoToFollowProductContext(
                        HomeReverseChronWhoToFollowProductContext {
                            wtf_reactive_context: Some(reactive),
                        },
                    ),
                ),
            },
        ),
        _ => (
            Product::HomeWhoToFollow,
            ProductContext {
                context: Some(product_context::Context::HomeWhoToFollowProductContext(
                    HomeWhoToFollowProductContext {
                        wtf_reactive_context: Some(reactive),
                    },
                )),
            },
        ),
    };

    AccountRecommendationsMixerRequest {
        client_context: Some(ClientContext {
            user_id: Some(query.user_id as i64),
            app_id: Some(query.client_app_id as i64),
            country_code: Some(query.country_code.clone()),
            language_code: Some(query.language_code.clone()),
            ip_address: Some(query.ip_address.clone()),
            user_agent: Some(query.user_agent.clone()),
            ..Default::default()
        }),
        product: product as i32,
        debug_params: None,
        cursor: None,
        product_context: Some(product_context),
    }
}"##

source_item whoExcluded r##"fn get_excluded_user_ids(query: &ScoredPostsQuery) -> Vec<i64> {
    query
        .served_history
        .iter()
        .flat_map(|sh| &sh.entries)
        .filter(|entry| entry.entity_type == EntityIdType::WHO_TO_FOLLOW)
        .flat_map(|entry| {
            entry
                .item_ids
                .iter()
                .flatten()
                .filter_map(|item| item.user_id)
        })
        .take(EXCLUDED_USER_IDS_LIMIT)
        .collect()
}"##

-- home-mixer/sources/prompts_source.rs
source_item promptsSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let request = build_get_injections_request(query);

        let injections = self
            .prompts_client
            .get_injections(request)
            .await
            .map_err(|e| format!("PromptsSource: {e}"))?;

        injections
            .into_iter()
            .map(|injection| {
                let bytes = xai_prompts_thrift::serialize_binary(&injection)
                    .map_err(|e| format!("PromptsSource: serialization failed: {e}"))?;
                Ok(FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Prompt(Prompt {
                        injection: bytes.into(),
                    })),
                })
            })
            .collect()
    }"##

source_item promptsRequest r##"fn build_get_injections_request(query: &ScoredPostsQuery) -> GetInjectionsRequest {
    let client_context = ClientContext {
        user_id: Some(query.user_id as i64),
        client_application_id: Some(query.client_app_id as i64),
        device_id: if query.device_id.is_empty() {
            None
        } else {
            Some(query.device_id.clone())
        },
        country_code: Some(query.country_code.clone()),
        language_code: Some(query.language_code.clone()),
        user_agent: Some(query.user_agent.clone()),
        ip_address: Some(query.ip_address.clone()),
    };

    let display_location = match query.request_type {
        RequestType::Following => DisplayLocation::HOME_LATEST_TIMELINE,
        _ => DisplayLocation::HOME_TIMELINE,
    };
    let display_context = DisplayContext {
        display_location,
        timeline_id: None,
    };

    let request_targeting_context = RequestTargetingContext {
        ranking_disabler_with_latest_controls_avaliable: None,
        is_empty_state: None,
        is_first_request_after_signup: None,
        is_end_of_timeline: None,
    };

    let supported_prompt_types: BTreeSet<PromptType> = [
        PromptType::INLINE_PROMPT,
        PromptType::FULL_COVER,
        PromptType::HALF_COVER,
        PromptType::RELEVANCE_PROMPT,
    ]
    .into_iter()
    .collect();

    let user_roles = if query.user_roles.is_empty() {
        None
    } else {
        Some(query.user_roles.iter().cloned().collect())
    };

    GetInjectionsRequest {
        client_context,
        display_context,
        request_targeting_context: Some(request_targeting_context),
        user_roles,
        supported_prompt_types: Some(supported_prompt_types),
    }
}"##

-- home-mixer/sources/push_to_home_source.rs
source_item maxRepliers r##"const MAX_REPLIERS: usize = 3;"##

source_item pushSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let focal_tweet_id = match query.push_to_home_post_id {
            Some(id) => id,
            None => return Ok(vec![]),
        };

        let core_data = self
            .tes_client
            .get_tweet_core_datas(vec![focal_tweet_id])
            .await;

        let core_data = match core_data.get(&focal_tweet_id) {
            Some(Ok(Some(cd))) => cd,
            Some(Ok(None)) => return Ok(vec![]),
            Some(Err(e)) => {
                return Err(format!(
                    "PushToHomeSource: TES error for tweet {focal_tweet_id}: {e}"
                ));
            }
            None => return Ok(vec![]),
        };

        let is_root = core_data.in_reply_to_tweet_id.is_none();

        let facepile_ids = if is_root {
            self.fetch_top_repliers(query.user_id, focal_tweet_id, core_data.author_id)
                .await
        } else {
            vec![]
        };

        let pth_post = PushToHomePost {
            tweet_id: focal_tweet_id,
            author_id: core_data.author_id,
            in_reply_to_tweet_id: core_data.in_reply_to_tweet_id.unwrap_or(0),
            conversation_id: core_data.conversation_id.unwrap_or(0),
            facepile_user_ids: facepile_ids,
            served_type: ServedType::ForYouPushToHome as i32,
        };

        Ok(vec![FeedItem {
            position: 0,
            item: Some(feed_item::Item::PushToHome(pth_post)),
        }])
    }"##

source_item topRepliers r##"    async fn fetch_top_repliers(
        &self,
        viewer_id: u64,
        focal_tweet_id: u64,
        author_id: u64,
    ) -> Vec<u64> {
        match self
            .reply_mixer_client
            .get_scored_replies(viewer_id, focal_tweet_id, focal_tweet_id, author_id)
            .await
        {
            Ok(replies) => replies
                .into_iter()
                .filter_map(|r| {
                    r.author_id
                        .map(|id| id as u64)
                        .filter(|&id| id != author_id)
                })
                .take(MAX_REPLIERS)
                .collect(),
            Err(e) => {
                warn!(error = %e, "PushToHomeSource: reply-mixer failed, skipping repliers");
                vec![]
            }
        }
    }"##

-- home-mixer/sources/jetfuel_frame_source.rs
source_item frameSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let viewer = query.get_viewer();
        let viewer = viewer.as_ref();
        let fetched = join_all(frames::requests(query, via_strato).into_iter().map(
            |request| async move {
                let payload = self
                    .strato_client
                    .get_jetfuel_payload(&request.fetch_route, viewer)
                    .await
                    .map_err(|e| e.to_string());
                (request, payload)
            },
        ))
        .await;
        frames::collect("JetfuelFrameSource", fetched)
    }"##

source_item viaStrato r##"fn via_strato(frame: &FrameDef) -> bool {
    frame.fetch == Fetch::Strato
}"##

-- home-mixer/sources/jetfuel_direct_frame_source.rs
source_item directSource r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let view = view(query);
        let view = &view;
        let fetched = join_all(frames::requests(query, via_jetfuel).into_iter().map(
            |request| async move {
                let Fetch::Jetfuel { height } = request.frame.fetch else {
                    return (request, Ok(None));
                };
                let payload = self
                    .jetfuel_client
                    .fetch_payload(&request.fetch_route, view)
                    .await
                    .map(|payload| payload.map(|payload| (payload, height)))
                    .map_err(|e| e.to_string());
                (request, payload)
            },
        ))
        .await;
        frames::collect("JetfuelDirectFrameSource", fetched)
    }"##

source_item viaJetfuel r##"fn via_jetfuel(frame: &FrameDef) -> bool {
    matches!(frame.fetch, Fetch::Jetfuel { .. })
}"##

source_item jetfuelView r##"pub(crate) fn view(query: &ScoredPostsQuery) -> JetfuelView {
    JetfuelView {
        client_app_id: i64::from(query.client_app_id),
        client_version: query.client_version.clone(),
        user_agent: query.user_agent.clone(),
        locale: query.language_code.clone(),
        country_code: query.country_code.clone(),
        user_id: (query.user_id != 0).then_some(query.user_id),
        ..Default::default()
    }
}"##

-- home-mixer/frames/request.rs
source_item frameRequests r##"pub fn requests(
    query: &ScoredPostsQuery,
    include: impl Fn(&FrameDef) -> bool,
) -> Vec<FrameRequest> {
    let mut wanted: Vec<(&'static FrameDef, u32)> = Vec::new();
    for frame in eligible(query).filter(|frame| include(frame)) {
        for occurrence in 0..frame.placement.occurrences(MAX_ORGANIC_FEED_LEN) {
            wanted.push((frame, occurrence as u32));
        }
    }
    wanted.sort_by_key(|(frame, occurrence)| {
        let recurring = !matches!(frame.placement, Placement::Pinned { .. });
        (recurring, *occurrence)
    });
    wanted.truncate(MAX_JETFUEL_FRAMES_PER_RESPONSE);

    wanted
        .into_iter()
        .map(|(frame, occurrence)| {
            let fetch_route = match frame.placement {
                Placement::EveryNItems { rotating: true, .. } => {
                    let next_card = resume_index(&query.served_history, frame.route)
                        .map_or(0, |last_served| last_served.wrapping_add(1));
                    format!("{}?i={}", frame.route, next_card.wrapping_add(occurrence))
                }
                _ => frame.route.to_string(),
            };
            FrameRequest {
                frame,
                occurrence,
                fetch_route,
            }
        })
        .collect()
}"##

source_item collectFrames r##"pub fn collect(
    component: &str,
    fetched: Vec<(FrameRequest, FetchedPayload)>,
) -> Result<Vec<FeedItem>, String> {
    let mut items = Vec::new();
    let mut failed_routes = Vec::new();
    for (request, payload) in fetched {
        match payload {
            Ok(Some((payload, height))) if !payload.is_empty() => items.push(FeedItem {
                position: 0,
                item: Some(feed_item::Item::Frame(Frame {
                    payload,
                    height,
                    is_dismissible: request.frame.is_dismissible,
                    placement_id: request.frame.placement_id,
                    route: request.frame.route.to_string(),
                    occurrence: request.occurrence,
                    fetch_route: request.fetch_route,
                })),
            }),
            Ok(_) => {}
            Err(_) => failed_routes.push(request.frame.route),
        }
    }

    if failed_routes.is_empty() {
        return Ok(items);
    }
    if let Some(receiver) = global_stats_receiver() {
        let metric = format!("{component}.payload_failed");
        for route in &failed_routes {
            receiver.incr(&metric, &[("route", route)], 1);
        }
    }
    if items.is_empty() {
        return Err(format!(
            "jetfuel payload fetch failed for {}",
            failed_routes.join(", ")
        ));
    }
    warn!(
        routes = failed_routes.join(", "),
        "{component}: some jetfuel payloads failed, serving the rest"
    );
    Ok(items)
}"##

-- home-mixer/sources/feed_survey_source.rs
source_item surveySource r##"    async fn source(&self, _query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        Ok(vec![FeedItem {
            position: FEED_SURVEY_POSITION as i32,
            item: Some(feed_item::Item::FeedSurvey(FeedSurvey {})),
        }])
    }"##

-- home-mixer/params/config.rs
source_item surveyPosition r##"pub const FEED_SURVEY_POSITION: usize = 12;"##

source_item maxFrames r##"pub const MAX_JETFUEL_FRAMES_PER_RESPONSE: usize = 8;"##

end OuterSource.Src
