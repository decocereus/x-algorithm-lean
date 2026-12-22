import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/util/urt/video_carousel_marshaller.rs
output_item carouselNamespace r##"const ENTRY_NAMESPACE_VIDEO_CAROUSEL: &str = "video-carousel";"##

-- home-mixer/util/urt/video_carousel_marshaller.rs
output_item marshalCarousel r##"pub(super) fn marshal_video_carousel(
    carousel: &VideoCarouselModule,
    sort_index: i64,
    module_id: i64,
    language: &str,
    country: Option<&str>,
    header_icon: bool,
    feedback_info: Option<FeedbackInfo>,
) -> Option<TimelineEntry> {
    if carousel.videos.is_empty() {
        return None;
    }
    let module_entry_id = format!("{ENTRY_NAMESPACE_VIDEO_CAROUSEL}-{module_id}");

    let items: Vec<ModuleItem> = carousel
        .videos
        .iter()
        .enumerate()
        .map(|(index, video)| {
            let video = as_source_tweet(video);
            let mut tweet = make_tweet(video.tweet_id);
            tweet.display_type = TweetDisplayType::MEDIA_SHORT;
            ModuleItem {
                entry_id: format!(
                    "{module_entry_id}-{ENTRY_NAMESPACE_TWEET}-{}",
                    video.tweet_id
                ),
                item: make_tweet_item(
                    tweet,
                    Some(video_carousel_item_client_event_info(&video, index as i32)),
                    None,
                ),
                dispensable: None,
                tree_display: None,
                pill_group: None,
            }
        })
        .collect();

    Some(TimelineEntry {
        entry_id: module_entry_id,
        sort_index,
        content: TimelineEntryContent::TimelineModule(TimelineModule {
            items,
            display_type: ModuleDisplayType::COMPACT_CAROUSEL,
            header: header(lookup(HEADER_KEY, language, country), header_icon),
            footer: None,
            client_event_info: Some(video_carousel_module_client_event_info()),
            feedback_info,
            metadata: None,
            show_more_behavior: None,
        }),
        expiry_time: None,
    })
}"##

-- home-mixer/util/urt/video_carousel_marshaller.rs
output_item asSourceTweet r##"fn as_source_tweet(video: &ScoredPost) -> ScoredPost {
    if video.retweeted_tweet_id == 0 {
        return video.clone();
    }
    ScoredPost {
        tweet_id: video.retweeted_tweet_id,
        author_id: video.retweeted_user_id,
        retweeted_tweet_id: 0,
        retweeted_user_id: 0,
        ..video.clone()
    }
}"##

-- home-mixer/util/urt/wtf_marshaller.rs
output_item userNamespace r##"const ENTRY_NAMESPACE_USER: &str = "user";"##

-- home-mixer/util/urt/wtf_marshaller.rs
output_item wtfNamespace r##"const ENTRY_NAMESPACE_WTF: &str = "who-to-follow";"##

-- home-mixer/util/urt/wtf_marshaller.rs
output_item marshalWtf r##"pub(super) fn marshal_wtf(
    wtf: &WhoToFollowModule,
    sort_index: i64,
    client_app_id: i32,
    module_id: i64,
) -> Option<TimelineEntry> {
    let is_android = ClientPlatform::is_android(client_app_id);
    let user_display_type = if is_android {
        UserDisplayType::USER_COMPACT
    } else {
        UserDisplayType::USER
    };
    let module_display_type = if is_android {
        ModuleDisplayType::COMPACT_CAROUSEL
    } else {
        ModuleDisplayType::VERTICAL
    };
    let resp = wtf.who_to_follow_response.as_ref()?;

    let module_entry_id = format!("{}-{}", ENTRY_NAMESPACE_WTF, module_id);

    let header = resp.header.as_ref().and_then(|h| {
        h.title.as_ref().map(|title| ModuleHeader {
            text: title.clone(),
            sticky: Some(false),
            context: None,
            social_context: None,
            icon: None,
            button: None,
            custom_icon: None,
            display_type: Some(ModuleHeaderDisplayType::CLASSIC),
            landing_url: None,
        })
    });

    let footer = resp.footer.as_ref().and_then(|f| {
        f.action.as_ref().map(|action| ModuleFooter {
            text: action.title.clone(),
            url: None,
            landing_url: Some(Url {
                url_type: UrlType::DEEP_LINK,
                url: action.action_url.clone(),
                urt_endpoint_options: None,
            }),
            dismiss_after_interaction: None,
            display_type: Some(ModuleFooterDisplayType::CLASSIC),
        })
    });

    let module_items: Vec<ModuleItem> = resp
        .user_recommendations
        .iter()
        .map(|rec| {
            let social_context = rec.social_text.as_ref().map(|text| {
                let context_type = match rec.context_type() {
                    wtf_proto::ContextType::Geo => ContextType::LOCATION,
                    wtf_proto::ContextType::NewUser => ContextType::NEW_USER,
                    _ => ContextType::FOLLOW,
                };
                SocialContext::GeneralContext(GeneralContext {
                    context_type,
                    text: text.clone(),
                    url: None,
                    context_image_urls: None,
                    landing_url: None,
                })
            });

            let promoted_metadata = rec.ad_impression.as_ref().and_then(|imp| {
                imp.impression_id.as_ref().map(|id| PromotedMetadata {
                    advertiser_id: rec.user_id,
                    impression_id: None,
                    disclosure_type: None,
                    experiment_values: None,
                    promoted_trend_id: None,
                    promoted_trend_name: None,
                    promoted_trend_query_term: None,
                    ad_metadata_container: None,
                    promoted_trend_description: None,
                    impression_string: Some(id.clone()),
                    click_tracking_info: None,
                    advertiser_name: None,
                    rtb_ad_metadata: None,
                })
            });

            let user = User {
                id: rec.user_id,
                display_type: user_display_type,
                promoted_metadata,
                social_context,
                highlights: None,
                enable_reactive_blending: Some(true),
                reactive_triggers: None,
                awards_given: None,
            };
            ModuleItem {
                entry_id: format!(
                    "{}-{}-{}",
                    module_entry_id, ENTRY_NAMESPACE_USER, rec.user_id
                ),
                item: TimelineItem {
                    content: TimelineItemContent::User(user),
                    client_event_info: Some(wtf_item_client_event_info(
                        rec.tracking_token.as_deref(),
                    )),
                    feedback_info: None,
                    prompt: None,
                    reactive_triggers: None,
                },
                dispensable: None,
                tree_display: None,
                pill_group: None,
            }
        })
        .collect();

    let first_tracking_token = resp
        .user_recommendations
        .first()
        .and_then(|rec| rec.tracking_token.as_deref());

    Some(TimelineEntry {
        entry_id: module_entry_id,
        sort_index,
        content: TimelineEntryContent::TimelineModule(TimelineModule {
            items: module_items,
            display_type: module_display_type,
            header,
            footer,
            client_event_info: Some(wtf_module_client_event_info(first_tracking_token)),
            feedback_info: None,
            metadata: None,
            show_more_behavior: None,
        }),
        expiry_time: None,
    })
}"##

-- home-mixer/util/urt/feed_survey_marshaller.rs
output_item surveyId r##"const ENTRY_ID: &str = "relevanceprompt-feed-survey-prompt";"##

-- home-mixer/util/urt/feed_survey_marshaller.rs
output_item marshalSurvey r##"pub(super) fn marshal_feed_survey(
    sort_index: i64,
    language_code: &str,
    served_id: u64,
) -> TimelineEntry {
    let strings = survey_strings(language_code);

    let relevance = RelevancePrompt {
        title: strings.title.to_string(),
        confirmation: strings.confirmation.to_string(),
        is_relevant_text: strings.is_relevant.to_string(),
        not_relevant_text: strings.not_relevant.to_string(),
        is_relevant_callback: survey_callback("Relevant", served_id),
        not_relevant_callback: survey_callback("NotRelevant", served_id),
        reactive_triggers: None,
        display_type: Some(RelevancePromptDisplayType::COMPACT),
        is_relevant_follow_up: None,
        not_relevant_follow_up: None,
        subtitle: None,
        neutral_text: Some(strings.neutral.to_string()),
        neutral_callback: Some(survey_callback("Neutral", served_id)),
    };

    let prompt = Prompt {
        content: PromptContent::RelevancePrompt(relevance),
        client_event_info: Some(ClientEventInfo {
            component: Some(COMPONENT.to_string()),
            element: Some(ELEMENT.to_string()),
            details: None,
            action: None,
            entity_token: None,
        }),
        impression_callbacks: None,
    };

    TimelineEntry {
        entry_id: ENTRY_ID.to_string(),
        sort_index,
        content: TimelineEntryContent::Item(TimelineItem {
            content: TimelineItemContent::Prompt(prompt),
            client_event_info: None,
            feedback_info: None,
            prompt: None,
            reactive_triggers: None,
        }),
        expiry_time: None,
    }
}"##

end OutputProof.Src
