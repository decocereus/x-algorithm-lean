import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/util/urt/ad_marshaller.rs
output_item promotedNamespace r##"const ENTRY_NAMESPACE_PROMOTED_TWEET: &str = "promoted-tweet";"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item rtbNamespace r##"const ENTRY_NAMESPACE_RTB_IMAGE_AD: &str = "rtb-image-ad";"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item headerNamespace r##"const ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD: &str = "header-image-prompt-ad";"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item dspPreamble r##"const DSP_IMPRESSION_PREAMBLE: &str = "IS1:";"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item marshalAd r##"pub(super) fn marshal_ad(
    ad: &AdIndexInfo,
    sort_index: i64,
    request_type: RequestType,
) -> TimelineEntry {
    let impression_string = format!("{:x}", ad.impression_id);

    if let Some(info) = &ad.header_image_prompt_ad_info {
        return marshal_header_image_prompt_ad(
            ad,
            info,
            sort_index,
            request_type,
            &impression_string,
        );
    }

    if ad.post_id == 0 && ad.rtb_ad_metadata.is_some() {
        return marshal_ssp_ad(ad, sort_index, &impression_string);
    }

    let entry_id = format!(
        "{}-{}-{}",
        ENTRY_NAMESPACE_PROMOTED_TWEET, ad.post_id, impression_string
    );

    let url_params: BTreeMap<String, String> = ad
        .url_params
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let url_override = if ad.click_tracking_url_override.is_empty() {
        None
    } else {
        Some(ad.click_tracking_url_override.clone())
    };
    let url_override_type = match ad.click_tracking_url_override_type {
        1 => Some(UrlOverrideType::DCM),
        _ => None,
    };

    let has_preroll = ad.preroll_info.is_some();
    let is_sponsorship = ad.preroll_info.as_ref().is_some_and(|pi| pi.is_sponsorship);

    let click_tracking_info = ClickTrackingInfo {
        url_params: if url_params.is_empty() {
            None
        } else {
            Some(url_params)
        },
        url_override,
        url_override_type,
    };

    let ad_metadata_container = AdMetadataContainer {
        remove_promoted_attribution_for_preroll: if has_preroll {
            Some(!is_sponsorship)
        } else {
            None
        },
        video_analytics_scribe_passthrough: None,
        preroll: None,
        sponsorship_candidate: None,
        sponsorship_organization: None,
        sponsorship_organization_website: None,
        sponsorship_type: None,
        disclaimer_type: None,
        sk_ad_network_data_list: convert_skan_list(&ad.sk_ad_network_data),
        sk_ad_network_data: convert_skan_cta(&ad.sk_ad_network_data),
        unified_card_override: if ad.unified_card_override.is_empty() {
            None
        } else {
            Some(ad.unified_card_override.clone())
        },
        render_legacy_website_card: Some(false),
        render_sales_cta_website_card: Some(ad.render_sales_cta_website_card),
        render_custom_cta_website_card: None,
        is_quick_promote: Some(ad.is_quick_promote),
        destination_url_params: if ad.destination_url_params.is_empty() {
            None
        } else {
            Some(
                ad.destination_url_params
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect(),
            )
        },
        is_external_browser: Some(ad.is_external_browser),
        model_scores: None,
        likely_to_open_link: Some(likely_to_open_link(ad)),
        promoted_by_id: ad.promoted_by.filter(|&id| id != 0),
        overlay_media: if ad.overlay_media_id == 0 {
            None
        } else {
            Some(ApiMediaKey::TweetImage(TweetImageKey::new(
                ad.overlay_media_id,
                0,
            )))
        },
        show_overlay_on_first_card: Some(ad.overlay_on_first_card),
        boost_cta: ad.boost_cta.as_ref().and_then(|cta| {
            let boosted_by = cta.boosted_by.filter(|&id| id != 0)?;
            Some(BoostCta::new(
                cta.action_url.clone(),
                boosted_by,
                cta.action_text.map(BoostCtaActionText),
            ))
        }),
        allow_spine_clicks: Some(ad.allow_spine_clicks),
    };

    let promoted_metadata = PromotedMetadata {
        advertiser_id: ad.author_id,
        impression_id: Some(impression_string.clone()),
        disclosure_type: None,
        experiment_values: None,
        promoted_trend_id: None,
        promoted_trend_name: None,
        promoted_trend_query_term: None,
        ad_metadata_container: Some(ad_metadata_container),
        promoted_trend_description: None,
        impression_string: Some(impression_string),
        click_tracking_info: Some(click_tracking_info),
        advertiser_name: None,
        rtb_ad_metadata: rtb_ad_metadata(ad),
    };

    let preroll_metadata = ad.preroll_info.as_ref().map(|pi| {
        let call_to_action = if pi.cta_type.is_empty() {
            None
        } else {
            Some(CallToAction {
                call_to_action_type: Some(pi.cta_type.clone()),
                url: Some(pi.cta_url.clone()),
                type_: None,
            })
        };

        let video_variants: Vec<VideoVariant> = pi
            .video_variants
            .iter()
            .map(|v| VideoVariant {
                url: Some(v.url.clone()),
                content_type: Some(v.content_type.clone()),
                bitrate: Some(v.bitrate),
            })
            .collect();

        let media_info = MediaInfo {
            uuid: Some(pi.creative_media_id.clone()),
            publisher_id: Some(ad.author_id),
            call_to_action,
            duration_millis: Some(pi.duration_millis),
            video_variants: Some(video_variants),
            advertiser_name: Some(pi.advertiser_name.clone()),
            render_ad_by_advertiser_name: Some(!pi.is_sponsorship),
            advertiser_profile_image_url: Some(pi.advertiser_profile_image_url.clone()),
        };

        PrerollMetadata {
            preroll: Some(Preroll {
                preroll_id: Some(pi.creative_media_id.clone()),
                dynamic_preroll_type: Some(DynamicPrerollType::AMPLIFY),
                media_info: Some(media_info),
            }),
            video_analytics_scribe_passthrough: None,
            promoted_content: None,
        }
    });

    let mut tweet = make_tweet(ad.post_id as u64);
    tweet.promoted_metadata = Some(promoted_metadata);
    tweet.preroll_metadata = preroll_metadata;
    tweet.contextual_tweet_ref = Some(contextual_ref(ad.post_id));

    TimelineEntry {
        entry_id,
        sort_index,
        content: TimelineEntryContent::Item(make_tweet_item(
            tweet,
            Some(ad_client_event_info(ad, request_type)),
            None,
        )),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item marshalHeaderAd r##"fn marshal_header_image_prompt_ad(
    ad: &AdIndexInfo,
    info: &HeaderImagePromptAdInfo,
    sort_index: i64,
    request_type: RequestType,
    impression_string: &str,
) -> TimelineEntry {
    let header_image = MessageImage {
        image_variants: BTreeSet::from([ImageVariant {
            url: info.image_url.clone(),
            width: info.image_width,
            height: info.image_height,
            palette: None,
        }]),
        background_color: None,
    };

    let plain_rich_text = |text: &str| RichText {
        text: text.to_string(),
        entities: vec![],
        rtl: None,
        alignment: None,
    };

    let button_action =
        |text: &str, url: &str, cta_action: &str, callbacks: &[String]| MessageTextAction {
            text: text.to_string(),
            action: MessageAction {
                dismiss_on_click: info.dismiss_on_click,
                url: Some(url.to_string()),
                client_event_info: Some(ClientEventInfo {
                    component: None,
                    element: None,
                    details: None,
                    action: Some(cta_action.to_string()),
                    entity_token: None,
                }),
                on_click_callbacks: to_callbacks(callbacks),
                on_click_reactive_trigger: None,
            },
        };

    let primary_button_action = button_action(
        &info.button_text,
        &info.landing_url,
        "primary_cta",
        &info.click_callback_endpoints,
    );
    let secondary_button_action = (!info.secondary_button_text.is_empty()).then(|| {
        button_action(
            &info.secondary_button_text,
            &info.secondary_landing_url,
            "secondary_cta",
            &[],
        )
    });

    let body_text = (!info.body_text.is_empty()).then(|| info.body_text.clone());
    let content = MessageContent::HeaderImagePrompt(HeaderImagePrompt {
        header_image,
        header_text: Some(info.header_text.clone()),
        body_text: body_text.clone(),
        primary_button_action: Some(primary_button_action),
        secondary_button_action,
        action: None,
        header_rich_text: Some(plain_rich_text(&info.header_text)),
        body_rich_text: body_text.as_deref().map(plain_rich_text),
    });

    let message_prompt = MessagePrompt {
        content,
        impression_callbacks: to_callbacks(&info.impression_callback_endpoints),
    };

    let mut client_event_info = ad_client_event_info(ad, request_type);
    client_event_info.element = None;

    TimelineEntry {
        entry_id: format!("{ENTRY_NAMESPACE_HEADER_IMAGE_PROMPT_AD}-{impression_string}"),
        sort_index,
        content: TimelineEntryContent::Item(TimelineItem {
            content: TimelineItemContent::Message(message_prompt),
            client_event_info: Some(client_event_info),
            feedback_info: None,
            prompt: None,
            reactive_triggers: None,
        }),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item marshalSspAd r##"fn marshal_ssp_ad(ad: &AdIndexInfo, sort_index: i64, impression_string: &str) -> TimelineEntry {
    let dsp_impression_string = format!("{DSP_IMPRESSION_PREAMBLE}{impression_string}");
    let promoted_metadata = PromotedMetadata {
        advertiser_id: ad.author_id,
        impression_id: Some(dsp_impression_string.clone()),
        disclosure_type: None,
        experiment_values: None,
        promoted_trend_id: None,
        promoted_trend_name: None,
        promoted_trend_query_term: None,
        ad_metadata_container: None,
        promoted_trend_description: None,
        impression_string: Some(dsp_impression_string),
        click_tracking_info: None,
        advertiser_name: None,
        rtb_ad_metadata: rtb_ad_metadata(ad),
    };

    let rtb_image_ad = RtbImageAd {
        promoted_metadata,
        text: None,
        title: GOOGLE_SDK_NATIVE_AD.to_string(),
        landing_url: Url {
            url_type: UrlType::EXTERNAL_URL,
            url: EMPTY_LANDING_URL.to_string(),
            urt_endpoint_options: None,
        },
        vanity_url: Some(GOOGLE_SDK_NATIVE_AD.to_string()),
        image: Some(ImageVariant {
            url: GOOGLE_SDK_NATIVE_AD.to_string(),
            width: 0,
            height: 0,
            palette: None,
        }),
        creative_id: Some(DEFAULT_DSP_CREATIVE_ID.to_string()),
        advertiser_name: None,
        advertiser_avatar_image_url: None,
        bundle: None,
    };

    TimelineEntry {
        entry_id: format!("{ENTRY_NAMESPACE_RTB_IMAGE_AD}-{impression_string}"),
        sort_index,
        content: TimelineEntryContent::Item(TimelineItem {
            content: TimelineItemContent::RtbImageAd(rtb_image_ad),
            client_event_info: None,
            feedback_info: None,
            prompt: None,
            reactive_triggers: None,
        }),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/ad_marshaller.rs
output_item contextualRef r##"fn contextual_ref(post_id: i64) -> ContextualTweetRef {
    ContextualTweetRef {
        id: post_id,
        hydration_context: Some(Box::new(TweetHydrationContext {
            safety_level_override: Some(SafetyLevel::TIMELINE_HOME_PROMOTED_HYDRATION),
            outer_tweet_context: None,
        })),
    }
}"##

end OutputProof.Src
