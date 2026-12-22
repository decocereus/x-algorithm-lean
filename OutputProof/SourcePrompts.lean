import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/util/urt/prompt_marshaller.rs
output_item promptNamespace r##"const ENTRY_NAMESPACE: &str = "flip-prompt-message";"##

-- home-mixer/util/urt/prompt_marshaller.rs
output_item marshalPrompt r##"pub(super) fn marshal_prompt(module: &PromptProto, sort_index: i64) -> Option<PromptUrtResult> {
    let injection: Injection = xai_prompts_thrift::deserialize_binary(&module.injection)
        .map_err(|e| warn!("failed to deserialize injection: {e}"))
        .ok()?;

    match injection {
        Injection::InlinePrompt(p) => {
            marshal_inline_prompt(&p, sort_index).map(PromptUrtResult::Entry)
        }
        Injection::RelevancePrompt(p) => {
            marshal_relevance_prompt(&p, sort_index).map(PromptUrtResult::Entry)
        }
        Injection::FullCover(c) => marshal_full_cover(&c).map(PromptUrtResult::Instruction),
        Injection::HalfCover(c) => marshal_half_cover(&c).map(PromptUrtResult::Instruction),
    }
}"##

-- home-mixer/util/urt/prompt_marshaller.rs
output_item marshalInline r##"fn marshal_inline_prompt(p: &FlipInlinePrompt, sort_index: i64) -> Option<TimelineEntry> {
    let id = p
        .injection_identifier
        .clone()
        .unwrap_or_else(|| "0".to_string());

    let content = match &p.image {
        Some(img) => MessageContent::HeaderImagePrompt(HeaderImagePrompt {
            header_image: convert_message_image(img),
            header_text: Some(p.header_text.text.clone()),
            body_text: p.body_text.as_ref().map(|b| b.text.clone()),
            primary_button_action: p.primary_action.as_ref().map(convert_button_action),
            secondary_button_action: p.secondary_action.as_ref().map(convert_button_action),
            action: None,
            header_rich_text: Some(convert_rich_text(&p.header_text)),
            body_rich_text: p.body_text.as_ref().map(convert_rich_text),
        }),
        None => MessageContent::InlinePrompt(InlinePrompt {
            header_text: p.header_text.text.clone(),
            body_text: p.body_text.as_ref().map(|b| b.text.clone()),
            primary_button_action: p.primary_action.as_ref().map(convert_button_action),
            secondary_button_action: p.secondary_action.as_ref().map(convert_button_action),
            header_rich_text: Some(convert_rich_text(&p.header_text)),
            body_rich_text: p.body_text.as_ref().map(convert_rich_text),
            social_context: p.social_context.as_ref().map(convert_social_context),
            user_facepile: p.prompt_user_facepile.as_ref().map(convert_user_facepile),
        }),
    };

    let message_prompt = MessagePrompt {
        content,
        impression_callbacks: p
            .impression_callbacks
            .as_ref()
            .map(|cbs| cbs.iter().map(convert_callback).collect()),
    };

    let client_event_info = build_inline_prompt_client_event_info(p);
    let feedback_info = p.feedback_info.as_ref().map(convert_feedback_info);

    let entry_id = format!("{}-{}", ENTRY_NAMESPACE, id);
    Some(TimelineEntry {
        entry_id,
        sort_index,
        content: TimelineEntryContent::Item(TimelineItem {
            content: TimelineItemContent::Message(message_prompt),
            client_event_info,
            feedback_info,
            prompt: None,
            reactive_triggers: None,
        }),
        expiry_time: None,
    })
}"##

-- home-mixer/util/urt/prompt_marshaller.rs
output_item marshalRelevance r##"fn marshal_relevance_prompt(p: &FlipRelevancePrompt, sort_index: i64) -> Option<TimelineEntry> {
    let confirmation = build_relevance_confirmation(p);

    let is_relevant_callback = convert_relevance_callback(&p.is_relevant_button);
    let not_relevant_callback = convert_relevance_callback(&p.not_relevant_button);

    let display_type = match p.display_type {
        FlipRelevanceDisplayType::NORMAL => Some(RelevancePromptDisplayType::NORMAL),
        FlipRelevanceDisplayType::COMPACT => Some(RelevancePromptDisplayType::COMPACT),
        FlipRelevanceDisplayType::LARGE => Some(RelevancePromptDisplayType::LARGE),
        _ => None,
    };

    let relevance = RelevancePrompt {
        title: p.title.text.clone(),
        confirmation,
        is_relevant_text: p.is_relevant_button.text.clone(),
        not_relevant_text: p.not_relevant_button.text.clone(),
        is_relevant_callback,
        not_relevant_callback,
        reactive_triggers: None,
        display_type,
        is_relevant_follow_up: None,
        not_relevant_follow_up: None,
        subtitle: p.subtitle.clone(),
        neutral_text: None,
        neutral_callback: None,
    };

    let prompt = Prompt {
        content: PromptContent::RelevancePrompt(relevance),
        client_event_info: Some(ClientEventInfo {
            component: Some(format!("onboarding_{}", p.injection_identifier)),
            element: Some("relevance_prompt".to_string()),
            details: None,
            action: None,
            entity_token: None,
        }),
        impression_callbacks: Some(
            p.impression_callbacks
                .iter()
                .map(convert_callback)
                .collect(),
        ),
    };

    let entry_id = format!("{}-{}", ENTRY_NAMESPACE, p.injection_identifier);
    Some(TimelineEntry {
        entry_id,
        sort_index,
        content: TimelineEntryContent::Item(TimelineItem {
            content: TimelineItemContent::Prompt(prompt),
            client_event_info: None,
            feedback_info: None,
            prompt: None,
            reactive_triggers: None,
        }),
        expiry_time: None,
    })
}"##

-- home-mixer/util/urt/prompt_marshaller.rs
output_item marshalFullCover r##"fn marshal_full_cover(c: &FlipFullCover) -> Option<TimelineInstruction> {
    let cover = urt_cover::FullCover {
        display_type: urt_cover::FullCoverDisplayType::COVER,
        primary_text: convert_rich_text(&c.primary_text),
        primary_cover_cta: convert_cover_cta(&c.primary_button_action),
        secondary_cover_cta: c.secondary_button_action.as_ref().map(convert_cover_cta),
        secondary_text: c.secondary_text.as_ref().map(convert_rich_text),
        image: c.image.as_ref().map(convert_image_variant),
        details: c.detail_text.as_ref().map(convert_rich_text),
        dismiss_info: c.dismiss_info.as_ref().map(convert_dismiss_info),
        image_display_type: c.image.as_ref().map(convert_cover_image_display_type),
        impression_callbacks: c
            .impression_callbacks
            .as_ref()
            .map(|cbs| cbs.iter().map(convert_callback).collect()),
    };

    let client_event_info = convert_client_event_info(&c.client_event_info);

    Some(TimelineInstruction::ShowCover(ShowCover {
        cover: urt_cover::Cover::FullCover(cover),
        client_event_info: Some(client_event_info),
    }))
}"##

-- home-mixer/util/urt/prompt_marshaller.rs
output_item marshalHalfCover r##"fn marshal_half_cover(c: &FlipHalfCover) -> Option<TimelineInstruction> {
    let display_type = c
        .display_type
        .as_ref()
        .map(convert_half_cover_display_type)
        .unwrap_or(urt_cover::HalfCoverDisplayType::COVER);

    let cover = urt_cover::HalfCover {
        display_type,
        primary_text: convert_rich_text(&c.primary_text),
        primary_cover_cta: convert_cover_cta(&c.primary_button_action),
        secondary_cover_cta: c.secondary_button_action.as_ref().map(convert_cover_cta),
        secondary_text: c.secondary_text.as_ref().map(convert_rich_text),
        image: None,
        impression_callbacks: c
            .impression_callbacks
            .as_ref()
            .map(|cbs| cbs.iter().map(convert_callback).collect()),
        dismissible: c.dismissible,
        cover_image: c.image.as_ref().map(convert_cover_image),
        dismiss_info: c.dismiss_info.as_ref().map(convert_dismiss_info),
    };

    let client_event_info = convert_client_event_info(&c.client_event_info);

    Some(TimelineInstruction::ShowCover(ShowCover {
        cover: urt_cover::Cover::HalfCover(cover),
        client_event_info: Some(client_event_info),
    }))
}"##

end OutputProof.Src
