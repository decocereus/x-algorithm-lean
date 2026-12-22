import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/util/urt/mod.rs
output_item makeUrtTimeline r##"pub(crate) fn make_urt_timeline(
    items: &[FeedItem],
    cursor: Option<&UrtOrderedCursor>,
    request_context: &str,
    client_app_id: i32,
    viewer_id: u64,
    language_code: &str,
    country_code: Option<&str>,
    entry_id_nonce: Option<u64>,
    request_type: RequestType,
    request_id: u64,
    video_carousel_header_icon: bool,
    video_carousel_see_less_often: bool,
) -> TimelineResponse {
    let page = urt_page(request_type);
    let initial_sort_index = cursors::initial_sort_index(cursor);

    let mut all_feedback_actions: BTreeMap<String, FeedbackAction> = BTreeMap::new();
    let mut instructions =
        navigation::build_navigation_instructions(request_context, client_app_id, items);
    instructions.extend(new_tweets_pill::build_new_tweets_pill_instruction(
        request_context,
        items,
        viewer_id,
        cursor,
        language_code,
        country_code,
        true,
    ));

    let mut post_entry_id: Option<String> = None;
    let mut entries: Vec<TimelineEntry> = items
        .iter()
        .filter_map(|feed_item| match &feed_item.item {
            Some(FeedItemKind::Post(post)) => {
                let fb = feedback::build_dont_like_feedback(
                    post,
                    viewer_id,
                    language_code,
                    country_code,
                );
                let feedback_info = fb.as_ref().map(|f| f.feedback_info.clone());
                if let Some(f) = fb {
                    all_feedback_actions.extend(f.actions);
                }

                let mut entry = if post.ancestors.is_empty()
                    && post.following_replied_user_ids.is_empty()
                {
                    post_marshaller::marshal_post(post, feed_item.position as i64, feedback_info)
                } else {
                    convo_marshaller::marshal_conversation_module(
                        post,
                        feed_item.position as i64,
                        feedback_info,
                    )
                };
                if let Some(nonce) = entry_id_nonce {
                    entry.entry_id = format!("{}-{}", entry.entry_id, nonce);
                }
                post_entry_id = Some(entry.entry_id.clone());
                Some(entry)
            }
            Some(FeedItemKind::PushToHome(post)) => Some(
                push_to_home_marshaller::marshal_push_to_home(post, feed_item.position as i64),
            ),
            Some(FeedItemKind::Ad(ad)) => Some(ad_marshaller::marshal_ad(
                ad,
                feed_item.position as i64,
                request_type,
            )),
            Some(FeedItemKind::WhoToFollow(wtf)) => wtf_marshaller::marshal_wtf(
                wtf,
                feed_item.position as i64,
                client_app_id,
                initial_sort_index,
            ),
            Some(FeedItemKind::Prompt(module)) => {
                match prompt_marshaller::marshal_prompt(module, feed_item.position as i64) {
                    Some(prompt_marshaller::PromptUrtResult::Entry(entry)) => Some(entry),
                    Some(prompt_marshaller::PromptUrtResult::Instruction(instr)) => {
                        instructions.push(instr);
                        None
                    }
                    None => None,
                }
            }
            Some(FeedItemKind::Frame(f)) => Some(frame_marshaller::marshal_frame(
                f,
                feed_item.position as i64,
                initial_sort_index,
                post_entry_id
                    .as_deref()
                    .filter(|_| f.route == HEADS_CARD_ROUTE),
            )),
            Some(FeedItemKind::FeedSurvey(_)) => Some(feed_survey_marshaller::marshal_feed_survey(
                feed_item.position as i64,
                language_code,
                request_id,
            )),
            Some(FeedItemKind::VideoCarousel(carousel)) => {
                let fb = video_carousel_see_less_often
                    .then(|| feedback::build_video_carousel_feedback(language_code, country_code))
                    .flatten();
                let entry = video_carousel_marshaller::marshal_video_carousel(
                    carousel,
                    feed_item.position as i64,
                    initial_sort_index,
                    language_code,
                    country_code,
                    video_carousel_header_icon,
                    fb.as_ref().map(|f| f.feedback_info.clone()),
                )?;
                if let Some(f) = fb {
                    all_feedback_actions.extend(f.actions);
                }
                Some(entry)
            }
            _ => None,
        })
        .collect();

    for (i, entry) in entries.iter_mut().enumerate() {
        entry.sort_index = initial_sort_index - i as i64;
    }

    let (top_post_id, bottom_post_id) = cursor_post_ids(items);
    let (top_cursor, bottom_cursor) =
        cursors::build_cursors(&entries, initial_sort_index, top_post_id, bottom_post_id);

    let mut all_entries = Vec::with_capacity(entries.len() + 2);
    all_entries.push(top_cursor);
    all_entries.append(&mut entries);
    all_entries.push(bottom_cursor);

    instructions.push(TimelineInstruction::AddEntries(AddEntries {
        entries: all_entries,
    }));

    let response_objects = if all_feedback_actions.is_empty() {
        None
    } else {
        Some(ResponseObjects {
            feedback_actions: Some(all_feedback_actions),
            immediate_reactions: None,
        })
    };

    TimelineResponse {
        state: TimelineState::OK,
        timeline: Timeline {
            id: page.to_string(),
            instructions,
            response_objects,
            metadata: Some(TimelineMetadata {
                title: None,
                scribe_config: Some(TimelineScribeConfig {
                    page: Some(page.to_string()),
                    section: None,
                    entity_token: None,
                }),
                reader_mode_config: None,
                display_type_config: None,
            }),
        },
    }
}"##

-- home-mixer/util/urt/mod.rs
output_item urtPage r##"fn urt_page(request_type: RequestType) -> &'static str {
    match request_type {
        RequestType::ForYou => "for_you",
        RequestType::RankedFollowing => "ranked_following",
        RequestType::Following => "following",
        RequestType::ScoredPosts => "scored_posts",
        RequestType::PhoenixScores => "phoenix_scores",
    }
}"##

-- home-mixer/util/urt/mod.rs
output_item cursorPostIds r##"fn cursor_post_ids(items: &[FeedItem]) -> (Option<i64>, Option<i64>) {
    let mut ids = items.iter().filter_map(|feed_item| match &feed_item.item {
        Some(FeedItemKind::Post(post)) if post.tweet_id > 0 => Some(post.tweet_id as i64),
        _ => None,
    });
    let top = ids.next();
    let bottom = ids.next_back().or(top);
    (top, bottom)
}"##

-- home-mixer/util/urt/cursors.rs
output_item topCursorOffset r##"const TOP_CURSOR_OFFSET: i64 = 10000;"##

-- home-mixer/util/urt/cursors.rs
output_item cursorTopId r##"const CURSOR_TOP_ENTRY_ID: &str = "cursor-top";"##

-- home-mixer/util/urt/cursors.rs
output_item cursorBottomId r##"const CURSOR_BOTTOM_ENTRY_ID: &str = "cursor-bottom";"##

-- home-mixer/util/urt/cursors.rs
output_item initialSortIndex r##"pub(super) fn initial_sort_index(cursor: Option<&UrtOrderedCursor>) -> i64 {
    let is_top = cursor
        .and_then(|c| c.cursor_type.as_ref())
        .map(|ct| *ct == CursorType::TOP)
        .unwrap_or(false);

    if is_top {
        current_time_to_id()
    } else {
        cursor
            .map(|c| c.initial_sort_index)
            .unwrap_or_else(current_time_to_id)
    }
}"##

-- home-mixer/util/urt/cursors.rs
output_item buildCursors r##"pub(super) fn build_cursors(
    entries: &[TimelineEntry],
    initial_sort_index: i64,
    top_post_id: Option<i64>,
    bottom_post_id: Option<i64>,
) -> (TimelineEntry, TimelineEntry) {
    let top_sort_index = entries
        .first()
        .map(|e| e.sort_index + 1)
        .unwrap_or(initial_sort_index + 1);

    let bottom_sort_index = entries
        .last()
        .map(|e| e.sort_index - 1)
        .unwrap_or(initial_sort_index);

    let top_cursor = build_cursor_entry(
        CURSOR_TOP_ENTRY_ID,
        top_sort_index,
        CursorType::TOP,
        &UrtOrderedCursor::new(
            top_sort_index + TOP_CURSOR_OFFSET,
            top_post_id.or(Some(0)),
            Some(CursorType::TOP),
            None::<i64>,
        ),
    );

    let bottom_cursor = build_cursor_entry(
        CURSOR_BOTTOM_ENTRY_ID,
        bottom_sort_index,
        CursorType::BOTTOM,
        &UrtOrderedCursor::new(
            bottom_sort_index - 2,
            bottom_post_id.or(Some(0)),
            Some(CursorType::BOTTOM),
            None::<i64>,
        ),
    );

    (top_cursor, bottom_cursor)
}"##

-- home-mixer/util/urt/cursors.rs
output_item buildCursorEntry r##"fn build_cursor_entry(
    entry_id: &str,
    sort_index: i64,
    cursor_type: CursorType,
    cursor: &UrtOrderedCursor,
) -> TimelineEntry {
    let cursor_value =
        xai_urt_thrift::cursor_to_string(&RequestCursor::UrtOrderedCursor(cursor.clone()))
            .expect("cursor serialization should not fail");

    TimelineEntry {
        entry_id: format!("{}-{}", entry_id, sort_index),
        sort_index,
        content: TimelineEntryContent::Operation(TimelineOperation::Cursor(TimelineCursor {
            value: cursor_value,
            cursor_type,
            display_treatment: None,
            stop_on_empty_response: None,
            cursor_info: None,
            url: None,
        })),
        expiry_time: None,
    }
}"##

-- home-mixer/util/heads_card.rs
output_item cardRoute r##"pub const HEADS_CARD_ROUTE: &str = "/cards/under_the_hood/heads";"##

end OutputProof.Src
