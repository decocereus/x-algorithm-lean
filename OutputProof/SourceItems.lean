import OutputProof.Syntax

/-! Texts of xai-org/x-algorithm `706805e`, byte for byte. `checks/TimelineOutput.py` compares each with upstream. -/
namespace OutputProof.Src

-- home-mixer/util/urt/post_marshaller.rs
output_item tweetNamespace r##"pub(super) const ENTRY_NAMESPACE_TWEET: &str = "tweet";"##

-- home-mixer/util/urt/post_marshaller.rs
output_item makeTweet r##"pub(super) fn make_tweet(id: u64) -> Tweet {
    make_tweet_helper(id, None, None)
}"##

-- home-mixer/util/urt/post_marshaller.rs
output_item makeTweetHelper r##"pub(super) fn make_tweet_helper(
    id: u64,
    tweet_facepile: Option<TweetFacepile>,
    tweet_context: Option<TweetContext>,
) -> Tweet {
    Tweet {
        id: id as i64,
        display_type: TweetDisplayType::TWEET,
        promoted_metadata: None,
        social_context: None,
        highlights: None,
        campaign_metadata: None,
        display_size: None,
        inner_tombstone_info: None,
        follow_prompt: None,
        tweet_composer: None,
        timelines_score_info: None,
        preroll_metadata: None,
        quote_pivot: None,
        preview_metadata: None,
        min_spacing: None,
        reply_badge: None,
        has_moderated_replies: None,
        tweet_context,
        tweet_social_proof: None,
        forward_pivot: None,
        education_prompt: None,
        rux_context: None,
        inner_forward_pivot: None,
        reactive_triggers: None,
        topic_follow_prompt: None,
        conversation_annotation: None,
        contextual_tweet_ref: None,
        reactive_triggers_v2: None,
        destination: None,
        ssp_metadata: None,
        tweet_facepile,
        supplementary_frame: None,
    }
}"##

-- home-mixer/util/urt/post_marshaller.rs
output_item makeTweetItem r##"pub(super) fn make_tweet_item(
    tweet: Tweet,
    client_event_info: Option<ClientEventInfo>,
    feedback_info: Option<FeedbackInfo>,
) -> TimelineItem {
    TimelineItem {
        content: TimelineItemContent::Tweet(tweet),
        client_event_info,
        feedback_info,
        prompt: None,
        reactive_triggers: None,
    }
}"##

-- home-mixer/util/urt/post_marshaller.rs
output_item marshalPost r##"pub(super) fn marshal_post(
    post: &ScoredPost,
    sort_index: i64,
    feedback_info: Option<FeedbackInfo>,
) -> TimelineEntry {
    let component = served_type_component(post.served_type);
    let cei = post_client_event_info(&component, post, sort_index as i32);
    let mut tweet = make_tweet_helper(post.tweet_id, None, tweet_context_from_post(post));
    tweet.supplementary_frame = post.supplementary_frame.as_ref().map(|f| {
        frame::Frame::new(
            f.payload.clone(),
            f.height as i16,
            f.is_dismissible,
            f.placement_id,
        )
    });
    TimelineEntry {
        entry_id: format!("{}-{}", ENTRY_NAMESPACE_TWEET, post.tweet_id),
        sort_index,
        content: TimelineEntryContent::Item(make_tweet_item(tweet, Some(cei), feedback_info)),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/convo_marshaller.rs
output_item conversationNamespace r##"const ENTRY_NAMESPACE_CONVERSATION: &str = "home-conversation";"##

-- home-mixer/util/urt/convo_marshaller.rs
output_item intermediateAncestors r##"const NUM_INTERMEDIATE_ANCESTORS: usize = 1;"##

-- home-mixer/util/urt/convo_marshaller.rs
output_item marshalConversation r##"pub(super) fn marshal_conversation_module(
    post: &ScoredPost,
    sort_index: i64,
    feedback_info: Option<FeedbackInfo>,
) -> TimelineEntry {
    let focal_id = post.tweet_id;
    let component = served_type_component(post.served_type);
    let tombstone_ids: HashSet<u64> = post.tombstone_ancestor_ids.iter().copied().collect();

    let mut parent_tweets: Vec<u64> = post.ancestors.clone();
    parent_tweets.sort_unstable();
    parent_tweets.reverse();

    let root = parent_tweets.last().copied();
    let intermediates: Vec<u64> = if parent_tweets.len() > 1 {
        parent_tweets[..parent_tweets.len() - 1]
            .iter()
            .take(NUM_INTERMEDIATE_ANCESTORS)
            .rev()
            .copied()
            .collect()
    } else {
        vec![]
    };

    let all_tweet_ids: Vec<i64> = {
        let mut ids: Vec<u64> = post.ancestors.clone();
        ids.push(focal_id);
        ids.sort_unstable();
        ids.iter().map(|&id| id as i64).collect()
    };

    let item_ids: Vec<u64> = root
        .into_iter()
        .chain(intermediates.iter().copied())
        .chain(std::iter::once(focal_id))
        .collect();

    let cei = || post_client_event_info(&component, post, sort_index as i32);
    let facepile = following_replied_facepile(post);

    let module_items: Vec<ModuleItem> = item_ids
        .into_iter()
        .filter(|id| *id == focal_id || !tombstone_ids.contains(id))
        .map(|id| {
            let mut tweet = make_tweet_helper(id, facepile.clone(), None);
            let mut fi = None;
            if id == focal_id {
                tweet.supplementary_frame = post.supplementary_frame.as_ref().map(|f| {
                    frame::Frame::new(
                        f.payload.clone(),
                        f.height as i16,
                        f.is_dismissible,
                        f.placement_id,
                    )
                });
                fi = feedback_info.clone();
            }
            ModuleItem {
                entry_id: format!("{}-{}", ENTRY_NAMESPACE_TWEET, id),
                item: make_tweet_item(tweet, Some(cei()), fi),
                dispensable: None,
                tree_display: None,
                pill_group: None,
            }
        })
        .collect();

    let module_cei = ClientEventInfo {
        component: Some(component.to_string()),
        element: None,
        details: None,
        action: None,
        entity_token: None,
    };

    TimelineEntry {
        entry_id: format!("{}-{}", ENTRY_NAMESPACE_CONVERSATION, focal_id),
        sort_index,
        content: TimelineEntryContent::TimelineModule(TimelineModule {
            items: module_items,
            display_type: ModuleDisplayType::VERTICAL_CONVERSATION,
            header: None,
            footer: None,
            client_event_info: Some(module_cei),
            feedback_info: None,
            metadata: Some(ModuleMetadata {
                ads_metadata: None,
                conversation_metadata: Some(ModuleConversationMetadata {
                    all_tweet_ids: Some(all_tweet_ids),
                    social_context: None,
                    enable_deduplication: Some(true),
                }),
                grid_carousel_metadata: None,
                vertical_metadata: None,
                pill_group_metadata: None,
                bento_metadata: None,
                classifier: None,
            }),
            show_more_behavior: None,
        }),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/convo_marshaller.rs
output_item facepile r##"fn following_replied_facepile(post: &ScoredPost) -> Option<TweetFacepile> {
    if post.following_replied_user_ids.is_empty() {
        return None;
    }
    Some(TweetFacepile {
        user_ids: post
            .following_replied_user_ids
            .iter()
            .map(|&id| id as i64)
            .collect(),
        display_type: Some(TweetFacepileDisplayType::MUTUAL_REPLIED),
    })
}"##

-- home-mixer/util/urt/push_to_home_marshaller.rs
output_item pushNamespace r##"const ENTRY_NAMESPACE: &str = "push-to-home";"##

-- home-mixer/util/urt/push_to_home_marshaller.rs
output_item marshalPush r##"pub(super) fn marshal_push_to_home(post: &PushToHomePost, sort_index: i64) -> TimelineEntry {
    let focal_id = post.tweet_id;
    let component = super::client_event::served_type_component(post.served_type);

    let cei = build_client_event_info(&component);

    let is_root = post.in_reply_to_tweet_id == 0;
    let root = if post.conversation_id != 0 && post.conversation_id != focal_id {
        Some(post.conversation_id)
    } else {
        None
    };

    let focal_tweet = if is_root && !post.facepile_user_ids.is_empty() {
        let facepile = TweetFacepile::new(
            post.facepile_user_ids.iter().map(|&id| id as i64).collect(),
            None::<TweetFacepileDisplayType>,
        );
        make_tweet_helper(focal_id, Some(facepile), None)
    } else {
        make_tweet(focal_id)
    };

    let mut module_items: Vec<ModuleItem> = Vec::with_capacity(2);
    if let Some(root_id) = root {
        module_items.push(ModuleItem {
            entry_id: format!("{ENTRY_NAMESPACE_TWEET}-{root_id}"),
            item: make_tweet_item(make_tweet(root_id), Some(cei.clone()), None),
            dispensable: None,
            tree_display: None,
            pill_group: None,
        });
    }
    module_items.push(ModuleItem {
        entry_id: format!("{ENTRY_NAMESPACE_TWEET}-{focal_id}"),
        item: make_tweet_item(focal_tweet, Some(cei.clone()), None),
        dispensable: None,
        tree_display: None,
        pill_group: None,
    });

    let all_tweet_ids = build_all_tweet_ids(post);

    TimelineEntry {
        entry_id: format!("{ENTRY_NAMESPACE}-{focal_id}"),
        sort_index,
        content: TimelineEntryContent::TimelineModule(TimelineModule {
            items: module_items,
            display_type: ModuleDisplayType::VERTICAL_CONVERSATION,
            header: None,
            footer: None,
            client_event_info: Some(ClientEventInfo {
                component: Some(component),
                element: None,
                details: None,
                action: None,
                entity_token: None,
            }),
            feedback_info: None,
            metadata: Some(ModuleMetadata {
                ads_metadata: None,
                conversation_metadata: Some(ModuleConversationMetadata {
                    all_tweet_ids: Some(all_tweet_ids),
                    social_context: None,
                    enable_deduplication: Some(true),
                }),
                grid_carousel_metadata: None,
                vertical_metadata: None,
                pill_group_metadata: None,
                bento_metadata: None,
                classifier: None,
            }),
            show_more_behavior: None,
        }),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/push_to_home_marshaller.rs
output_item allTweetIds r##"fn build_all_tweet_ids(post: &PushToHomePost) -> Vec<i64> {
    let mut ids: Vec<i64> = Vec::with_capacity(3);
    if post.conversation_id != 0 {
        ids.push(post.conversation_id as i64);
    }
    if post.in_reply_to_tweet_id != 0 && !ids.contains(&(post.in_reply_to_tweet_id as i64)) {
        ids.push(post.in_reply_to_tweet_id as i64);
    }
    if !ids.contains(&(post.tweet_id as i64)) {
        ids.push(post.tweet_id as i64);
    }
    ids
}"##

-- home-mixer/util/urt/frame_marshaller.rs
output_item frameNamespace r##"const ENTRY_NAMESPACE_FRAME: &str = "frame";"##

-- home-mixer/util/urt/frame_marshaller.rs
output_item marshalFrame r##"pub(super) fn marshal_frame(
    f: &Frame,
    sort_index: i64,
    page: i64,
    post_entry_id: Option<&str>,
) -> TimelineEntry {
    let item = TimelineItem {
        content: TimelineItemContent::Frame(frame::Frame::new(
            f.payload.clone(),
            f.height as i16,
            f.is_dismissible,
            f.placement_id,
        )),
        client_event_info: Some(build_frame_client_event_info(COMPONENT_FRAME)),
        feedback_info: None,
        prompt: None,
        reactive_triggers: None,
    };

    TimelineEntry {
        entry_id: frame_entry_id(f, page, post_entry_id),
        sort_index,
        content: TimelineEntryContent::Item(item),
        expiry_time: None,
    }
}"##

-- home-mixer/util/urt/frame_marshaller.rs
output_item frameEntryId r##"fn frame_entry_id(f: &Frame, page: i64, post_entry_id: Option<&str>) -> String {
    let slug = f.route.trim_start_matches('/').replace('/', "-");
    match post_entry_id {
        Some(post) => format!("{ENTRY_NAMESPACE_FRAME}-{slug}-{post}"),
        None => format!("{ENTRY_NAMESPACE_FRAME}-{slug}-{page}-{}", f.occurrence),
    }
}"##

end OutputProof.Src
