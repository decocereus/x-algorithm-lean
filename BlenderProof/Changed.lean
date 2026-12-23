import BlenderProof.Example

/-!
Changed texts, for which the results differ. They are not upstream's.
-/
namespace BlenderProof.Changed
open Bridge (Rs)

-- Each post is copied into the feed a second time.
blender_item cloneTwice r##"fn partition_feed_items(items: Vec<FeedItem>) -> PartitionedFeedItems {
    let mut posts = Vec::new();
    let mut ads = Vec::new();
    let mut wtf_modules = Vec::new();
    let mut prompts = Vec::new();
    let mut push_to_home = None;
    let mut frames = Vec::new();
    let mut feed_survey = None;
    let mut video_carousel = None;
    for item in items {
        match item.item {
            Some(feed_item::Item::Post(post)) => { posts.push(post.clone()); posts.push(post) }
            Some(feed_item::Item::Ad(ad)) => ads.push(ad),
            Some(feed_item::Item::WhoToFollow(wtf)) => wtf_modules.push(wtf),
            Some(feed_item::Item::Prompt(prompt)) => prompts.push(prompt),
            Some(feed_item::Item::PushToHome(pth)) => push_to_home = Some(pth),
            Some(feed_item::Item::Frame(f)) => frames.push(f),
            Some(feed_item::Item::FeedSurvey(s)) => feed_survey = Some(s),
            Some(feed_item::Item::VideoCarousel(c)) => video_carousel = Some(c),
            None => {}
        }
    }
    PartitionedFeedItems {
        posts,
        ads,
        wtf_modules,
        prompts,
        push_to_home,
        frames,
        feed_survey,
        video_carousel,
    }
}"##

-- A post that nobody retrieved takes the place of the survey.
blender_item newPost r##"fn insert_feed_survey(blended: &mut Vec<FeedItem>, feed_survey: Option<FeedSurvey>) {
    let Some(survey) = feed_survey else {
        return;
    };
    let insert_idx = FEED_SURVEY_POSITION.saturating_sub(1).min(blended.len());
    blended.insert(
        insert_idx,
        FeedItem {
            position: FEED_SURVEY_POSITION as i32,
            item: Some(feed_item::Item::Post(ScoredPost { tweet_id: 7 })),
        },
    );
}"##

-- Posts are not collected.
blender_item forgetPosts r##"fn partition_feed_items(items: Vec<FeedItem>) -> PartitionedFeedItems {
    let mut posts = Vec::new();
    let mut ads = Vec::new();
    let mut wtf_modules = Vec::new();
    let mut prompts = Vec::new();
    let mut push_to_home = None;
    let mut frames = Vec::new();
    let mut feed_survey = None;
    let mut video_carousel = None;
    for item in items {
        match item.item {
            Some(feed_item::Item::Post(post)) => {}
            Some(feed_item::Item::Ad(ad)) => ads.push(ad),
            Some(feed_item::Item::WhoToFollow(wtf)) => wtf_modules.push(wtf),
            Some(feed_item::Item::Prompt(prompt)) => prompts.push(prompt),
            Some(feed_item::Item::PushToHome(pth)) => push_to_home = Some(pth),
            Some(feed_item::Item::Frame(f)) => frames.push(f),
            Some(feed_item::Item::FeedSurvey(s)) => feed_survey = Some(s),
            Some(feed_item::Item::VideoCarousel(c)) => video_carousel = Some(c),
            None => {}
        }
    }
    PartitionedFeedItems {
        posts,
        ads,
        wtf_modules,
        prompts,
        push_to_home,
        frames,
        feed_survey,
        video_carousel,
    }
}"##

-- Who to Follow at the front.
blender_item whoFirst r##"fn insert_who_to_follow(blended: &mut Vec<FeedItem>, wtf_modules: Vec<WhoToFollowModule>) {
    let Some(wtf) = wtf_modules.into_iter().next() else {
        return;
    };
    let insert_idx = 0;
    blended.insert(
        insert_idx,
        FeedItem {
            position: WHO_TO_FOLLOW_POSITION as i32,
            item: Some(feed_item::Item::WhoToFollow(wtf)),
        },
    );
}"##

-- Who to Follow takes the place of an item.
blender_item whoInstead r##"fn insert_who_to_follow(blended: &mut Vec<FeedItem>, wtf_modules: Vec<WhoToFollowModule>) {
    let Some(wtf) = wtf_modules.into_iter().next() else {
        return;
    };
    let insert_idx = WHO_TO_FOLLOW_POSITION.saturating_sub(1).min(blended.len());
    blended.remove(insert_idx);
    blended.insert(
        insert_idx,
        FeedItem {
            position: WHO_TO_FOLLOW_POSITION as i32,
            item: Some(feed_item::Item::WhoToFollow(wtf)),
        },
    );
}"##

-- The carousel stays next to Who to Follow.
blender_item keepCarousel r##"fn drop_carousel_if_who_to_follow_present(
    video_carousel: Option<VideoCarouselModule>,
    wtf_modules: &[WhoToFollowModule],
) -> Option<VideoCarouselModule> {
    video_carousel
}"##

-- The prompts in the other order.
blender_item promptsReversed r##"fn insert_prompts(blended: &mut Vec<FeedItem>, prompts: Vec<Prompt>) {
    for (i, prompt) in prompts.into_iter().enumerate() {
        blended.insert(
            0,
            FeedItem {
                position: PROMPTS_POSITION,
                item: Some(feed_item::Item::Prompt(prompt)),
            },
        );
    }
}"##

-- A frame does not count the frames before it.
blender_item framesDrift r##"fn insert_planned_frames(blended: &mut Vec<FeedItem>, planned: Vec<(usize, Frame)>) {
    let mut next_index = 0;
    for (already_inserted, (slot, frame)) in planned.into_iter().enumerate() {
        let insert_idx = slot.max(next_index).min(blended.len());
        blended.insert(
            insert_idx,
            FeedItem {
                position: insert_idx as i32,
                item: Some(feed_item::Item::Frame(frame)),
            },
        );
        next_index = insert_idx + 1;
    }
}"##

/-- `published` with one function changed. -/
def with_ (name : String) (text : Rs) : Texts := { published with function := fun file f => if f = name then some ("selector", text) else published.function file f }
end BlenderProof.Changed

namespace BlenderProof.Example
open Small ServerProof

/-- With modules around it, two prompts and two frames. -/
def more : List I := feed ++ [other "Prompt" 4, frame "/g" 3]

open Changed in
/-- **A text that makes a post gives no feed.** The evaluator refuses it. A text that copies each post gives no feed either, since a copy is
not the post that was moved in. So `runSelector_count` is not true because the evaluator cannot say otherwise: it says that it does not know. -/
theorem no_new_post : forges (run (with_ "insert_feed_survey" newPost) {} feed) = true ∧ order (run (with_ "partition_feed_items" cloneTwice) {} feed) = none := by decide +kernel

open Changed in
/-- A text can lose posts, and the count says so: `≤`, not `=`. -/
theorem lost_posts : ids (run (with_ "partition_feed_items" forgetPosts) {} feed) = some [] ∧ ids (run (with_ "insert_who_to_follow" whoInstead) {} feed) = some [1, 2, 3, 5, 6, 7, 8, 9] ∧
    left (run (with_ "insert_who_to_follow" whoInstead) {} feed) = some 2 := by decide +kernel

open Changed in
/-- **Each of these changes to an insertion changes the feed.** -/
theorem changes_show : let r := order (run published {} more)
    r = some [("PushToHome", 3), ("Prompt", 2), ("/f", 2), ("Prompt", 4), ("/g", 3), ("Post", 1), ("Ad", 100), ("Post", 2), ("WhoToFollow", 1), ("Post", 3), ("Post", 4), ("FeedSurvey", 5),
      ("Ad", 101), ("Post", 5), ("Post", 6), ("Post", 7), ("Post", 8), ("Post", 9)] ∧
    order (run (with_ "insert_who_to_follow" whoFirst) {} more) ≠ r ∧ order (run (with_ "drop_carousel_if_who_to_follow_present" keepCarousel) {} more) ≠ r ∧
    order (run (with_ "insert_prompts" promptsReversed) {} more) ≠ r ∧ order (run (with_ "insert_planned_frames" framesDrift) {} more) ≠ r := by decide +kernel

end BlenderProof.Example
