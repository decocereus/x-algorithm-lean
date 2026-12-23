import PushProof.World
import BlenderProof.Changed

/-!
Changed texts of the selector, which are not upstream's. The evaluator runs them, and they make or leak a push item. So the theorems are about X's text and not about the evaluator.
-/
namespace PushProof.Changed
open Bridge (Rs)
open BlenderProof

-- The survey goes into the feed as a push item.
blender_item surveyPushed r##"fn insert_feed_survey(blended: &mut Vec<FeedItem>, feed_survey: Option<FeedSurvey>) {
    let Some(survey) = feed_survey else {
        return;
    };
    let insert_idx = FEED_SURVEY_POSITION.saturating_sub(1).min(blended.len());
    blended.insert(
        insert_idx,
        FeedItem {
            position: FEED_SURVEY_POSITION as i32,
            item: Some(feed_item::Item::PushToHome(survey)),
        },
    );
}"##

-- Without a pushed post, a new one is put in.
blender_item pinAlways r##"fn pin_push_to_home(blended: &mut Vec<FeedItem>, push_to_home: Option<PushToHomePost>) {
    let Some(pth) = push_to_home else {
        blended.insert(
            0,
            FeedItem {
                position: 0,
                item: Some(feed_item::Item::PushToHome(PushToHomePost { tweet_id: 6 })),
            },
        );
        return;
    };
    blended.insert(
        0,
        FeedItem {
            position: 0,
            item: Some(feed_item::Item::PushToHome(pth)),
        },
    );
}"##

-- An ad goes into the feed as a push item.
blender_item adPushed r##"fn select_ads_only(candidates: Vec<FeedItem>) -> SelectResult<FeedItem> {
    let mut dropped_posts = 0;
    let mut ads = Vec::new();
    for candidate in candidates {
        match candidate.item {
            Some(feed_item::Item::Ad(ad)) => ads.push(ad),
            Some(feed_item::Item::Post(_)) => dropped_posts += 1,
            _ => {}
        }
    }
    let selected: Vec<FeedItem> = ads
        .into_iter()
        .enumerate()
        .map(|(position, ad)| FeedItem {
            position: position as i32,
            item: Some(feed_item::Item::PushToHome(ad)),
        })
        .collect();
    SelectResult {
        non_selected: build_non_selected(dropped_posts, Vec::new(), &selected),
        selected,
    }
}"##

-- A timeline with ads only keeps the pushed post.
blender_item adsAndPush r##"fn select_ads_only(candidates: Vec<FeedItem>) -> SelectResult<FeedItem> {
    let mut dropped_posts = 0;
    let mut selected = Vec::new();
    for candidate in candidates {
        match candidate.item {
            Some(feed_item::Item::Ad(ad)) => selected.push(FeedItem { position: 0, item: Some(feed_item::Item::Ad(ad)) }),
            Some(feed_item::Item::PushToHome(pth)) => selected.push(FeedItem { position: 0, item: Some(feed_item::Item::PushToHome(pth)) }),
            Some(feed_item::Item::Post(_)) => dropped_posts += 1,
            _ => {}
        }
    }
    SelectResult {
        non_selected: build_non_selected(dropped_posts, Vec::new(), &selected),
        selected,
    }
}"##

-- The pushed post is put in twice.
blender_item pinTwice r##"fn pin_push_to_home(blended: &mut Vec<FeedItem>, push_to_home: Option<PushToHomePost>) {
    let copy = push_to_home.clone();
    let Some(pth) = push_to_home else {
        return;
    };
    let Some(again) = copy else {
        return;
    };
    blended.insert(
        0,
        FeedItem {
            position: 0,
            item: Some(feed_item::Item::PushToHome(again)),
        },
    );
    blended.insert(
        0,
        FeedItem {
            position: 0,
            item: Some(feed_item::Item::PushToHome(pth)),
        },
    );
}"##

-- The pushed post is dropped.
blender_item pinNothing r##"fn pin_push_to_home(blended: &mut Vec<FeedItem>, push_to_home: Option<PushToHomePost>) {
}"##

end PushProof.Changed
