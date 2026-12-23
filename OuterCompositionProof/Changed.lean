import OuterCompositionProof.Stages
import OuterSourceProof.Edited
import BlenderProof.Changed

/-!
The same requests with one edit in one of X's texts.
-/
namespace OuterComposition.Example

-- Not upstream's: `partition_feed_items` that drops the push item.
blender_item forgetPush r##"fn partition_feed_items(items: Vec<FeedItem>) -> PartitionedFeedItems {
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
            Some(feed_item::Item::Post(post)) => posts.push(post),
            Some(feed_item::Item::Ad(ad)) => ads.push(ad),
            Some(feed_item::Item::WhoToFollow(wtf)) => wtf_modules.push(wtf),
            Some(feed_item::Item::Prompt(prompt)) => prompts.push(prompt),
            Some(feed_item::Item::PushToHome(pth)) => push_to_home = None,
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

/-- **One edit in one text, in each of three places.** They show what these runs rest on.

* With `PushToHomeSource` making an ordinary post of the lost one, the filter still takes out both copies, and the answer is the same. So that edit alone does not bring the post back.
* With `partition_feed_items` forgetting the push item, a post that was found is neither a push item nor a post.
* With `partition_feed_items` forgetting posts, there are none. -/
theorem edits :
    (stages { look := .missing } (asked (some 6)) { sources := fun | .push => OuterSource.Edited.pushSource | k => k.text }).map (fun r => (r.filtered, forms_ (some r) 6)) =
      some ([("Item::Ad", 101), ("Item::Post", 6), ("Item::Post", 6)], some (false, false)) ∧
    forms_ (stages {} (asked (some 6)) { selector := BlenderProof.Changed.with_ "partition_feed_items" forgetPush }) 6 = some (false, false) ∧ forms_ (stages {} (asked (some 6))) 6 = some (true, false) ∧
    posts (stages {} (asked none) { selector := BlenderProof.Changed.with_ "partition_feed_items" BlenderProof.Changed.forgetPosts }) = some [] ∧
    posts (stages {} (asked none)) = some [1, 2, 3, 4, 5, 6, 7] := by decide +kernel

/-- **A blender that copies posts gives no feed here at all.** The evaluator refuses to copy a post. So `few_posts` holds for such a text because it has no run, and not because a run was counted. That X's
text makes no copy is seen in two ways: these runs of it come to an end, and compiled Rust gives no post twice that Phoenix gave once (`checks/OuterComposition.py`, where the copying blender does). -/
theorem copies :
    stages { posts := 3, ads := [] } (asked none) { selector := BlenderProof.Changed.with_ "partition_feed_items" BlenderProof.Changed.cloneTwice } = none ∧
    posts (stages { posts := 3, ads := [] } (asked none)) = some [1, 2, 3] := by decide +kernel

end OuterComposition.Example
