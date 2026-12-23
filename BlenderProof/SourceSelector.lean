import BlenderProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/BlenderPath.py` compares it with
upstream byte for byte. Attributes in front of a function are left out.
-/
namespace BlenderProof.Src

-- candidate-pipeline/selector.rs
blender_item selectorRun r##"    fn run(&self, query: &Q, candidates: Vec<C>, stage: PipelineStage) -> SelectResult<C> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let input_count = candidates.len();
        let result = self.select(query, candidates);
        stats.finish_with_input(input_count);
        let span = Span::current();
        span.record("selected_count", result.selected.len());
        span.record("non_selected_count", result.non_selected.len());
        self.stat(&result, stage);
        result
    }"##

-- home-mixer/selectors/blender_selector.rs
blender_item newBlender r##"    pub fn new() -> Self {
        Self {
            safe_gap_blender: SafeGapAdsBlender::default(),
            partition_organic_blender: PartitionOrganicAdsBlender,
            multi_risk_blender: MultiRiskAdsBlender,
            least_movement_blender: LeastMovementAdsBlender,
        }
    }"##

blender_item select r##"    fn select(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> SelectResult<FeedItem> {
        if query.is_ads_only_timeline() {
            return select_ads_only(candidates);
        }
        let PartitionedFeedItems {
            posts,
            ads,
            wtf_modules,
            prompts,
            push_to_home,
            frames,
            feed_survey,
            video_carousel,
        } = partition_feed_items(candidates);
        let video_carousel = drop_carousel_if_who_to_follow_present(video_carousel, &wtf_modules);

        let input_post_count = posts.len();
        let input_ads = ads.clone();

        let time_gap_blender;
        let slot_spread_blender;
        let blender: &dyn AdsBlender = match query.params.get(AdsBlenderType).as_str() {
            "partition_organic_low_risk" => &self.partition_organic_blender,
            "safe_gap" => &self.safe_gap_blender,
            "multi_risk" => &self.multi_risk_blender,
            "slot_spread" => {
                slot_spread_blender = SlotSpreadAdsBlender {
                    load: UserAdLoad::for_request(query),
                };
                &slot_spread_blender
            }
            "least_movement" => &self.least_movement_blender,
            "time_gap" => {
                time_gap_blender = TimeGapAdsBlender {
                    config: TimeGapConfig {
                        t_sec: query.params.get(AdsTimeGapTSec),
                        clamp_lo: query.params.get(AdsTimeGapClampLo),
                        clamp_hi: query.params.get(AdsTimeGapClampHi),
                        min_organic_gap: query.params.get(AdsTimeGapMinOrganicGap) as usize,
                    },
                };
                &time_gap_blender
            }
            _ => &self.partition_organic_blender,
        };
        let mut drops = Vec::new();
        let mut blended = blender.blend(posts, ads, &mut drops);
        query.ad_drops.extend(drops);

        insert_prompts(&mut blended, prompts);
        insert_who_to_follow(&mut blended, wtf_modules);
        insert_video_carousel(
            &mut blended,
            video_carousel,
            query.params.get(VideoCarouselPosition) as usize,
        );
        pin_push_to_home(&mut blended, push_to_home);
        insert_frames(&mut blended, frames);
        insert_feed_survey(&mut blended, feed_survey);

        let output_post_count = blended
            .iter()
            .filter(|i| matches!(i.item, Some(feed_item::Item::Post(_))))
            .count();
        let dropped_posts = input_post_count.saturating_sub(output_post_count);
        let non_selected = build_non_selected(dropped_posts, input_ads, &blended);

        SelectResult {
            selected: blended,
            non_selected,
        }
    }"##

blender_item insertPrompts r##"fn insert_prompts(blended: &mut Vec<FeedItem>, prompts: Vec<Prompt>) {
    for (i, prompt) in prompts.into_iter().enumerate() {
        blended.insert(
            i,
            FeedItem {
                position: PROMPTS_POSITION,
                item: Some(feed_item::Item::Prompt(prompt)),
            },
        );
    }
}"##

blender_item insertWhoToFollow r##"fn insert_who_to_follow(blended: &mut Vec<FeedItem>, wtf_modules: Vec<WhoToFollowModule>) {
    let Some(wtf) = wtf_modules.into_iter().next() else {
        return;
    };
    let insert_idx = WHO_TO_FOLLOW_POSITION.saturating_sub(1).min(blended.len());
    blended.insert(
        insert_idx,
        FeedItem {
            position: WHO_TO_FOLLOW_POSITION as i32,
            item: Some(feed_item::Item::WhoToFollow(wtf)),
        },
    );
}"##

blender_item insertVideoCarousel r##"fn insert_video_carousel(
    blended: &mut Vec<FeedItem>,
    video_carousel: Option<VideoCarouselModule>,
    position: usize,
) {
    let Some(carousel) = video_carousel else {
        return;
    };
    let insert_idx = position.saturating_sub(1).min(blended.len());
    blended.insert(
        insert_idx,
        FeedItem {
            position: position as i32,
            item: Some(feed_item::Item::VideoCarousel(carousel)),
        },
    );
}"##

blender_item dropCarouselIfWhoToFollowPresent r##"fn drop_carousel_if_who_to_follow_present(
    video_carousel: Option<VideoCarouselModule>,
    wtf_modules: &[WhoToFollowModule],
) -> Option<VideoCarouselModule> {
    video_carousel.filter(|_| wtf_modules.is_empty())
}"##

blender_item pinPushToHome r##"fn pin_push_to_home(blended: &mut Vec<FeedItem>, push_to_home: Option<PushToHomePost>) {
    let Some(pth) = push_to_home else {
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

blender_item insertFrames r##"fn insert_frames(blended: &mut Vec<FeedItem>, frames: Vec<Frame>) {
    if frames.is_empty() {
        return;
    }
    let planned = frames::plan(frames, blended.len());
    insert_planned_frames(blended, planned);
}"##

blender_item insertPlannedFrames r##"fn insert_planned_frames(blended: &mut Vec<FeedItem>, planned: Vec<(usize, Frame)>) {
    let mut next_index = 0;
    for (already_inserted, (slot, frame)) in planned.into_iter().enumerate() {
        let insert_idx = (slot + already_inserted).max(next_index).min(blended.len());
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

blender_item insertFeedSurvey r##"fn insert_feed_survey(blended: &mut Vec<FeedItem>, feed_survey: Option<FeedSurvey>) {
    let Some(survey) = feed_survey else {
        return;
    };
    let insert_idx = FEED_SURVEY_POSITION.saturating_sub(1).min(blended.len());
    blended.insert(
        insert_idx,
        FeedItem {
            position: FEED_SURVEY_POSITION as i32,
            item: Some(feed_item::Item::FeedSurvey(survey)),
        },
    );
}"##

blender_item partitionFeedItems r##"fn partition_feed_items(items: Vec<FeedItem>) -> PartitionedFeedItems {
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

-- home-mixer/selectors/mod.rs
blender_item buildNonSelected r##"fn build_non_selected(
    dropped_posts: usize,
    mut dropped_ads: Vec<AdIndexInfo>,
    selected: &[FeedItem],
) -> Vec<FeedItem> {
    for item in selected {
        if let Some(feed_item::Item::Ad(ad)) = &item.item
            && let Some(index) = dropped_ads
                .iter()
                .position(|dropped| dropped.impression_id == ad.impression_id)
        {
            dropped_ads.remove(index);
        }
    }
    let mut non_selected = Vec::with_capacity(dropped_posts + dropped_ads.len());
    for _ in 0..dropped_posts {
        non_selected.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(ScoredPost::default())),
        });
    }
    non_selected.extend(dropped_ads.into_iter().map(|ad| FeedItem {
        position: 0,
        item: Some(feed_item::Item::Ad(ad)),
    }));
    non_selected
}"##

blender_item selectAdsOnly r##"fn select_ads_only(candidates: Vec<FeedItem>) -> SelectResult<FeedItem> {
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
            item: Some(feed_item::Item::Ad(ad)),
        })
        .collect();
    SelectResult {
        non_selected: build_non_selected(dropped_posts, Vec::new(), &selected),
        selected,
    }
}"##

-- home-mixer/ads/mod.rs
blender_item blendInner r##"    fn blend_inner(&self, scored_posts: Vec<ScoredPost>, ads: Vec<AdIndexInfo>) -> Vec<FeedItem> {
        self.blend_inner_with_drops(scored_posts, ads, &mut Vec::new())
    }"##

blender_item blendInnerWithDrops r##"    fn blend_inner_with_drops(
        &self,
        scored_posts: Vec<ScoredPost>,
        ads: Vec<AdIndexInfo>,
        _drops: &mut Vec<DroppedAd>,
    ) -> Vec<FeedItem> {
        self.blend_inner(scored_posts, ads)
    }"##

blender_item blendAds r##"    fn blend(
        &self,
        scored_posts: Vec<ScoredPost>,
        ads: Vec<AdIndexInfo>,
        drops: &mut Vec<DroppedAd>,
    ) -> Vec<FeedItem> {
        record_post_verdict_stats(&scored_posts);
        record_ad_risk_stats(&ads);
        self.blend_inner_with_drops(scored_posts, ads, drops)
    }"##

-- home-mixer/params/config.rs
blender_item resultSize r##"pub const RESULT_SIZE: usize = 35;"##

blender_item promptsPosition r##"pub const PROMPTS_POSITION: i32 = 0;"##

blender_item whoToFollowPosition r##"pub const WHO_TO_FOLLOW_POSITION: usize = 6;"##

blender_item feedSurveyPosition r##"pub const FEED_SURVEY_POSITION: usize = 12;"##

end BlenderProof.Src
