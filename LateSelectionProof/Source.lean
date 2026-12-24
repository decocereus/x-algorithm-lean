import Bridge.SourceFilters
import TopKProof.Source
import LateSelectionProof.Syntax

/-!
The texts that this proof adds: the switch and the body of `VideoCarouselFilter`, the test for a video of the carousel, the switch of
`AncestorVideoFilter`, and the trait methods `enable`, `run` and `stat` that every filter has. The kernel parses each of them.
`checks/LateSelection.py` compares them, byte for byte, with commit 706805eb64838b32149655d53aad106794f71122 of xai-org/x-algorithm, and the texts of
`Bridge.Src` and `TopKProof.Src` that are used as well. Those texts are upstream's, under its Apache License 2.0.

`LateSelectionProof.parseItem` reads them. It is `TopKProof.parseItem` with the template `{:.3}` of `run`.
-/
namespace LateSelectionProof.Src
open Bridge TopKProof

-- candidate-pipeline/filter.rs
late_item filterRun r##"    fn run(&self, query: &Q, candidates: Vec<C>, stage: PipelineStage) -> FilterResult<C> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        let result = self.filter(query, candidates);
        stats.finish_filter(result.kept.len(), result.removed.len());
        let total = result.kept.len() + result.removed.len();
        let rate = if total > 0 {
            result.removed.len() as f64 / total as f64
        } else {
            0.0
        };
        let span = Span::current();
        span.record("kept_count", result.kept.len());
        span.record("removed_count", result.removed.len());
        span.record("filter_rate", format!("{:.3}", rate).as_str());
        self.stat(&result, stage);
        result
    }"##

-- candidate-pipeline/filter.rs
late_item filterStat r##"    fn stat(&self, result: &FilterResult<C>, stage: PipelineStage) {
        if let Some(receiver) = global_stats_receiver() {
            let metric_name = format!("{}.run", self.name());
            receiver.incr(
                metric_name.as_str(),
                &stage.stat_labels(self.name(), "kept"),
                result.kept.len() as u64,
            );
            receiver.incr(
                metric_name.as_str(),
                &stage.stat_labels(self.name(), "removed"),
                result.removed.len() as u64,
            );
        }
    }"##

-- candidate-pipeline/filter.rs
late_item alwaysOn r##"    fn enable(&self, _query: &Q) -> bool {
        true
    }"##

-- home-mixer/filters/ancestor_video_filter.rs
late_item ancestorOn r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.exclude_videos
    }"##

-- home-mixer/filters/video_carousel_filter.rs
late_item carouselOn r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        video_carousel::is_enabled(query)
    }"##

-- home-mixer/filters/video_carousel_filter.rs
late_item carouselFilter r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let (mut removed, kept): (Vec<_>, Vec<_>) = candidates
            .into_iter()
            .partition(|candidate| candidate.video_carousel_extra);
        let take_from_feed = query.params.get(EnableVideoCarouselTakeFromFeed);
        let pool_start = if take_from_feed {
            (query.params.get(VideoCarouselPosition) as usize).saturating_sub(1)
        } else {
            RESULT_SIZE
        };
        let posts_above_pool = &kept[..pool_start.min(kept.len())];
        let drop_high_risk = query.params.get(EnableVideoCarouselHighRiskFilter);
        let drop_medium_risk = query.params.get(EnableVideoCarouselMediumRiskFilter);
        let excluded_labels = excluded_safety_labels(query);
        let allowed_source = video_carousel::allowed_source(query);
        let carousel = video_carousel::select_videos(
            kept.iter()
                .skip(pool_start)
                .chain(&removed)
                .filter(|candidate| allowed_source(candidate))
                .filter(|candidate| {
                    !video_carousel::was_seen(&query.seen_carousel_video_ids, candidate)
                })
                .filter(|candidate| match candidate.brand_safety_verdict {
                    Some(BrandSafetyVerdict::HighRisk) => !drop_high_risk,
                    Some(BrandSafetyVerdict::MediumRisk) => !drop_medium_risk,
                    Some(_) => true,
                    None => !drop_high_risk && !drop_medium_risk,
                })
                .filter(|candidate| {
                    !candidate
                        .safety_labels
                        .iter()
                        .any(|label| excluded_labels.contains(&label.label_type))
                }),
            posts_above_pool,
            &CarouselScoring::from_query(query),
            query.params.get(EnableVideoCarouselAuthorDedupe),
            query.params.get(VideoCarouselSemanticIdDedupeLevels) as usize,
            query
                .params
                .get(EnableVideoCarouselEmbeddingDedupe)
                .then(|| query.params.get(VideoCarouselEmbeddingDedupeThreshold)),
        );
        let kept = if take_from_feed {
            let (taken, kept): (Vec<_>, Vec<_>) = kept
                .into_iter()
                .partition(|post| video_carousel::shows_carousel_video(post, &carousel));
            removed.extend(taken);
            kept
        } else {
            kept
        };
        let _ = query.video_carousel.set(carousel);
        FilterResult { kept, removed }
    }"##

-- home-mixer/util/video_carousel.rs
late_item showsCarouselVideo r##"pub(crate) fn shows_carousel_video(post: &PostCandidate, carousel: &[PostCandidate]) -> bool {
    carousel.iter().any(|video| {
        video.tweet_id == post.tweet_id
            || video
                .video_media_id
                .is_some_and(|id| post.video_media_id == Some(id))
            || md5_hashes(video).any(|hash| md5_hashes(post).any(|other| other == hash))
    })
}"##

-- home-mixer/util/video_carousel.rs
late_item md5Hashes r##"fn md5_hashes(post: &PostCandidate) -> impl Iterator<Item = &str> {
    post.video_md5_hashes.iter().flatten().map(String::as_str)
}"##

-- home-mixer/params/config.rs
rust_item resultSize r##"pub const RESULT_SIZE: usize = 35;"##

end LateSelectionProof.Src
