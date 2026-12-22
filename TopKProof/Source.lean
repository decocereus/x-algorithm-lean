import TopKProof.Syntax

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0).
`checks/TopKSelection.py` compares every byte with upstream. `topk_item` marks what only the parser in
`TopKProof/Syntax.lean` accepts. `rust_item` is `Bridge.parseItem`.
-/
namespace TopKProof.Src
set_option maxRecDepth 100000

-- home-mixer/selectors/top_k_score_selector.rs
topk_item select r##"    fn select(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> SelectResult<PostCandidate> {
        let moe_carousel_only = video_carousel::moe_source_is_carousel_only(query);
        let (carousel_only, candidates): (Vec<_>, Vec<_>) = candidates
            .into_iter()
            .partition(|candidate| video_carousel::is_carousel_only(candidate, moe_carousel_only));
        let mut selected = self.sort(candidates);
        let mut non_selected =
            selected.split_off(params::TOP_K_CANDIDATES_TO_SELECT.min(selected.len()));
        non_selected.extend(carousel_only.into_iter().map(|candidate| PostCandidate {
            score: None,
            carousel_only: true,
            ..candidate
        }));
        if video_carousel::is_enabled(query) {
            let allowed_source = video_carousel::allowed_source(query);
            selected.extend(video_carousel::top_videos_by_carousel_score(
                non_selected
                    .iter()
                    .filter(|candidate| allowed_source(candidate)),
                query.params.get(VideoCarouselExtraCandidates),
                &CarouselScoring::from_query(query),
                &query.seen_carousel_video_ids,
            ));
        }
        SelectResult {
            selected,
            non_selected,
        }
    }"##

rust_item size r##"    fn size(&self) -> Option<usize> {
        Some(params::TOP_K_CANDIDATES_TO_SELECT)
    }"##

-- home-mixer/util/video_carousel.rs
rust_item isEnabled r##"pub(crate) fn is_enabled(query: &ScoredPostsQuery) -> bool {
    is_wanted(query) && query.video_carousel_eligible
}"##

rust_item isWanted r##"pub(crate) fn is_wanted(query: &ScoredPostsQuery) -> bool {
    query.request_type == RequestType::ForYou
        && query.params.get(EnableVideoCarousel)
        && !query.video_carousel_hidden
        && !query.is_bottom_request
}"##

rust_item moeSourceIsCarouselOnly r##"pub(crate) fn moe_source_is_carousel_only(query: &ScoredPostsQuery) -> bool {
    query.params.get(EnableVideoCarouselMoeSource)
        && !query.params.get(EnablePhoenixMOESource)
        && !sid_source_enabled(query)
}"##

-- home-mixer/sources/sid_source.rs
rust_item sidSourceEnabled r##"pub fn sid_source_enabled(query: &ScoredPostsQuery) -> bool {
    query.params.get(EnableSidSource)
}"##

-- home-mixer/util/video_carousel.rs
rust_item isCarouselOnly r##"pub(crate) fn is_carousel_only(candidate: &PostCandidate, moe_carousel_only: bool) -> bool {
    candidate.carousel_only
        || (!candidate.retrieval_sources.is_empty()
            && candidate
                .retrieval_sources
                .iter()
                .all(|source| match source.served_type {
                    pb::ServedType::ForYouPhoenixRetrievalPopularVideo => true,
                    pb::ServedType::ForYouPhoenixRetrievalMoe => moe_carousel_only,
                    _ => false,
                }))
}"##

topk_item allowedSource r##"pub(crate) fn allowed_source(query: &ScoredPostsQuery) -> impl Fn(&PostCandidate) -> bool {
    let moe_only = query.params.get(EnableVideoCarouselMoeOnly) && !sid_source_enabled(query);
    let popular_only = query.params.get(EnableVideoCarouselPopularOnly);
    move |candidate| {
        !(moe_only || popular_only)
            || candidate
                .retrieval_sources
                .iter()
                .any(|source| match source.served_type {
                    pb::ServedType::ForYouPhoenixRetrievalMoe => moe_only,
                    pb::ServedType::ForYouPhoenixRetrievalPopularVideo => popular_only,
                    _ => false,
                })
    }
}"##

rust_item wasSeen r##"pub(crate) fn was_seen(seen: &HashSet<u64>, candidate: &PostCandidate) -> bool {
    seen.contains(&candidate.tweet_id) || seen.contains(&candidate.get_original_tweet_id())
}"##

rust_item isCarouselVideo r##"pub(crate) fn is_carousel_video(candidate: &PostCandidate) -> bool {
    candidate.has_video == Some(true)
        && candidate.media_count.is_none_or(|count| count <= 1)
        && candidate.in_reply_to_tweet_id.is_none()
        && candidate.phoenix_scores.video_open_score.is_some()
}"##

rust_item videoOpenScore r##"fn video_open_score(candidate: &PostCandidate) -> f64 {
    candidate.phoenix_scores.video_open_score.unwrap_or(0.0)
}"##

rust_item rank r##"    pub(crate) fn rank(&self, a: &PostCandidate, b: &PostCandidate) -> Ordering {
        self.score(b)
            .total_cmp(&self.score(a))
            .then_with(|| video_open_score(b).total_cmp(&video_open_score(a)))
    }"##

topk_item topVideos r##"pub(crate) fn top_videos_by_carousel_score<'a>(
    candidates: impl IntoIterator<Item = &'a PostCandidate>,
    count: usize,
    scoring: &CarouselScoring,
    seen: &HashSet<u64>,
) -> Vec<PostCandidate> {
    let mut videos: Vec<&PostCandidate> = candidates
        .into_iter()
        .filter(|candidate| is_carousel_video(candidate) && !was_seen(seen, candidate))
        .collect();
    videos.sort_by(|a, b| scoring.rank(a, b));
    videos
        .into_iter()
        .take(count)
        .map(|video| PostCandidate {
            video_carousel_extra: true,
            ..video.clone()
        })
        .collect()
}"##

-- candidate-pipeline/selector.rs
rust_item run r##"    fn run(&self, query: &Q, candidates: Vec<C>, stage: PipelineStage) -> SelectResult<C> {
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

rust_item resultLen r##"    pub fn len(&self) -> usize {
        self.selected.len()
    }"##

rust_item resultIsEmpty r##"    pub fn is_empty(&self) -> bool {
        self.selected.is_empty() && self.non_selected.is_empty()
    }"##

topk_item stat r##"    fn stat(&self, result: &SelectResult<C>, stage: PipelineStage) {
        if let Some(receiver) = global_stats_receiver() {
            let metric_name = format!("{}.run", self.name());
            let result_size = result.len() as f64;
            receiver.observe(
                metric_name.as_str(),
                &stage.stat_labels(self.name(), "result_size"),
                result_size,
                HistogramBuckets::Bucket0To50,
            );
            if result_size == 0.0 {
                receiver.incr(
                    metric_name.as_str(),
                    &stage.stat_labels(self.name(), "result_empty"),
                    1u64,
                );
            }
        }
    }"##


end TopKProof.Src
