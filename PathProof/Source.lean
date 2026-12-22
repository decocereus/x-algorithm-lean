import PathProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/ForYouPath.py`
compares it with upstream byte for byte. `ScoredPostsSource::enable` and `is_ads_only_timeline` are already in
`Activation.Src`.
-/
namespace PathProof.Src

-- home-mixer/sources/scored_posts_source.rs
path_item source r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let output = self
            .scored_posts_server
            .run_pipeline(query.clone())
            .await
            .map_err(|e| format!("ScoredPostsSource: {e}"))?;

        let posts = output.scored_posts.into_iter().map(|post| FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(post)),
        });
        let video_carousel = output.video_carousel.map(|carousel| FeedItem {
            position: 0,
            item: Some(feed_item::Item::VideoCarousel(carousel)),
        });

        Ok(posts.chain(video_carousel).collect())
    }"##

-- candidate-pipeline/source.rs, the default method of the trait `Source`. Its two attributes record statistics and a span.
path_item sourceRun r##"    async fn run(&self, query: &Q, stage: PipelineStage) -> Result<Vec<C>, String> {
        let stats = ComponentStats::begin(stage, self.name(), type_name_of_val(self));
        match self.source(query).await {
            Ok(candidates) => {
                stats.finish_source(candidates.len());
                Ok(candidates)
            }
            Err(err) => {
                stats.finish_failed();
                error!("{} Failed: {}", self.name(), err);
                Err(err)
            }
        }
    }"##

end PathProof.Src
