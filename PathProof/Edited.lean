import PathProof.Source

/-! Texts that upstream does not have. `PathProof.Example` shows that each one changes the response. -/
namespace PathProof.Edited

-- Without the carousel.
path_item postsOnly r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let output = self
            .scored_posts_server
            .run_pipeline(query.clone())
            .await
            .map_err(|e| format!("ScoredPostsSource: {e}"))?;

        let posts = output.scored_posts.into_iter().map(|post| FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(post)),
        });

        Ok(posts.collect())
    }"##

-- Posts at position 1.
path_item secondPlace r##"    async fn source(&self, query: &ScoredPostsQuery) -> Result<Vec<FeedItem>, String> {
        let output = self
            .scored_posts_server
            .run_pipeline(query.clone())
            .await
            .map_err(|e| format!("ScoredPostsSource: {e}"))?;

        let posts = output.scored_posts.into_iter().map(|post| FeedItem {
            position: 1,
            item: Some(feed_item::Item::Post(post)),
        });
        let video_carousel = output.video_carousel.map(|carousel| FeedItem {
            position: 0,
            item: Some(feed_item::Item::VideoCarousel(carousel)),
        });

        Ok(posts.chain(video_carousel).collect())
    }"##

-- `enable` without the negation.
path_item adsOnlyOnly r##"    fn enable(&self, query: &ScoredPostsQuery) -> bool {
        query.is_ads_only_timeline()
    }"##

end PathProof.Edited
