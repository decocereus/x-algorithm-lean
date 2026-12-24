import FilterMissingProof.Reader

/-!
Verbatim text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122 (Apache-2.0). Each item keeps the text, parses it in Lean, and proves
that the parser maps that text to the syntax tree used by the theorems. `rust_item` is the reader of `Bridge`, `missing_item` that of `Reader.lean`.
-/
namespace FilterMissing.Src
set_option maxRecDepth 100000

-- home-mixer/filters/fav_holdout_filter.rs
rust_item favSteps r##"    const STEPS: &'static [(i64, u32)] = &[
        (10000, 15),
        (5000, 15),
        (3000, 15),
        (2000, 14),
        (1500, 13),
        (1000, 13),
        (750, 12),
        (500, 11),
        (300, 10),
        (200, 9),
        (150, 8),
        (100, 7),
        (75, 7),
        (50, 6),
        (30, 6),
        (20, 5),
        (15, 5),
        (10, 5),
        (7, 4),
        (5, 4),
        (3, 3),
        (2, 3),
        (1, 2),
    ];"##

-- home-mixer/filters/fav_holdout_filter.rs
missing_item favHoldoutPercent r##"    pub(crate) fn holdout_percent(fav_count: Option<i64>) -> u32 {
        let favs = fav_count.unwrap_or(0);
        if favs <= 1 {
            return 0;
        }
        for &(k, pct) in Self::STEPS {
            if favs > k {
                return pct;
            }
        }
        0
    }"##

-- home-mixer/filters/fav_holdout_filter.rs
rust_item favHoldoutFilter r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_id = query.user_id;
        FilterResult::partition(candidates, |c| {
            let percent = Self::holdout_percent(c.fav_count);
            !InventoryHoldoutFilter::is_held_out(c.get_original_tweet_id(), viewer_id, percent)
        })
    }"##

-- home-mixer/filters/inventory_holdout_filter.rs
missing_item inventoryHoldoutFilter r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<PostCandidate>,
    ) -> FilterResult<PostCandidate> {
        let viewer_id = query.user_id;
        let originals_pct = query.params.get(InventoryHoldoutOriginalsPercent).min(100);
        let replies_pct = query.params.get(InventoryHoldoutRepliesPercent).min(100);
        let retweets_pct = query.params.get(InventoryHoldoutRetweetsPercent).min(100);

        FilterResult::partition(candidates, |c| {
            let percent = match PostKind::of(c) {
                PostKind::Original => originals_pct,
                PostKind::Reply => replies_pct,
                PostKind::Retweet => retweets_pct,
            };
            !Self::is_held_out(c.get_original_tweet_id(), viewer_id, percent)
        })
    }"##

-- home-mixer/filters/inventory_holdout_filter.rs
missing_item postKindOf r##"    fn of(candidate: &PostCandidate) -> Self {
        if candidate.retweeted_tweet_id.is_some() {
            PostKind::Retweet
        } else if candidate.in_reply_to_tweet_id.is_some() {
            PostKind::Reply
        } else {
            PostKind::Original
        }
    }"##

-- home-mixer/filters/inventory_holdout_filter.rs
rust_item isHeldOut r##"    pub(crate) fn is_held_out(post_id: u64, viewer_id: u64, percent: u32) -> bool {
        Self::holdout_bucket(post_id, viewer_id) < percent as u64
    }"##

end FilterMissing.Src
