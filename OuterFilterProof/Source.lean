import OuterFilterProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/OuterFilters.py` compares it with
upstream byte for byte. The three `enable` methods are already in `Activation.Src`.
-/
namespace OuterFilter.Src

-- home-mixer/filters/organic_same_author_ad_filter.rs
feed_item organic r##"    fn filter(
        &self,
        _query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> FilterResult<FeedItem> {
        let organic_authors: HashSet<u64> = candidates
            .iter()
            .filter_map(|item| match &item.item {
                Some(feed_item::Item::Post(post)) => Some(post),
                _ => None,
            })
            .flat_map(|post| {
                [post.author_id, post.retweeted_user_id]
                    .into_iter()
                    .chain(post.ancestor_users.iter().copied())
            })
            .filter(|&author| author > 0)
            .collect();
        FilterResult::partition(candidates, |item| match &item.item {
            Some(feed_item::Item::Ad(ad)) => u64::try_from(ad.author_id)
                .ok()
                .is_none_or(|author| !organic_authors.contains(&author)),
            _ => true,
        })
    }"##

-- home-mixer/filters/push_to_home_dedup_filter.rs
feed_item push r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> FilterResult<FeedItem> {
        let push_to_home_id = query.push_to_home_post_id.unwrap_or(u64::MAX);
        let (kept, removed) = candidates.into_iter().partition(|item| match &item.item {
            Some(feed_item::Item::Post(post)) => {
                post.tweet_id != push_to_home_id && post.retweeted_tweet_id != push_to_home_id
            }
            _ => true,
        });

        FilterResult { kept, removed }
    }"##

-- home-mixer/filters/ad_adjacent_served_filter.rs
feed_item adjacent r##"    fn filter(
        &self,
        query: &ScoredPostsQuery,
        candidates: Vec<FeedItem>,
    ) -> FilterResult<FeedItem> {
        if candidates.is_empty() {
            return FilterResult {
                kept: candidates,
                removed: Vec::new(),
            };
        }
        let served: HashSet<u64> = query.served_ids.iter().copied().collect();

        let (served_posts, unserved_posts) = count_served_posts(&candidates, &served);
        emit_feed_posts(served_posts, unserved_posts);
        emit_unserved_bucket(unserved_posts);

        if served.is_empty() {
            emit_ad_status(candidates.iter().filter_map(as_ad).count() as u64, 0);
            emit_feed_status(false);
            return FilterResult {
                kept: candidates,
                removed: Vec::new(),
            };
        }

        let total_ads = candidates.iter().filter_map(as_ad).count() as u64;
        let mut items = candidates;
        let mut removed: Vec<FeedItem> = Vec::new();
        let mut drops: Vec<DroppedAd> = Vec::new();
        let mut insert_count: u64 = 0;
        let mut drop_count: u64 = 0;
        let mut acted_ad_ids: HashSet<i64> = HashSet::new();

        while let Some((ad_idx, side)) = first_served_adjacency(&items, &served) {
            if let Some(ad) = as_ad(&items[ad_idx]) {
                acted_ad_ids.insert(ad.post_id);
            }
            match find_swap_in_candidate(&items, ad_idx, side, &served) {
                Some(c_idx) => {
                    insert_eligible_neighbour(&mut items, ad_idx, side, c_idx);
                    insert_count += 1;
                }
                None => {
                    emit_swap_failure(classify_swap_failure(&items, ad_idx, &served));
                    let neighbour_idx = match side {
                        Side::Above => ad_idx - 1,
                        Side::Below => ad_idx + 1,
                    };
                    if let (Some(ad), Some(post)) =
                        (as_ad(&items[ad_idx]), as_post(&items[neighbour_idx]))
                    {
                        drops.push(blocked_ad(ad, AdDropReason::ServedNeighbour, post.tweet_id));
                    }
                    removed.push(items.remove(ad_idx));
                    drop_count += 1;
                }
            }
        }

        if drop_count > 0 {
            while items.last().is_some_and(is_ad) {
                removed.push(items.pop().unwrap());
            }
            while items.first().is_some_and(is_ad) {
                removed.push(items.remove(0));
            }
            let trimmed = removed[drop_count as usize..].iter().filter_map(as_ad);
            drops.extend(trimmed.map(|ad| dropped_ad(ad, AdDropReason::Truncated)));
            query.ad_drops.extend(drops);
        }

        if insert_count > 0 || !removed.is_empty() {
            for (i, item) in items.iter_mut().enumerate() {
                item.position = i as i32;
            }
        }

        if !acted_ad_ids.is_empty() {
            let surviving: HashSet<i64> =
                items.iter().filter_map(as_ad).map(|a| a.post_id).collect();
            let kept_ads = acted_ad_ids
                .iter()
                .filter(|id| surviving.contains(*id))
                .count() as u64;
            let dropped_ads = acted_ad_ids.len() as u64 - kept_ads;
            emit_ad_outcome(kept_ads, dropped_ads);
        }

        let acted_count = acted_ad_ids.len() as u64;
        emit_ad_status(total_ads.saturating_sub(acted_count), acted_count);
        emit_feed_status(acted_count > 0);

        emit_action_metrics(insert_count, drop_count);
        FilterResult {
            kept: items,
            removed,
        }
    }"##

feed_item isAd r##"fn is_ad(item: &FeedItem) -> bool {
    matches!(item.item, Some(feed_item::Item::Ad(_)))
}"##

feed_item asAd r##"fn as_ad(item: &FeedItem) -> Option<&AdIndexInfo> {
    match &item.item {
        Some(feed_item::Item::Ad(ad)) => Some(ad),
        _ => None,
    }
}"##

feed_item asPost r##"fn as_post(item: &FeedItem) -> Option<&ScoredPost> {
    match &item.item {
        Some(feed_item::Item::Post(post)) => Some(post),
        _ => None,
    }
}"##

feed_item postTweetId r##"fn post_tweet_id(item: &FeedItem) -> Option<u64> {
    as_post(item).map(|post| post.tweet_id)
}"##

feed_item firstServedAdjacency r##"fn first_served_adjacency(items: &[FeedItem], served: &HashSet<u64>) -> Option<(usize, Side)> {
    for (i, item) in items.iter().enumerate() {
        if !is_ad(item) {
            continue;
        }
        let above_served = i
            .checked_sub(1)
            .and_then(|j| post_tweet_id(&items[j]))
            .is_some_and(|id| served.contains(&id));
        if above_served {
            return Some((i, Side::Above));
        }
        let below_served = items
            .get(i + 1)
            .and_then(post_tweet_id)
            .is_some_and(|id| served.contains(&id));
        if below_served {
            return Some((i, Side::Below));
        }
    }
    None
}"##

feed_item isEligibleNeighbour r##"fn is_eligible_neighbour(ad: &AdIndexInfo, post: &ScoredPost, served: &HashSet<u64>) -> bool {
    !served.contains(&post.tweet_id)
        && !has_avoid(post)
        && !should_drop_bsr_low(ad, Some(post), None)
        && !should_drop_handle(ad, Some(post), None)
        && !should_drop_keyword(ad, Some(post), None)
}"##

feed_item isAdNeighbour r##"fn is_ad_neighbour(items: &[FeedItem], idx: usize) -> bool {
    let above_is_ad = idx.checked_sub(1).is_some_and(|j| is_ad(&items[j]));
    let below_is_ad = items.get(idx + 1).is_some_and(is_ad);
    above_is_ad || below_is_ad
}"##

feed_item findSwapInCandidate r##"fn find_swap_in_candidate(
    items: &[FeedItem],
    ad_idx: usize,
    side: Side,
    served: &HashSet<u64>,
) -> Option<usize> {
    let ad = as_ad(&items[ad_idx])?;
    let len = items.len();

    let left: Vec<usize> = if ad_idx >= 2 {
        (0..=ad_idx - 2).rev().collect()
    } else {
        Vec::new()
    };
    let right: Vec<usize> = ((ad_idx + 2)..len).collect();

    let order: Vec<usize> = match side {
        Side::Above => left.into_iter().chain(right).collect(),
        Side::Below => right.into_iter().chain(left).collect(),
    };

    order.into_iter().find(|&c| {
        !is_ad_neighbour(items, c)
            && as_post(&items[c]).is_some_and(|p| is_eligible_neighbour(ad, p, served))
    })
}"##

feed_item insertEligibleNeighbour r##"fn insert_eligible_neighbour(items: &mut Vec<FeedItem>, ad_idx: usize, side: Side, c_idx: usize) {
    let cand = items.remove(c_idx);
    let insert_at = match (c_idx < ad_idx, side) {
        (true, Side::Above) => ad_idx - 1,
        (true, Side::Below) => ad_idx,
        (false, Side::Above) => ad_idx,
        (false, Side::Below) => ad_idx + 1,
    };
    items.insert(insert_at, cand);
}"##

end OuterFilter.Src
