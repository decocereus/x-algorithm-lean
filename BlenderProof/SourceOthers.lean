import BlenderProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/BlenderPath.py` compares it with
upstream byte for byte. Attributes in front of a function are left out.
-/
namespace BlenderProof.Src

-- home-mixer/ads/partition_organic_blender.rs
blender_item partitionOrganic r##"    fn blend_inner(&self, scored_posts: Vec<ScoredPost>, ads: Vec<AdIndexInfo>) -> Vec<FeedItem> {
        blend_impl(scored_posts, ads, MIN_POSTS_FOR_ADS)
    }"##

blender_item partitionBlend r##"pub(crate) fn blend_impl(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
) -> Vec<FeedItem> {
    let n = scored_posts.len();

    if ads.is_empty() || n < min_posts {
        emit_serving_limitation(if ads.is_empty() {
            "no_ads"
        } else {
            "too_few_posts"
        });
        return posts_to_feed_items(scored_posts);
    }

    let spacing = compute_spacing(&ads);

    let safe_count = scored_posts.iter().filter(|p| !has_avoid(p)).count();
    let max_from_safe = safe_count / 2;
    let expected_from_spacing = n
        .saturating_sub(1)
        .checked_div(spacing.requested)
        .unwrap_or(0);
    let actual_ads = ads.len().min(expected_from_spacing).min(max_from_safe);
    emit_serving_limitation(serving_limitation(
        ads.len(),
        expected_from_spacing,
        max_from_safe,
    ));

    if actual_ads == 0 {
        return posts_to_feed_items(scored_posts);
    }

    let mut safe: Vec<ScoredPost> = Vec::new();
    let mut unsafe_posts: Vec<ScoredPost> = Vec::new();
    for post in scored_posts {
        if has_avoid(&post) {
            unsafe_posts.push(post);
        } else {
            safe.push(post);
        }
    }

    let num_safe = safe.len();
    let group_size = num_safe / actual_ads;

    let mut safe_opts: Vec<Option<ScoredPost>> = safe.into_iter().map(Some).collect();
    let mut triples: Vec<(AdIndexInfo, ScoredPost, ScoredPost)> = Vec::new();

    let mut slot_tokens: Option<[Option<TokenSequence>; 2]> = None;

    let mut bsr_drop: u64 = 0;
    let mut bsr_ok: u64 = 0;
    let mut handle_drop: u64 = 0;
    let mut keyword_drop: u64 = 0;

    let mut slot_rejections = SlotRejections::default();

    let mut group_idx = 0;

    for ad in ads {
        if group_idx >= actual_ads {
            break;
        }
        let group_start = group_idx * group_size;
        let above_ref = safe_opts[group_start].as_ref();
        let below_ref = safe_opts[group_start + 1].as_ref();

        if should_drop_bsr_low(&ad, above_ref, below_ref) {
            bsr_drop += 1;
            slot_rejections.bsr_low += 1;
            continue;
        }
        if is_bsr_low_ad(&ad) {
            bsr_ok += 1;
        }

        if should_drop_handle(&ad, above_ref, below_ref) {
            handle_drop += 1;
            slot_rejections.handle += 1;
            continue;
        }

        if let Some(keywords) = tokenize_ad_keywords(&ad) {
            let tokens = slot_tokens.get_or_insert_with(|| {
                [above_ref, below_ref].map(|post| post.map(|p| tokenize_tweet_text(&p.tweet_text)))
            });
            let matches = |t: &Option<TokenSequence>| {
                t.as_ref()
                    .is_some_and(|t| tokens_match_any_keyword(t, &keywords))
            };
            if matches(&tokens[0]) || matches(&tokens[1]) {
                keyword_drop += 1;
                slot_rejections.keyword += 1;
                continue;
            }
        }

        let above = safe_opts[group_start].take().unwrap();
        let below = safe_opts[group_start + 1].take().unwrap();
        triples.push((ad, above, below));
        group_idx += 1;
        slot_tokens = None;
        slot_rejections = SlotRejections::default();
    }

    let placed_ads = triples.len();
    emit_enforcement_metrics(bsr_drop, bsr_ok, handle_drop, keyword_drop);
    emit_slot_outcome_metrics(
        placed_ads as u64,
        (actual_ads - placed_ads) as u64,
        &slot_rejections,
    );

    if placed_ads == 0 {
        let mut all_posts: Vec<ScoredPost> = safe_opts.into_iter().flatten().collect();
        all_posts.extend(unsafe_posts);
        all_posts.sort_by(|a, b| {
            b.score
                .partial_cmp(&a.score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        return posts_to_feed_items(all_posts);
    }

    let mut filler: Vec<ScoredPost> =
        Vec::with_capacity(num_safe - 2 * placed_ads + unsafe_posts.len());
    filler.extend(safe_opts.into_iter().flatten());
    filler.extend(unsafe_posts);
    filler.sort_by(|a, b| {
        b.score
            .partial_cmp(&a.score)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let inter_ad_gaps = placed_ads;
    let filler_per_gap = filler.len() / inter_ad_gaps;
    let remainder = filler.len() % inter_ad_gaps;
    let mut filler_iter = filler.into_iter();

    let mut items: Vec<FeedItem> = Vec::with_capacity(n + placed_ads);

    for (i, (ad, above, below)) in triples.into_iter().enumerate() {
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(above)),
        });
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Ad(ad)),
        });
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(below)),
        });

        let count = filler_per_gap + if i >= inter_ad_gaps - remainder { 1 } else { 0 };
        for _ in 0..count {
            if let Some(post) = filler_iter.next() {
                items.push(FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Post(post)),
                });
            }
        }
    }

    items.truncate(RESULT_SIZE);
    if matches!(items.last(), Some(item) if matches!(item.item, Some(feed_item::Item::Ad(_)))) {
        items.pop();
    }
    for (i, item) in items.iter_mut().enumerate() {
        item.position = i as i32;
    }

    items
}"##

-- home-mixer/ads/safe_gap_blender.rs
blender_item newSafeGap r##"    fn default() -> Self {
        Self {
            result_size: RESULT_SIZE,
        }
    }"##

blender_item safeGap r##"    fn blend_inner(&self, scored_posts: Vec<ScoredPost>, ads: Vec<AdIndexInfo>) -> Vec<FeedItem> {
        blend_impl(scored_posts, ads, MIN_POSTS_FOR_ADS, self.result_size)
    }"##

blender_item safeGapBlend r##"pub(crate) fn blend_impl(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
    result_size: usize,
) -> Vec<FeedItem> {
    let n = scored_posts.len();

    if ads.is_empty() || n < min_posts {
        return posts_to_feed_items(scored_posts);
    }

    let safe_gaps = find_safe_gaps(&scored_posts);
    let spacing = compute_spacing(&ads);
    let first_ideal = ads[0].insert_position.max(0) as usize;
    let placements = assign_ads_to_gaps(&safe_gaps, ads.len(), &spacing, first_ideal);

    interleave_and_finalize(scored_posts, ads, &placements, result_size)
}"##

blender_item assignAdsToGaps r##"pub(crate) fn assign_ads_to_gaps(
    safe_gaps: &[usize],
    num_ads: usize,
    spacing: &AdSpacing,
    first_ideal: usize,
) -> Vec<usize> {
    let mut placements: Vec<usize> = Vec::new();
    let mut search_from: usize = 0;
    let mut prev_ideal = first_ideal;

    for _ in 0..num_ads {
        if search_from >= safe_gaps.len() {
            break;
        }

        let (ideal, min) = match placements.last() {
            None => (first_ideal, 1),
            Some(&last_actual) => {
                let ideal = prev_ideal + spacing.requested;
                let min = (prev_ideal + spacing.min).max(last_actual + DEFAULT_SPACING.min);
                (ideal, min)
            }
        };

        let gap = find_best_gap(&safe_gaps[search_from..], ideal, min);

        match gap {
            Some((offset, g)) => {
                placements.push(g);
                search_from += offset + 1;
                prev_ideal = ideal;
            }
            None => break,
        }
    }

    placements
}"##

blender_item findBestGap r##"pub(crate) fn find_best_gap(gaps: &[usize], ideal: usize, min: usize) -> Option<(usize, usize)> {
    let min_offset = gaps.partition_point(|&g| g < min);
    if min_offset >= gaps.len() {
        return None;
    }
    let candidates = &gaps[min_offset..];
    let ideal_pos = candidates.partition_point(|&g| g < ideal);

    let chosen = if ideal_pos >= candidates.len() {
        candidates.len() - 1
    } else if ideal_pos == 0 {
        0
    } else {
        let below = candidates[ideal_pos - 1];
        let above = candidates[ideal_pos];
        if ideal - below <= above - ideal {
            ideal_pos - 1
        } else {
            ideal_pos
        }
    };

    Some((min_offset + chosen, candidates[chosen]))
}"##

-- home-mixer/ads/multi_risk_blender.rs
blender_item multiRisk r##"    fn blend_inner_with_drops(
        &self,
        scored_posts: Vec<ScoredPost>,
        ads: Vec<AdIndexInfo>,
        drops: &mut Vec<DroppedAd>,
    ) -> Vec<FeedItem> {
        blend_with_drops(scored_posts, ads, MIN_POSTS_FOR_ADS, drops)
    }"##

blender_item multiRiskBlend r##"pub(crate) fn blend_with_drops(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
    drops: &mut Vec<DroppedAd>,
) -> Vec<FeedItem> {
    let n = scored_posts.len();

    if ads.is_empty() || n < min_posts {
        METRICS.emit_serving_limitation(if ads.is_empty() {
            "no_ads"
        } else {
            "too_few_posts"
        });
        drops.extend(
            ads.iter()
                .map(|ad| dropped_ad(ad, AdDropReason::TooFewPosts)),
        );
        return posts_to_feed_items(scored_posts);
    }

    let spacing = compute_spacing(&ads);
    let spacing_cap = n
        .saturating_sub(1)
        .checked_div(spacing.requested)
        .unwrap_or(0);

    let safe_count = scored_posts
        .iter()
        .filter(|p| !is_medium_risk(p) && !is_high_risk(p))
        .count();
    let medium_count = scored_posts.iter().filter(|p| is_medium_risk(p)).count();
    let max_safe_slots = safe_count / 2;
    let max_medium_slots = medium_count / 2;
    let num_ads = ads.len();
    let safe_budget = num_ads.min(spacing_cap).min(max_safe_slots);
    METRICS.emit_serving_limitation(serving_limitation(num_ads, spacing_cap, max_safe_slots));

    let any_bsr_high = ads.iter().any(is_bsr_high_ad);
    if safe_budget == 0 && !(any_bsr_high && max_medium_slots > 0 && spacing_cap > 0) {
        let reason = if spacing_cap == 0 {
            AdDropReason::SpacingCap
        } else {
            AdDropReason::NoEligibleNeighbours
        };
        drops.extend(ads.iter().map(|ad| dropped_ad(ad, reason)));
        return posts_to_feed_items(scored_posts);
    }

    let mut safe: Vec<ScoredPost> = Vec::new();
    let mut medium: Vec<ScoredPost> = Vec::new();
    let mut high: Vec<ScoredPost> = Vec::new();
    for post in scored_posts {
        if is_high_risk(&post) {
            high.push(post);
        } else if is_medium_risk(&post) {
            medium.push(post);
        } else {
            safe.push(post);
        }
    }

    let num_safe = safe.len();
    let group_size = num_safe.checked_div(safe_budget).unwrap_or(0);

    let mut safe_opts: Vec<Option<ScoredPost>> = safe.into_iter().map(Some).collect();
    let mut medium_opts: Vec<Option<ScoredPost>> = medium.into_iter().map(Some).collect();
    let mut triples: Vec<(AdIndexInfo, ScoredPost, ScoredPost)> = Vec::new();

    let mut slot_tokens: SlotTokens = None;
    let mut medium_slot_tokens: SlotTokens = None;

    let mut bsr_ok: u64 = 0;
    let mut rejections = SlotRejections::default();
    let mut slot_rejections = SlotRejections::default();

    let mut safe_group_idx = 0;
    let mut medium_pair_idx = 0;

    for ad in ads {
        if triples.len() >= spacing_cap {
            drops.push(dropped_ad(&ad, AdDropReason::SpacingCap));
            continue;
        }

        if is_bsr_high_ad(&ad) && medium_pair_idx < max_medium_slots {
            let start = medium_pair_idx * 2;
            let above_ref = medium_opts[start].as_ref();
            let below_ref = medium_opts[start + 1].as_ref();
            match handle_block(&ad, above_ref, below_ref)
                .or_else(|| keyword_block(&ad, above_ref, below_ref, &mut medium_slot_tokens))
            {
                None => {
                    let above = medium_opts[start].take().unwrap();
                    let below = medium_opts[start + 1].take().unwrap();
                    triples.push((ad, above, below));
                    medium_pair_idx += 1;
                    medium_slot_tokens = None;
                    slot_rejections = SlotRejections::default();
                    continue;
                }
                Some(block) if safe_group_idx >= safe_budget || group_size == 0 => {
                    rejections.count(&block.reason);
                    slot_rejections.count(&block.reason);
                    drops.push(adjacency_drop(&ad, block));
                    continue;
                }
                Some(_) => {}
            }
        }

        if safe_group_idx >= safe_budget || group_size == 0 {
            drops.push(dropped_ad(&ad, AdDropReason::NoEligibleNeighbours));
            continue;
        }
        let group_start = safe_group_idx * group_size;
        let above_ref = safe_opts[group_start].as_ref();
        let below_ref = safe_opts[group_start + 1].as_ref();

        let low_risk = low_risk_block(&ad, above_ref, below_ref);
        if is_bsr_low_ad(&ad) && low_risk.is_none() {
            bsr_ok += 1;
        }
        let block = low_risk
            .or_else(|| handle_block(&ad, above_ref, below_ref))
            .or_else(|| keyword_block(&ad, above_ref, below_ref, &mut slot_tokens));
        if let Some(block) = block {
            rejections.count(&block.reason);
            slot_rejections.count(&block.reason);
            drops.push(adjacency_drop(&ad, block));
            continue;
        }

        let above = safe_opts[group_start].take().unwrap();
        let below = safe_opts[group_start + 1].take().unwrap();
        triples.push((ad, above, below));
        safe_group_idx += 1;
        slot_tokens = None;
        slot_rejections = SlotRejections::default();
    }

    let placed_ads = triples.len();
    METRICS.emit_enforcement(
        rejections.bsr_low,
        bsr_ok,
        rejections.handle,
        rejections.keyword,
    );
    let offered_slots = num_ads
        .min(spacing_cap)
        .min(max_safe_slots.saturating_add(medium_pair_idx));
    METRICS.emit_slot_outcome(
        placed_ads as u64,
        offered_slots.saturating_sub(placed_ads) as u64,
        &slot_rejections,
    );

    if placed_ads == 0 {
        let mut all_posts: Vec<ScoredPost> = safe_opts.into_iter().flatten().collect();
        all_posts.extend(medium_opts.into_iter().flatten());
        all_posts.extend(high);
        all_posts.sort_by(|a, b| {
            b.score
                .partial_cmp(&a.score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        return posts_to_feed_items(all_posts);
    }

    let mut filler: Vec<ScoredPost> =
        Vec::with_capacity(num_safe + medium_count + high.len() - 2 * placed_ads);
    filler.extend(safe_opts.into_iter().flatten());
    filler.extend(medium_opts.into_iter().flatten());
    filler.extend(high);
    filler.sort_by(|a, b| {
        b.score
            .partial_cmp(&a.score)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let inter_ad_gaps = placed_ads;
    let filler_per_gap = filler.len() / inter_ad_gaps;
    let remainder = filler.len() % inter_ad_gaps;
    let mut filler_iter = filler.into_iter();

    let mut items: Vec<FeedItem> = Vec::with_capacity(n + placed_ads);

    for (i, (ad, above, below)) in triples.into_iter().enumerate() {
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(above)),
        });
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Ad(ad)),
        });
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(below)),
        });

        let count = filler_per_gap + if i >= inter_ad_gaps - remainder { 1 } else { 0 };
        for _ in 0..count {
            if let Some(post) = filler_iter.next() {
                items.push(FeedItem {
                    position: 0,
                    item: Some(feed_item::Item::Post(post)),
                });
            }
        }
    }

    truncate_recording_drops(&mut items, RESULT_SIZE, drops);
    for (i, item) in items.iter_mut().enumerate() {
        item.position = i as i32;
    }

    items
}"##

-- home-mixer/ads/time_gap_blender.rs
blender_item normalizedDwell r##"    pub(crate) fn normalized_dwell(&self, post: &ScoredPost) -> f64 {
        let t = self.t_sec;
        let lo = self.clamp_lo * t;
        let hi = self.clamp_hi * t;
        let raw = post
            .predicted_dwell_sec
            .filter(|d| d.is_finite() && *d > 0.0)
            .map(|d| d as f64)
            .unwrap_or(t);
        raw.clamp(lo, hi)
    }"##

blender_item needSec r##"    fn need_sec(&self, spacing: &AdSpacing) -> f64 {
        self.t_sec * spacing.requested as f64
    }"##

blender_item timeGap r##"    fn blend_inner(&self, scored_posts: Vec<ScoredPost>, ads: Vec<AdIndexInfo>) -> Vec<FeedItem> {
        blend_impl(scored_posts, ads, MIN_POSTS_FOR_ADS, self.config)
    }"##

blender_item timeGapBlend r##"pub(crate) fn blend_impl(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
    cfg: TimeGapConfig,
) -> Vec<FeedItem> {
    let n = scored_posts.len();

    if ads.is_empty() || n < min_posts {
        return posts_to_feed_items(scored_posts);
    }

    let spacing = compute_spacing(&ads);

    let safe_count = scored_posts.iter().filter(|p| !has_avoid(p)).count();
    let max_from_safe = safe_count / 2;
    let expected_from_spacing = n
        .saturating_sub(1)
        .checked_div(spacing.requested)
        .unwrap_or(0);
    let actual_ads = ads.len().min(expected_from_spacing).min(max_from_safe);

    if actual_ads == 0 {
        return posts_to_feed_items(scored_posts);
    }

    let mut safe: Vec<ScoredPost> = Vec::new();
    let mut unsafe_posts: Vec<ScoredPost> = Vec::new();
    for post in scored_posts {
        if has_avoid(&post) {
            unsafe_posts.push(post);
        } else {
            safe.push(post);
        }
    }

    let num_safe = safe.len();
    let group_size = num_safe / actual_ads;

    let mut safe_opts: Vec<Option<ScoredPost>> = safe.into_iter().map(Some).collect();
    let mut triples: Vec<(AdIndexInfo, ScoredPost, ScoredPost)> = Vec::new();

    let mut slot_tokens: Option<[Option<TokenSequence>; 2]> = None;

    let mut bsr_drop: u64 = 0;
    let mut bsr_ok: u64 = 0;
    let mut handle_drop: u64 = 0;
    let mut keyword_drop: u64 = 0;

    let mut group_idx = 0;

    for ad in ads {
        if group_idx >= actual_ads {
            break;
        }
        let group_start = group_idx * group_size;
        let above_ref = safe_opts[group_start].as_ref();
        let below_ref = safe_opts[group_start + 1].as_ref();

        if should_drop_bsr_low(&ad, above_ref, below_ref) {
            bsr_drop += 1;
            continue;
        }
        if is_bsr_low_ad(&ad) {
            bsr_ok += 1;
        }

        if should_drop_handle(&ad, above_ref, below_ref) {
            handle_drop += 1;
            continue;
        }

        if let Some(keywords) = tokenize_ad_keywords(&ad) {
            let tokens = slot_tokens.get_or_insert_with(|| {
                [above_ref, below_ref].map(|post| post.map(|p| tokenize_tweet_text(&p.tweet_text)))
            });
            let matches = |t: &Option<TokenSequence>| {
                t.as_ref()
                    .is_some_and(|t| tokens_match_any_keyword(t, &keywords))
            };
            if matches(&tokens[0]) || matches(&tokens[1]) {
                keyword_drop += 1;
                continue;
            }
        }

        let above = safe_opts[group_start].take().unwrap();
        let below = safe_opts[group_start + 1].take().unwrap();
        triples.push((ad, above, below));
        group_idx += 1;
        slot_tokens = None;
    }

    let placed_ads = triples.len();
    emit_enforcement_metrics(bsr_drop, bsr_ok, handle_drop, keyword_drop);

    if placed_ads == 0 {
        let mut all_posts: Vec<ScoredPost> = safe_opts.into_iter().flatten().collect();
        all_posts.extend(unsafe_posts);
        all_posts.sort_by(|a, b| {
            b.score
                .partial_cmp(&a.score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        return posts_to_feed_items(all_posts);
    }

    let mut filler: Vec<ScoredPost> =
        Vec::with_capacity(num_safe - 2 * placed_ads + unsafe_posts.len());
    filler.extend(safe_opts.into_iter().flatten());
    filler.extend(unsafe_posts);
    filler.sort_by(|a, b| {
        b.score
            .partial_cmp(&a.score)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let mut items: Vec<FeedItem> = Vec::with_capacity(n + placed_ads);
    assemble_time_gap(&mut items, triples, filler, &spacing, cfg);

    items.truncate(RESULT_SIZE);
    if matches!(items.last(), Some(item) if matches!(item.item, Some(feed_item::Item::Ad(_)))) {
        items.pop();
    }
    for (i, item) in items.iter_mut().enumerate() {
        item.position = i as i32;
    }

    items
}"##

blender_item pushPost r##"fn push_post(items: &mut Vec<FeedItem>, post: ScoredPost) {
    items.push(FeedItem {
        position: 0,
        item: Some(feed_item::Item::Post(post)),
    });
}"##

blender_item pushAd r##"fn push_ad(items: &mut Vec<FeedItem>, ad: AdIndexInfo) {
    items.push(FeedItem {
        position: 0,
        item: Some(feed_item::Item::Ad(ad)),
    });
}"##

blender_item assembleTimeGap r##"fn assemble_time_gap(
    items: &mut Vec<FeedItem>,
    triples: Vec<(AdIndexInfo, ScoredPost, ScoredPost)>,
    filler: Vec<ScoredPost>,
    spacing: &AdSpacing,
    cfg: TimeGapConfig,
) {
    let need = cfg.need_sec(spacing);
    let min_gap = cfg.min_organic_gap;
    let mut filler = filler.into_iter();
    let mut triples = triples.into_iter();

    let Some((ad, above, below)) = triples.next() else {
        for post in filler {
            push_post(items, post);
        }
        return;
    };
    let mut prev_below_dwell = cfg.normalized_dwell(&below);
    push_post(items, above);
    push_ad(items, ad);
    push_post(items, below);

    while let Some((ad, above, below)) = triples.next() {
        let mut organics_between = 1usize;
        let mut filler_need = need - prev_below_dwell - cfg.normalized_dwell(&above);
        while filler_need > 0.0 || (min_gap > 0 && organics_between + 1 < min_gap) {
            let Some(post) = filler.next() else {
                push_post(items, above);
                push_post(items, below);
                for (_dropped_ad, a, b) in triples {
                    push_post(items, a);
                    push_post(items, b);
                }
                for post in filler {
                    push_post(items, post);
                }
                return;
            };
            filler_need -= cfg.normalized_dwell(&post);
            organics_between += 1;
            push_post(items, post);
        }
        prev_below_dwell = cfg.normalized_dwell(&below);
        push_post(items, above);
        push_ad(items, ad);
        push_post(items, below);
    }

    for post in filler {
        push_post(items, post);
    }
}"##

end BlenderProof.Src
