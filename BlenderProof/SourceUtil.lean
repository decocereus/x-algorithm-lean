import BlenderProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/BlenderPath.py` compares it with
upstream byte for byte. Attributes in front of a function are left out.
-/
namespace BlenderProof.Src

-- home-mixer/ads/util.rs
blender_item hasAvoid r##"pub(crate) fn has_avoid(post: &ScoredPost) -> bool {
    matches!(
        post.brand_safety_verdict(),
        BrandSafetyVerdict::MediumRisk | BrandSafetyVerdict::HighRisk
    )
}"##

blender_item isHighRisk r##"pub(crate) fn is_high_risk(post: &ScoredPost) -> bool {
    post.brand_safety_verdict() == BrandSafetyVerdict::HighRisk
}"##

blender_item isMediumRisk r##"pub(crate) fn is_medium_risk(post: &ScoredPost) -> bool {
    post.brand_safety_verdict() == BrandSafetyVerdict::MediumRisk
}"##

blender_item findSafeGaps r##"pub(crate) fn find_safe_gaps(scored_posts: &[ScoredPost]) -> Vec<usize> {
    let n = scored_posts.len();
    let mut safe = Vec::new();
    for g in 1..n {
        if has_avoid(&scored_posts[g - 1]) {
            continue;
        }
        if g < n && has_avoid(&scored_posts[g]) {
            continue;
        }
        safe.push(g);
    }
    safe
}"##

blender_item computeSpacing r##"pub(crate) fn compute_spacing(ads: &[AdIndexInfo]) -> AdSpacing {
    if ads.len() < 2 {
        return DEFAULT_SPACING;
    }

    let mut positions: Vec<i32> = ads.iter().take(4).map(|a| a.insert_position).collect();
    positions.sort_unstable();

    let min_diff = positions
        .windows(2)
        .map(|w| (w[1] - w[0]) as usize)
        .filter(|&d| d > 0)
        .min();

    match min_diff {
        Some(requested) if requested >= MIN_REQUESTED_GAP => AdSpacing {
            requested,
            min: requested.div_ceil(2),
        },
        _ => DEFAULT_SPACING,
    }
}"##

blender_item isBsrLowAd r##"pub(crate) fn is_bsr_low_ad(ad: &AdIndexInfo) -> bool {
    let risk = ad
        .ad_adjacency_control
        .as_ref()
        .map(|c| c.brand_safety_risk())
        .unwrap_or(BrandSafetyRiskLevel::BsrUnknown);
    matches!(
        risk,
        BrandSafetyRiskLevel::BsrLow | BrandSafetyRiskLevel::BsrIas
    )
}"##

blender_item isBsrHighAd r##"pub(crate) fn is_bsr_high_ad(ad: &AdIndexInfo) -> bool {
    ad.ad_adjacency_control
        .as_ref()
        .map(|c| c.brand_safety_risk())
        .unwrap_or(BrandSafetyRiskLevel::BsrUnknown)
        == BrandSafetyRiskLevel::BsrHigh
}"##

blender_item isBsrIasAd r##"fn is_bsr_ias_ad(ad: &AdIndexInfo) -> bool {
    ad.ad_adjacency_control
        .as_ref()
        .map(|c| c.brand_safety_risk())
        .unwrap_or(BrandSafetyRiskLevel::BsrUnknown)
        == BrandSafetyRiskLevel::BsrIas
}"##

blender_item lowRiskBlock r##"pub(crate) fn low_risk_block(
    ad: &AdIndexInfo,
    above: Option<&ScoredPost>,
    below: Option<&ScoredPost>,
) -> Option<Block> {
    if !is_bsr_low_ad(ad) {
        return None;
    }
    let needs_sfa_score = is_bsr_ias_ad(ad);
    [above, below]
        .into_iter()
        .flatten()
        .find(|p| {
            p.brand_safety_verdict() == BrandSafetyVerdict::LowRisk
                || (needs_sfa_score && !p.sfa_score.is_none_or(|score| score >= 1.0))
        })
        .map(|post| Block {
            tweet_id: post.tweet_id,
            reason: BlockReason::LowRiskNeighbour,
        })
}"##

blender_item handleBlock r##"pub(crate) fn handle_block(
    ad: &AdIndexInfo,
    above: Option<&ScoredPost>,
    below: Option<&ScoredPost>,
) -> Option<Block> {
    let handles = match ad.ad_adjacency_control.as_ref() {
        Some(ctrl) if !ctrl.handles.is_empty() => &ctrl.handles,
        _ => return None,
    };
    [above, below].into_iter().flatten().find_map(|post| {
        [post.author_id, post.retweeted_user_id, post.quoted_user_id]
            .iter()
            .chain(&post.ancestor_users)
            .find(|&&id| id != 0 && handles.contains(&(id as i64)))
            .map(|&id| Block {
                tweet_id: post.tweet_id,
                reason: BlockReason::ExcludedHandle(id),
            })
    })
}"##

blender_item keywordBlock r##"pub(crate) fn keyword_block(
    ad: &AdIndexInfo,
    above: Option<&ScoredPost>,
    below: Option<&ScoredPost>,
    slot_tokens: &mut SlotTokens,
) -> Option<Block> {
    let keywords = ad_keywords(ad)?;
    let tokens = slot_tokens.get_or_insert_with(|| {
        [above, below].map(|post| post.map(|p| tokenize_tweet_text(&p.tweet_text)))
    });
    [above, below]
        .into_iter()
        .zip(tokens.iter())
        .find_map(|(post, tokens)| {
            let (post, tokens) = (post?, tokens.as_ref()?);
            keywords
                .iter()
                .find(|(_, keyword)| tokens.contains_keyword_sequence(keyword))
                .map(|&(keyword, _)| Block {
                    tweet_id: post.tweet_id,
                    reason: BlockReason::ExcludedKeyword(keyword.to_string()),
                })
        })
}"##

blender_item shouldDropBsrLow r##"pub(crate) fn should_drop_bsr_low(
    ad: &AdIndexInfo,
    above: Option<&ScoredPost>,
    below: Option<&ScoredPost>,
) -> bool {
    low_risk_block(ad, above, below).is_some()
}"##

blender_item shouldDropHandle r##"pub(crate) fn should_drop_handle(
    ad: &AdIndexInfo,
    above: Option<&ScoredPost>,
    below: Option<&ScoredPost>,
) -> bool {
    handle_block(ad, above, below).is_some()
}"##

blender_item postsToFeedItems r##"pub(crate) fn posts_to_feed_items(scored_posts: Vec<ScoredPost>) -> Vec<FeedItem> {
    scored_posts
        .into_iter()
        .enumerate()
        .map(|(i, post)| FeedItem {
            position: i as i32,
            item: Some(feed_item::Item::Post(post)),
        })
        .collect()
}"##

blender_item interleaveAndFinalize r##"pub(crate) fn interleave_and_finalize(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    placements: &[usize],
    result_size: usize,
) -> Vec<FeedItem> {
    let n = scored_posts.len();
    let mut items: Vec<FeedItem> = Vec::with_capacity(n + placements.len());
    let mut ads_iter = ads.into_iter();
    let mut pi = 0;

    for (i, post) in scored_posts.into_iter().enumerate() {
        if pi < placements.len() && placements[pi] == i {
            items.push(FeedItem {
                position: 0,
                item: Some(feed_item::Item::Ad(ads_iter.next().unwrap())),
            });
            pi += 1;
        }
        items.push(FeedItem {
            position: 0,
            item: Some(feed_item::Item::Post(post)),
        });
    }

    items.truncate(result_size);
    if matches!(items.last(), Some(item) if matches!(item.item, Some(feed_item::Item::Ad(_)))) {
        items.pop();
    }

    for (i, item) in items.iter_mut().enumerate() {
        item.position = i as i32;
    }

    items
}"##

-- home-mixer/ads/util.rs
blender_item minPostsForAds r##"pub(crate) const MIN_POSTS_FOR_ADS: usize = 5;"##

blender_item minRequestedGap r##"pub(crate) const MIN_REQUESTED_GAP: usize = 3;"##

blender_item defaultSpacing r##"pub(crate) const DEFAULT_SPACING: AdSpacing = AdSpacing {
    requested: 3,
    min: 2,
};"##

-- home-mixer/ads/drops.rs
blender_item truncateRecordingDrops r##"pub(crate) fn truncate_recording_drops(
    items: &mut Vec<FeedItem>,
    len: usize,
    drops: &mut Vec<DroppedAd>,
) {
    let mut removed: Vec<FeedItem> = items.split_off(len.min(items.len()));
    if matches!(items.last(), Some(item) if matches!(item.item, Some(feed_item::Item::Ad(_)))) {
        removed.extend(items.pop());
    }
    drops.extend(removed.iter().filter_map(|item| match &item.item {
        Some(feed_item::Item::Ad(ad)) => Some(dropped_ad(ad, AdDropReason::Truncated)),
        _ => None,
    }));
}"##

-- home-mixer/ads/neighbours.rs
blender_item newRules r##"    pub(crate) fn new(ad: &'a AdIndexInfo) -> Self {
        Self {
            ad,
            sensitive: is_bsr_low_ad(ad),
            bsr_high: is_bsr_high_ad(ad),
            keywords: OnceCell::new(),
        }
    }"##

blender_item newChecker r##"    pub(crate) fn new(posts: &'a [ScoredPost]) -> Self {
        Self {
            posts,
            tokens: posts.iter().map(|_| None).collect(),
        }
    }"##

blender_item fit r##"    pub(crate) fn fit(&mut self, rules: &AdRules, post: usize) -> Fit {
        let candidate = &self.posts[post];
        if is_high_risk(candidate) || (is_medium_risk(candidate) && !rules.bsr_high) {
            return Fit::Risk;
        }
        if let Some(block) = low_risk_block(rules.ad, Some(candidate), None)
            .or_else(|| handle_block(rules.ad, Some(candidate), None))
        {
            return Fit::Blocked(block);
        }
        let Some(keywords) = rules.keywords() else {
            return Fit::Compatible;
        };
        let tokens =
            self.tokens[post].get_or_insert_with(|| tokenize_tweet_text(&candidate.tweet_text));
        match keywords.first_match(tokens) {
            Some(keyword) => Fit::Blocked(Block {
                tweet_id: candidate.tweet_id,
                reason: BlockReason::ExcludedKeyword(keyword.to_string()),
            }),
            None => Fit::Compatible,
        }
    }"##

blender_item compatible r##"    pub(crate) fn compatible(&mut self, rules: &AdRules, post: usize) -> bool {
        matches!(self.fit(rules, post), Fit::Compatible)
    }"##

blender_item classOf r##"    pub(crate) fn class(&self, post: usize) -> PostClass {
        PostClass::of(&self.posts[post])
    }"##

blender_item tweetId r##"    pub(crate) fn tweet_id(&self, post: usize) -> u64 {
        self.posts[post].tweet_id
    }"##

blender_item postClass r##"    pub(crate) fn of(post: &ScoredPost) -> Self {
        match post.brand_safety_verdict() {
            BrandSafetyVerdict::HighRisk => Self::High,
            BrandSafetyVerdict::MediumRisk => Self::Medium,
            BrandSafetyVerdict::LowRisk => Self::Low,
            _ => Self::Safe,
        }
    }"##

blender_item classCounts r##"    pub(crate) fn of(posts: &[ScoredPost]) -> Self {
        let mut counts = Self::default();
        for post in posts {
            match PostClass::of(post) {
                PostClass::Safe => counts.safe += 1,
                PostClass::Low => counts.low += 1,
                PostClass::Medium => counts.medium += 1,
                PostClass::High => {}
            }
        }
        counts
    }"##

blender_item assemble r##"pub(crate) fn assemble(
    posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    order: &[usize],
    ad_before: &[(usize, usize)],
    result_size: usize,
    drops: &mut Vec<DroppedAd>,
) -> Vec<FeedItem> {
    let mut posts: Vec<Option<ScoredPost>> = posts.into_iter().map(Some).collect();
    let mut ads: Vec<Option<AdIndexInfo>> = ads.into_iter().map(Some).collect();
    let mut ad_at: Vec<Option<usize>> = vec![None; order.len()];
    for &(index, ad) in ad_before {
        match ad_at.get_mut(index) {
            Some(slot) => *slot = Some(ad),
            None => {
                if let Some(cut) = ads[ad].take() {
                    drops.push(dropped_ad(&cut, AdDropReason::Truncated));
                }
            }
        }
    }
    let mut items: Vec<FeedItem> = Vec::with_capacity(order.len() + ad_before.len());
    for (index, &post) in order.iter().enumerate() {
        if let Some(ad) = ad_at[index].and_then(|ad| ads[ad].take()) {
            items.push(FeedItem {
                position: 0,
                item: Some(feed_item::Item::Ad(ad)),
            });
        }
        if let Some(post) = posts[post].take() {
            items.push(FeedItem {
                position: 0,
                item: Some(feed_item::Item::Post(post)),
            });
        }
    }
    truncate_recording_drops(&mut items, result_size, drops);
    for (i, item) in items.iter_mut().enumerate() {
        item.position = i as i32;
    }
    items
}"##

blender_item pageCapacity r##"pub(crate) fn page_capacity(spacing: usize, posts: usize, result_size: usize) -> usize {
    if posts < 2 || result_size < 3 || spacing == 0 {
        return 0;
    }
    ((posts - 2) / spacing + 1).min((result_size - 2 + spacing) / (spacing + 1))
}"##

blender_item unplaceableDrop r##"pub(crate) fn unplaceable_drop(ad: &AdIndexInfo, fits: impl IntoIterator<Item = Fit>) -> DroppedAd {
    let mut eligible = 0;
    let mut first: [Option<Block>; 3] = [None, None, None];
    for fit in fits {
        match fit {
            Fit::Risk => continue,
            Fit::Compatible => {}
            Fit::Blocked(block) => {
                let rank = match block.reason {
                    BlockReason::LowRiskNeighbour => 0,
                    BlockReason::ExcludedHandle(_) => 1,
                    BlockReason::ExcludedKeyword(_) => 2,
                };
                first[rank].get_or_insert(block);
            }
        }
        eligible += 1;
    }
    match first.into_iter().flatten().next() {
        Some(block) if eligible >= 2 => adjacency_drop(ad, block),
        _ => dropped_ad(ad, AdDropReason::NoEligibleNeighbours),
    }
}"##

blender_item safeSlotEstimate r##"pub(crate) fn safe_slot_estimate(posts: &[ScoredPost], ads: &[AdIndexInfo]) -> usize {
    let counts = ClassCounts::of(posts);
    let normal_ads = ads.iter().filter(|ad| !is_bsr_low_ad(ad)).count();
    let high_ads = ads.iter().filter(|ad| is_bsr_high_ad(ad)).count();
    ((counts.safe + counts.low) / 2).min(counts.safe / 2 + normal_ads)
        + high_ads.min(counts.medium / 2)
}"##

end BlenderProof.Src
