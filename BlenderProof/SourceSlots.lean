import BlenderProof.Syntax

/-!
Exact text from xai-org/x-algorithm 706805eb64838b32149655d53aad106794f71122, Apache-2.0. `checks/BlenderPath.py` compares it with
upstream byte for byte. Attributes in front of a function are left out.
-/
namespace BlenderProof.Src

-- home-mixer/ads/slot_spread_blender.rs
blender_item slotSpread r##"    fn blend_inner_with_drops(
        &self,
        scored_posts: Vec<ScoredPost>,
        ads: Vec<AdIndexInfo>,
        drops: &mut Vec<DroppedAd>,
    ) -> Vec<FeedItem> {
        blend_with_load(scored_posts, ads, MIN_POSTS_FOR_ADS, self.load, drops)
    }"##

blender_item blendWithLoad r##"pub(crate) fn blend_with_load(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
    load: UserAdLoad,
    drops: &mut Vec<DroppedAd>,
) -> Vec<FeedItem> {
    let first_drop = drops.len();
    let (items, offered) = blend(scored_posts, ads, min_posts, load, drops);
    METRICS.emit_page(offered, &items, &drops[first_drop..]);
    items
}"##

blender_item blend r##"fn blend(
    scored_posts: Vec<ScoredPost>,
    ads: Vec<AdIndexInfo>,
    min_posts: usize,
    load: UserAdLoad,
    drops: &mut Vec<DroppedAd>,
) -> (Vec<FeedItem>, usize) {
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
        return (posts_to_feed_items(scored_posts), 0);
    }

    let load = load.for_page(&scored_posts);
    let spacing = load
        .spacing
        .unwrap_or_else(|| compute_spacing(&ads).requested);
    let page_slots = page_capacity(spacing, n, RESULT_SIZE);
    let safe_slots = safe_slot_estimate(&scored_posts, &ads);
    METRICS.emit_serving_limitation(serving_limitation(ads.len(), page_slots, safe_slots));
    let capacity = page_slots.min(ads.len());
    let slot_count = capacity.min(safe_slots);
    if slot_count == 0 {
        let reason = if capacity == 0 {
            AdDropReason::SpacingCap
        } else {
            AdDropReason::NoEligibleNeighbours
        };
        drops.extend(ads.iter().map(|ad| dropped_ad(ad, reason)));
        return (posts_to_feed_items(scored_posts), 0);
    }

    let shown = n.min(RESULT_SIZE - slot_count);
    let slots = if load.even_spread {
        match load.kept_count(slot_count) {
            0 => Vec::new(),
            kept => spread_slots(kept, spacing, shown, load.first_slot),
        }
    } else {
        load.thin(spread_slots(slot_count, spacing, shown, load.first_slot))
    };
    let overflow = if slot_count >= capacity || slots.len() < slot_count {
        AdDropReason::SpacingCap
    } else {
        AdDropReason::NoEligibleNeighbours
    };
    let (organic, placed) = assign(&scored_posts, &ads, &slots, overflow, drops);
    if placed.is_empty() {
        return (posts_to_feed_items(scored_posts), slots.len());
    }

    let ad_before: Vec<(usize, usize)> = placed
        .iter()
        .enumerate()
        .map(|(k, &ad)| (slots[k] + 1, ad))
        .collect();
    (
        assemble(scored_posts, ads, &organic, &ad_before, RESULT_SIZE, drops),
        slots.len(),
    )
}"##

blender_item spreadSlots r##"fn spread_slots(slots: usize, spacing: usize, shown: usize, start: usize) -> Vec<usize> {
    if shown < start + 2 {
        return Vec::new();
    }
    let room = shown - start - 2;
    let slots = slots.min(room / MIN_REQUESTED_GAP + 1);
    let spacing = match slots {
        0 | 1 => spacing,
        _ => spacing.min(room / (slots - 1)).max(MIN_REQUESTED_GAP),
    };
    if slots == 0 {
        return Vec::new();
    }
    let surplus = room.saturating_sub((slots - 1) * spacing);
    let (per_gap, remainder) = (surplus / slots, surplus % slots);
    let mut above = Vec::with_capacity(slots);
    let mut index = start;
    for k in 0..slots {
        above.push(index);
        index += spacing + per_gap + usize::from(k >= slots - remainder);
    }
    above
}"##

blender_item assign r##"fn assign(
    posts: &[ScoredPost],
    ads: &[AdIndexInfo],
    slots: &[usize],
    overflow: AdDropReason,
    drops: &mut Vec<DroppedAd>,
) -> (Vec<usize>, Vec<usize>) {
    let n = posts.len();
    let mut checker = NeighbourChecker::new(posts);
    let rules: Vec<AdRules> = ads.iter().map(AdRules::new).collect();
    let mut sensitive_after = vec![0; rules.len() + 1];
    for j in (0..rules.len()).rev() {
        sensitive_after[j] = sensitive_after[j + 1] + usize::from(rules[j].sensitive);
    }
    let counts = ClassCounts::of(posts);
    let (mut safe_free, mut low_free) = (counts.safe, counts.low);
    let mut organic: Vec<usize> = (0..n).collect();
    let mut used = vec![false; n];
    let mut placed: Vec<usize> = Vec::new();

    for (j, rule) in rules.iter().enumerate() {
        if placed.len() >= slots.len() {
            drops.push(dropped_ad(rule.ad, overflow));
            continue;
        }
        if !rule.bsr_high && safe_free + low_free < 2 {
            drops.push(dropped_ad(rule.ad, AdDropReason::NoEligibleNeighbours));
            continue;
        }
        if rule.sensitive && safe_free < 2 {
            drops.push(low_risk_shortage_drop(rule.ad, &checker, &organic, &used));
            continue;
        }

        let above = slots[placed.len()];
        let below = above + 1;
        let slots_left = slots.len() - placed.len() - 1;
        let prefer_low = !rule.sensitive
            && low_free > 0
            && safe_free / 2 < slots_left.min(sensitive_after[j + 1]);
        let Some(first) = pick(
            &mut checker,
            rule,
            above,
            &organic,
            &used,
            &[below],
            prefer_low,
        ) else {
            drops.push(unpaired_drop(rule, &mut checker, &organic, &used));
            continue;
        };
        let Some(second) = pick(
            &mut checker,
            rule,
            below,
            &organic,
            &used,
            &[above, first],
            prefer_low,
        ) else {
            drops.push(unpaired_drop(rule, &mut checker, &organic, &used));
            continue;
        };

        organic.swap(above, first);
        organic.swap(below, second);
        used[above] = true;
        used[below] = true;
        for position in [above, below] {
            match checker.class(organic[position]) {
                PostClass::Safe => safe_free -= 1,
                PostClass::Low => low_free -= 1,
                PostClass::Medium | PostClass::High => {}
            }
        }
        placed.push(j);
    }
    (organic, placed)
}"##

blender_item pick r##"fn pick(
    checker: &mut NeighbourChecker,
    rule: &AdRules,
    index: usize,
    organic: &[usize],
    used: &[bool],
    exclude: &[usize],
    prefer_low: bool,
) -> Option<usize> {
    let passes: &[bool] = if prefer_low { &[true, false] } else { &[false] };
    passes.iter().find_map(|&low_only| {
        let mut usable = |position: usize| {
            !used[position]
                && !exclude.contains(&position)
                && (!low_only || checker.class(organic[position]) == PostClass::Low)
                && checker.compatible(rule, organic[position])
        };
        nearest(index, organic.len(), &mut usable)
    })
}"##

blender_item nearest r##"fn nearest(index: usize, len: usize, usable: &mut impl FnMut(usize) -> bool) -> Option<usize> {
    if usable(index) {
        return Some(index);
    }
    for distance in 1..len {
        let lower = index.checked_sub(distance);
        let upper = index + distance;
        if lower.is_none() && upper >= len {
            break;
        }
        if let Some(lower) = lower.filter(|&position| usable(position)) {
            return Some(lower);
        }
        if upper < len && usable(upper) {
            return Some(upper);
        }
    }
    None
}"##

blender_item unpairedDrop r##"fn unpaired_drop(
    rule: &AdRules,
    checker: &mut NeighbourChecker,
    organic: &[usize],
    used: &[bool],
) -> DroppedAd {
    let fits = organic
        .iter()
        .zip(used)
        .filter(|&(_, &taken)| !taken)
        .map(|(&post, _)| checker.fit(rule, post));
    unplaceable_drop(rule.ad, fits)
}"##

blender_item lowRiskShortageDrop r##"fn low_risk_shortage_drop(
    ad: &AdIndexInfo,
    checker: &NeighbourChecker,
    organic: &[usize],
    used: &[bool],
) -> DroppedAd {
    organic
        .iter()
        .zip(used)
        .find(|&(&post, &taken)| !taken && checker.class(post) == PostClass::Low)
        .map(|(&post, _)| {
            adjacency_drop(
                ad,
                Block {
                    tweet_id: checker.tweet_id(post),
                    reason: BlockReason::LowRiskNeighbour,
                },
            )
        })
        .unwrap_or_else(|| dropped_ad(ad, AdDropReason::NoEligibleNeighbours))
}"##

-- home-mixer/ads/user_load.rs
blender_item tier r##"    fn tier(&self, posts: &[ScoredPost]) -> Option<(usize, f64)> {
        let scores: Vec<f64> = posts
            .iter()
            .take(self.top_k)
            .map(|post| post.score as f64)
            .filter(|score| score.is_finite())
            .collect();
        if scores.is_empty() {
            return None;
        }
        let mean = scores.iter().sum::<f64>() / scores.len() as f64;
        let tier = if mean < self.low {
            0
        } else if mean < self.high {
            1
        } else {
            2
        };
        Some((tier, mean))
    }"##

blender_item forPage r##"    pub(crate) fn for_page(self, posts: &[ScoredPost]) -> Self {
        let Some((page, (tier, mean))) = self.page.and_then(|p| p.tier(posts).map(|t| (p, t)))
        else {
            return self;
        };
        let label = PAGE_TIERS[tier];
        record_request(label, "active");
        if let Some(receiver) = global_stats_receiver() {
            receiver.observe_vm(PAGE_SCORE_METRIC, &[("tier", label)], mean);
        }
        let spacing = Some(page.spacing[tier])
            .filter(|&s| s > 0)
            .map(|s| (s as usize).max(MIN_REQUESTED_GAP));
        Self {
            keep_rate: page.keep_pct[tier].clamp(MIN_KEEP_PCT, 100) as f64 / 100.0,
            spacing,
            state: Some(label),
            ..self
        }
    }"##

blender_item keptCount r##"    pub(crate) fn kept_count(&self, planned: usize) -> usize {
        let kept = if self.keep_rate >= 1.0 {
            planned
        } else {
            let expected = planned as f64 * self.keep_rate;
            let floor = expected.floor();
            let round_up = unit_hash(self.seed, u64::MAX) < expected - floor;
            let kept = (floor as usize + usize::from(round_up)).min(planned);
            if self.protect_first {
                kept.max(planned.min(1))
            } else {
                kept
            }
        };
        if let Some(state) = self.state {
            record_slots(state, kept, planned - kept);
        }
        kept
    }"##

blender_item thin r##"    pub(crate) fn thin(&self, slots: Vec<usize>) -> Vec<usize> {
        let planned = slots.len();
        let kept: Vec<usize> = if self.keep_rate >= 1.0 {
            slots
        } else {
            slots
                .into_iter()
                .enumerate()
                .filter(|&(k, _)| {
                    (self.protect_first && k == 0)
                        || unit_hash(self.seed, k as u64) < self.keep_rate
                })
                .map(|(_, slot)| slot)
                .collect()
        };
        if let Some(state) = self.state {
            record_slots(state, kept.len(), planned - kept.len());
        }
        kept
    }"##

blender_item minKeepPct r##"const MIN_KEEP_PCT: u64 = 50;"##

blender_item pageTiers r##"const PAGE_TIERS: [&str; 3] = ["page_low", "page_mid", "page_high"];"##

end BlenderProof.Src
