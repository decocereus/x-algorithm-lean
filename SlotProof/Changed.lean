import SlotProof.Requests

/-!
Changed texts of the slot-spread blender, for which the results fail. They are not upstream's: each is the published text with the one change that its comment names.
`checks/SlotSpread.py` makes the same changes in X's Rust.
-/
namespace SlotProof.Changed
open Bridge (Rs)
open BlenderProof (Texts published)

-- The list is cut one place earlier.
blender_item cutEarly r##"fn blend(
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
        assemble(scored_posts, ads, &organic, &ad_before, RESULT_SIZE - 1, drops),
        slots.len(),
    )
}"##

-- The list is also cut if no ad was placed.
blender_item cutAlways r##"fn blend(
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
    if placed.len() > RESULT_SIZE {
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

-- An ad goes in front of the upper post of its slot.
blender_item adFirst r##"fn blend(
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
        .map(|(k, &ad)| (slots[k], ad))
        .collect();
    (
        assemble(scored_posts, ads, &organic, &ad_before, RESULT_SIZE, drops),
        slots.len(),
    )
}"##

-- The slots are two places apart.
blender_item tight r##"fn spread_slots(slots: usize, spacing: usize, shown: usize, start: usize) -> Vec<usize> {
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
        index += 2;
    }
    above
}"##

-- A post is written over another one, not exchanged with it.
blender_item copied r##"fn assign(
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

        organic[above] = organic[first];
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

-- The lower post may be the one that was just picked as the upper post.
blender_item twice r##"fn pick(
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
                && true
                && (!low_only || checker.class(organic[position]) == PostClass::Low)
                && checker.compatible(rule, organic[position])
        };
        nearest(index, organic.len(), &mut usable)
    })
}"##

/-- `published` with one function of the slot-spread blender changed. -/
def with_ (name : String) (text : Rs) : Texts := { published with function := fun file f => if f = name ∧ file = "slot_spread" then some ("slot_spread", text) else published.function file f }
end SlotProof.Changed
