# What an ad costs your post under `slot_spread`

[SlotSpread.lean](../SlotSpread.lean), [SlotProof/](../SlotProof), [checks/SlotSpread.py](../checks/SlotSpread.py)

`slot_spread` is the published value of the switch `AdsBlenderType`. It decides where ads go among the ranked posts. [BlenderPath](BlenderPath.md) runs X's text of it in Lean, proves what happens when there are no ads, and leaves open what happens when there are. This note answers that from the same text, for every page and every list of ads that meet [the assumptions](#what-is-assumed).

There are two claims, both at level `source`. They discharge no obligation. They are about `selection-blending-2` and `end-to-end-1` in `Inventory/areas.json`, which stay open. A second agent has reviewed them, and no person.

**All of it is about the list that the selector returns.** "In the list" does not mean on a screen. After the selector come the outer filters, the cut to 48 items, the reply and the app. A filter that is off in the published defaults (`AdAdjacentServedFilter`) can also move or take out ads there. So an ad that nobody sees can have cost a post.

## What it means for a creator

- **At this step, ads never cost more posts than there are ads.** On a page of up to 35 posts, `k` ads in the list push out exactly `n + k - 35` of `n` posts, or none if that is negative. (`lost_exactly`, `lost_at_most_ads`)
- **An ad that finds no place costs nothing.** If no ad is in the list, every post is there in its old order. (`loss_needs_an_ad`)
- **Only full pages lose posts.** If the posts and the ads in the list fit into 35 places, every post stays. (`room_for_all`)
- **There are at most nine ads, so at most nine posts are lost.** (`nine_ads_nine_posts` reaches this)
- **An ad can change the order.** At most four places per ad get another post, counting posts alone. One ad can move the first two posts down. (`places_changed`, `one_ad_moves_four`)
- **Which post is lost is not always the last.** It is the last one after the exchanges. `ad_costs_the_second_post` in BlenderPath loses the second in rank.
- **Between two ads there are at least three posts,** and an ad is neither the first nor the last item, counting posts and ads alone. (`feed_with_ads`)
- **No ad stands directly next to a post with the verdict `HighRisk`,** and next to `MediumRisk` only an ad with the risk level `BsrHigh`. The low-risk, account and keyword rules of the ad hold for both of its neighbours too. (`neighbours_allowed`, `never_beside_high_risk`)

| Posts on the page | Ads in the list | Posts lost |
| --- | --- | --- |
| 26 | 9 | 0 |
| 30 | 5 | 0 |
| 30 | 6 | 1 |
| 34 | 1 | 0 |
| 35 | 1 | 1 |
| 35 | 9 | 9 |
| any number | 0 | 0 |
| **36** | **1** | **2** |

**Where the rule ends.** With 36 posts or more, one ad in the list costs all posts over 35 and one more, since only then the list is cut to 35. So "no more posts than ads" is false there, and `thirty_six` is the counterexample. **For You has no such page.** All posts of this selector come from `ScoredPostsSource`, which runs `PhoenixCandidatePipeline`. Its `result_size` is 35, and its answer is handed over one to one. This was read in X's code. The check pins `result_size`. It is not part of the theorem.

## What the text does

1. It works out how many ads fit (`page_capacity`, `safe_slot_estimate`) and spreads that many slots over the page (`spread_slots`).
2. For each ad it looks for two posts that the ad may stand between, the nearest to the slot, or the nearest low-risk one if safe posts are short for later ads (`pick`), and swaps them in (`assign`). An ad without such posts is dropped and takes no slot.
3. If no ad has a place it returns the posts as they came. This is why such an ad costs nothing.
4. Otherwise it puts the ads in and cuts the list to 35 (`assemble`). Each slot is so far up that no placed ad is cut, so all that is cut are posts.

Step 2 only swaps, so no post is doubled or gone. Lean derives this from the swaps. It is not assumed: posts are counted as whole values with all their fields, and in `changed_texts` a text that copies a post in place of a swap loses post 1.

## What is proved

All of it is about `BlenderSelector` as a whole (`runSelector published`), so the ads blender is run by the selector with its real arguments. The six steps that put modules in come after it and are included.

| Theorem | What it says |
| --- | --- |
| `comes_back` | The run ends with a list that is `Blended`. No panic, and no gap in the evaluator |
| `feed_with_ads` | The same for any run: which posts stay, how many moved, the order and distance of ads, what is reported as left out |
| `posts_shown`, `lost_exactly`, `lost_at_most_ads`, `loss_needs_an_ad`, `room_for_all`, `longer_page` | The counts above |
| `places_changed` | At most `4k` places of the returned posts have another post than the page had there |
| `neighbours_allowed`, `never_beside_high_risk` | X's own `fit`, run from its text with the rules of the ad, answers `Compatible` for the post before it and for the post after it |
| `server_with_ads` | The same for the selector call in the model of the server |
| `published_load` | In any world: if `for_request` answers `UserAdLoad::default()`, nothing else is assumed of the load |
| `any_page`, `any_posts_and_ads`, `defaults_fit` | The assumptions can be met. In the small world of the examples they hold for any posts, ads, modules and frames, with the published defaults |
| `nine_ads_nine_posts`, `room_for_nine`, `one_ad_moves_four`, `thirty_six`, `no_place_no_loss`, `kept_apart` | Single pages, run by the kernel |
| `changed_texts`, `without_the_check` | Six texts with one change each that break the results |

**Two orders.** `Blended.posts` says that at most `4k` places differ in the order before the cut, without the ads. `places_changed` says it for the posts that are returned. Neither counts that an ad pushes each later post down by one item.

**Posts and ads alone.** Distances and neighbours leave out the modules that the selector puts in later: prompts, Who to Follow, the survey, the video carousel and frames. One of them can stand between an ad and its post.

## What is assumed

`Request` in [SlotProof/Run.lean](../SlotProof/Run.lean) has the full list.

1. **The setting is `slot_spread`** and the timeline is not for ads only.
2. **The user's ad load has no page tiers and `even_spread` is off.** `published_load` starts from the default load. [AdLoadPath](AdLoadPath.md) proves that `UserAdLoad::for_request` returns it when unset switches take their declared defaults. Other values of `spacing`, `first_slot`, the keep rate and `protect_first` are covered if the first two are below 2^62.
3. **The first four ads wish for places less than 2^31 apart.** `compute_spacing` subtracts two `i32`. Later ads may wish for any place. The check finds the edge: wishes of 0 and 2^31 - 1 run, and -1 and 2^31 - 1 panic, in a build with overflow checks. The release does not say how X builds it. In a build without them, tried once in the review, four of the five such pairs that were tried ran and kept the counts, but -2^31 and 2^31 - 1 still panicked, by a division by zero.
4. **There are fewer than 2^61 items.** Then no `usize` overflows.
5. **Answers from outside have values of their types** and are the same for the whole call: the brand-safety verdict and risk, `insert_position`, `impression_id`, the keyword index, the tokenizer, `unit_hash` and `frames::plan`.
6. **The items are of known kinds,** and the planned frames have slots below 2^63, as in `without_ads`.

## What is missing

- **`even_spread` and page tiers are not proved.** In 2,000 random pages with them, compiled Rust had the same properties. That is a test and no theorem.
- **Which of the allowed posts an ad gets is not stated.** So there is no theorem that it gets the nearest ones, nor that a post that moved had to move. The check has two changes to this choice, and the results do not notice them.
- **What the keyword index and the tokenizer answer** is taken as given. "Allowed" is what `fit` answers with them.
- **The log of dropped ads** is not stated. If two ads have the same `impression_id`, the report of what is left out can name the other one.
- **What comes after the selector.** `AdAdjacentServedFilter`, if enabled, and the cut to 48 items can take away more, and can change what stands next to an ad.
- **Rust itself.** The evaluator, the parser and the library methods are written by hand in `BlenderProof`. That they read Rust correctly is tested, not proved.
- **What X runs.** The release has defaults and no live settings. How many ads X sends, how often a page has 35 posts and which verdicts posts get is not known here.

## The check

`checks/SlotSpread.py` compiles X's `BlenderSelector` and compares.

| Kind of evidence | What was run |
| --- | --- |
| Text | X's texts, byte for byte. The six changed texts differ in one place each. The published defaults |
| Proof | No warnings, standard axioms only, each module of `SlotProof` replayed by `leanchecker` |
| The pages above | The same lists from compiled Rust with no switch set, also for the six changed texts |
| Properties in Rust | 6,000 random pages of 0 to 60 posts with 0 to 14 ads, and all 10,240 pages of 5 and 6 posts with four verdicts and two lists of ads. 1,657 of the random pages lose posts, and 203 have nine ads |
| The rule on neighbours | Written a second time in Python from the fields of the ad and the post, and held against all of these pages |
| Lean against Rust | 240 pages, item by item, with what is left out |
| Changes in X's rules | 21 single changes in Rust. Each breaks a property, the rarest on 58 pages. Eight of them break only the rule on neighbours. Two more are known to break none, see above |

The check sees what the selector returns. The order before the cut is not in that answer, so the first half of `Blended.posts` rests on the proof alone.

Rust reports what `for_request`, `frames::plan` and the switches answer, and Lean takes that as given. Prost types, the tokenizer and the counters are stand-ins from `checks/Delivery.py`, whose `ScoredPost` has 13 of the fields. The proof is about all fields.

## Attribution

One agent wrote the proofs, the check and this note. An independent review of BlenderPath had found the question and tested it on 3,000 pages.

A second agent reviewed them. It added the rule on neighbours to the proof and the check, `places_changed`, `published_load`, `any_page`, `kept_apart` and the sixth changed text. It found that the random pages never had an `sfa_score` below 1, so one of the rules was not tested, and mended that. It also corrected places where this note said "shown" for "returned by the selector". It is the author of these parts, and nobody else has reviewed them.

The text comes from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/ads/slot_spread_blender.rs), Apache-2.0. The parsed texts, the evaluator and the results without ads are those of `BlenderProof`. `server_with_ads` builds on `StageProof`, `WiringProof`, `PathProof`, `ServerProof` and `SharedTimeline`. The Rust side is that of `checks/BlenderPath.py` and `checks/Delivery.py`.
