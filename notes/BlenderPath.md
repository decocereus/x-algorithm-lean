# How the For You feed is put together from posts, ads and modules

[BlenderPath.lean](../BlenderPath.lean), [BlenderProof/](../BlenderProof), [checks/BlenderPath.py](../checks/BlenderPath.py)

`BlenderSelector` gets ranked posts, ads, prompts and other items and makes one list of them. [Delivery](Delivery.md) and `FeedComposition` describe it with a model written by hand. Here Lean runs the published text itself: the selector, its six ads blenders and all they call in the release, 102 functions and constants from 15 files.

There are five claims, all at level `source`. **They discharge no obligation.** A second agent has reviewed them, and no person has. They are about `selection-blending-2` and `end-to-end-1` in `Inventory/areas.json`, which stay open.

## What it means for a creator

- **An ad or a module cannot change your post.** Whatever X sets, a feed that comes out of the selector has no new, copied or edited post. (`posts_conserved`, with [these limits](#what-is-proved))
- **When the selector receives no ads on an ordinary timeline, it keeps every post in the same relative order.** Modules can still change a post's position. This covers every blender setting under the input assumptions of `without_ads`. Ads-only requests are excluded.
- **An ad can cost you a place, or the place in the feed.** With the published setting, a post that no ad may stand next to can fall behind the next one. And the blender ends its list at 35 items with the ads counted, so an ad can push a post out of a full page. (`order_can_change`, `ad_costs_a_post`)
- **The post that is pushed out need not be the last.** It can be the second in rank. (`ad_costs_the_second_post`)
- **Modules push your post down but do not reorder posts.** (`insertions_keep_order`)
- **The number `position` in an item is not its place in the feed.** The blender writes it before the modules go in, and only the third outer filter, which is off in the release, writes it again. (`published_feed`)

The [outer pipeline](OuterFilters.md) runs two filters before the selector. Afterwards, it runs the ad-adjacency filter if enabled and keeps up to 48 items. The server can still add cards or a trace frame.

## One feed

Post 2 has the brand-safety verdict `HighRisk`. The ad wishes for the place after post 1.

| Place | `slot_spread`, published | `safe_gap` |
| --- | --- | --- |
| 0 | post 1 | post 1 |
| 1 | **ad** | **post 2** |
| 2 | **post 3** | post 3 |
| 3 | **post 2** | **ad** |
| 4 to 6 | posts 4, 5, 6 | posts 4, 5, 6 |

## A full page

`PhoenixCandidatePipeline` hands over 35 posts at most. Here is what one ad does to such a page, with every switch at its published default. The ad wishes for the place after post 1. Without the ad each page keeps posts 1 to 35 in order.

| Page | Feed with the ad | Lost |
| --- | --- | --- |
| 35 safe posts | 1, **ad**, 2 to 34 | post 35 |
| the same, but post 2 is `HighRisk` | 1, **ad**, 3, 2, 4 to 34 | post 35 |
| only posts 1 and 35 are safe, the others `MediumRisk` | 1, **ad**, 35, 3 to 34 | **post 2** |
| 35 posts, all `HighRisk` | 1 to 35, and no ad | none |
| 34 safe posts | 1, **ad**, 2 to 34 | none |

The kernel runs these from X's text, and the check gets the same feeds from compiled Rust. The verdicts are chosen for the example. How often such pages come up is not known here.

**What it takes to lose a post.** For ordinary timelines, `change_needs_ad` shows that losing a post at this stage requires an ad in the selector input. A separate [slot-spread proof](SlotSpread.md) gives the exact loss for pages of up to 35 posts under its stated assumptions. Under the alternative `safe_gap` setting, the selector can omit a post even if it returns no ad (`safe_gap_loses_for_nothing`).

**Four limits, one after the other.**

| Where | Most items | What it counts |
| --- | --- | --- |
| the end of `PhoenixCandidatePipeline` | 35 | posts |
| the ads blender, if it places ads | 35 | posts and ads |
| `BlenderSelector` | none | the modules go in after the blender, so `more_than_35` has 40 items |
| the end of `ForYouCandidatePipeline`, after the outer filters | 48 | everything |

A post that is out at the second limit does not come back. The response can have fewer items than the last one allows. Ranked Following ends at 38.

## Where the modules go

These steps run after the ads are in, [in this order](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/blender_selector.rs). In a feed that is too short an item goes to the end.

| Step | Goes before place | `position` it gets | Which one |
| --- | --- | --- | --- |
| Prompts | 0, in their order | 0 | all |
| Who to Follow | 5 | 6 | the first |
| Video carousel | `p - 1` | `p`, the switch `VideoCarouselPosition`, published as 6 | the last, and none if there is Who to Follow |
| Pushed post | 0, so above the prompts | 0 | the last |
| Frames | as `frames::plan` says | their place | all that are planned |
| Survey | 11 | 12 | the last |

`insertions` proves the places for any blended feed. The column *Which one* is partly proved (Who to Follow) and otherwise shown by examples (`one_of_each`, `published_feed`), since it is decided before that step. For requests without ads all of it is proved, in `without_ads`: there `partsOf` says which one is used.

## The settings

`AdsBlenderType` picks the ads blender. *Moved posts* says whether posts came out in another order in any of the 1,280 random requests of the comparison.

| Value | Moved posts | A NaN score |
| --- | --- | --- |
| `slot_spread`, published | yes | no panic seen |
| `partition_organic_low_risk`, also for any unknown value | yes | can panic |
| `multi_risk` | yes | can panic |
| `time_gap` | yes | can panic |
| `least_movement` | yes | no panic seen |
| `safe_gap` | none seen, not proved | no panic seen |

**The panic.** Three blenders sort posts with `partial_cmp(..).unwrap_or(Equal)`. If a score is NaN this is no order, and since Rust 1.81 `sort_by` may panic on that, which ends the request. The check makes it happen in compiled Rust. Whether a score can be NaN there is not known from this work.

What X runs with is not in the release.

## What is proved

| Theorem | For which runs |
| --- | --- |
| `without_ads`, `change_needs_ad`, `server_without_ads` | every request without ads, for any setting, any number of posts and any modules. The run comes back |
| `posts_conserved`, `posts_from_input` | every run that comes back: any setting, items, answers from outside, any amount of steps, even any other text |
| `no_copy_in_the_text` | all 102 texts: the list of places that copy a value or build a post |
| `insertions`, `insertions_keep_order` | the six calls of the text, for any blended feed |
| `selector_gives_no_new_post`, `text_fits` | any server whose selector is this text, and that every server can have it |
| `answered`, `blends_met` | `SharedTimeline.answered` without its assumption on the selector (not its part on encoding and layout), and servers that meet the rest |
| `published_feed`, `other_settings`, `ads_only`, `one_of_each`, `order_can_change`, the pages above | single requests, run by the kernel |
| `changed_posts`, `changed_insertions` | the same requests with a changed text |

**Why `posts_conserved` holds for any text.** The evaluator tracks ownership. Moving a post removes it from its previous location. Borrowing a post does not create another copy. Building a new post or editing a post field stops the run. The proof counts posts in memory at each step. In `changed_posts`, a modified program that creates a post fails to return a feed. Another modified program drops posts.

**What that says about Rust.** Less than it may seem. Rust has no such rule: `ScoredPost` is `Clone`, and a text could copy one or write to a field. Lean would then say `forged` or `stuck`, and the theorem would hold because no run comes back. Three things say that this does not happen here:

- `no_copy_in_the_text` lists every place in the texts that copies something or builds a post. It is the ads, lists of places in `least_movement`, and blank posts for a count. That none of these is a post of the feed is read off the types by a reader.
- `without_ads` proves that the run comes back if there is no ad.
- With ads, the kernel examples and the 1,280 compared requests come back with the feed of compiled Rust.

## What is assumed or missing

1. **Runs that come back.** This module proves termination without ads on ordinary timelines. [SlotSpread](SlotSpread.md) also proves it with ads under its input assumptions. The comparison checks other settings on finite examples.
2. **The insertions start from a given state.** `Has` says that the variables of `select` hold the modules, and that `blended` holds the feed. Without ads this is proved. With ads it is shown by examples and the comparison, so there is no theorem for all inputs that says where each module ends up in such a run.
3. **With ads**, [SlotSpread](SlotSpread.md) proves a bound on changes to post order and an exact count of omitted posts for its settings. There is no corresponding result here covering all six blenders.
4. **Outside of the text**, as any functions whose answers hold no post: arithmetic of `f32` and `f64`, `UserAdLoad::for_request`, `unit_hash`, the tokenizer and `KeywordIndex`, `frames::plan`, the switches, the generated types and all counters. They answer the same for the whole call. The log of dropped ads is not modelled.
5. **The link to the server.** `FromText` assumes that the runner's call of the selector is this text. It replaces the assumption on posts in `SharedTimeline.Passes`. The assumptions on sources stay. Those on the filters follow from [their texts](OuterFilters.md).
6. **Rust itself.** The evaluator and its library of vector, option and iterator methods are written by hand. Iterators run at once and not on demand, unsigned integers are unbounded with a panic at 2^64, and sorts are stable.
7. **Wished places far apart.** `compute_spacing` subtracts two `i32`. If the wishes of two ads are further apart than an `i32` can say, Rust panics if it was built with overflow checks. Without them it goes on with a wrong number. Lean does not follow such a run (`too_far_apart`), and the check makes compiled Rust panic. How X builds its server, and whether an ad server sends such a wish, is not in the release.
8. **The parser.** `BlenderProof.parseItem` is `Bridge.parseItem` with six more forms. It refuses what it does not know. The kernel runs it on each text. That its trees mean what Rust means is read, not proved.

Ranked Following uses the same selector. The theorems about the selector alone hold there as well. The ones about the server are for For You.

## The check

`checks/BlenderPath.py` compares each text with upstream byte for byte, and the tables that say which file a name belongs to. It notices one missing letter in any of the texts. Then it runs 1,280 random requests through X's compiled `BlenderSelector` and through the text in Lean, with real floats, for all six settings, an unknown one and the timeline for ads only. Compared are the order, each position, the fields of each post and what was not selected. 39 single changes in X's rules are all noticed, among them a changed score, a second copy and a lost post.

The pages above run with no switch set. Then 3,000 random pages of up to 35 posts run for each of the six settings, once with ads and once without. Without ads each keeps all posts in order.

Rust reports what `for_request`, `frames::plan` and the switches answer, and Lean takes that as given. Prost types, the tokenizer and the counters are stand-ins from `checks/Delivery.py`, whose `ScoredPost` has 13 of the fields. The Lean proof is about all fields. Requests have items in orders that For You's sources would not give, too.

## Attribution

The selector, its proofs and the comparison are the work of one agent. A second agent reviewed them and added `Partition`, `Closures`, `NoAds*`, `Reach` and `Copies`, the pages in the check and the limit on signed integers.

The texts in `BlenderProof/Source*.lean` are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122), Apache-2.0. The tokenizer and parser build on `Bridge`, the runner on `StageProof`, `WiringProof`, `PathProof` and `SharedTimeline` of this repository, and the comparison on `checks/Delivery.py`.
