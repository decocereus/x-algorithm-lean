# The list with ads: 2026-12-18 and 2026-12-23

**The Rust comparison passed. The Lean proofs are still under review.** In [the first run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51521327468) the two compiled releases matched the expected results for 22 paired pages. The checks also passed on 6,000 random requests. Lean stopped in `World.lean` after 205 of 209 modules passed. The table below describes what the proofs are intended to establish. The comparison between Lean and Rust has yet to run.

[`ReleaseComparison/Ads`](../Ads/README.md) shows that three declared defaults change the ad load of some requests between two public releases of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm). This folder follows the change one step further, to the list that `BlenderSelector` returns with its published blender, `slot_spread`. The text of the selector and its blenders is the same in both releases.

## What it means for posts

An ad can push a post off a full page. With up to 35 posts and `k` ads in the list, `n` posts lose exactly `n + k - 35`, or none if that is negative. This rule is the same in both releases. The newer defaults change how many ads fit and where the first one stands. Which of the changes below applies depends on the viewer and the request, not on the author.

| Viewer (For You) | What changes in the list |
| --- | --- |
| Premium or Premium+ | Nothing, if the same posts and ads come in |
| State 1 to 5 without Premium, not a bottom request | At least five posts before the first ad, where one was enough. At most eight ads, where there could be nine. At least 27 posts stay from a full page |
| State 6 or 7 without Premium | The minimum gap is three posts. The request ID can cause a planned slot to be skipped. The number of posts can rise, fall or stay the same |
| State 0, no state, or states 1 to 5 on a bottom request | The sampled lists matched in both releases. There is no general proof for this row |

### What a creator can infer

- In the state 1 example, two fewer ads leave room for posts 27 and 28. When all the original posts already fit, removing ads cannot add any more of those posts.
- With one ad in the state 1 example, only the ad position changes. This example gives no guarantee about other viewer states.
- For viewers in the second row, at least five posts precede the first ad. The selector can reorder those posts to satisfy the rules for which posts may appear beside an ad.
- The viewer’s state and subscription determine which defaults apply. A place in the list does not guarantee a view. Later filters and the app can still change what appears.

## One page in both releases

35 posts with the verdict `Safe`, twelve ads that wish for the places 1, 4, 7 and so on, request ID 4. Posts, ads, viewer and ID are the same on both sides. All are made up.

| Request | 2026-12-18 | 2026-12-23 | Theorem |
| --- | --- | --- | --- |
| State 1 | 26 posts, 9 ads, the first after post 1 | 28 posts, 7 ads, the first after post 5. Posts 27 and 28 are added and none goes | `light_page`, `light_difference` |
| The same with Premium | 26 posts, 9 ads | the same list | `premium_page` |
| The same as a bottom request | 26 posts, 9 ads | the same list | `later_page` |
| State 1, one ad | 34 posts, ad after post 1 | 34 posts, ad after post 5 | `one_ad` |
| State 1, eight ads | 27 posts, 8 ads | 27 posts, 8 ads | `eight_ads` |
| State 1, 26 posts | 26 posts, 9 ads | 26 posts, 7 ads | `short_page` |
| State 6 | 26 posts, 9 ads | 28 posts, 7 ads | `heavy_fewer` |
| State 6, ads that wish for 1, 6, 11 and so on | 29 posts, 6 ads | 28 posts, 7 ads | `heavy_more` |
| State 6, those ads, request ID 15 | 29 posts, 6 ads | 26 posts, 9 ads | `heavy_most` |

So for state 6 the newer defaults have no single direction (`both_directions`).

## For every page

- `dec23_request`, `dec23_blended`, `dec23_lost`: what [`SlotSpread`](../../notes/SlotSpread.md) proves of a list with ads holds at the newer defaults, with the load that `for_request` gives there.
- `five_before`, `at_most_eight`, `most_stay`: the second row of the first table.
- `premium_same`, `other_kind_same`: equal lists for Premium viewers and for requests that are not for For You.
- `any_page`: any posts and any ads give such a list in both releases, in the made-up world of the examples. So the assumptions can be met.

`First.lean` has the reason for the five posts. It repeats seven proofs of `SlotProof` with one more fact, that no ad comes before the first slot.

## Limits

- Lean runs the published text in a handwritten evaluator. The comparison with compiled Rust checks examples. Agreement on those examples cannot establish that the evaluator always matches Rust.
- The newer release kept at least as many posts as the older one in the sampled requests for states 1 to 5. The proposed theorem `most_stay` gives a lower bound in the newer release alone.
- The examples use a Lean translation of `unit_hash`. Only the Rust test runs its published implementation.
- This comparison holds the incoming posts and their order fixed. It isolates three declared defaults. It does not measure changes in ranking, actual ad loads or reach. X’s live settings, viewer mix and available ads are unknown.
- The bounds cover the ads placed by this selector. Other modules and promoted content elsewhere are outside the comparison.
- The equal-list claims assume the three switches affect the selector only through `for_request`. The checker searches both releases for their names.
- The Rust harness supplies replacements for private dependencies and the query.

## Check it

```sh
python3 -B ReleaseComparison/Slots/check.py OLD_ROOT NEW_ROOT [--compiled DIR]
```

`OLD_ROOT` is a copy of [`706805e`](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) and `NEW_ROOT` one of [`7e15606`](https://github.com/xai-org/x-algorithm/tree/7e15606a396122627075f34345461fa9090c8ac2). The script needs `rustc`. It also swaps the three defaults between the releases, and edits single lines, to see that the lists change only where they should. With `--compiled` it compares the pages and 120 random requests with the text run in Lean.
