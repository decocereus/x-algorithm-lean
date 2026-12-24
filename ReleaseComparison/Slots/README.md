# The list with ads: 2026-12-18 and 2026-12-23

**Status: draft. Nothing in this folder has been compiled or run yet.** The statements below are what the files claim, and count as checked only after a run that this page links to.

[`ReleaseComparison/Ads`](../Ads/README.md) shows that three declared defaults change the ad load of some requests between two public releases of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm). This folder follows the change one step further, to the list that `BlenderSelector` returns with its published blender, `slot_spread`. The text of the selector and its blenders is the same in both releases.

## What it means for posts

An ad can push a post off a full page. With up to 35 posts and `k` ads in the list, `n` posts lose exactly `n + k - 35`, or none if that is negative. This rule is the same in both releases. The newer defaults change how many ads fit and where the first one stands. That depends on who looks, not on who wrote the post.

| Viewer (For You) | What changes in the list |
| --- | --- |
| Premium or Premium+ | Nothing, if the same posts and ads come in |
| State 1 to 5 without Premium, not a bottom request | At least five posts before the first ad, where one was enough. At most eight ads, where there could be nine. At least 27 posts stay from a full page |
| State 6 or 7 without Premium | Places three posts apart, and a hash of the request ID drops some. More posts or fewer, depending on the ads and the request |
| State 0, no state, or states 1 to 5 on a bottom request | Nothing, if the same posts and ads come in |

For somebody who posts:

- **The posts that can come back are those at the end of the page**, 27 and 28 of 35 in the example. There is no gain if one ad is offered, or if posts and ads fit into 35 places together.
- **The first five posts now come before any ad** for the viewers in the second row. They can still change order among themselves and with others, if an ad needs a neighbour that X's rules allow.
- **There is nothing here to act on for a single post.** The viewer's state and subscription decide, and the author sees neither.
- A place in this list is not a view. Later filters and the app can take away more.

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

## What is proved and what is tested

- **Proved, under the assumptions of the theorems:** statements about the published Rust text, run by an evaluator that is written by hand. That evaluator is tested and not proved to match Rust.
- **Tested:** `check.py` compiles the selector of each release and compares the lists on the pages above and on random requests. These are samples. Their counts say nothing of real feeds.
- In the examples the hash `unit_hash` is written again in Lean. Its Rust text is run only in the compiled program.

## What this does not say

- **Not what X runs.** The defaults are those declared in the release. Values set by rule or experiment are not published.
- **Not what people see.** Unknown are the state of a viewer, how many viewers have each state, which ads are offered, and where these wish to stand. That the same ads would come in for a Premium viewer is part of the comparison and not known of X.
- Not how the ranking changed. The posts and their order are the same on both sides here. The newer release changes other code too.
- The list of the selector goes through more filters and cuts before a screen shows it.
- `at_most_eight` and `five_before` are about the ads of the ad blender in this list, and not about other modules or promoted content elsewhere.
- For equal lists it is assumed that the three switches reach the selector only through `for_request`. `check.py` looks for their names in both sources.
- The Rust is built with stand-ins for X's private crates and for the query.

## Check it

```sh
python3 -B ReleaseComparison/Slots/check.py OLD_ROOT NEW_ROOT [--compiled DIR]
```

`OLD_ROOT` is a copy of [`706805e`](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) and `NEW_ROOT` one of [`7e15606`](https://github.com/xai-org/x-algorithm/tree/7e15606a396122627075f34345461fa9090c8ac2). The script needs `rustc`. It also swaps the three defaults between the releases, and edits single lines, to see that the lists change only where they should. With `--compiled` it compares the pages and 120 random requests with the text run in Lean.
