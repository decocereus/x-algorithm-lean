# X's blender inside a whole For You request

`RequestFlow.lean` follows one request to its response, but it assumes what the blender does to posts. `Delivery.lean` models X's blenders and module insertion, but on its own item types. `FeedComposition.lean` joins them. The assumption becomes a theorem, and results about ads, pushed posts and modules now hold for the response. Its 113 theorems are about xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/FeedComposition.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute.

**The definitions are written by hand from the Rust.** The theorems are about those definitions. They say nothing about what X runs in production, and they close no obligation in `Inventory/areas.json`.

## How the two models meet

| Step | Definition |
| --- | --- |
| Wire item to blender item | `view`, `postView`, `adView` |
| Blending and module insertion | `Delivery.forYouSelect`, unchanged |
| Blender item back to wire item | `pull`: the first unused input item with the wanted view |
| The `position` that each insertion writes | `place` |
| All of the above | `blend` |
| New positions from the served-post filter | `reposition` |
| Fetched items to the 48 selected | `select` |
| The pipeline as a relation, and as a function | `Composed`, `compose` |

Going back to wire items needs care, because the blender's items leave out payloads. Three theorems show that nothing goes wrong.

- `blend_bag`: the blender adds, repeats and edits no item of any kind. This holds for every blender in `Delivery.lean`.
- `blend_view`: item by item, the wire feed looks like the feed that `Delivery.lean` reasons about. Nothing is lost.
- `blend_only`: if no two input items look alike, this is the only such feed.

`blend_selects` is the contract that `RequestFlow.Stages` asks for. `compatible_agrees` shows that the blender and the served-post filter, which come from different models, agree on which posts an ad may touch.

## What is proved about a response

"Own items" are the items without the frames that the server adds.

| Part | Result | Theorem |
| --- | --- | --- |
| Total | At most 48 own items. With server frames at most 84 rows, or 49 if cards are attached to posts. | `response_counts` |
| Total | Every own item was fetched, and is shown no more often than it was fetched. | `response_fetched` |
| Organic | At most 35 posts, all distinct. | `response_counts` |
| Organic | Every post and carousel video passed the enabled filters. Muted words, own posts, seen posts, and blocked and muted authors stay out, as in `RequestFlow.lean`. | `response_posts`, `response_exclusions` |
| Organic | In-network-only requests and stored opt-outs hold, as in `RequestFlow.lean`. | `response_in_network` |
| Push | At most one. It is the post that the request named. No organic post is that post or a repost of it. | `response_counts`, `response_push` |
| Modules | At most one survey, one Who To Follow row **or** carousel, and eight catalog frames. | `response_counts` |
| Ads | No two ads touch, and X's neighbour test accepts each organic post beside an ad. | `response_ads_fit` |
| Ads | With the served-post filter on, no ad touches an organic post from the served list. | `response_avoids_served` |
| Ads | With the same-author filter on, no ad shares an account with an organic post in the response. | `response_author_ads` |
| Ads-only | Fetched ads and server frames, nothing else. Every fetched ad appears, up to 48. | `response_ads_only` |
| Timeline | At most 35 focal posts, all distinct, all passed. | `timeline_posts` |

`response_ads_fit` needs a blender that checks neighbours: `slot_spread` (the published default), `partition_organic_low_risk`, `multi_risk` or `time_gap`. It survives the served-post filter, the cut at 48 and the server's frames.

`request_gets_feed` shows that every valid request gets a response, unless a trace frame is due and that call never ends.

## Examples

Each runs a request through the filters, the default blender, module insertion, the served-post filter and the server's cards. Posts, ads and answers are made up.

| Case | Theorem |
| --- | --- |
| Posts, an ad, a push, a prompt, a pinned frame, Who To Follow, a survey and a heads card in one response. One ad is dropped because its author is shown. | `full_response` |
| The same with the card attached to its post | `attached_card` |
| The same in ads-only mode. The pushed post is gone too. | `ads_only_response` |
| A pushed post that is also a carousel video | `push_repeats_in_carousel` |
| The served-post filter moves a post next to an ad and renumbers the feed | `served_filter_response` |

## What does not connect

1. **Positions.** `RequestFlow.Connected` keeps the position that the blender wrote. X's served-post filter writes new ones when it moves or drops anything. `positions_do_not_connect` gives a real output that `Connected` excludes. `composed_connected` proves that positions are the only difference, and `timeline_connected` that a timeline is not affected. A client that reads `position` from the feed response can see it. That filter is off by default.
2. **A push can repeat.** The push filter looks at organic posts only, so the pushed post can also be a carousel video. "No repeats" therefore holds for organic posts, not for the whole response.
3. **Two blenders are outside `response_ads_fit`.** `safe_gap` ignores excluded handles and keywords. `least_movement` is modelled as any plan that meets its contract, so it can drop or place ads in ways that this file does not fix. The other results hold for both.
4. **Ads beside other rows.** X checks ads against organic posts only. Nothing here covers an ad beside a pushed post or a carousel.
5. **Ad spacing.** `Delivery.lean` proves a gap in posts between ads for the blender alone. Moves and drops by the served-post filter come later, so only the neighbour rule is carried to the response.

## Assumptions

- **Items that look alike** can trade places. This matters for two ads with the same facts and impression ID. Organic posts have distinct IDs.
- **Parameters.** Ad facts, the tokenizer, the numbers given to keywords, and the blender with its ad load are arguments (`Wiring`). Keywords need different numbers for the keyword rule to mean what X's does.
- **Numbers.** Scores become exact rationals. NaN becomes 0. That gives the right answer to `score >= 1.0` and could give a wrong order in a sort. The default blender does not sort by score.
- **Verdicts.** The filters' model has no "unspecified" verdict and reads it as safe. No filter tells them apart.
- **Fetched modules** are arbitrary. Their gates, apart from the pushed post, are not modelled. Ads and prompts have no limit of their own.
- Everything that `RequestFlow.lean` assumes, except the blender contract. In particular Thunder returns only followed authors, the muted-word prefilter skips no real match, and remote answers are arbitrary.
- Rust means what the Lean definitions say. There is no proved translation.

## How it is tied to the source

- 63 files must match their SHA-256 digests. The three fixed positions, two defaults and the six catalog routes are read from source.
- X's pipeline engine, both feed filters, `BlenderSelector` and the served-post filter are compiled and run on 4,000 random feeds. Lean's `select` returns the same items in the same order, with the same `position`, frame payload and IDs. Cases include repeated IDs, IDs above 2^63, unknown verdicts, infinite and NaN brand-safety scores, repeated modules and routes that only the server uses. Post scores are finite.
- 18 rules for positions, modules and filters are changed one at a time in X's code. The comparison notices each.
- This is testing, not proof. Protobuf types, the tokenizer and other external crates are the stand-ins from `checks/Delivery.py`. `least_movement` is not run here.
- The server's frames, the request handlers and the stages before blending are not run here. `checks/Entry.py` and `checks/RequestFlow.py` cover those.
