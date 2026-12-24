# Which videos the carousel gets

`VideoCarouselFilter` offers a pool of posts to `select_videos`, which picks the videos of the carousel. [LateSelection](LateSelection.md) says what the filter does with the answer, and leaves the answer open. `CarouselSelection.lean` says what it is, for the published text of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/CarouselSelection.py UPSTREAM_ROOT          # needs Lean 4.37.1 and rustc
python3 -B checks/CarouselSelection.py --text UPSTREAM_ROOT   # only the texts, without Lean and Rust
```

**Status: the 21 theorems of the claims compile, and the comparison with Rust passes.** Both jobs of the sixth [run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51495700790) passed, on `d5e1f76cff80e16d31a1785c032fde000b19f0da`. The five runs before failed. In the last of them the comparison passed, and the kernel job stopped at the layout of one definition in `Examples.lean` ([fifth](https://github.com/decocereus/x-algorithm-lean/actions/runs/51490970104), [fourth](https://github.com/decocereus/x-algorithm-lean/actions/runs/51485934106), [third](https://github.com/decocereus/x-algorithm-lean/actions/runs/51480728839), [second](https://github.com/decocereus/x-algorithm-lean/actions/runs/51476922157), [first](https://github.com/decocereus/x-algorithm-lean/actions/runs/51471426345)). The proof files and comparison script match the tested snapshot. The accompanying notes and claim descriptions have since been clarified.

| What | In the sixth run |
| --- | --- |
| 209 modules: `CarouselSelection` and all that it imports | **Compiled, audited and replayed.** The axioms are `propext`, `Classical.choice` and `Quot.sound` |
| 32 claim files of these modules | Read, and their theorems exist. This job reads no upstream source, so it gives no coverage result |
| The 13 texts, 55 altered copies | Match upstream, and all refused |
| Ten of the eleven tests of `video_carousel.rs` | Passed in compiled Rust |
| 1,561 pools | **Compiled Rust, a rule written in Python and Lean on the parsed text pick the same.** 636 of them give a carousel, and 160 are emptied by duplicates, of each other or of the feed above |
| 28 edits, on 461 pools | Each changes what Rust picks, in 11 to 208 pools. Lean on the edited text follows, and the theorem about the text fails |
| 22 example calls and two filter runs | Compiled Rust gives what the theorems state |

The theorems are about the parsed text, with a meaning of Rust that is written by hand in Lean. For compiled Rust the evidence is these samples, with made-up posts and scores. The run is of this module and its imports, and not of the whole repository. The claims close no obligation. No person has reviewed the work. The proofs use no `sorry`, no `native_decide` and no new axiom.

## What it does

`select_videos` is an equation between the parsed function and `choose`, for every pool of posts with the declared fields, every feed above and all three switches. It takes the scores as given, and that the sort keeps its contract. `choose` is short enough to read (`CarouselSelectionProof/Model.lean`):

1. Start with eligible posts.
2. Sort them.
3. Go from the best down. Keep each video that is not too like the feed above or a video kept before. Stop at five.
4. If fewer than three are kept, return none.

| Question | Theorem | Answer |
| --- | --- | --- |
| Which posts qualify? | `eligible` | A post of the pool with a video, at most one media, no reply, a video-open prediction, and an aspect ratio below 1. A ratio that is missing, 1 or NaN is not enough. |
| In which order? | `sorted` | Higher carousel score first, then higher prediction, both by `total_cmp`. Ties keep the order of the pool. |
| How many? | `count` | **None, or three to five** |
| What do no two have in common? | `apart` | Media id, any hash, and by the switches original author, prefix of the semantic ids, and embeddings at or above the threshold |
| What is compared with the feed above? | `not_above` | **Only media ids and hashes.** Not authors, codes or embeddings |
| Why is one left out? | `left_out_for_a_reason` | Five are kept without it, or it clashes with the feed above and a first part of those kept. That the five rank before it is not stated. This counts videos before step 4. If fewer than three remain, the picker returns none |

The feed above is what the filter passes: the first 35 posts, or those before the place of the carousel if it takes from the feed.

## The three switches

- **Author** (`author_rule`). The author of a repost is the author of the reposted post.
- **Semantic ids** (`prefix_rule`). The first `n` codes are compared. A post with fewer than `n` is never like another. With `n = 0` nothing is compared.
- **Embeddings** (`embedding_rule`). They are compared if there is a threshold. **A post that quotes another is outside this rule**, both when it comes and for later ones. A similarity equal to the threshold is enough. The longer embedding is cut. One with norm 0 has similarity 0 to every other.

Media ids and hashes have no switch. A hash is a name that is compared for equality. Nothing is said about how it is made.

## A duplicate can empty the carousel

The minimum is asked after the comparison. So a pool of three good videos with one duplicate gives none (`below_minimum`). Upstream has a test of this for authors, `dedupe_below_the_minimum_drops_the_carousel`. The kernel runs the parsed text on made-up posts, with the author switch on (`duplicate_empties`):

| Three videos, and | Result |
| --- | --- |
| nothing in common | 1, 2, 3 |
| 2 has the author of 1 | none |
| 2 reposts the author of 1 | none |
| 2 has the media id of 1 | none |
| 2 has one of the two hashes of 1 | none |
| the media of 1 is in the feed above | none |

The two author examples depend on the author check. With it off, the picker returns all three videos (`author_switch`). A fourth, distinct video can also bring the count back to three (`next_fills`).

**A higher-scoring video can empty the carousel** (`better_video_empties`). The picker initially returns videos 2, 3 and 4. Now add video 1. It scores highest, shares video 2’s author and has video 3’s media ID. With the author check on, the picker takes 1 first, skips 2 and 3, then takes 4. Two fall short of the minimum, so it returns nothing. It never retries the original three.

The published defaults turn the author check on and the carousel itself off. The example supplies the scores. A higher carousel score tells us nothing about which video a viewer would prefer.

In the filter (`filter_example`), seven videos are in the feed and the carousel takes from it. It gets three, and four leave the feed. If the third has the author of the first, and the author switch is on, the carousel is empty and all seven stay.

**These posts are made up.** How often a real pool has so few videos or such duplicates is not known, and nothing here says that a user sees or misses anything.

## How it joins the late stage

`LateSelection` asks for `Picks`: `select_videos` answers every list of posts with posts, and does nothing else. There are two ways in.

- `filter_with_picker` puts the parsed `select_videos` into the parsed filter. It asks for the ten more fields only of the posts in the pool. It says what the filter returns and what it writes to the request. The check does not run this pair in Lean against Rust, except for the two made-up feeds of `filter_example`.
- `late_stage_picks` gives `Picks` itself, so the theorems of `LateSelection` about whole requests hold for this picker. `Picks` speaks of all lists, also of posts without the ten fields. There the picker, `Parts.guarded`, returns none. **Upstream has no such test.** Where the posts have the fields it is the parsed function, which the same theorem says.

`Filters.lean` has an older `selectVideos`, written by hand and compared with Rust on samples. It is not used here. No theorem joins the two.

## What is assumed

- **`CarouselScoring::score`** is a parameter: a number for each post, with no side effect. `rank` is parsed. How the number is made from the weights, the click model or the value model is not part of this, and neither is `from_query`. The Rust runs set two weights, for the prediction and for the weighted score. They have no click model, and the value model is off.
- **`f64::sqrt`** is a parameter, and nothing is assumed of it. So no theorem says that a similarity is a cosine, or is at most 1.
- **`slice::sort_by`** keeps its contract. The order needs `total_cmp` to be a total preorder, which is proved for binary64 (`binary64`).
- **An `f32`** is the `f64` with the same value. `f64::from` is exact, and the aspect ratio is only compared with 1.
- **A `HashSet`** is a list, and two slices are equal if their elements are. The texts only insert, extend and ask `contains`. This meaning, `flat_map` and `extend` are written by hand in `CarouselSelectionProof/Context.lean`, like the meaning of Rust in `Bridge`. They are compared with compiled Rust, and not proved against it.
- **The posts have the declared fields**, with any values. The type of `video_open_score` is in a crate that upstream does not publish. `unwrap_or(0.0)` says that it is an `Option<f64>`.

## The check

1. The 13 texts are the pinned ones: nine that are new here, three of `TopKProof` and one of `LateSelectionProof`. So are 18 other pieces of text: types of fields, `HashSet`, and the call in the filter. 55 altered copies are refused.
2. `video_carousel.rs`, `video_carousel_filter.rs` and the params are compiled unchanged. Ten of the eleven tests of `video_carousel.rs` run. The other is about the value model, which is a stand-in. The tests of `video_carousel_filter.rs` are run by `checks/LateSelection.py`, and not here.
3. 1,561 pools go through compiled `select_videos` and through a rule written in Python. The pools have ties, signed zeros, infinities, NaN of both signs, ratios next to 1, thresholds that are met exactly, and embeddings of other lengths. Each reason to leave a video out must occur.
4. The parsed text gives the same in Lean, on the bits of `f64`, with Lean's `Float.sqrt`.
5. The posts of `Examples.lean` are read from that file and must give in Rust what the theorems say: 22 calls of `select_videos` and two of the filter.
6. 28 edits must change what Rust does, on 461 of the pools. Lean must follow each on the edited text, and the theorem about the text must fail. Only an error counts as that. A warning does not.

**What Lean gets from Rust:** the bits of the carousel scores. Rust leaves the sign of a NaN from arithmetic open, and `total_cmp` sorts by it. **Which videos are picked, and their order, Lean works out from them.** So the comparison does not test how a score is made.

**What a broken theorem shows.** For `select_videos`, `take_distinct` and `cosine_similarity` it is the equation between the text and the tree that the proof is about, so any change of the text breaks it. That the behaviour is another one is what step 6 shows by running both. It shows this for these 28 edits, and not for every wrong edit.

## Not covered

- `is_enabled`, `CarouselScoring::score`, `from_query`, `excluded_safety_labels` and `top_videos_by_carousel_score`. For the last see [TopKSelection](TopKSelection.md).
- What the module that shows the carousel does with the videos.
- Whether hydrators fill these fields.
- Any live request. `EnableVideoCarousel` is off in the published defaults, and what X has switched on is not in the source.

## Files

| File | What |
| --- | --- |
| `Syntax`, `Source` | The parser, wider by slices of `f32` and one form of constant, and the texts |
| `Model` | `choose` |
| `Context` | Which function each call goes to, and the methods of sets |
| `Steps`, `Leaves`, `Take`, `Select` | The proof that the parsed text returns `choose` |
| `Facts` | What follows for the result |
| `Wired` | The filter around it, and `Picks` |
| `Examples` | Made-up posts |
