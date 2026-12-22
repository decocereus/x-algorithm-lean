# One For You request, from the handler to the response

`RequestFlow.lean` joins four models that were separate: the request handlers and response in `Entry.lean`, the source gates in `Retrieval.lean`, the filter lists in `Filters.lean`, and scoring to late hydration in `FilterComposition.lean`. Its 48 theorems are about xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RequestFlow.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute.

**The definitions are written by hand from the Rust.** The theorems are about those definitions. They say nothing about what X runs in production, and they close no obligation in `Inventory/areas.json`.

## The path

`Entry.lean` takes the pipeline as an argument. `Connected` is that argument, built in the wired order:

| Step | Definition | From |
| --- | --- | --- |
| Request to query | `Entry.admit` | Entry |
| For You query hydrators | `outerQuery` | new |
| Inner query hydrators and the cache rule | `innerQuery`, `hasCached` | new |
| Ten source gates | `flags`, `enabled`, `retrieved` | Retrieval, new projection |
| Sixteen candidate hydrators | `hydrated`, `write` | Retrieval's runner, new writes |
| 22 filters | `survivors phoenixPre` | Filters |
| Scorers, top 50, late hydrators | `published` | FilterComposition |
| Five filters, 35 posts, the carousel | `innerPosts`, `carousel` | Filters |
| Response posts | `wire`, `Entry.toPost`, `scoredItems` | Entry, new projection |
| Feed sources and filters | `feedItems`, `Runs` | Filters, new projection |
| Blender | `Stages.blend` | [Proved for the For You model](FeedComposition.md) |
| 48 items, server frames, timeline | `Connected`, `Entry.Serves` | Entry |

Every remote answer is an arbitrary value in `Answers`, and each can be a failure.

## What is proved about a response

| Result | Theorem | Needs |
| --- | --- | --- |
| Every post and carousel video passed all the enabled filters before scoring. | `response_posts` | blender contract |
| If the profile arrives in time, no returned text matches a muted word. | `muted_words_stay_out` | a prefilter that skips no real match |
| If the **request** asks for in-network only, each post is by a followed account or came from the viewer's cache. This holds whatever the profile call does. | `request_flag_reaches_feed` | Thunder returns only followed authors |
| The same for a **stored opt-out**, if the profile arrives in time. | `opt_out_reaches_feed` | the same |
| The viewer's own posts and the request's seen IDs never appear. Nor do authors on the block and mute lists that loaded. | `never_returned` | blender contract |
| At most 35 posts, none repeated. Carousel videos are not counted. | `selected_ids`, `timeline_posts_passed` | blender contract |
| Every valid request gets a response. | `request_gets_feed` | no trace, or Jetfuel ends the trace call |

"In time" means under 200 ms. All rows need the blender contract. Muted words are matched against a post's own text, not the text of a post it quotes. A failed block or mute list removes nobody.

`thunder_follows_only` derives the Thunder condition from the Thunder model, for viewers who do not follow account 0.

## Examples

These run the whole path at published defaults, with made-up posts, no scores and a blender that changes nothing. Viewer 9 follows account 1, turned recommendations off and muted one word. They show that something can happen, not how often.

| Case | Returned | Theorem |
| --- | --- | --- |
| The profile arrives | the clean in-network post | `lost_profile_changes_feed` |
| The profile call hangs | also the muted post and an out-of-network post | `lost_profile_changes_feed` |
| It hangs, but the request asks for in-network only | also the muted post, but nothing out of network | `request_flag_survives_failure` |
| The request lists a served post, and served history loads without it | the served post | `served_history_replaces_request` |
| A supplied cache holds 500 posts by one unfollowed account. An in-network-only request cannot populate this exact cache under the modeled limits. | 35 of them, marked in-network | `cached_unfollowed_author` |
| The request names a pushed post | the pushed post | `pushed_post_ignores_opt_out` |

What the last three rest on in the source:

- **Served IDs.** On For You, served history replaces the IDs in the request when its call succeeds. The setting that turns it on defaults to true.
- **The cache.** With 500 or more stored posts, only the cache is read, and the hydrator that recomputes the in-network flag is skipped. The stored flag is used as it is. Entries are written with a 180 second lifetime, so this window is short. The key function receives the in-network flag but is not in the release. The model allows any entry.
- **The pushed post.** `PushToHomeSource` checks only that the request names a post. The 22 post filters never see it, so no in-network or muted-word result covers it.

## The unpublished default profile

A failed profile call gives `ViewerData::default()`, which is not in the release. `Entry.lean` assumes an empty one.

- **Depends on it:** the hung-call rows, as far as they lose a muted word or the stored opt-out.
- **Does not depend on it:** every result for a profile that arrives, and the in-network result for a request that sets the flag.
- `profile_decides` covers any default. The opt-out survives a failed call exactly when the default itself says `Some(false)`, or the request or feed sets the flag.

## Assumptions

- **The blender** may drop posts or carousels but must not duplicate, invent or edit them. This module takes that as a premise. [FeedComposition.lean](../FeedComposition.lean) proves it for the modeled For You selector in `blend_selects`.
- **Thunder** returns only followed authors, as above. This is used only for the in-network results.
- **Carousel ranking** adds no video. The source sorts a list.
- **The muted-word prefilter** skips no text that the matcher would flag. Both are outside the release.
- Rust's arithmetic, collections and async code mean what the Lean definitions say.

## How the models connect and what remains open

1. **Blender types.** [FeedComposition](FeedComposition.md) projects wire items into `Delivery` and back. It proves that the selected item sequence agrees. The earlier `Connected` model omits a position update after filtering. The joined model includes it. This changes position metadata in some examples but leaves the timeline unchanged.
2. **Services.** This module accepts arbitrary cache and history replies. [SideEffects](SideEffects.md) connects the writer and reader. With the carousel off, a usable in-network-only cache needs at least seven authors. A two-request example with ten authors still returns posts from a newly unfollowed author. The cache key and external storage behavior remain assumptions.
3. **Other feeds.** Following, Ranked Following, Scored Posts and Phoenix Scores are not connected. `Connected` is the For You pipeline, so read these results only for the four For You methods.
4. **Values no filter reads.** Response scores, screen names and similar fields are arbitrary (`Answers.dress`). Nothing ties the response score to the rank.
5. **Ads, prompts and other modules** are opaque items. Their gates, apart from the pushed post, are not modelled. A closed gate is the same as an empty reply.
6. **Time.** Only the profile, resurrection, card and trace calls have timing. Other calls just succeed or fail. Side effects are left out.
7. **Rust to Lean.** There is no proved translation.

## How it is tied to the source

- 37 files must match their SHA-256 digests.
- The order of sources, hydrators, feed sources and feed filters, and 13 switch defaults, are read from source and compared with Lean.
- The fields that each of the 16 hydrators assigns, and whether a used cache skips it, are compared with `write` and `skipsCached`.
- No Home Mixer code outside tests assigns the in-network flag, muted words, seen IDs, viewer ID or pushed ID after the query is built, except the Following handlers. This is a text search for direct assignments.
- X's own code for twelve source gates, the cache rule, the follow rule and the served-history update is compiled and run on 6,000 random queries beside the Lean definitions. This is testing, not proof. The query and switch types are stand-ins.
- The projections `wire`, `facts` and `feedQuery` were written from reading and are not run against Rust.
