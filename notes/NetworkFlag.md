# The flag `in_network_only`, from the request to the retrieval sources

An X account can opt out of recommendations. For the For You feed that setting ends up in one Boolean of the query, `in_network_only`. [HandlerQueries](HandlerQueries.md) says when the query of the first pipeline has it. `NetworkFlag.lean` and `NetworkProof/` carry it on: through both query stages of For You, the clone, both query stages of Phoenix, to the ten sources that read it. Everything targets xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/NetworkFlag.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes one to two minutes. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: reviewed by an independent sub-agent. Two claims at level `source`, the one about the cache at level `model`. No obligation is discharged.** They belong to query-hydration-1 and end-to-end-1, and both stay open. The reviewer corrected some statements and added theorems, listed [below](#the-review). Nobody else has reviewed those.

## Four things that are not the same

| | What it is | Where it is settled |
| --- | --- | --- |
| The stored preference | What the account chose | Outside the release |
| The profile in use | The answer of the profile service, or `ViewerData::default()` after an error or if `timeout` gives up. That default is not in the release | [server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs#L100), `HandlerQueries` |
| **The flag** | Set exactly if the request asks for it or the profile in use opts out | **Followed here** |
| The posts that come back | What `ThunderSource` or the cache answers | Not proved. `ThunderSource` and the `thunder/` service are in the release, but no theorem here is about them. The list of followed accounts that they are given and Redis are not in it |

A late answer is not always lost: `tokio::time::timeout` polls the call before its timer, so an answer at 200 ms or later can still be used, and then it counts. And a default profile is not the same as no opt-out. The release does not say what `ViewerData::default()` holds.

So a stored opt-out can be lost before the query exists. After that, the text does not lose the flag. And the flag decides **which sources are asked**, not whose posts they return.

## Theorems

All are in namespace `NetworkFlag`.

| Theorem | Statement |
| --- | --- |
| `wired_text` | The lists of the six pipelines are what the text of each constructor gives. |
| `update_text` | The text of each of the 35 `update` methods, run on any two queries, is one record update (`NetworkProof.effect`). |
| `update_keeps`, `all_wired` | None changes the flag or any other field that no update assigns. All 34 query hydrators in the six pipelines are among them. `ImpressedPostsQueryHydrator` is in no pipeline. |
| `hydration_keeps`, `nested_keeps` | Both query stages of each pipeline keep the flag, also when one pipeline runs inside another. |
| `every_method` | The flag after the query stages of the first pipeline, for all twelve methods of `server.rs`. |
| `flag_closes` | With the flag, eight of the ten sources of Phoenix are off, for every value of the switches, deciders and other fields. |
| `flag_matters` | Each of the eight runs for some request without the flag. |
| `flag_readers` | All conditions that read the flag: those eight, `RecentViewsQueryHydrator`, `TopicFeedbackContextHydrator`, `AiTrendFeedbackContextHydrator` and `RetrievalCandidatesKafkaSideEffect`. |
| `frame_readers` | Four conditions of For You reach the flag through the frame catalog: `FrameDismissalQueryHydrator`, `JetfuelFrameSource`, `JetfuelDirectFrameSource` and `FrameDismissalSideEffect`. With the flag the catalog has no frame for the home timeline. |
| `flag_fetches` | With the flag, Phoenix fetches the answer of `CachedPostsSource` if the query has cached posts and of `ThunderSource` if not. If that one fails, it fetches nothing. |
| `request_carried` | **The whole way**, for the four For You methods, on top of `ForYouPath.for_you_path`. |
| `parsed_request` | The same for components whose `update` and conditions are the parsed texts. Then `Follows` and `Reads` are proved and not assumed. |
| `request_feed` | **The feed.** Each `Item::Post` in the feed of a flagged request is one that `ThunderSource` or `CachedPostsSource` gave when Phoenix ran for it, if no later stage and no other source of For You adds one. |
| `shared_carried`, `shared_reached` | The flag and the closed sources for components that share a cell, on top of `ForYouPath.shared_path`. The second is about the runs that made the feed. |
| `selected_origin` | Every post that Phoenix selects for a flagged query has the key of a post in the answer of one of these two sources. |
| `same_key`, `posts_by_flag`, `flagged_posts`, `key_must_tell` | The cache, below. |
| `opt_out`, `late_but_used`, `failures`, `cache`, `not_every_item`, `edited_update` | Twelve requests that the kernel runs. |
| `example_applies`, `feed_applies`, `cache_applies`, `shared_applies`, `edited_fails` | The examples meet every assumption, so none of the theorems is empty. With the edited `update` they do not. |

## What we found

- **No published query hydrator changes the flag.** By reading, their `hydrate` methods return a new query whose flag is off. So one more line in one `update` would be enough to lose it. `edited_update` shows this with `BlockedUserIdsQueryHydrator`: a stored opt-out that arrived in time then has no effect.
- **Nothing takes the place of a failed source.** If `ThunderSource` fails for a flagged query without cached posts, Phoenix has no posts. It does not fall back to other sources.
- **Items of For You do not stop for the flag.** [`PushToHomeSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/push_to_home_source.rs) puts the post of a notification into the feed, whoever wrote it. It is an `Item::PushToHome`, so `request_feed` does not speak of it. The home frames are the exception: they do stop.
- **The cache depends on a function that is not published.** Reading and writing pass the flag to `cached_posts_key`. Assume the cache follows `Written`, every ID returned by `CachedPostsSource` comes from the corresponding entry, and the key separates flagged and unflagged requests. Then each post ID fetched for a flagged request came from `ThunderSource` on this request or another flagged request with the same key (`posts_by_flag`). If the function tells all four arguments apart, that was a request of the same viewer (`flagged_posts`). If the key ignores the flag, an unflagged request can supply the entry read by a flagged request (`key_must_tell`). The model does not establish a time order. The release does not say which holds.

## What is assumed

- `Follows`: the `update` of each query hydrator does what its text does. `parsed_request` does not need it. Nothing is assumed about when a hydrator is on, what it returns or whether it fails.
- `Reads`: the conditions of Phoenix read the flag and `has_cached_posts` of the query that they get. `parsed_request` does not need it either. Instead the switches that the model uses for an ads-only request must be those that the condition of `ScoredPostsSource` reads.
- `CacheTyped`: `CachedPostsQueryHydrator` returns a Boolean for `has_cached_posts`. In Rust its type says so.
- `KeepsKey`, for `selected_origin` only: the hydrators, filters, scorers and selector of Phoenix keep the key of a post, and none adds a post.
- `Passes`, for `request_feed` only: no hydrator, filter, scorer or selector of the two pipelines adds a post, `candidates_to_scored_posts` makes its rows of the candidates it gets, and of the sources of For You only `ScoredPostsSource` gives an `Item::Post`. The check reads the last part off the text of the eight sources. The [post conversion](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L105) is published. This theorem assumes its behavior and that of the other stages.
- `Site.Sound` or `Live.Sound` of [ForYouPath](ForYouPath.md), for `request_carried` or `shared_carried`. `FollowingRepliedUsersHydrator` reads a cell that `ThunderSource` fills. If it is on, only `shared_carried` and `shared_reached` apply. They say which sources were on, not what Phoenix fetched.
- `Written`, for the cache: nobody else writes to it, an entry holds posts that the writing request had fetched, and it may vanish at any time. It has no order in time.

The evaluator in `NetworkProof/Update.lean` reads five kinds of statement. Its `if let` goes to `else` only if the value certainly fails the pattern (`Refused.patterns`, `Refused.if_let_unread`). Until 2026-12-23 it also did so for a pattern that it cannot read, such as a constant. The only `if let` in the 35 texts has `Some(model)`, so no result changed. It treats a reference as the value behind it and copies a query by value. Five cells of the query are behind an `Arc`, so in Rust a clone shares them. The flag is a plain `bool` and is not affected.

## The check

1. **Text.** All 35 `update` texts and both key calls equal upstream byte for byte, and there is no other `impl QueryHydrator`. Outside tests only `server.rs` and the constructor of the query give the flag a value. The query derives `Clone`. The frame catalog asks `Surface::matches` for every frame, and only `ScoredPostsSource` names `Item::Post`. 61 altered copies are noticed.
2. **Each update in compiled Rust**, on upstream's struct with all 99 fields. Every field must be the one that Lean gets.
3. **The whole way in compiled Rust**: upstream's server, both constructors, the clone and the runner, with upstream's `update` for every query hydrator and upstream's `enable` for the ten sources, the pushed-post source and the cache hydrator. Each hydrator returns a query with the opposite flag. Each source marks its posts with the flag that it read. 256 requests give the same items, sources and flags in Lean.
4. **Edits.** Lean follows three edited updates. Four edits of the clone, two sources and the server change compiled Rust.
5. **A forged proof** about an `update` that copies the flag is rejected by the kernel.
6. **Patterns.** Compiled Rust runs the `if let` of `Refused.patterns` on its 17 values and takes the listed branch. For the 5 where Lean is stuck it takes the first one, so `else` would be wrong.

## What is not covered

- Items of the feed that are not an `Item::Post`: ads, the video carousel, pushed posts, prompts and the rest. The carousel comes from the same run of Phoenix, but no theorem says so.
- Whether `ThunderSource` or the cache returns only posts of followed accounts. Nothing here says that every post is from a followed account.
- The bodies of `hydrate` and `side_effect`, so also which posts are in the cache. Of these two only the arguments of the key are read, so that claim is a model. The threshold of 500 posts and the expiry are in [RetrievalRoutes](RetrievalRoutes.md).
- What a failed hydrator leaves behind, field by field. query-hydration-1 asks for that.
- What scorers, side effects and the served type in [`ThunderSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs) do with the flag.
- Following and Ranked Following from the request to an inner pipeline. `every_method` covers their first pipeline and `nested_keeps` the inner one, but no theorem here joins them through their source.
- The switches and deciders that X runs with. The theorems hold for all of them. The kernel examples use the published defaults.

## The review

What the first version had wrong or left open:

- It said that no condition of For You reads the flag. Four do, through the frame catalog (`frame_readers`).
- It stopped at the sources that are asked and the posts that Phoenix selects. `request_feed` goes on to the feed.
- `Follows` and `Reads` were only assumed. `parsed_request` proves them for the parsed texts.
- The last part of `shared_carried` is about all runs that could have happened. `shared_reached` is about those that did.
- The example gave the pushed post the kind `Item::Post`. In the release it is `Item::PushToHome`.
- The cache needed only that the key shows the flag, not that it tells all four arguments apart. "An earlier request" had no support, because the model has no order in time.
- "Too late" and "no answer" were one case. `late_but_used` has the third.
- The claim about the cache was at level `differential`, but neither body is run.

## Source text

The texts in `NetworkProof/Source.lean` are from xai-org/x-algorithm, Apache-2.0: the `update` methods in `home-mixer/query_hydrators/*.rs`, and the key calls in `cached_posts_query_hydrator.rs` and `redis_post_candidate_cache_side_effect.rs`.
