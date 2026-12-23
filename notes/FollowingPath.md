# The pipeline inside the Following pipeline

[HandlerQueries](HandlerQueries.md) says which query each gRPC method hands to its pipeline. In Following, the first source of that pipeline runs a second pipeline on a query of its own. `FollowingPath.lean` describes that step from the exact Rust text, and joins it to the server above it and to the runner on both sides.

| Step | Upstream | Lean |
| --- | --- | --- |
| `GetFollowingFeedUrt` | [server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs), [following_feed_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/following_feed_server.rs) | `HandlerProof` |
| The runner, for Following | [candidate_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs) | `StageProof`, `RunnerProof` |
| Its components, limit and hooks | [following_candidate_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/following_candidate_pipeline.rs) | `WiringProof` |
| `update` of its three query hydrators | [served history](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/served_history_query_hydrator.rs), [request times](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/past_request_timestamps_query_hydrator.rs), [followed accounts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/followed_user_ids_query_hydrator.rs) | `FollowingProof`, new here |
| **Its first source**: `enable`, `source` and the conversion of a post | [reverse_chron_posts_source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/reverse_chron_posts_source.rs) | `FollowingProof`, new here |
| `Source::run`, `execute` | [source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/source.rs), candidate_pipeline.rs | texts of `PathProof`, `HandlerProof` and `ServerProof` |
| The same runner, for the inner pipeline | as above | `StageProof`, `RunnerProof` |
| Its components, limit and hooks | [reverse_chron_posts_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/reverse_chron_posts_pipeline.rs) | `WiringProof` |

**No obligation is discharged.** An independent review strengthened the main theorem. See [The review](#the-review). It describes the nested query that the `entry-1` claim names as missing, for Following. It covers one of the conversions in `entry-3`. `entry-3`, `sources-1`, `query-hydration-1` and `end-to-end-1` stay open. For You and Ranked Following are not covered here. [ForYouPath](ForYouPath.md) is about For You.

## What the release does

1. **When the inner pipeline runs.** If and only if the hydrated query lists a followed account and `is_ads_only_timeline()` is false (`source_on`).
2. **Which query it gets.** A clone of the query of the outer pipeline after its query hydrators, without a change (`source_run`). That query is the one that the server handed over, except for eight fields (`hydrated_query`): `served_ids`, `served_history`, `who_to_follow_eligible`, `feed_survey_eligible`, `video_carousel_eligible`, `non_polling_timestamps`, `followed_user_ids_hydrated` and `user_features.followed_user_ids`. So overrides, switches, cursor and `in_network_only` arrive as the server set them. The clone shares the cell `following_pagination_meta`.
3. **What comes back.** One item for each selected post, in order, at position 0. Never an `Err`. If the inner pipeline panics or hangs, so does the source, and the cell stays empty.
4. **The page**, written once to the shared cell (`inner_page`, `page_bottom`):
   - `response_truncated`: Night Owl gave at least 101 posts, counted before any filter.
   - `bottom_tweet_id`: the lowest ID above 0 of the posts that all filters left. `None` if there is none.
5. **What the server reads.** That page, or `FollowingPaginationMeta::default()` if the source was off (`following_path`).

The query that goes in lists no followed account and has a new, empty cell (`fresh_query`). So the source runs only after `FollowedUserIdsQueryHydrator` answered with a list that is not empty. After an `Err` it stays off.

Four things follow that a reader may not expect:

- **A full page that the filters empty** has `response_truncated = true` and no ID. See [A page with nothing left](#a-page-with-nothing-left).
- **The timeline cannot tell an error from the end.** After an error of Night Owl, after an empty answer, and with the source off, it gets the same page `(false, None)`. In the first two the page was written, in the last it was not. For the first two this needs `Plain`, below: a filter that adds posts would break it.
- **The ID of the page need not be in the timeline.** It is the lowest ID that the inner pipeline selected. The filters and the blender of the outer pipeline run later.
- **Following posts carry less.** Compared with the other feeds, dwell time, topic feedback, AI trends, under-the-hood data and the sensitive-author flag keep their default (`following_differs`).

### Which posts, and in which order

`source` keeps the order of the inner pipeline (`source_run`). What that order is depends on components that are not verified. `FollowingProof.Plain` says what they do on reading:

- `FollowingNightOwlSource` gives every post the score 0.0 and sorts by descending ID.
- None of the seven hydrators writes the ID or the score.
- Every filter leaves some of the posts in their order.
- `PassthroughSelector` does not pass posts through. It sorts by score, and the sort is stable. All scores are 0.0, so nothing moves.

Then the posts that are left are some of those of Night Owl in its order (`plain_page`). This is the order that the source hands over. The outer pipeline decides the final one.

### A page with nothing left

If Night Owl gives at least 101 posts and the filters drop all of them, the page is `(true, None)`, whatever the components are (`emptied`). In the examples, the page and the request cursor reach `make_urt_timeline` (`emptied_requests`). In the model, the first and last entries are the top and bottom cursors. Both keep the positive request ID, if any (`emptied_cursors`). The compiled Rust examples produced no gap cursor. The following table shows what the bottom cursor requests next in the model (`emptied_asks`).

| Request | Next bottom request |
| --- | --- |
| no cursor, or older than `i` | the same page again |
| newer than `i` | older than `i`. No gap cursor marks the posts above `i` that this page did not reach. The top cursor still asks for posts above `i`. |
| the gap from `i` down to `g` | older than `i`, without the end at `g` |

| What | How we know |
| --- | --- |
| The page `(true, None)` | theorem on parsed text |
| It reaches `make_urt_timeline` with a cursor | kernel runs of examples, and compiled Rust |
| The cursors | theorem on the model in `Entry.lean`, and compiled Rust |
| The next request | theorem on the model in `Delivery.lean` |
| Published filter code can empty a page | compiled Rust: `SelfReplyChainFilter` drops 101 replies in chains of an account that the viewer does not follow |
| It happens at X, or how often | **unknown** |

### Scores

`candidate.score.unwrap_or(0.0) as f32` is `Entry.narrow`, a model on bits. If the `f64` scores of a list never rise, neither do the `f32` ones (`scores_narrowed`, for scores that are not NaN). Different scores may become equal. A finite score beyond `f32` becomes infinite, an infinite one stays, and NaN stays NaN (`nonfinite`). Rust does not fix the sign and the payload of a NaN. On an ARM Mac, `rustc` gives some NaNs other bits than the model does. Night Owl of this release gives only 0.0, so none of this arises with it. A missing score is 0 and a missing brand safety verdict is 3, `MediumRisk`.

## Theorems

- `wirings`: the component lists of both pipelines that the theorems use are what the texts of the two constructors and their `impl`s give.
- `source_on`, `source_run`, `post_text`: the three functions of the source, for every query and every candidate.
- `hydrated_query`: what the query hydrators change, whichever of them are on or fail.
- `following_request`: a finished request of the outer runner. The source was off and nobody wrote to the cell, or the inner pipeline came back once on the returned query, its posts lead the retrieved list, and its page is the one write.
- `inner_page`, `page_bottom`: the page, if the inner pipeline is the parsed runner with its parsed lists.
- `following_path`: all of this together, from `GetFollowingFeedUrt` to the call of `make_urt_timeline`. It gives the calls of the request one by one, and says that the pipeline started from the history before it.
- `fresh_query`: the query that goes in lists no followed account, and its cell is empty.
- `plain_page`, `emptied`, `emptied_cursors`, `emptied_asks`, `emptied_requests`: the two sections above.
- `nonfinite`: scores that are not finite.
- `running_good`, `example_good`, `example_finishes`, `example_plain`: the assumptions can be met, for every choice of the components whose `update` is the published one, and by a whole server.
- `timelines`, `uses_hydrated`, `full_page`, `source_off`: the kernel runs requests with all components of both constructors under their own conditions. 101 fetched posts are a full page and 100 are not. A viewer follows nobody before the hydrator, and the posts of the account that it finds come back.
- `edited_source`: six other texts of `source` give other results. `FollowingProof/Changed.lean` also has other texts of `enable` and of the conversion, and what the evaluator refuses. There `patterns` and `if_let_unread` say that `if let` goes to `else` only if the value certainly fails the pattern. Until 2026-12-23 it also did so for a pattern that the evaluator cannot read, such as a constant. The two `if let` of these texts have only `Some` and a pair of `Some`, so no result changed.

## What is assumed

`FollowingProof.Assumed`, in full:

- `published`: the source and its conversion are the texts. The negative controls replace them.
- `inner`, `silent`, and a part of `join`: **nothing but this source writes `following_pagination_meta`.** The script finds by a text search that no other file of the release names the field, apart from its declaration and the server that reads it. This is not proved.
- `enable`: a condition of a component is one function of the query.
- `join`: `join_all` gives one answer for each source, in order. The sources may finish in any order.
- `updates`: `update` of the three query hydrators is its text. `hydrate` may return any query, fail or panic.

Also:

- `Host.Good.sorts`: `sort_unstable_by_key` sorts.
- `Around.Runs`: the inner pipeline is the parsed runner, and each of its components is a fixed function while it runs. The outer components may depend on what happened before.
- `Reads`: `on` for the source, and for `FollowedUserIdsQueryHydrator`, is what the text of `enable` gives.
- `Host.Lists`: `FollowedUserIdsQueryHydrator` answers with a list. In Rust the field is a `Vec`, so there is no other case.
- `T.noPage` is `FollowingPaginationMeta::default()`. It is a parameter. The script checks that the text derives `Default`.
- `Plain`, for `plain_page` alone.

**Trusted joins.** `ServerProof` stores in a query what a cell holds, and this folder stores the address of the cell. `Host.start` is the step between them: `QueryBuilder` made a new cell, and it gets the address 0. The page that the server sees is the first write to that address (`Host.found`). Both are definitions that someone wrote. So are the five evaluators. The comparison with `rustc` tests them.

## What is missing

1. **The bodies of the components.** `FollowingNightOwlSource` with its request, limits and errors, all filters and hydrators of the inner pipeline, and `hydrate` of the three query hydrators. So nothing here says that the posts are from followed accounts, recent, visible or in order of time.
2. **The final order.** `following_path` says that the posts lead the *retrieved* list of the outer pipeline. What its filters and `FollowingBlenderSelector` make of it is an input.
3. **The timeline.** `make_urt_timeline` and the encoder are parameters. The theorem gives their arguments. What the cursor does with a page is in [Delivery](Delivery.md) and [Entry](Entry.md), for models.
4. **Requests that do not come back**, and Rust that the evaluators do not know.
5. **Order of calls.** The calls of the inner pipeline do not enter the history of the outer request. Nothing is said about time or overlap.
6. **Other shared cells.** `ad_drops`, `video_carousel`, `video_carousel_ctr_model` and `served_post_score_infos` are behind an `Arc` too, so both pipelines share them. They are not followed.
7. **Side effects.** Both pipelines spawn theirs. What these do is not stated.
8. **Library calls.** `safety_label_to_proto`, the conversion of the visibility reason and the order of a `HashMap` are parameters or have no meaning.
9. **The debug method.** `GetDebugFollowingFeed` is in the comparison, and `following_path` is about the URT method alone.

## The check

```sh
python3 -B checks/FollowingPath.py DIR   # about a minute and a half
```

- Compares 15 texts with upstream, and 8 edited ones with a list of edits. It also checks what the theorems take from the text around them. 41 altered copies are noticed.
- Compiles the whole path as one Rust program: upstream's handlers, `FollowingFeedServer`, both constructors with their `impl`s, the source, the URT code and the `candidate-pipeline` crate. Components and clients are stand-ins, with upstream's `enable` and `update` where the theorems use them.
- Sends 600 random and 16 fixed requests to the two methods. Compiled Rust and Lean, which runs the parsed texts, agree on the query that Night Owl got, the page, the response with each field of each post or the timeline, and the calls. In 332 requests the inner pipeline ran and came back. Night Owl also fails, panics or never returns, and the source finishes first or last. Scores include NaN and both infinities.
- Sends full pages that the filters emptied, without a cursor and with one of each kind. There is no gap cursor and both cursors have the ID of the request. The same posts without the filter do give a gap cursor after a refresh. In Rust alone, upstream's `SelfReplyChainFilter` empties the page too.
- Makes 8 edits of the source. Each changes answers of compiled Rust, and Lean follows. It refuses 2 more.
- Makes 10 edits elsewhere, such as a cell of its own for the clone, or two sources in the other order. Each changes answers of compiled Rust.
- Forges proofs that altered texts parse to the published trees. The kernel rejects them.
- Runs the `if let` of `patterns` on its 17 values in compiled Rust, which takes the listed branch. For the 5 where Lean is stuck it takes the first one, so `else` would be wrong.

The server's page is noted by one line that the script adds to `following_feed_server.rs`. Not compared: real components and clients, Tokio, and overlap.

## The review

A second reader compared the statements with the Rust text and changed these files.

| Found | Now |
| --- | --- |
| `following_path` had `∀ ids, followed r.query = .list ids → …`. It said nothing about the page if the field was not a list, and it did not say where the list came from. | The list exists. It is what the hydrator answered for this query, or empty after an `Err`. |
| The history `g` was only said to exist, and `r` was not tied to a call of the pipeline. Any history would have done. | `g` is the history up to the call, `T.stages .following q g` gave `r`, and `t` is written out call by call. |
| Nothing said that the query goes in without followed accounts and with an empty cell. | `fresh_query` |
| "An error gives the default page" was one example, and the note stated it in general. | `plain_page`, with its assumption named |
| What an emptied page does to the cursors was left to another note. | `emptied`, `emptied_cursors`, `emptied_asks`, kernel examples and compiled Rust |
| The random scores had neither NaN nor -inf. | Both are in the comparison, and it fails if they do not come up. |

The rest held: the 101 posts are counted before the filters, the conversion keeps the order, the clone shares the cell, only this source writes it, and the first write wins. `entry-3` stays open because it names `candidates_to_scored_posts` and the URT conversion. `sources-1`, `query-hydration-1` and `end-to-end-1` stay open for the reasons under [What is missing](#what-is-missing).

## Attribution

The Rust texts in `FollowingProof/Source.lean` are from [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), under the Apache License 2.0. Those in `FollowingProof/Edited.lean` are the same texts with one change each, for negative controls.
