# Home Mixer entry and exit

`Entry.lean` models how Home Mixer turns a request into a query, and how it turns pipeline output into a response. It has 96 theorems in `ForYou.Entry`. `checks/Entry.py` runs its definitions against the Rust at [706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122/home-mixer).

This module provides differential evidence. [HandlerQueries](HandlerQueries.md#why-entry-1-is-closed) separately proves entry-1 from the published text for the first pipeline each server calls. The other entry obligations and end-to-end-4 remain open.

## Run the check

```sh
python3 -B checks/Entry.py UPSTREAM_ROOT
```

It needs `lean`, `rustc` and Python 3. It checks SHA-256 digests of the pinned files, compiles `Entry.lean` with warnings as errors, and allows only `propext`, `Classical.choice` and `Quot.sound`. Then it compares Rust and Lean on random cases:

| Cases | Count | What runs |
| --- | ---: | --- |
| Requests | 6,000 | All twelve gRPC handlers, from the request message to the response |
| Score narrowing | 6,000 | `as f32` and comparison, on bit patterns |
| Conversation grouping | 3,000 | `select_conversation_modules` |
| Candidate utilities | 3,000 | Related IDs, video eligibility, carousel source rules |
| Carousel | 3,000 | `select_videos`, `top_videos_by_carousel_score`, `shows_carousel_video` |

The run fails if the random cases never reach a listed behaviour, such as a hung trace call, a gap cursor or a full page that clears the cache.

33 upstream files are compiled as they are, after one added import line. `server.rs` is used up to its start-up code. Nine more files are used in part. The query check also confirms that every `ScoredPostsQuery` field missing from the model still has its default value.

## What is proved

| Obligation | Results |
| --- | --- |
| entry-1, request to query | `admit_error_iff`, `in_network_only_iff`, `opt_out_honoured`, `opt_out_lost_on_failure`, `request_fields_kept`, `urt_device_ids_come_from_strato`, `cursor_direction` |
| entry-2, feed response | `finish_extends`, `trace_frame_is_first`, `finish_without_jetfuel`, `supplementary_mode_keeps_rows` |
| entry-3, posts and timelines | `toPosts_order`, `references_kept`, `narrow_mono`, `timeline_posts`, `timeline_strictly_descends`, `trace_order` |
| entry-4, utilities | `mem_relatedIds`, `vqvEligible_iff`, `reply_kept_iff`, `one_reply_per_root`, `selectVideos_contract`, `topVideos_contract` |
| end-to-end-4, server side | `response_from_pipeline`, `urt_errors`, `response_exists`, `hung_trace_blocks_the_feed`, `jetfuel_outage_keeps_the_feed` |

`pipeline_property_reaches_client` is the theorem to use for composition. Give it a pipeline relation and a property that holds for every selected item. It says the property holds for every response item except the frames that the server adds. The property must ignore supplementary frames.

## What the code does

These follow from the model, and the checks reach most of them. They are descriptions, not claims about intent.

- **The stored opt-out fails open, if the default profile is empty.** When Gizmoduck fails or takes longer than 200 ms, the handler uses `ViewerData::default()`. That type is not in the release. If its default has no opt-out and no muted words, as assumed here, a viewer who turned recommendations off gets a query that allows out-of-network posts and has no muted keywords. On For You, nothing in the released Home Mixer code sets either value later.
  - A request that sets `in_network_only` itself keeps it, whatever Gizmoduck does. The Following feeds always set it. Neither depends on the default.
  - This is about the query. Whether such a post is then returned depends on retrieval, filters and ranking. [RequestFlow](RequestFlow.md) follows it to the response and shows one case where it is.
- **The trace frame has no timeout here.** `trace_frame` awaits Jetfuel directly. If it never answers, the finished feed waits for a deadline outside this code. Heads cards have a 300 ms limit.
- **A missing score reads as 0.** The selector ranks it last, but the response reports 0.0, which can be higher than the post above it.
- **Close scores can become equal.** The response score is `f32`. List order is still right.
- **Predicted dwell can be infinite.** It is checked for finiteness before narrowing, not after.
- **URT handlers replace device IDs.** They use the Strato header. Without it, the IDs in the request body are dropped.
- **Following drops four kinds of item.** Its timeline ignores pushed posts, frames, surveys and carousels.
- **Following keeps the newest reply per conversation.** It goes by ID, not by place in the list.

## Assumptions

- `ViewerData::default()` is the derived default: no opt-out and no muted words. The type is not in the release. `opt_out_lost_on_failure` and `slow_opt_out_may_be_lost` need this. `opt_out_honoured` and `in_network_only_iff` do not.
- Feature switches, shadow sampling, request IDs, request-context names, client platforms, cursor text, the Strato header and the Thrift encoder are functions given to the model. The checks use simple versions of each.
- A reply that is ready when the task is polled is used, even after the limit. `Settles` allows both outcomes for a late reply. The checks try prompt and slow polling with a simulated clock.
- Post and user IDs are not 0. Response fields use 0 for a missing ID.
- Sort indexes do not overflow `i64`, and frame heights fit `i16`.

## What is not covered

- **The pipelines.** They are inputs here. [RequestFlow](RequestFlow.md) supplies a modelled For You pipeline. The other feeds have none yet.
- **Real clients and runtime.** gRPC, tokio scheduling, cancellation, connection start-up and the clients' own deadlines.
- **Entry contents.** Ads, prompts, Who to Follow, feedback actions, client events, social context, facepiles and localised text. Only an entry's ID, kind, posts, frame and cursor are compared.
- **Side output.** Debug JSON, statistics, logs, cached score records and the JSON sent to Jetfuel, apart from the post ID on a card.
- **Carousel ranking.** The order is an argument. The CTR model, immersive scores and value model are not run.
- **Other entry files.** Background jobs, query hydrators, remote clients, frame definitions and most of `models/` and `util/`.
- **Links to other modules.** `RequestFlow.lean` connects the handlers, `toPost`, `sourceItems` and the For You response to the retrieval, filter and middle-stage models. No theorem yet connects the conversation, carousel and Following utilities to them.
