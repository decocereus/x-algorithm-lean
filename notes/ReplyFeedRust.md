# ReplyFeed in compiled Rust

[checks/ReplyFeed.py](../checks/ReplyFeed.py). The theorems are described in [ReplyFeed.md](ReplyFeed.md).

**Status: the Rust half passes. The comparison with Lean has never run.** [Run 51524996342](https://github.com/decocereus/x-algorithm-lean/actions/runs/51524996342) on 24 December 2026 ran `--rust-only` on snapshot `d6cb4ab8ce19b2b1b5c6c9024bcab7085857b1ae`, on x86-64 Linux with rustc 1.97.1. The compiled Rust gave the results below, which were worked out by hand before it. That is so for the four requests, the two with videos and the four edits.

That snapshot has no Lean file of ReplyFeed, and the run did not install Lean. So it says nothing about those proofs, and nothing here has been compared with them yet. A second agent has read the check and the log. No person has reviewed the work.

It sends the four made-up requests of ReplyFeed through X's published filters, scorers, ranker and selector, compiled by rustc, and compares each step with the runs in Lean. It is a comparison on four requests. It proves nothing and discharges no target.

    python3 -B checks/ReplyFeed.py --rust-only UPSTREAM_ROOT   # Needs rustc. Does not read ReplyFeed.lean or ReplyFeedProof.
    python3 -B checks/ReplyFeed.py UPSTREAM_ROOT               # Needs lean too. Runs the Rust first, then compiles ReplyFeed and what it imports.

## The requests

Seven posts, and 3 is a reply to 1. One like for each original post is the only prediction.

| Request | What changes | Response, by hand | Removed, in order |
| --- | --- | --- | --- |
| `parentAhead` | nothing: 1 has 0.25 and its reply 3 has 0.0625 | 1, 2 | 1 (the second copy), 5, 30, 4, 3 |
| `replyMore` | only the like of 3, to 0.375 | 3, 2 | 1 (the second copy), 5, 30, 4, 1 |
| `parentLess` | only the like of 1, to 0.03125 | 2, 3 | 1 (the second copy), 5, 30, 4, 1 |
| `withoutVideos` | only `exclude_videos`, to true | 1, 2 | as for `parentAhead` |

## What runs

Four programs, one after the other. Python hands the result of each to the next, with all bits of each number.

1. **Early filters.** All 22 of the constructor, in its order, in upstream's `run_filters`. Each is asked by its own `enable`. Runs with the first 1, 2, ... filters show which one removes a post.
2. **`PhoenixScorer`**, in upstream's `score` of the pipeline with its other scorers. Only the likes that it writes, and which scorers ran, are used.
3. **`VMRanker::score` and `update`**, with the published value model. The request that `VMRanker` sends goes to the compiled gRPC method and `rank`, and `score` runs again with that answer.
4. **`TopKScoreSelector`, the five late filters and the cut**, with upstream's `select`, `filter_post_selection` and the last lines of `execute_stages`.

`VideoFilter` is in the first program and `AncestorVideoFilter` in the last. One value in Python is `exclude_videos` of both.

## What is compared

- With results written by hand: the filters that are on, what each early filter removes, the posts and likes that each scorer gets, the order of the selector, how many posts each late filter keeps and removes, the response, and the removed posts.
- The ranker must answer with one row for each post, in order, with the score that was sent, and no fallback may be counted.
- The scores, with a like times its weight plus the offset, to 1e-12.
- With Lean, bit for bit: `report` and `trips`, which the theorems are about. The runner in Lean also prints the posts, the likes, `exclude_videos` and the lists of what is on, and these must be the inputs of the Rust. Lean gets no result of rustc.

Two more requests, in Rust only, are `replyMore` with a video in post 2 and one above the reply 3. With videos allowed the response is 3, 2. With `exclude_videos` one filter removes 2 and the other removes 3, and the response is 1.

Four edits of the Rust are controls:

| Edit | What must happen |
| --- | --- |
| `DedupConversationFilter` keeps the lower score | the other one of 1 and 3 stays, in all four requests |
| `PhoenixScorer` looks a repost up by its own id | 2 has no like, and `parentLess` ends with 3, 2 |
| `VMRanker::update` does not write the score | the likes decide nothing |
| the ranker drops its last row | one fallback is counted, and no response changes |

## What is not run, and what stands in

- **There is no single compiled run of `execute_stages`.** The four programs are joined by Python. That upstream joins them so is read from its text, and is what the run in Lean is about.
- **Not run at all:** sources, query hydrators, hydrators, side effects, caches, `finalize`, and everything of For You after the response of Phoenix. So `other_posts_in_the_feed` and `feeds_from_these_runs` are not compared with Rust.
- **Phoenix's model, the visibility service and the video lookup** are the values of the request: one like for each original, `Drop` for 4, and no video.
- **The clients, the network and the messages** are stand-ins. The bytes of a request are not those of X's protobuf.
- **Feature switches** are a table with the published defaults of the compiled `param.rs`. Lean has `EnableViewerColdStart` off, and the release has it on. The third program runs with both values, and the scores must be the same. No post here has an age or a follower count of its author there, so this is no test of the cold start.
- **The age of a post** is one hour for every id in the first program. The stand-in clock of `checks/Filters.py` would make 5 and 30 too old or from the future.
- **The ranker has no config, no model for diversity (DPP) and no debias models.** Without a config it returns the scores that it gets. Whether X runs one is not known. With one, the scores and the response may differ.
- The second program has its own `VMRanker`, with a stand-in value model and no reachable ranker. Its scores are not used.
- `tokio`, `tonic`, `prost`, logs, metrics, tracing and random numbers are stand-ins. Those of the older checks are listed in `ActivePhoenix.py`, `ContentRoundTrip.py`, `EarlySelection.py` and `LateSelection.py`.

## What a pass would not say

- That production selects these posts, or that such a request happens.
- How often a reply takes the place of its parent, or what a reply does for the reach of either.
- That the parent is not visible. A client can show it above the reply.
- Anything about other requests, or about real predictions, which have many more numbers than one like.
