# A reply or its parent in the feed

A post and a reply to it are in one conversation. [`DedupConversationFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/dedup_conversation_filter.rs) keeps the one with the better score. `ReplyFeed.lean` follows one made-up request from seven full posts to a For You feed, and changes one prediction. **The other post of the two is then in the feed.** The code is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

**Status: the proofs pass. This is a result about the model, and no person has reviewed it.** [Run 51522556714](https://github.com/decocereus/x-algorithm-lean/actions/runs/51522556714) on Linux passed on 24 December 2026, on snapshot `a8556a6b` with Lean 4.37.1. An agent then read the statements, the upstream texts and the logs. After the run, edits clarified the comments, this note and the scope of the claims. No definition, theorem statement or proof changed. The claims are at `model` and close no obligation.

- **Kernel job:** 477 modules and 43 claim files, which are `ReplyFeed.lean` and what it imports. Each module was compiled, audited and replayed by `leanchecker`, and uses no axioms but `propext`, `Classical.choice` and `Quot.sound`. `ReplyFeed.lean` states 11 theorems.
- **FullPostFeed job:** the older check of the [FullPostFeed](FullPostFeed.md) texts and its own examples, in Python. It does not run the requests of this note.
- **Not run:** the whole repository. The kernel job did not read upstream (`--no-source`), so it gives no coverage result, and it compared nothing with compiled Rust. [ReplyFeedRust](ReplyFeedRust.md) is a separate comparison and has its own status.

## What it repairs

[ActivePhoenix](ActivePhoenix.md) and the scored request of [FullPostFeed](FullPostFeed.md) rest on two inputs that upstream cannot give.

| There | Here |
| --- | --- |
| All 22 early filters are on because a list says so. `VideoFilter` is on and `AncestorVideoFilter` is off, but both read `query.exclude_videos` | Both video filters use one query. The first case enables 14 of the 22 early filters |
| The rows of the ranker are written down, and post 1 has none | The parsed `rank` answers the request that the parsed `VMRanker` sent. There is a row for each post |
| The value model is a stand-in | The parsed value model with the published weights |

The two older examples stay as they are.

## The request

Seven posts come in, because both sources give 1.

| Post | What it is | Source | Predicted probability of a like | What happens |
| --- | --- | --- | --- | --- |
| 1 | A post | both | 0.25 | Kept once by the early filters. Then the conversation filter compares it with 3 |
| 3 | Reply to 1 | `ThunderSource` | 0.0625 | See below |
| 2 | Repost of 900 | `ThunderSource` | 0.125, for 900 | In each response |
| 30 | Another repost of 900 | `ThunderSource` | | Removed before the scorers |
| 5 | Repost from outside the network | `PhoenixSource` | | Removed before the scorers |
| 4 | From outside the network | `PhoenixSource` | 0.5 | Best score. The visibility filter removes it |

| Change | Response and feed | Removed in the conversation |
| --- | --- | --- |
| None | 1, 2 | the reply 3 |
| **Raise the prediction for reply 3 to 0.375** | **3, 2** | the parent 1 |
| Lower the prediction for parent 1 to 0.03125 | 2, 3 | the parent 1 |
| `exclude_videos` is on | 1, 2 | the reply 3 |

The last row shows that both video filters can be on in one run. It does not test what they remove: `VideoFilter` is one of the filters whose answers are written down, and no post here has a video.

The place in the list changes too. In the third row 2 is first, because 3 has less than 2.

## The switches

`on` asks `Store.enabled` of `RouteProof` with the published `enable` of a component. Fields come from the query. Boolean switches come from its table, and all others are the published defaults. `one_field_decides_both` holds for every query: the two video filters give the value of `exclude_videos`.

The lists below are proved for the query of the first request. The second and the third have the same query, because only the likes differ and the query does not hold them. No theorem says that separately.

- On before the scorers: drop duplicates, core data, age, self tweet, reposts and replies from outside the network, SimClusters NSFW, repost deduplication, subscription, both seen filters, served, muted keywords, social graph, fair share.
- Off: zero-fav codivert, both soft NSFW filters, video, topics, engagement for new users, both holdouts.
- On after the selector: visibility, ancillary visibility, conversation.

**One switch differs from the release: `EnableViewerColdStart` is on there and off here**, because its sort does not run in the kernel. No filter or scorer reads it in `enable`. A query hydrator does, and it changes nothing here. `VMRanker` reads it while it scores. `ColdStartSelection.published_rank` has that at the published values only a pool of 16 or more gets a lift, and four posts are scored here.

`defaults_kept` compares Boolean switches only. `store` gives every other switch its published default, whatever the query holds. The list of all components in that theorem leaves out the side effects, and none of them runs here.

Whatever is neither a field nor a switch is answered with `false`: whether an `Option` is `None`, a decider, the age of an account. The query has a scoring sequence and no decider that is set, so this fits. It is an answer that is written down all the same.

## The reply of the ranker

The server has no config and no DPP client. These are two settings of the published service, `config_sync_enabled` and `dpp_enabled`, and both are off by default. **Both matter:** without a config but with a DPP client, `rank` would run DPP. With neither, `rank` keeps the scores that were sent, and `RankRoundTrip` proves so for every such request. `a_row_for_every_post` shows it for these runs: four posts asked for, four rows back, the same scores, no fallback.

**So the order here is that of the home mixer.** With a config the ranker may run its value model on the predictions, with factors for the author and for posts from outside the network. Whether X runs with a config or with DPP is not published. This example does not say what happens then.

The history of a run does not keep the calls that a scorer makes to services. `trips` takes the query and the posts of the call to `VMRanker` from that history and applies the same parsed function to them again. That is a second evaluation and not a second request.

## What is given

- **The posts**, and which source gives which. The hydrators leave them as they are, though many are on.
- **One predicted like probability per original post.** The example omits the other predictions that the public scoring code can use. The numbers are supplied inputs, not observed engagement or thresholds for ranking.
- **The verdict of the visibility service** for 4, and a model of the hydrator that writes it.
- **The answers of the early filters that are read as partitions.** They keep every post. Only the filters for copies, reposts and posts from outside the network run their parsed texts.
- The viewer has 120 followers, no topics and no recent views. The services for labels and topics give nothing.
- The clients of For You.

## What it does not say

- **That the parent is not visible.** The feed here is a list of ordinary posts, without their ancestors. Upstream hands the ancestors of a reply on, and the client modules can show them above it. If the reply stays, the parent may be on the screen as part of a thread.
- That such a request happens on X, how often, or what a reply does for the reach of a post.
- That Phoenix would predict these numbers.
- Which posts a request of For You leads to. The query and the posts of the run are those of the case, as in FullPostFeed.
- That the conditions of `PhoenixSelection.request_to_response` hold for these runs. `ActivePhoenixProof/Met.lean` proves that for the older request. With `on` from the published texts, the steps about hydrators and sources would have to be written again.
- That the Rust does the same when compiled. The meaning of the Rust is written by hand, and the run above compares nothing with rustc. What [ReplyFeedRust](ReplyFeedRust.md) compares is listed there.
