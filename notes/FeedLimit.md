# How long a For You feed can be

[FeedLimit.lean](../FeedLimit.lean), [FeedLimitProof/](../FeedLimitProof), [checks/FeedLimit.py](../checks/FeedLimit.py)

The target `selection-blending-3` reads: "The final feed respects FOR_YOU_MAX_RESULT_SIZE." That constant is 48.

**It is true of what the pipeline selects. As a rule for what the server returns, for every setting of its switches, it is false.** X's code gives 84 items for a request that turns three switches on, if the services answer as [assumed below](#a-request-that-gets-84). With the switches as published the feed stays within 48.

**This is a conditional example and not a report about X.** Nothing here says that X serves such a feed. It is no evidence of a bug either: the release uses the constant as the `result_size` of the pipeline and to size the requests for frames, and nothing in it says that it should also bound the rows added later.

"All four" means `get_for_you_feed`, `get_debug_for_you_feed`, `get_for_you_feed_urt` and `get_debug_for_you_feed_urt`. There are two claims, both at level `differential`. **They discharge nothing.** "Final feed" can mean the pipeline's list or the server's response, and the text does not say which. For the first it is `pipeline_size`. For the second it is false without a condition on the switches. An independent review agent checked the claims against the source and left the target open and its text as it is. It also added `off_for_request`, `without_heads`, `met_off` and `fewer_needs`, which nobody else has read.

## Where 35 and 48 hold

| What | At most | Why | Evidence |
| --- | --- | --- | --- |
| Ordinary posts | **35** | Phoenix selects 35, and no other part of For You adds one | proved |
| Posts and ads after an ads blender | 35 | each of the six blenders ends at `RESULT_SIZE` if it placed an ad | tested only |
| Prompts, Who to Follow, carousel, pushed post, frames, survey | no limit by 35 | they go in after that cut | proved in an example ([BlenderPath](BlenderPath.md)) |
| A timeline for ads only | 48 | it skips the blenders, so 35 does not apply | tested only |
| What the pipeline selects | **48** | the last step of `execute_stages` cuts there | proved for all sources, filters and selectors |
| Feed of the server, `EnableUnderTheHood` off for the request | **48** | it is the pipeline's list | proved, if no query hydrator writes the switches |
| Feed of the server, no post with a card to send | **49** | only the trace frame is new | proved, and reached |
| Feed of the server, cards on the posts | **49** | a trace frame is new | proved, and reached |
| Feed of the server | **84** | also a row below each of the 35 posts | proved, and reached |
| Feed for the test users 123 and 234 | 0 | no pipeline runs | proved |
| Entries of a URT timeline | feed + 2 | one entry or none for each item, and two cursors | proved. 86, 50 and 2 are reached |

48 is `RESULT_SIZE` 35 + `FEED_MODULE_SLOTS` 5 + `MAX_JETFUEL_FRAMES_PER_RESPONSE` 8. The 5 and 8 are only parts of the sum here. Nothing keeps prompts to five, so 13 prompts and 35 posts are 48 items too.

## Why the server can return more

`execute_stages` cuts, and then [`get_for_you_feed`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/for_you_server.rs#L39) does two more things:

1. [`add_cards`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/heads_card.rs#L40) puts a card below each post, as an item of its own. With `EnablePostHeadsSupplementaryFrame` the card goes on the post and is no item.
2. It puts one trace frame in front.

No cut comes after that. So the bound is 48 + 35 + 1 = 84.

## Items, posts and entries

These are three counts, and 48 is only about the first.

- **Items** are the elements of `items` in the response. A row and a trace frame are items. A row has the `position` of its post, and the trace frame has 0, so `position` does not count them.
- **Posts** here are items of the kind `Post`. What a person sees can be more posts: an answer is shown as a conversation with its ancestors in one entry (`entered_answer` in [OuterComposition](OuterComposition.md)), and a carousel has several videos in one item.
- **Entries** of a timeline include two cursors, which show nothing. So 50 entries for 48 items is not a feed over 48.

## A request that gets 84

`over_the_limit` is one request in which the pipeline selected 48 items and the server returned 84. The kernel runs it from X's texts. Compiled Rust gives the same items in the same order.

| Request | Items | Posts | Entries of its timeline |
| --- | --- | --- | --- |
| Debug method, three overrides | **84** | 35 | **86** |
| The same, with cards on the posts | 49 | 35 | |
| The same, with one prompt more | 83 | 34 | |
| The same, without any prompt | **71** | 35 | |
| Debug method, no switch for cards | 49 | 35 | |
| Debug method, three overrides, no post with top heads (only in Rust) | 49 | 35 | |
| Switches as published | 48 | 35 | 50 |
| Test user, three overrides | 0 | 0 | 2 |

In the third line the pipeline cuts a post, so its card is missing too. The fourth shows that **a feed over 48 does not need 13 prompts**. Only the 84 needs 13 other items.

**What this needs:**

| | State |
| --- | --- |
| `EnableUnderTheHood`, `EnableUnderTheHoodFrame`, `EnablePostHeadsCard` | **off as published.** The debug methods let a request turn them on |
| `EnableRanking` | on as published |
| 35 posts | assumed |
| 13 other items, for 84 | assumed. 13 prompts here. `PromptsSource` passes on all that its service sends and has no limit. How many it sends is not in the release. In Rust also 6 NFL frames, Who to Follow, a pushed post, a survey and 4 prompts, given to the selector by one made-up source. Frames and survey are off as published |
| Each post has a top head | assumed. X takes them only from VMRanker's answer, and VMRanker computes them only with a ranking config. **`--config-sync-enabled` is off as published** ([Ranker startup](../VERIFICATION.md#ranker-startup)). Without it there is no row, and the bound is 49 |
| Jetfuel answers each card within 300 ms, and the trace | assumed |

**With the switches as published there is no such request.** `off_for_request` says it for all four methods: if the switch service and the overrides that the method takes leave `EnableUnderTheHood` off, a method that comes back refused the request or shows at most 48 items. `over_needs` says that a longer feed needs that switch. The plain methods take no overrides. They give 84 too if X's switch service turns the three on, which compiled Rust shows. What X has on, and who can call the debug methods, is not in the release.

## What is assumed

`request_limits` has the assumptions of [`request_to_response`](OuterComposition.md#what-is-assumed): `Live.Sound`, `FromTexts`, `InPhoenix` and `Quiet`, and it is only about methods that come back. `met` has a server for which all of them hold, the one of the table above. `over_the_limit` applies the theorem to that server and that request. `off_for_request` also assumes `KeepsSwitches`, that no query hydrator of For You writes `params`. `met_off` has it for the same server. `pipeline_size` needs none of these beyond a finished run of the pipeline's text.

## Limits

- **`KeepsSwitches` is checked in the text and not proved from it.** For You has six query hydrators, and one has another inside. Each line of their `update` copies one field, and none is `params`. Their `hydrate` gets the query only to read.
- **That VMRanker has no heads without its config is read and not run.** The check looks for the lines that say so.
- **35 is about ordinary posts.** A pushed post or the videos of a carousel come on top.
- **35 for posts and ads together** is not a theorem.
- **An item can have no entry**, so a timeline can be shorter than the feed. The bound on entries holds if there is room for the sort indexes.
- **The evaluators of Rust are written by hand.** They are tested and not proved.
- [Delivery](Delivery.md) also bounds a feed, for a model written by hand. Nothing here uses it.

## What was tested

`checks/FeedLimit.py` took 98 seconds.

- **One program with X's real files**: the handlers, the server, the URT marshaller, the whole `candidate-pipeline` crate, `BlenderSelector` with `ads/` and `frames/`, and `params/`. The cut has the size that X's constructor gives.
- 23 named requests have the lengths above. The six ads blenders each keep 28 posts and 7 ads of 35 posts and 9 ads.
- 3,000 random requests, each for items and for a timeline, stay within every bound of the first table. The numbers of rows and frames are exactly those that the switches and replies give, and the server changes no other item. 463 of these feeds are longer than 48. They are not X's traffic.
- 56 requests are also run in Lean, with the same kinds, IDs and order, or as many entries.
- Nine edits of X's files change named lengths. Among them are no cut in the pipeline, a cut after the cards, no trace frame, and a blender without its cut. All but the one that makes 48 smaller also break a bound in random requests.
- The text of the hydrators and of VMRanker is read as [above](#limits). Two edits of a hydrator and two of VMRanker are noticed.
- Made up: the source, the query hydrators, the services, and the marshallers of ads and prompts. There is no filter.

`leanchecker` accepts `FeedLimit` and the eight modules of `FeedLimitProof`. The proofs use `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

The Rust texts are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), commit `706805eb64838b32149655d53aad106794f71122`, Apache-2.0. No text is embedded here for the first time. The proofs build on OuterComposition, SharedTimeline, ServerPath, ForYouPath, TimelineOutput, OuterSources, OuterFilters and BlenderPath of this repository. The example is the server of `OuterCompositionProof/Example.lean` with other services. The check extends the program of `checks/ServerPath.py` and uses stand-ins of `checks/Entry.py`, `checks/Delivery.py` and `checks/StageRunner.py`.
