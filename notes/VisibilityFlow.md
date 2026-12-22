# VisibilityFlow: from a visibility verdict to the feed

`VisibilityFlow.lean` joins three parts that were modelled apart, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`: the rules in `Visibility.lean`, the client that asks for verdicts, and the two Home Mixer hydrators and filters that act on them. Its main result, `response_shown`, starts from the rules and ends at the returned posts, for both kinds of feed.

```sh
python3 -B checks/VisibilityFlow.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 15 seconds.

The definitions are written by hand. The check runs X's own code beside them on 782 cases. That is testing, not proof. No obligation in `Inventory/areas.json` is closed.

"For You" below means `VFCandidateHydrator`, which For You, Ranked Following and Scored Posts share. "Following" means `VFFollowingCandidateHydrator`.

## The main result

A returned post was selected before visibility ran. Unless the call for the post itself failed, no level blocks any of these on the facts its call returned (`response_shown`):

- the post
- an ancestor that is not marked deleted
- the post it quotes
- the original it reposts

"Blocks" means that the post did not resolve, or that a drop rule of the level applies. In the other direction, `vf_stage` says the two visibility filters keep every selected post that meets this condition. Later filters can still remove it. A dropped post is not replaced, because selection does not depend on visibility (`selected_first`).

Each RPC may fail alone and look its facts up alone. `Visibility.lean` assumed that a reply depends only on the IDs in it. That assumption is gone. The older model is a special case (`content_model`).

## One call can end in several ways

`filter_tweets` sends 50 IDs per RPC. The hydrators sort their IDs and remove repeats, so each post is in exactly one RPC per level. `client_reads` gives the answer in full:

| What happened to the post's RPC | The client gives | The post itself | As an ancestor, quote or original |
|---|---|---|---|
| It failed or timed out | An error | Kept | Ignored |
| It returned without the post | `NotEvaluated` | Dropped | Drops the post |
| The row has no action, or one this client does not know | `NotEvaluated` | Dropped | Drops the post |
| The row says Drop or Tombstone | The same | Dropped | Drops the post |
| The row says Allow, Interstitial, Avoid or Downrank | The same | Kept | No effect |
| Several rows for the post | The last one | | |

- An empty reply drops every post in it. A failed call keeps them all (`empty_reply_drops`).
- If a caller repeats an ID, the last RPC that answered decides. Two chunks with the same contents can end differently (`equal_chunks_differ`).
- When the post's own call fails, the answers for its quote, original and ancestors are discarded too, even if one of them is a drop (`own_error_hides_quote`).

The other endpoints have no error for a single post. `evaluate_tweets` and `filter_search` return one result per entry in order, or fail as a whole (`evaluate_fails`, `evaluate_aligned`, `search_all_or_nothing`). A drop with an unknown reason number is still a drop (`outcome_kept`).

### Chunks for `evaluate_tweets`

This call keeps a quote beside its outer post. For every request:

- Each RPC has 1 to 50 entries (`plan_size`).
- Every entry is sent, so the error "missed a request index" cannot happen (`plan_covers`).
- An RPC with a quote also has its outer post, if the caller sent that post by itself. This holds even when one post has too many quotes for one RPC. The outer post is then sent again with each part (`quote_with_outer`).

Home Mixer's ranking path does not use this call.

## Two levels

| | For You | Following |
|---|---|---|
| In-network post | `TimelineHome` | `TimelineHome` |
| Other post | `TimelineHomeRecommendations` | `TimelineHome` |
| Reposted original | `TimelineHome` | `TimelineHome` |
| Quoted post or ancestor | `TimelineHomeRecommendations` | `TimelineHome` |

`TimelineHomeRecommendations` blocks everything that `TimelineHome` blocks on the same facts, and more.

For You merges both answers into one map, and `TimelineHome` wins. So a quoted post is judged by the lighter level when some other row asks for it there (`for_you_level`). Two things follow, both in `quote_depends_on_feed_and_batch`:

- The same quoting post can be hidden or shown depending on which other posts are on the page.
- If the `TimelineHome` call fails, its error replaces a drop from the other level.

These are facts about the code. The proofs do not say how often they occur or whether they are intended.

## Mutes

Both levels drop a post when the signed-in viewer mutes its author, and drop a repost when the viewer turned off that account's reposts (`mute_blocks`). Neither reads muted keywords (`no_keyword_rule`).

| Who is muted | For You | Following |
|---|---|---|
| The post's author | Home Mixer's mute list and visibility | Visibility only |
| The author of the original, the quote or an ancestor | Visibility only | Visibility only |
| An account whose reposts are off | Visibility only | Visibility only |
| A keyword | Home Mixer's filters only | Home Mixer's filters only |

If a returned RPC saw the mute, both feeds honour it, unless the call for the post itself failed (`mutes_honoured`).

A failed mute lookup is different. The service marks the evaluation as partial, but `FilterTweets` sends a plain `Allow` (`failed_lookup_reads_allowed`). Nothing in the reply shows the failure. In the example `failed_lookup_by_feed`:

| | Following | For You | For You, mute list empty |
|---|---|---|---|
| The lookup worked | Hidden | Hidden | Hidden |
| The lookup failed | **Shown** | Hidden | **Shown** |

The last column stands for a mute list that did not load. Home Mixer then keeps an empty list.

## Batches

A batch equals single requests if every RPC returns and finds the same facts for the post (`batch_equals_single`). Without that it can fail. In `batches_can_differ` a muted post is dropped when asked alone, and allowed when it is 51st and the second RPC's mute lookup failed. So the second half of obligation `visibility-service-2` holds only with those two conditions.

## How it is tied to the source

1. 17 source files must match their SHA-256 hashes.
2. X's `filter_tweets`, `evaluate_tweets`, `filter_search`, chunk planner, converters, both hydrators and both filters are compiled together. They call a scripted service whose RPCs fail one by one and whose replies are short, reordered, repeated or padded.
3. Lean must give the same answers on 160 `filter_tweets` calls, 320 pages, 221 `evaluate_tweets` calls and 80 searches, and on one table of outcomes and reasons. The script fails if the cases miss the branches that matter.
4. The mute stakes, the edge rule, the position of the filters and which pipelines load the mute list are read as text.
5. No compiler warnings or `sorry`. Axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

As a separate trial, 25 deliberate mistakes were put into the Rust copy one at a time. The first run missed one, because the padded ID was never printed. The case was fixed and all 25 are now caught. That trial is not part of the script.

## Limits

- **Rules to response is a theorem about the model.** The rules and the client were each run against Rust, in two different checks. No test runs the real service, client and Home Mixer together.
- **Hydration inside the service.** Which facts an RPC finds is an input here. The mute example uses a small hand-written version of `edges_and_failed`, which was read and not run.
- **Execution.** Timeouts, retries and cancellation only appear as a failed RPC. The stand-in for `join_all` runs the RPCs one after another.
- **Stand-ins.** The generated protobuf types, the RPC wrapper, `anyhow` and `futures` are not published with the release and are replaced. Reason numbers 0 to 7 are assumed to be the known ones. Decoding of Thrift result states is replaced by a length test.
- **The Strato client.** Only its table from reason to action is compared. The hydrators are run with the newer client, which is the default.
- **Deleted ancestors.** `Filters.lean` has no field for `tombstone_ancestor_ids`. Here a function of the post ID supplies them.
- **`filter_notifications`.** Its outcome decoder is compared. Its request building is not modelled.
- **Retrieval, blending and ads** are outside this file, as in [`FilterComposition.md`](FilterComposition.md#limits). Phoenix Scores has no visibility step.
