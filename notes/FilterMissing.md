# Filters and missing data

[FilterMissing.lean](../FilterMissing.lean), [FilterMissingProof/](../FilterMissingProof), [checks/FilterMissing.py](../checks/FilterMissing.py)

**Status: not accepted. The Kernel job failed, and the repair has not been compiled.** Run [51503701094](https://github.com/decocereus/x-algorithm-lean/actions/runs/51503701094) on Linux checked commit `042d8643` with Lean 4.37.1 on 24 December 2026.

| Part | Result |
| --- | --- |
| `checks/FilterMissing.py` | Passed. The 17 texts match upstream, and an altered copy of each is refused |
| `Reader`, the five `Source` files, `Common`, `Defaults`, `Lookup`, `Engagement` | Compiled, audited for axioms and replayed. No axioms besides `propext`, `Classical.choice` and `Quot.sound` |
| `Holdout`, `Muted`, `Seen`, `Retweets` | Failed in proof steps. These were changed after the run, and no statement was |
| `Table.lean`, `FilterMissing.lean` | Skipped, because they import the four. They have never been compiled |

So the theorems about a failed visibility lookup have passed in `Lookup.lean`, but not under the names that the claims use, which are in `FilterMissing.lean`. "Proven" below means that a theorem and a proof are written down. It counts only once a run passes with all files. An agent has reviewed the statements, and no person has.

The question is `candidate-hydration-3`: what do filters do with a post if a hydrator failed or found nothing, and is a post kept if its visibility lookup fails? Nothing here discharges it.

## A failed visibility lookup

`VFCandidateHydrator` (Phoenix) and `VFFollowingCandidateHydrator` (Following) write `visibility_action`, `visibility_reason` and `drop_ancillary_posts`. `VFFilter` and `AncillaryVFFilter` read the first and the third.

| The lookup | Action after it | Flag after it | Is the post kept? |
| --- | --- | --- | --- |
| failed | as before | as before | if the **old** values let it, also if an attached post is to be dropped |
| failed, and both were empty | empty | empty | yes |
| answered, without an entry for this post | empty | from the attached posts | if no attached post is dropped |
| answered with an action | that action | from the attached posts | if neither says drop |

Empty fields are sufficient for the post to pass both visibility filters. An earlier Allow decision with no drop flag also lets it pass. An earlier Drop decision still removes it. The theorems have the old values as variables (`for_you_failed_lookup`, `following_failed_lookup`), and the empty case has its condition written out (`for_you_failed_and_empty_kept`).

**Can earlier values survive?** The public code suggests a possible route through the cache. The proof does not establish that this happens in a real request.

- The two fields are part of what is [serialized with a post](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/candidate.rs#L165-L170).
- `RedisPostCandidateCacheSideEffect` stores posts after a request, and `CachedPostsSource` returns them as candidates in a later one. Whether an earlier verdict reaches the next lookup depends on which fields survive that round trip.
- By reading, this route does not bring back a verdict that drops a post. The [pipeline](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs) looks posts up after the selection. What the two filters remove is not handed to the cache, and posts that were not selected were not looked up in that request. The side effect is off in a request that itself started from the cache. None of this is proven, and other ways for old values to get in were not searched for.

An attached post is a quoted or reposted post or an ancestor. If only its lookup failed, it does not count as dropped.

## All filters

[Table.lean](../FilterMissingProof/Table.lean) has a line for each of the 35 types. The kernel compares the list with the parsed constructors: 42 places in six pipelines, none left out. It does not check what a line says. The status was given by hand.

| Status | Types | Places |
| --- | ---: | ---: |
| a theorem says what a missing field does | 26 | 33 |
| reads no field that can be missing | 2 | 2 |
| run from its text, missing data not stated apart | 3 | 3 |
| helpers only | 2 | 2 |
| nothing from the text | 2 | 2 |

**A missing field removes the post** in three filters: `CoreDataHydrationFilter` (author 0), `AgeFilter` (no creation time) and `OONRetweetReplyFilter` (an answer without ancestors, also from an account that the viewer follows). In `ViewerMutedKeywordFilter` it can: an empty text goes to the matcher, which is not published. `FollowingViewerMutedKeywordFilter` skips empty texts.

Many others keep the post. That includes a post for subscribers whose author was not loaded, a video without durations, and a post whose author blocks the viewer if that was not looked up.

**In some, a missing field changes what is compared**, and the post can go because of that. Without a network, `PreviouslySeenPostsFilter` gives no exemption from the lists of the viewer's other accounts. In `DedupConversationFilter` a missing score counts as 0 and can lose to another post. In `InventoryHoldoutFilter` a repost without its ID gets the setting for originals. The filters that compare IDs use the post's own.

**Missing and zero can differ.** In `NewUserMinEngagementFilter` a condition holds for a missing count of views, and fails for a count of zero.

### Still open

- **`TopicIdsFilter`**: no reader here takes its `HashMap` and set operations. By reading, a post without `filtered_topic_ids` is removed if the viewer excluded topics, and also by a request for one to six topics. A request for more than six that excludes none keeps it. This one matters most, since it removes posts for a failed lookup.
- **`InvalidConversationModuleFilter`**: calls `select_conversation_modules`, which is not read. `Filters.lean` has a model written by hand.
- **`NewUserMinEngagementFilter`** and **`ZeroFavCodivertFilter`**: only their helpers. By reading, the first keeps a post whose network is missing, and the second one without a served type.
- **`PushToHomeDedupFilter`, `AdAdjacentServedFilter`, `VideoCarouselFilter`**: run elsewhere from their text, with no theorem about missing fields.

## What is assumed

- **Two evaluators.** `TimelineProof` runs the hydrators and `Bridge` the filters. Both are written by hand. `Same` says that the post that the filters get has the action and the flag that the hydrator left. It compares nothing else, not even the ID or the place in the list. That it is the same post is for the reader to supply.
- **The other hydrators of the stage** leave the two fields alone. `failed_through_stage` has this as a condition. `only_visibility_writes` supports it from their texts, but the two are not joined. If a hydrator that ran panics, so does the stage, and then no post reaches the filters. The theorem allows for that and does not exclude it.
- **Following** is stated for its one hydrator, not through its stage. `following_failed_lookup` is about `apply`, for any reply. That the parsed `fetch` hands on the client's reply is `following_fetch` in `Lookup.lean`, which no claim lists.
- **From other hydrators to other filters** there is no chain. The theorems start from a field that is missing, whatever made it so.
- **Arbitrary functions**: the visibility client, the Bloom filter, the tokenizer and matcher, `holdout_bucket`, the decoder of post IDs. They write nothing and return.
- **The reader** in `Reader.lean` turns variants of three enums into strings and shows `Bridge.accepts` a changed copy of two constructs. Its head says why. All claims are at level `model`. The run had a row for this reader in `Inventory/Audit.lean`, which raises none of them.

`checks/FilterMissing.py` compares the 17 texts with upstream. Equal text says nothing about its meaning, and nothing here was compared with compiled Rust.
