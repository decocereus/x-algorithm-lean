# Filters and missing data

[FilterMissing.lean](../FilterMissing.lean), [FilterMissingProof/](../FilterMissingProof), [checks/FilterMissing.py](../checks/FilterMissing.py)

**Status: draft.** When this was written, no file here had been compiled, the check had not been run, and nobody had reviewed it. "Proven" below means that a theorem and a proof are written down. It counts only once `VerifyAll.py` passes.

The question is `candidate-hydration-3`: what do filters do with a post if a hydrator failed or found nothing, and is a post kept if its visibility lookup fails? Nothing here discharges it.

## A failed visibility lookup

`VFCandidateHydrator` (Phoenix) and `VFFollowingCandidateHydrator` (Following) write `visibility_action`, `visibility_reason` and `drop_ancillary_posts`. `VFFilter` and `AncillaryVFFilter` read the first and the third.

| The lookup | Action after it | Flag after it | Is the post kept? |
| --- | --- | --- | --- |
| failed | as before | as before | if the **old** values let it |
| failed, and both were empty | empty | empty | yes |
| answered, without an entry for this post | empty | from the attached posts | if no attached post is dropped |
| answered with an action | that action | from the attached posts | if neither says drop |

Empty fields are sufficient for the post to pass both visibility filters. An earlier Allow decision with no drop flag also lets it pass. An earlier Drop decision still removes it. The theorems have the old values as variables (`for_you_failed_lookup`, `following_failed_lookup`), and the empty case has its condition written out (`for_you_failed_and_empty_kept`).

**Can earlier values survive?** The public code suggests a possible route through the cache. The proof does not establish that this happens in a real request.

- The two fields are part of what is [serialized with a post](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/candidate.rs#L165-L170).
- `RedisPostCandidateCacheSideEffect` stores posts after a request, and `CachedPostsSource` returns them as candidates in a later one. Whether an earlier verdict reaches the next lookup depends on which fields survive that round trip.
- Posts that were selected had passed both filters, so an old verdict that drops them is unlikely. It is not excluded here, and posts that were not selected are stored too.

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

In most others the post is kept. That includes a post for subscribers whose author was not loaded, a video without durations, and a post whose author blocks the viewer if that was not looked up.

**Missing and zero can differ.** In `NewUserMinEngagementFilter` a condition holds for a missing count of views, and fails for a count of zero.

### Still open

- **`TopicIdsFilter`**: no reader here takes its `HashMap` and set operations. By reading, a post without `filtered_topic_ids` is removed if the viewer excluded topics, and kept by a bulk topic request that excludes none. This one matters most, since it removes posts for a failed lookup.
- **`InvalidConversationModuleFilter`**: calls `select_conversation_modules`, which is not read. `Filters.lean` has a model written by hand.
- **`NewUserMinEngagementFilter`** and **`ZeroFavCodivertFilter`**: only their helpers. By reading, the first keeps a post whose network is missing, and the second one without a served type.
- **`PushToHomeDedupFilter`, `AdAdjacentServedFilter`, `VideoCarouselFilter`**: run elsewhere from their text, with no theorem about missing fields.

## What is assumed

- **Two evaluators.** `TimelineProof` runs the hydrators and `Bridge` the filters. Both are written by hand. `Same` says that the post that the filters get has the values that the hydrator left.
- **The other hydrators of the stage** leave the two fields alone. `failed_through_stage` has this as a condition. `only_visibility_writes` supports it from their texts, but the two are not joined.
- **Following** is stated for its one hydrator, not through its stage.
- **From other hydrators to other filters** there is no chain. The theorems start from a field that is missing, whatever made it so.
- **Arbitrary functions**: the visibility client, the Bloom filter, the tokenizer and matcher, `holdout_bucket`, the decoder of post IDs. They write nothing and return.
- **The reader** in `Reader.lean` turns variants of three enums into strings and shows `Bridge.accepts` a changed copy of two constructs. Its head says why. `Inventory/Audit.lean` does not know it, so all claims are at level `model`.

`checks/FilterMissing.py` compares the 17 texts with upstream. Equal text says nothing about its meaning, and nothing here was compared with compiled Rust.
