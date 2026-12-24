# Missing data in the compiled filters

[checks/FilterMissingRust.py](../checks/FilterMissingRust.py). The theorems are described in [FilterMissing.md](FilterMissing.md).

**Status: the whole check passes, all eight parts and all fourteen edits.** It ran in [run 51512890207](https://github.com/decocereus/x-algorithm-lean/actions/runs/51512890207) on Linux on 24 December 2026, with Lean 4.37.1 and Rust 1.97.1, on commit `271f8732` against X's pinned source. An agent reviewed the result, and no person has. The four visibility parts had passed alone before, in [run 51507692879](https://github.com/decocereus/x-algorithm-lean/actions/runs/51507692879), with the same counts.

It runs X's published Rust and Lean on the same posts. It is a comparison on samples. It proves nothing, supports no claim in the inventory, and discharges no target.

## A failed visibility lookup

A post enters `VFCandidateHydrator` (For You) or `VFFollowingCandidateHydrator` (Following) with an old action and an old flag. `VFFilter` and `AncillaryVFFilter` run after it.

| Input | Posts |
| --- | --- |
| Every combination of the values below | 5,184 single posts |
| Random pages, with a scripted client | 900 pages of 1 to 8 posts |
| Random pages, with X's `XaiVfClient` and RPCs that fail | 1,500 pages of 1 to 8 posts |

The combinations are: both feeds, nine answers (**failed**, **no entry**, seven actions), eight old actions (none, `NotEvaluated`, `Allow`, `Drop`, `Interstitial`, `Downrank`, `Tombstone`, `Avoid`), three old flags (none, false, true), three values of `in_network`, and four states of a quoted post (none, failed, allowed, dropped).

Failed and no entry are different inputs. After a failure the old values must stay and decide. Without an entry the action must be empty, and the flag must come from the attached posts.

What must agree with the compiled Rust:

1. For single posts, an expectation written in Python from reading the Rust. It gives the action, the flag and the decision, and which lookups failed. It does not give the reason.
2. The parsed text of the hydrators and the filters. This uses nothing from `FilterMissingProof`.
3. What the theorems of `Lookup.lean` speak about: `forYouSlot`, `following`, `newAct`, `newDrop` and `stays`.

2 and 3 compare which lookups failed, all nine fields of each post, and what both filters keep and remove, in order.

### What the run found for visibility

| Part | Result |
| --- | --- |
| Compiled Rust against the Python expectation | agree on all 5,184 single posts |
| Eight edits of the Rust | each changes exactly the single posts that it is about |
| Compiled Rust against the parsed text in Lean | agree on the 5,184 posts and all 2,400 pages |
| Compiled Rust against the definitions of `Lookup.lean` | agree on the 5,184 posts and all 2,400 pages |

- **A failed lookup is decided by the old values.** Of the 576 single posts with one, 240 are kept and 336 removed. A failure alone neither keeps nor removes a post.
- **Failed and no entry are told apart.** In each feed, treating a failure as no entry changes 276 posts and decides 156 of them differently. The opposite edit has the same counts, on the posts without an entry.
- **The pages** hold 3,393 failed lookups, 2,095 of them from failed RPCs of X's client. Every pair of old action and old flag occurs with a failure, in both feeds and with both clients.

The check compiles the Lean modules that it needs with warnings as errors. It does not audit axioms or statements. The Kernel job of the same run did that, with `VerifyAll.py`.

## Six more filters

Posts with and without the fields that the filter reads. The compiled filter, its parsed text, and the condition in its theorem must agree.

| Filter | Missing field |
| --- | --- |
| `PreviouslySeenPostsFilter` | repost ID, parent ID, `in_network` |
| `FavHoldoutFilter` | like count |
| `InventoryHoldoutFilter` | repost ID, parent ID |
| `FollowingRetweetDeduplicationFilter` | repost ID |
| `ViewerMutedKeywordFilter` | text (empty, since the field is a `String`) |
| `FollowingViewerMutedKeywordFilter` | text, quoted text, ancestor texts |

### What the run found for the six filters

They agree on every list:

| Module | Filters | Lists | Posts | Posts decided differently after the edit |
| --- | --- | ---: | ---: | --- |
| `Seen.lean` | `PreviouslySeenPostsFilter` | 36 | 432 | 11 |
| `Holdout.lean` | `FavHoldoutFilter`, `InventoryHoldoutFilter` | 162 | 2,064 | 12 and 70 |
| `Retweets.lean` | `FollowingRetweetDeduplicationFilter` | 305 | 2,019 | 1,358 |
| `Muted.lean` | `ViewerMutedKeywordFilter`, `FollowingViewerMutedKeywordFilter` | 42 | 504 | 27 and 52 |

The check also tests facts about missing fields on the compiled Rust alone. For example, all 120 posts without a like count and all 1,011 without a repost ID were kept, and 9 posts with an empty text were removed, because the stand-in matcher matched it. These are counts of made-up posts. They say nothing about how often this happens on X.

## Controls

Fourteen edits of the Rust are compiled too. The check fails if an edit changes nothing, or changes a post that it is not about.

- Visibility, eight edits. In each feed, a failure counts as no entry, and no entry counts as a failure. The others: the flag is not written, `VFFilter` drops a post without an action, `VFFilter` keeps `NotEvaluated`, and `AncillaryVFFilter` drops a post without a flag. For each one the check knows exactly which of the 5,184 posts must change, and some must be kept or removed differently.
- Six filters, one edit each. For example, a missing like count counts as 5,000.

## Stand-ins and assumptions

- **Not published, replaced:** the RPC wrapper and the generated types, `anyhow`, `futures`, the feature switches, the Bloom filter, the tokenizer and the keyword matcher. They come from `checks/VisibilityFlow.py` and `checks/Filters.py`. The prefilter of the matcher rejects texts that match, on purpose.
- **The framework:** only the text of `update_all` runs. `run`, `checked_len`, the stages and the other hydrators do not. For Following, `fetch` and `apply` are called one after the other.
- **From hydrator to filter:** the two Lean evaluators have different values. `toBridge` in the check turns one into the other. The theorems of `Lookup.lean` assume this as `Same`. [VisibilityTransfer](VisibilityTransfer.md) proves `Same` for a conversion of its own, and its check found that both conversions read these samples alike. `toBridge` takes a post only if its action and its flag print exactly as the values that `Same` asks for, with the full name of the enum and the data of `Drop`, and otherwise the check fails. In the run it took every post. An `example` in the runner has Lean check that `toBridge` writes each of the seven actions as `Same` does (`actB a = actV a`). The rest is a test on the samples. It does not prove `Same`, and `Same` is about these two fields only.
- **No entry:** `XaiVfClient` has an entry for every post that it was asked for, also after a failed RPC. The check asserts this on its pages. So "no entry" comes only from the scripted client here. Whether the Strato client can leave out a post depends on code that is not published.
- **Old values:** the check puts them in. It does not show that a post in production has any, or how often a lookup fails there.
- `holdout_bucket` in Lean is the one of `Filters.lean`. It is compared through the decisions only.

## Not covered

- The switch to the Strato client. `checks/TimelineRules.py` covers it.
- `TopicIdsFilter`, `InvalidConversationModuleFilter`, and the `filter` methods of `NewUserMinEngagementFilter` and `ZeroFavCodivertFilter`. No theorem about missing data exists for these.
- The filters in `Engagement.lean` and `Defaults.lean`.
- Which hydrator leaves which field empty, except for visibility.
