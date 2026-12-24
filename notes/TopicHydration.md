# From `FilteredTopicsHydrator` to `TopicIdsFilter`

[TopicHydration.lean](../TopicHydration.lean), [TopicHydrationProof/](../TopicHydrationProof), [checks/TopicHydration.py](../checks/TopicHydration.py)

**Status: a draft.** Nothing here has been compiled, the comparison with Rust has not run, and no person has reviewed it.

[TopicFilter.md](TopicFilter.md) says what the filter does with a post whose labels are absent, empty or available. This note is about the step before: which of these a post has after the hydrator, and what the filter then does. It is a part of `candidate-hydration-3` and discharges nothing.

The theorems run the parsed text of `enable`, `experiment` and `apply`, and of the functions they call: `TopicFilteringExperiment::parse`, `topic_ids_for_experiment` and `resolve`. What `apply` leaves is given to the parsed text of `filter`.

## What `apply` writes

`apply` gets one lookup for each post (`written_fields`, `apply_result`):

| Lookup | `filtered_topic_ids` | `unfiltered_topic_ids` |
| --- | --- | --- |
| `None`: failed | **as before** | **as before** |
| `Some(None)`: nothing for this post | absent | absent |
| `Some(Some(a))` | the list of the chosen experiment in `a`, or absent | the unfiltered list in `a`, or absent if the chosen experiment is `Unfiltered` |

A post without a lookup stays as it was, and a lookup without a post is not used (`short_and_long`). The number and the order of the posts do not change.

**The experiment** (`experiment_result`) is `Unfiltered` with more than six topics or with any excluded one, whatever the parameters say. Else the first requested topic with an override decides, and without one the parameter `TopicFilteringId`. A name that is not known gives `Unfiltered`.

## What the filter then does

- **The lookup failed.** The old labels decide. If every lookup failed, the result is the same as without the hydrator (`failed_lookups`).
- **No data.** The old labels do not matter. The post is kept exactly if nothing is excluded and the request has no topics or more than six (`empty_lookup`). An answer whose list for the chosen experiment is absent or empty counts the same, even if its unfiltered list matches (`chosen_list_missing`).
- **Labels, one to six topics.** The list of the chosen experiment has to match. The way over the supertopic also needs the unfiltered list, and is closed if the chosen experiment is `Unfiltered` (`few_topics`).
- **Labels, more than six topics.** The unfiltered list decides (`many_topics`).
- **Labels, excluded topics.** The unfiltered list decides here too, also with one to six topics (`excluded_topics`). So one excluded topic can remove a post that does not have it: the filter now reads another list (`exclusion_changes_list`).

**The same topic twice.** The number of topics is the length of the list. One topic seven times is a request for more than six (`seven_copies`). Up to six, naming a topic again at the end changes nothing (`repeated_topic`). An excluded topic named again changes nothing, if `expand` depends only on the members of its set (`repeated_exclusion`).

**Order.** Kept posts stay in order. Removed posts are first those that the topics remove, then those that the excluded topics remove (`chain_result`, `removed_out_of_order`).

## What is arbitrary

- **The lookups.** Any list of them. The theorems do not say when a lookup fails.
- **The overrides.** `TopicFilteringOverrideMap::parse` is any table.
- **The topic functions** of `TopicIdExpansion`, all other fields of posts and requests, and the receiver of the metric.

## What is assumed

- **The evaluator** `Bridge.eval`, written by hand.
- **The reader.** [Reader.lean](../TopicHydrationProof/Reader.lean) rewrites two forms that the evaluator lacks. The closure `topic_ids` is put in where it is called. An arm that names a variant becomes a comparison with it, which is right because `PartialEq` of the enum is derived. The check compares that declaration with upstream.
- **`iter_mut`** of a slice and **`is_empty`** of a map, written by hand in [Context.lean](../TopicHydrationProof/Context.lean). The reader allows `iter_mut` only in the loop of `apply`, where its elements are only written to.
- **`Arc`** is left out. Its content is never changed here.
- The assumptions of [TopicFilter.md](TopicFilter.md) for the filter.

## What the check does

It compares the six texts and the declarations they rely on with upstream. It then compiles the unmodified hydrator, filter and candidate-pipeline crate, with stand-ins for the client, the cache and the byte format. Compiled Rust fetches, applies and filters. Lean gets the lookups and the overrides that Rust found, and must reach the same labels and the same two lists. The two ways in which the engine runs such a hydrator must leave the same labels as well.

There are 21 named requests with answers written down beforehand, 265 random ones, and 14 edited files. Each edit must change the answer to a named request, and Lean must follow. Samples do not prove that the hand-written functions are those of the standard library.

## Still open

- **When a lookup fails.** By reading, `decode_topics` gives `None` for an error of the client and for bytes that cannot be decoded, and `Some(None)` for empty bytes. A cached value is used again, and a failed lookup is not cached. No theorem says so.
- **A fetch that fails as a whole.** By reading, `apply_output` then does nothing.
- **The pipeline.** That it calls the filter with the posts the hydrator left, and that nothing between them writes the labels, is not proved.
- **The published tables**, and all other hydrators and filters of `candidate-hydration-3`.
