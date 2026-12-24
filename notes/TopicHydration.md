# From `FilteredTopicsHydrator` to `TopicIdsFilter`

[TopicHydration.lean](../TopicHydration.lean), [TopicHydrationProof/](../TopicHydrationProof), [checks/TopicHydration.py](../checks/TopicHydration.py)

**Status: the comparison with Rust passes. The theorems are not accepted yet.** [Run 51518694006](https://github.com/decocereus/x-algorithm-lean/actions/runs/51518694006) tested commit `a25e6358192a13dcf8f4f4a7fc37b0b6585b86d7` on 24 December 2026, on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1.

- **Rust:** both jobs passed. [The check](#what-the-check-does) compared the runs of the texts and the specification with compiled Rust.
- **Proofs:** the job failed. Of `TopicHydration.lean` and the 153 modules it needs, 151 passed the build, the axiom audit and the kernel replay. `TopicHydrationProof/Rules.lean` stopped in `override_turn`, where Lean could not infer a type. So `TopicHydrationProof/Run.lean` and `TopicHydration.lean`, which has the 19 theorems, were not compiled.

The step has been repaired since, and two steps in `Run.lean` were written out as a precaution. No statement changed. The check changed in one place, described below. None of this has been compiled or run after that. What this note says of the theorems counts only once `VerifyAll.py` passes. An agent has reviewed the statements, and no person has.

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

It compares the six texts and the declarations they rely on with upstream. It then compiles the unmodified hydrator, filter and candidate-pipeline crate, with stand-ins for the client, the cache and the byte format. Compiled Rust fetches, applies and filters. Lean gets three things from Rust: the name of the experiment in the parameters, the overrides and the lookups. It does not get the labels or the two lists, and must reach the same ones. The two ways in which the engine runs such a hydrator must leave the same labels as well.

There are 21 named requests with answers written down beforehand, 265 random ones, and 14 edited files. Each edit must change the answer to a named request, and Lean must follow. For the two edits that change how a lookup is decoded, Lean follows only because it gets the lookups. Samples do not prove that the hand-written functions are those of the standard library.

**One edit was tested too weakly in that run.** The harness reads the overrides through `resolve`. With the edit "overrides are not used" it found none, so Lean agreed whatever its text said. The check now gives Lean the overrides of the unmodified code for the two edits of `resolve`.

**What the stand-ins leave out:**

- **The cache is never hit.** Every call gets a new hydrator, and one fetch asks the cache before it writes to it. The times to live are computed and not used.
- **Decoding** can fail only before the fields are read. The published `from_thrift` calls `unwrap` on every step, and no request makes one of them fail.

## Still open

- **Where old labels come from.** By reading, `PostCandidate` keeps both label fields when it is written to the cache of scored posts and read back as a candidate. The key of that cache gets the topics of the request and not the excluded ones. No theorem says that a post has labels before the hydrator.
- **When a lookup fails.** By reading, `decode_topics` gives `None` for an error of the client and for bytes that cannot be decoded, and `Some(None)` for empty bytes. A cached value is used again, and a failed lookup is not cached. No theorem says so.
- **A fetch that fails as a whole.** By reading, `apply_output` then does nothing. Also by reading, this hydrator does not get there: `fetch_cached` fails only if the number of values is wrong, and `fetch_values` gives one for each post it is asked for.
- **The pipeline.** The theorems run `apply` and `filter` also for a request for which `enable` is false. That the pipeline skips them then, that it calls the filter with the posts the hydrator left, and that nothing between them writes the labels, is not proved.
- **The published tables**, and all other hydrators and filters of `candidate-hydration-3`.
