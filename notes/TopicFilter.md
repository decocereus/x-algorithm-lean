# `TopicIdsFilter` and missing topic labels

[TopicFilter.lean](../TopicFilter.lean), [TopicFilterProof/](../TopicFilterProof), [checks/TopicFilter.py](../checks/TopicFilter.py)

**Status: the 12 theorems are checked, and the comparison with Rust passes.** All three jobs of [run 51513593356](https://github.com/decocereus/x-algorithm-lean/actions/runs/51513593356) passed on 24 December 2026, on commit `d5cfb22718820b67069825fb895e4e5642c81eae`, on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1.

- **Proofs:** `TopicFilter.lean` and the 145 modules it needs passed the build, the axiom audit and the kernel replay. The axioms are `propext`, `Classical.choice` and `Quot.sound`. The 29 claim files of these modules were read. This job reads no upstream source, so it gives no coverage result, and it is not a run of the whole repository.
- **Rust:** both jobs passed. [The check](#what-the-check-does) compared the runs of the texts and the specification with compiled Rust.

The [run before](https://github.com/decocereus/x-algorithm-lean/actions/runs/51510635063) stopped at one step of `own_run` in `TopicFilterProof/Run.lean`. That step was repaired, and three variables in the theorems were given their types. No statement changed in meaning. The Lean files and the check are those of the tested commit. Only this note and the gaps of the claims were changed after it.

The theorems are about the parsed text, with a meaning of Rust that is written by hand in Lean. For compiled Rust the evidence is samples. An agent has reviewed the statements, and no person has.

The question is a part of `candidate-hydration-3`: what do filters do with a post whose data a hydrator did not find? For `TopicIdsFilter` that is a post without `filtered_topic_ids`. Nothing here discharges the target.

## The answer

`filtered_topic_ids` is absent (`None`), empty (`Some(vec![])`) or available. The filter treats absent and empty alike (`absent_is_empty`). The request decides what happens (`missing_labels`):

| Request | Absent or empty | Available: the post is kept if |
| --- | --- | --- |
| standard: no topics, nothing excluded | kept, the filter is off | always |
| one to six topics | **removed**, even if an unfiltered label matches | for some topic asked for, a filtered label counts as it, or an unfiltered label does and a filtered one is in its supertopic |
| more than six topics (bulk) | **kept** | a label is in `expand` of the topics asked for, or is not in `all_production_topic_ids` |
| excluded topics only | **removed** | no label is excluded, itself or by the expansion |
| topics and excluded topics | **removed** | both conditions hold |

A label counts as a topic if it is in the topic's `category_ids`, or is the topic itself if it has none. The number of topics is the length of `topic_ids`, so a topic listed twice counts twice.

So a seventh topic lets posts without labels in (`seventh_topic`), and one excluded topic removes them all.

**Order.** Kept posts stay in the order given. Removed posts are first those that the topics of the request remove, then those that the excluded topics remove from the rest, each group in the order given (`filter_result`). The whole list of removed posts can therefore be out of order: `removed_out_of_order` has an example. No post is lost or doubled.

## Arbitrary inputs

- **`TopicIdExpansion`**: `expand`, `all_production_topic_ids`, `category_ids` and `expand_supertopic` are any functions. The theorems hold for every topic table, and say nothing about which topics the published one joins. Only `published_model` names tables: with those of [Filters.lean](../Filters.lean) the text does what the model there does. Those tables are written by hand and compared with compiled Rust on samples.
  By reading, the four group topics (`SCIENCE_TECHNOLOGY`, `ENTERTAINMENT`, `BUSINESS_FINANCE`, `SPORTS`) are not in their own categories. So with one to six topics a post labelled only with the ID of a group does not answer a request for that group by its filtered label. `expand` leaves these four out as well, and so does `all_production_topic_ids`.
- **Every other field** of a post and of the request.
- **The receiver of the metric**: there or not.

## What is assumed

- **The evaluator.** `Bridge.eval` runs the trees and is written by hand.
- **Linked functions.** `Bridge.eval` has no `HashMap`, `HashSet::difference`, `extend` between sets, `as_deref`, `slice::from_ref`, `to_string` or statistics. [Context.lean](../TopicFilterProof/Context.lean) gives them by hand. A set is a list of its members, in which one may occur twice. The filter only asks a set for a member, builds a set from it or extends it. `incr` returns and changes nothing in the filter.
- **The reader.** `Bridge.accepts` refuses `collect` into a `HashMap`. [Reader.lean](../TopicFilterProof/Reader.lean) shows it `Vec` there, and in return refuses a text that uses such a variable for anything but `get(&key)`. The tree in the theorems has the text as written. `Inventory/Audit.lean` does not know this reader, so the claims are not at level `source`.

## What the check does

It compares the five texts with upstream byte for byte. It then compiles the unmodified filter with the stand-ins of `checks/Filters.py`, and compares the answer of `enable` and both lists, in order, with the text run in Lean and with the specification. The requests cover each row of the table above, with counts of what was kept and removed. Eleven edited filters are compiled too. Each must change the answer to a named request, and Lean must follow it. Two of the edits change what happens to absent labels, two what happens to empty ones, one the limit of six and one the order of the removed posts.

The run compared 17 named and 292 random requests, and 24 of the random ones remove posts out of order. A separate job ran the same requests and edits on compiled Rust alone. The 17 named requests and the 11 edits have answers that were written down beforehand, and the random requests do not.

**The metric is not compared.** The stand-in for `global_stats_receiver` always gives none, so compiled Rust never enters that branch. Lean runs it with and without a receiver.

Samples do not prove that the linked functions are those of the standard library.

## Still open

- **From the hydrator to the filter.** By reading, [`FilteredTopicsHydrator`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/filtered_topics_hydrator.rs#L97-L121) writes nothing to a post whose lookup failed, and `None` to one that has no topics. So after a failed lookup the filter sees the old labels, which are absent if nobody wrote them before. No theorem here says so, and none joins the hydrator, the cache or the stages between to this filter.
- **Why the labels are missing** cannot be seen by the filter. If the field was empty before, a failed lookup and a post without topics are the same to it. So is a post whose topics have no list for the chosen experiment.
- **Which labels these are.** By reading, for more than six topics or any excluded topic the hydrator [chooses `Unfiltered`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/filtered_topics_hydrator.rs#L48-L55). Then `filtered_topic_ids` holds the unfiltered labels and `unfiltered_topic_ids` is `None`. The theorems take both fields as given.
- **The pipeline around it.** The theorems run `enable` and `filter`, and not the code that skips a filter that is off or the wrapper that records counts. Nothing is said about how often such requests or posts occur, or about how many people see a post.
- **The published tables** are not read from their text.
- **`TopicFilteringOverrideMap`**, in the same file, is not covered. It chooses the experiment whose labels the hydrator writes.
- **The other filters** that read data which a hydrator may not have found. This note is about one filter.
