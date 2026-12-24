# `TopicIdsFilter` and missing topic labels

[TopicFilter.lean](../TopicFilter.lean), [TopicFilterProof/](../TopicFilterProof), [checks/TopicFilter.py](../checks/TopicFilter.py)

**Status: draft.** When this was written, no file here had been compiled, the check had not been run, and nobody had reviewed it. "Proven" below means that a theorem and a proof are written down. It counts only once `VerifyAll.py` passes.

The question is a part of `candidate-hydration-3`: what do filters do with a post whose data a hydrator did not find? For `TopicIdsFilter` that is a post without `filtered_topic_ids`. Nothing here discharges the target.

## The answer

`filtered_topic_ids` is absent (`None`), empty (`Some(vec![])`) or available. The filter treats absent and empty alike (`absent_is_empty`). The request decides what happens (`missing_labels`):

| Request | Absent or empty | Available: the post is kept if |
| --- | --- | --- |
| standard: no topics, nothing excluded | kept, the filter is off | always |
| one to six topics | **removed**, even if an unfiltered label matches | for some topic asked for, a filtered label is in its category, or an unfiltered label is and a filtered one is in its supertopic |
| more than six topics (bulk) | **kept** | a label was asked for, or is not a published topic |
| excluded topics only | **removed** | no label is excluded, itself or by the expansion |
| topics and excluded topics | **removed** | both conditions hold |

So a seventh topic lets posts without labels in (`seventh_topic`), and one excluded topic removes them all.

**Order.** Kept posts stay in the order given. Removed posts are first those that the topics of the request remove, then those that the excluded topics remove from the rest, each group in the order given (`filter_result`). The whole list of removed posts can therefore be out of order: `removed_out_of_order` has an example. No post is lost or doubled.

## Arbitrary inputs

- **`TopicIdExpansion`**: `expand`, `all_production_topic_ids`, `category_ids` and `expand_supertopic` are any functions. The theorems hold for every topic table, and say nothing about which topics the published one joins. Only `published_model` names tables: with those of [Filters.lean](../Filters.lean) the text does what the model there does. Those tables are written by hand and compared with compiled Rust on samples.
- **Every other field** of a post and of the request.
- **The receiver of the metric**: there or not.

## What is assumed

- **The evaluator.** `Bridge.eval` runs the trees and is written by hand.
- **Linked functions.** `Bridge.eval` has no `HashMap`, `HashSet::difference`, `extend` between sets, `as_deref`, `slice::from_ref`, `to_string` or statistics. [Context.lean](../TopicFilterProof/Context.lean) gives them by hand. A set is a list of its members, in which one may occur twice. The filter only asks a set for a member, builds a set from it or extends it. `incr` returns and changes nothing in the filter.
- **The reader.** `Bridge.accepts` refuses `collect` into a `HashMap`. [Reader.lean](../TopicFilterProof/Reader.lean) shows it `Vec` there, and in return refuses a text that uses such a variable for anything but `get(&key)`. The tree in the theorems has the text as written. `Inventory/Audit.lean` does not know this reader, so the claims are not at level `source`.

## What the check does

It compares the five texts with upstream byte for byte. It then compiles the unmodified filter with the stand-ins of `checks/Filters.py`, and compares the answer of `enable` and both lists, in order, with the text run in Lean and with the specification. The requests cover each row of the table above, with counts of what was kept and removed. Eleven edited filters are compiled too. Each must change the answer to a named request, and Lean must follow it. Two of the edits change what happens to absent labels, two what happens to empty ones, one the limit of six and one the order of the removed posts.

Samples do not prove that the linked functions are those of the standard library.

## Still open

- **From the hydrator to the filter.** By reading, [`FilteredTopicsHydrator`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/filtered_topics_hydrator.rs#L97-L121) writes nothing to a post whose lookup failed, and `None` to one that has no topics. So after a failed lookup the filter sees the old labels, which are absent if nobody wrote them before. No theorem here says so, and none joins the hydrator, the cache or the stages between to this filter.
- **Why the labels are missing** cannot be seen by the filter. A failed lookup and a post without topics are the same to it.
- **The published tables** are not read from their text.
- **`TopicFilteringOverrideMap`**, in the same file, is not covered. It chooses the experiment whose labels the hydrator writes.
- **The other filters** that read data which a hydrator may not have found. This note is about one filter.
