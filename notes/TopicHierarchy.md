# X's topic tables, from their text to the filter

[TopicHierarchy.lean](../TopicHierarchy.lean), [TopicHierarchyProof/](../TopicHierarchyProof), [checks/TopicHierarchy.py](../checks/TopicHierarchy.py)

**Status: a draft. Lean has not compiled it, and the comparison with Rust has not run.** What follows is what the files state. No person has reviewed them.

[TopicFilter.md](TopicFilter.md) and [TopicHydration.md](TopicHydration.md) hold for arbitrary topic functions. Their published instance used tables that were typed by hand into `Filters.lean`. This part starts from the text of the whole block `impl TopicIdExpansion` in `home-mixer/filters/topic_ids_filter.rs`: 119 constants and six functions. It discharges nothing.

## What the theorems say

- **Every number.** `category_ids`, `supertopic`, `expand_supertopic` and `resolve_first`, run from their texts, give what `Filters.lean` gives for every number, also one that is no topic (`lookups_result`).
- **Every set.** `expand` and `all_production_topic_ids` give a set with the members that `Filters.lean` gives, whatever the order of the loop and however often a topic is named (`expand_result`, `production_result`).
- **The filter.** With the functions of the texts it does the same as with the tables of `Filters.lean`, for every request and all posts, in the same order (`linked_functions`, `filter_same`, `model_same`). The same holds behind the hydrator, for all lookups and overrides (`chain_same`, `one_post`).
- **A condition is gone.** `TopicHydration.repeated_exclusion` assumes that `expand` depends only on the members of its set. The published one does (`repeated_exclusion`).

**No mismatch was found** between the text and `Filters.lean`: the same constants, rows, numbers and order. This was seen by a comparison of the two texts. The kernel is to confirm it (`categories_model`, `parents_model`, `asked_model` in [Tables.lean](../TopicHierarchyProof/Tables.lean)).

## What is in the tables

- 90 topics have a category and 83 have a supertopic. None is in two arms (`table_sizes`).
- **Four groups:** `SCIENCE_TECHNOLOGY`, `ENTERTAINMENT`, `BUSINESS_FINANCE` and `SPORTS`. A group is not in its own category, and not among the published topics. All 115 other constants are (`published_topics`).
- **A number that is no constant** has no category, is its own supertopic, expands to itself and is not published (`unknown_number`).
- **The supertopic goes one step up.** That of `XAI_NBA` is `XAI_BASKETBALL`, and that of `XAI_BASKETBALL` is `XAI_SPORTS_REAL` (`topic_facts`).

## What this does to a post

A post has two lists of labels: one from the chosen experiment, here `PostBased50Pct`, and the unfiltered one. The labels below are made up. **Nothing here says which labels X gives to a post, or what people ask for.**

| Asked for | Excluded | Chosen list | Unfiltered list | Post | Theorem |
| --- | --- | --- | --- | --- | --- |
| AI | | technology | AI | kept | `ai_over_technology` |
| AI | | software development | AI | **removed** | `ai_over_technology` |
| AI | | technology | software development | removed | `ai_over_technology` |
| NBA | | WNBA | NBA | **kept** | `nba_over_basketball` |
| NBA | | sports (`XAI_SPORTS_REAL`) | NBA | removed | `nba_over_basketball` |
| AI | | AI | software development | kept | `excluded_sports_both_ways` |
| AI | the group sports | AI | software development | **removed** | `excluded_sports_both_ways` |
| AI | | software development | AI | removed | `excluded_sports_both_ways` |
| AI | the group sports | software development | AI | **kept** | `excluded_sports_both_ways` |
| | soccer | | UEFA Champions League | removed | `excluded_soccer` |
| | soccer | | Premier League | **kept** | `excluded_soccer` |
| | the group sports | | Premier League | removed | `excluded_soccer` |

- **AI and software.** If only the unfiltered list has AI, the chosen list needs the supertopic, technology. Software development has the same supertopic and does not help. For the NBA a sibling does help, because the category of basketball lists the WNBA.
- **An excluded topic that the post does not have** can remove the post, and can also bring it back. With an excluded topic the hydrator writes the unfiltered list in place of the chosen one.
- **To exclude soccer** covers the leagues in its category. The Premier League and Serie A have soccer as their supertopic and are not in that category.
- **A group as a label.** A post whose only label is the group does not answer a request for that group. To exclude the group removes it (`group_as_label`).
- **More than six topics.** One unfiltered label that is not published, an unknown number or a group, is enough to keep the post, whatever was asked for (`unpublished_label`).
- **An unknown topic, asked for alone,** needs that same number in the chosen list (`unknown_request`).

These are facts about the code at one commit. They do not say how often such posts or requests occur, that a kept post is shown, or what an author should do.

## What is trusted

- **The evaluator** `Bridge.eval`, written by hand.
- **The reader.** [Reader.lean](../TopicHierarchyProof/Reader.lean) rewrites three things: an arm with constants becomes a comparison with them, a `for` over a borrowed `HashSet` becomes a call of `visited'`, and a constant of the block gets its name `Self::A`. The parser runs in the kernel (`parsed_texts`).
- **By hand in [Context.lean](../TopicHierarchyProof/Context.lean):** `visited'`, which gives the members of a set in an arbitrary order, and `into` of an array.
- **A set is a list.** Its order means nothing. `Visits order` says that a loop leaves no member out and adds none.
- **How the filter calls the functions.** The theorems about the filter take the functions as values, and `linked_functions` says that these do what the texts do on a number and on a set. The check runs the filter with the texts themselves.
- The assumptions of the two notes above.

The tables that Lean reads from the trees are not trusted: [Shape.lean](../TopicHierarchyProof/Shape.lean) builds each tree again from them, and the kernel compares.

## What the check does

It is written and **has not run**. The seven texts must be the whole block upstream. The unmodified hydrator and filter are compiled with the stand-ins of `checks/TopicHydration.py`. Rust then answers for all 119 constants, 11 other numbers, 48 sets, 22 named questions and 200 random requests. A separate reading of the declaration in Python must give the same tables. Lean must give the same answers from the texts, with loops that visit a set forwards and backwards. Nine edited files must each change a named answer, and Lean must follow. `--rust` leaves Lean out.

## Still open

- How posts get their labels, and which requests the apps send.
- What the names of the topics mean. The filter compares numbers.
- Other users of these tables, and all that TopicHydration.md lists as open.
