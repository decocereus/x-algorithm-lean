# From a reply in Thunder to an account in the timeline

[TimelineOutput](TimelineOutput.md) follows a request to the encoded timeline, but assumes `Site.Sound`: no component reads what another one left. That is false for `FollowingRepliedUsersHydrator`, which reads the replies that `ThunderSource` saved. [ReplyContext](ReplyContext.md) covers that read and stops at the posts of Phoenix. `SharedTimeline.lean` joins the two. It assumes `Live.Sound`, where components may share state.

**The result, `answered`:** if a For You URT method comes back, it refused the request, or its answer is the encoded timeline that the text of `make_urt_timeline` gives for a feed. For that feed:

1. **Posts.** They are the posts in the result of the For You pipeline, in that order. With room for the sort indexes, each has one entry, in the same order and with its own ID.
2. **Origin.** Each post is made of a candidate that one run of Phoenix selected.
3. **Accounts.** The entry shows the accounts that the texts compute from the replies that Thunder gave while the sources of that same run were joined.

Two exceptions: the feed of a test user is empty, and if the encoder fails, the answer is an internal error.

An *account* here is a number under `user_ids` in a `TweetFacepile` of the answer. **Nothing here says that an app shows it, or that it changes reach.**

**The feature is off in this release.** [The switch](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L657-L674) is `false` by default. The maximum of posts with accounts is 0, so the switch alone names nobody (`nobody_at_limit_zero`). What X runs in production is not in the release.

**Level.** What the two marshallers do is `source`. The whole path is `differential`, because it assumes that both components see the same cell. A second agent has reviewed both claims, and no person has. They discharge no obligation.

## The way of an ID

| Step | Upstream | What happens |
| --- | --- | --- |
| Write | [thunder_source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L79) | Author and target of each reply go into `in_network_replies` |
| Read | [following_replied_users_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/following_replied_users_hydrator.rs#L66) | After the selection, up to three accounts go into the candidate |
| Post | [scored_posts_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L133) | `candidates_to_scored_posts` copies them |
| Kind of entry | [urt/mod.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/mod.rs#L77) | A post with ancestors or accounts becomes a conversation |
| Facepile | [convo_marshaller.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/convo_marshaller.rs#L121) | The accounts, cast to `i64`, under `MUTUAL_REPLIED` |

Lean parses each of these texts and runs it. The proof is in `SharedTimelineProof/`: `Cell` puts the shared cell into the server, `Feed` goes from Phoenix to the feed, `Faces` and `Path` through the marshallers, `Users` says which accounts, `Met` that the assumptions can be met, `Example` and `Requests` have requests that the kernel runs, and `Edited` has edited texts.

## When an entry has accounts

| Case | Accounts in the entry | Theorem |
| --- | --- | --- |
| The hydrator is on | One to three accounts, or none. Each wrote a reply to this post that Thunder gave in this run. The candidate has no parent ID. None is in the lists of blocked and muted accounts that the query has, and none wrote the post | `who_is_named` |
| It is on, and Thunder gave no posts (error, no channel, cached posts) | None | `nobody_without_posts` |
| It is on, and the maximum of posts is 0 or less | None | `nobody_at_limit_zero` |
| It is off | Those that the candidate had before. For a cached post that can be the accounts of an earlier request | `off_keeps_old` |

- **On** means that the switch is set and that at least 1,000 accounts follow the *viewer* (`when_on`). The exact rule, with the minimum of accounts and the maximum of posts, is `ruled`. Its two parts are described in [ReplyContext](ReplyContext.md).
- **Without accounts there is no facepile**, not an empty one (`facepile_text`).
- **An account need not have an entry of its own.** Its reply may have been filtered out later.
- **All posts of a conversation get the same accounts**, those of the last post (`module_text`). So an account can stand below a post that it did not reply to. In `accounts_above` account 50 replied to post 2 only, and stands below 1 and 2.
- **No parent ID does not mean no ancestors.** The hydrator looks at `in_reply_to_tweet_id`, the marshaller at `ancestors`. By reading, `CoreDataCandidateHydrator` clears the first for a post that its service does not have, and leaves the second.
- **An empty list of blocked accounts** can also mean that the lookup failed.
- **Old accounts** need a change between two requests. By reading, posts are cached for 180 seconds and per viewer. If the hydrator stays on, it removes the old ones and adds none.
- **Negative IDs** come back as they were sent, if they fit in an `i64`.

## Three things that are easy to mix up

- **What is returned.** The accounts are in the answer. That is proved, up to the encoder.
- **What is displayed.** Not known. The apps are not in the release.
- **What is ranked.** For **one given feed**, `make_urt_timeline` gives the same posts in the same order with the same sort indexes, whatever the accounts are (`ids_move_nothing`). That is about this function alone. Phoenix has selected before the hydrator runs. Its late filters and the filters and selector of For You run later. The theorem does not exclude that they look at the accounts. In the release none of them names the field, which the check finds by text search.

**What the accounts do change** in an entry of a post without ancestors:

- Its kind and name: `tweet-1` becomes `home-conversation-1` (`ids_change_the_entry`).
- It gets the facepile, and the metadata of a conversation.
- **It loses its topic or trend.** Only `marshal_post` puts that on a post (`ids_drop_context`). By reading, the hydrators of topics and trends skip posts that have accounts, but they run at the same time as the one that gives accounts. So a post can get both and then show only the accounts.

**Order.** The order in the timeline is that of For You. It need not be the order of Phoenix. In `other_order` the selector of For You turns the list around, and all assumptions hold.

## Requests that the kernel runs

One server meets every assumption (`example_met`). Its requests go from the text of the method to the entries.

| Viewer | Situation | Entries of posts |
| --- | --- | --- |
| 5 | 1,000 followers. 20 and 30 replied to post 1, 20 to post 6 | `home-conversation-1` with 20 and 30, `tweet-5`, `home-conversation-6` with 20, `tweet-7` |
| 6, 4, 8 | 999 followers, an unknown number, the switch as published | The same posts in the same places as `tweet-…`, without accounts |
| 9 | Thunder fails | None |
| 10, 11 | Thunder panics, or never answers | The request panics, or never ends |
| 14 | The core data has no post 2, which is a reply to 1. 50 replied to 2 | Post 2 with ancestor 1 and account 50. The module has 50 below both |
| 7, 12 | Cached post with account 20, hydrator on or off | Removed for 7, still there for 12 |

`each_text_counts` runs the texts without the pipelines, and then eight times with one edit. Each edit changes the timeline.

## What is assumed

- **`Live.Sound`**, from [ForYouPath](ForYouPath.md).
- **`Pair.InPhoenix`**, from [ReplyContext](ReplyContext.md): the hydrator sees the cell that the source wrote. Both are on exactly if their texts say so. The join asks `ThunderSource` once. The other late hydrators leave the accounts and the author, ID and parent alone. Late filters of Phoenix only drop candidates.
- **`Quiet`**: no query hydrator writes the cell.
- **`Passes`**: only `ScoredPostsSource` gives posts to For You. Its filters and its selector give no post that they did not get. **This is about posts, not whole items.** [`AdAdjacentServedFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs#L120-L124) moves items and writes a new `position` into each, so an item that it keeps need not be one that it got (`renumbering_allowed`). The post in it is the same. That the three published filters, the sources and the blenders are like this is by reading.
- **Room for the sort indexes**: overflow checks, `u64` IDs and fewer than 2^63 items, or a first sort index that leaves enough room. Without it, the timeline is still the one that the text gives, but `answered` does not describe its entries.
- **The panic of `make_urt_timeline`** is added around the method by `settled`, as in [TimelineOutput](TimelineOutput.md).

**Not assumed:** `Pair.Faithful` of ReplyContext, that both files mean the same fields of a candidate, is proved here (`faithful`). So is that a new query has an empty cell. The conversions run on the very candidates that the hydrator changed. `met` says which conditions on the other components are enough.

## What is missing

1. **Requests that do not come back.** `answered` says nothing about a panic or an endless wait.
2. **Thunder.** Its answer is an input. Nothing shows that it is recent, or that it has only accounts that the viewer follows.
3. **Overlap.** In Lean each source answers at one moment. Timeouts and Tokio are not modelled.
4. **Other facepiles.** A push-to-home entry has accounts from another field, without `MUTUAL_REPLIED`. The proofs do not describe them. The check compares them.
5. **The encoder and the clients.** The theorem ends at the value that goes into the encoder.
6. **Other methods.** Scored posts called directly, the plain For You methods and the Following feed are outside `answered`. The check runs the plain For You methods too.
7. **The meaning of Rust.** The evaluators are written by hand, and so is the step from a value of one to a value of another. Both are compared with `rustc` on finite inputs, not proved.

## The check

```sh
python3 -B checks/SharedTimeline.py DIR   # about 90 seconds
```

Both sides are in one compiled program: X's handlers, both pipelines, the runner, `thunder_source.rs`, `following_replied_users_hydrator.rs`, `scored_posts_source.rs`, both conversions and most marshallers. It is the program of `checks/TimelineOutput.py`, where these two components were made up. Here they are X's files. They share the real `OnceLock` in X's own query type.

- Compares 49 texts of the conversions and 9 of the two components with upstream. Exactly nine files may name `following_replied_user_ids`. A blender that reads it is noticed.
- Sends 420 requests. Each reply is the same in Rust and in Lean, with entry IDs, sort indexes, posts and the raw facepile below each post. 195 replies are timelines. In 29 there are accounts of the same request, in 13 those of an earlier one. Thunder also fails, panics, never answers or has no channel. The check fails if one of 18 listed situations is never reached. One is a feed that a filter numbered again.
- **Lean checks that the server it runs meets every assumption of `answered`**, for each request (`Case.meets`). So the requests are about the theorem.
- **Checks two properties without Lean.** Rust names an account 85 times while the hydrator is on. Each time Thunder had sent a reply of that account to that post. Three times the account also stands below an ancestor that it did not reply to. And no conversation shows a topic: 72 posts do, and 2 lose theirs because the hydrator gives them accounts.
- Compiles five edits of the conversions, the ones in `SharedTimelineProof/Edited.lean`. They change 7 to 20 of 90 replies, and Lean follows each.
- Breaks the link on purpose. If nothing is written, if the sources get a clone of the query, or if the hydrator gets a clone from before the join, 42 replies no longer match Lean. If the hydrator writes nothing, 61 do not, and 28 of them keep accounts of an earlier request that X's hydrator takes away. A clone made after the write changes nothing.

Thunder, its clients, all other components, the encoder, the URT crates and the marshallers of ads and prompts are stand-ins. No task is cancelled, and all runs in one thread. **Agreement on finite inputs does not prove that the evaluators read Rust correctly.**

## Review

A second agent read the statements against the source and changed the following:

- **"In that same run" was only in the prose.** `Accounts` now has the run of Phoenix, the order of its steps, and Thunder's answer from the join of that run.
- **`Passes` was false for `AdAdjacentServedFilter`.** It asked that each item a filter keeps is one that it got. The filter writes new positions. Now only the post has to be the same. The example and the check number items like that, and `answered` says as much as before.
- **Some sentences said too much**: that only the kind and name of an entry change, that accounts go to root posts only, that the viewer has not blocked them, and that the switch turns the feature on.
- New: `nobody_at_limit_zero`, `ids_drop_context`, `accounts_above`, `renumbering_allowed` and `Case.meets`.

The same cell, `Quiet` and `Passes` are still assumed. The runner passes the same `&hydrated_query` to both stages, and the check breaks this in three ways.

## Attribution

The Rust text is from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), Apache-2.0. The proof builds on `ForYouPath`, `ReplyContext` and `TimelineOutput` of this repository.
