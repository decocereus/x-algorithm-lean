# The replies that one component saves and another one reads

[ForYouPath](ForYouPath.md) follows a request through both pipelines. Its theorem `shared_path` lets components share state, but does not say that a read gives what was written. `ReplyContext.lean` closes this for one cell of the query, `in_network_replies`:

- `ThunderSource` [writes it](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L79) while Phoenix fetches posts.
- `FollowingRepliedUsersHydrator` [reads it](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/following_replied_users_hydrator.rs#L66) after the selection, and puts up to three accounts that replied to a post into `following_replied_user_ids`. Lean calls these user ids *faces*. They are ids in a field of the response. Nothing here proves that a client displays them, or that they change reach.

**The result:** in a Phoenix run that ended, the hydrator found exactly what the source had left in that run, and the posts that Phoenix returns have the user ids that the text of `hydrate` computes from it. This holds under the assumptions below, one of which is that both components see the same cell. The proof gives the order of the calls. That it is the same cell is tested in X's runner.

**The feature is off in this release.** [The switch](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L657-L674) is `false` by default, and the default limit of posts is 0. What X runs in production is not in the release.

There are two claims. `reply-context-bodies` is at level `source`: what the two bodies and their conditions do. `reply-context` is at level `differential`: that the read meets the write inside the pipeline. A second agent reviewed both. No person has. They discharge no obligation.

| Text | Upstream | Lean |
| --- | --- | --- |
| `source` | [thunder_source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L27) | `ReplyProof/Source.lean`, `Fetch.lean` |
| `build_reply_author_map`, `hydrate`, two constants | [following_replied_users_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/following_replied_users_hydrator.rs) | `ReplyProof/Source.lean`, `Hydrate.lean` |
| `update` of the hydrator | the same file | `HydrationProof`, reused |
| `enable` of both | the same two files | `Activation`, reused |
| Constructor, runner, server | as in [ForYouPath](ForYouPath.md) | `WiringProof`, `StageProof`, `RunnerProof`, `PathProof`, reused |

## What the two bodies do

- **The write.** If Thunder answered, `source` saves the author and the target of each post that is a reply. It uses `OnceLock::set` and ignores the result, so a cell that was set before keeps its content. After an error, a panic or a call that never ends, the cell stays as it was. An answer without replies sets the cell to an empty list. (`source_body`, `first_write`)
- **Whose ids.** Accounts that replied to the post, each once and in ascending order of ID, without accounts listed as blocked or muted in the query and without the author of the post. The first three are kept. So the lowest ids win, whatever the time, score or follower count of the reply or its author. (`whose_ids`)
- **Which posts.** Only posts with no parent ID. At least `MinUsers` such accounts must have replied, and fewer than `MaxPosts` posts before it took a slot. With `MinUsers` 0, the published default, a post with no parent ID without any replies takes a slot too, and a later post with replies can get nothing. (`face_list`, `empty_slots`)
- **The threshold is about the viewer.** At least 1,000 accounts must follow the viewer. How many follow the author does not matter. An unknown number counts as too few. (`conditions`)
- **Cached posts.** With cached posts `ThunderSource` does not run and the cell stays empty. If the hydrator is on, it then empties the list of every post. (`no_faces_without_posts`) If it is off, a cached post keeps the ids that it was cached with. (`off_changes_nothing`, `cached_requests`)

The [published cache writer](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs#L70-L130) runs when `is_prod()` is true and the query has no cached posts. It requests a 180-second expiry. The serialized candidate includes [the reply ID field](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/candidate.rs#L184). These details come from reading the code. The kernel example starts with a cached post that already contains a reply ID. It does not prove that an earlier request wrote that post or that a later client displayed the ID.

A negative reply ID, which should not occur, wraps to a large `u64` in the cell while the candidate gets no parent (`negative_id`).

## How the read meets the write

The runner's own text gives the order: both query stages, the join of all sources, the other stages, then the hydrators after the selection (`Timeline`). Within the join `ThunderSource` is asked once. Nobody writes to the cell before or after it.

The cell is not a value inside the query that the pipeline passes around. `Pair.cell` computes it from the history of calls: at each `ThunderSource` call it runs the parsed `source` on the cell so far. The hydrator runs its parsed `enable`, `hydrate` and `update` on the cell as it is at that moment.

- `reads_what_was_written`: for any pipeline with the two components in these places and any others beside them.
- `face_from_this_request`: if the cell began empty and the hydrator is on, each face is the author of a post that Thunder gave to the source in this run. That post replies to the post that has the face, and the source returned its candidate too. It may have been filtered out later and still count.
- `off_changes_nothing`: with the hydrator off, posts keep the ids they were selected with.
- `one_of_each`: Phoenix has one of each component and the other pipelines have no `ThunderSource`. Among all published `update`, `merge` and `apply` texts, only this hydrator writes the field.
- `reply_path`: the same from the gRPC request on, for the four methods of the For You service. The scored posts service calls Phoenix directly and is not covered. `ScoredPostsQuery::new` makes an empty cell. For You gives Phoenix a clone of its query, and that began empty too. `still_shared_path` says that nothing of `shared_path` is lost.
- `met`: the assumptions can be met.

The cell is not behind an `Arc`. So `query.clone()` copies its content, and For You never sees what Phoenix wrote to its own clone. In Lean this holds because queries are values. In Rust it is tested.

The cell has one more reader. When a query is written as JSON for a debug response, [a function](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/query.rs#L118) reads it. It writes nothing.

## Examples that the kernel runs

`example_requests` runs whole requests through both pipelines. Viewer 5 has 1,000 followers and the switch on, and gets ids 20 and 30 on post 1 and id 20 on post 6. The same posts come without ids for a viewer with 999 followers, for one with an unknown number and with the switch as published. `cached_requests` has a cached post with an old id, which the hydrator removes for one viewer and which stays for another. `ReplyProof/Runs.lean` also has an error of Thunder, a panic and a call that never ends.

A candidate in these runs is a record with the types of Rust: `u64` ids, an optional `u64` parent and a list of `u64`. So the assumptions about candidates hold for a type like the real one.

`changed_texts` runs six texts, the published one and five edited ones. Without `set`, or with an earlier `set` of an empty list, there are no ids. Other edits of the hydrator give other ids. So the theorems depend on the text.

## What is assumed

`Pair.Joined`, for each history of earlier calls, so Thunder may answer equal queries differently:

- `thunder`, `reader`: each of the two is on exactly if the text of its `enable` says so, and answers as its text does. `reader` also says that the hydrator looks at the cell that the calls before it made. The runner's text gives both the same `&hydrated_query`, but the Lean runner cannot tell a query from an earlier clone of it. **So this link is assumed in Lean and tested in Rust.**
- `asks`: the join asks `ThunderSource` once, and its first answer is that of the source at that call. If the source panics or hangs, the join does not return.
- `still`: no other call of the runner is recorded as a `ThunderSource` call.
- `others`: the other hydrators after the selection do not change the user ids, or the ID, author and parent of a candidate. `one_writer` supports this from their texts. The step from those texts to the components of the pipeline is by reading.
- `filters`: filters after the selection drop candidates and make no new ones.
- `faithful`: a candidate made from a post of Thunder has that post's id, author and parent, and a list of `u64` ids comes back from a candidate as it went in. The `update` text acts on candidates as on the evaluator's values. Ids in a cell that was set before are `u64`, and the two parameters fit in an `i64`. The example proves all of this for its record type.

`Pair.Fresh`: a query that the server builds has an empty cell, and no query hydrator writes the cell. The script finds by a text search that no other file writes it and that no query hydrator replaces the whole query. This is not proved.

`Live.Sound` of [ForYouPath](ForYouPath.md) for `reply_path`, with everything it assumes.

## What is missing

1. **Thunder.** Its answers are inputs. Nothing here says that they are recent, visible or from followed accounts, although the name of the feature suggests the last one. Nothing in the two texts checks that the viewer follows the accounts. Clients, the decider and all parameters are inputs too.
2. **Requests that did not end.** A run that panics, hangs or is dropped gives no response, and the theorems about the pipeline say nothing about it. For the body alone, `source_body` says that the cell is unchanged.
3. **Overlap.** Sources run at the same time in Tokio. Here each answers at one moment. The text of `source` awaits nothing between Thunder's answer and the write, so other futures cannot come between. In the check the sources overlap, in one thread. Timeouts are not modelled.
4. **What later code does with the ids.** By reading: [scored_posts_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L133) copies them. [The URT code](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/mod.rs#L77) makes a conversation module of a post that has some, and [adds a facepile](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/convo_marshaller.rs#L121) with the type `MUTUAL_REPLIED`. Whether and how an app draws it is not in the release. Two feedback hydrators skip posts that have some. They run in the same stage and look at the candidates from before it, so they see only ids from the cache. No scorer or filter reads them. None of this is a theorem here, and nothing here says that the ids cause more views or replies.
5. **Other shared cells.** The video carousel and four more are behind an `Arc`, so both pipelines share them. They are not followed.
6. **The meaning of Rust.** `ReplyProof.eval` is hand-written. It is compared with `rustc` and not proved. On syntax it does not know it is stuck. A `HashMap` is a list in insertion order, which `hydrate` cannot notice, since it sorts. Error texts are not compared.

## The check

```sh
python3 -B checks/ReplyContext.py DIR   # about a minute
```

- Compares the texts with upstream, and the edited ones with upstream plus one edit each. It also checks who names the cell, that it is not behind an `Arc`, that the stages get the same query, the defaults, and that the cache keeps the field. 44 altered copies are noticed.
- Compiles upstream's three files with stand-in clients and types and the real `OnceLock`. In 4,000 random cases compiled Rust and Lean, which runs the parsed texts, agree on the posts, the user ids and the cells of the query and of its clone. Here the two run one after the other. In 401 cases the clone gave ids while the cell of the first query stayed empty. Thunder also fails, panics or never answers, and the future is dropped. Some cells are set before.
- Makes 14 edits of the texts. Each changes answers of compiled Rust, and Lean follows.
- Runs both components and `cached_posts_source.rs` inside X's own `execute_stages`, for 2,000 requests. The files of the pipeline crate are upstream's, and one source may wait for longer than another. Lean runs the parsed runner with the functions that `met` puts into a server. Posts, ids and the cells of both queries agree. In 76 requests a post has ids after a write, in 23 of them Thunder answered last. In 102 an old id from the cache stays.
- Breaks the link on purpose. If the sources get a clone, if the late stage gets a clone from before the join, if clones share the cell or if nothing is written, results change in 76 to 1,126 requests and no longer match Lean. A clone made after the write changes nothing.
- Forges a proof that an altered text parses to the published tree. The kernel rejects it.

Types, clients, `join_all` and the other components are stand-ins, and Phoenix's own list of components is not compiled. **Agreement on finite inputs does not prove that the evaluator reads Rust correctly.**

## Attribution

The Rust text is from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), Apache-2.0.
