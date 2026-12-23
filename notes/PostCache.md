# The posts that one request saves and a later one reads

[ReplyContext](ReplyContext.md) shows that a cached post keeps old user ids if `FollowingRepliedUsersHydrator` is off. Its example `cached_requests` starts with a cached post that somebody assumed. `PostCache.lean` replaces that assumption: an earlier run of Phoenix writes the entry, and a later run reads it.

- `RedisPostCandidateCacheSideEffect` [writes it](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs#L75) after the posts of the first request are chosen, for 180 seconds.
- `CachedPostsQueryHydrator` [reads it](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/cached_posts_query_hydrator.rs#L40) before the sources of a later request run, and `CachedPostsSource` returns its posts.

**The results**, under the assumptions below:

| Field of a cached post | With the published defaults | What it says |
| --- | --- | --- |
| `in_network` | **Comes back** (`marker`) | Whether the viewer of the *earlier* request wrote the post or followed its author then. It is not computed again, so it can contradict the later list. |
| `following_replied_user_ids` | **None come back** (`usual_ids`) | The switch of the hydrator is off by default, so no request writes any. |
| the same, with the switch on earlier and the hydrator off later | Hypothetical: they come back (`ids`) | Each id is an account whose reply to this post Thunder gave to the earlier request. |
| the same, with the hydrator on in the later request | Hypothetical: they are cleared (`ids_cleared`) | A cached request has no replies of its own. |

For the third row nobody has to touch the switch between the requests. The hydrator also turns off if fewer than 1,000 accounts follow the viewer in the later request.

These are fields of an answer. Nothing here says what a client displays, how often this happens or what X runs.

**The old `in_network` still decides something.** After the selection, `VFCandidateHydrator` [asks the visibility service](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/vf_candidate_hydrator.rs#L71) about a post at `TimelineHome` if the field is true, and at the longer list `TimelineHomeRecommendations` otherwise. It also runs in a cached request. So for up to 180 seconds after the write, a post by an author the viewer has just unfollowed can be judged by the list for followed authors, and one by a newly followed author by the longer list. (`old_level`, `example_level`) [TimelineRules](TimelineRules.md) has the difference between the lists. X's service is not in the release, so nothing here says that a post was shown or dropped for this reason.

There are three claims. What the bodies do is `source`. The path between two requests and the visibility level are `differential`. They discharge no obligation. A second agent has reviewed the files. No person has.

| Text | Upstream | Lean |
| --- | --- | --- |
| `get_candidates_to_cache`, `side_effect`, the critic functions, two constants | [redis_post_candidate_cache_side_effect.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/redis_post_candidate_cache_side_effect.rs) | `CacheProof/Source.lean`, `Write.lean` |
| `hydrate`, two constants | [cached_posts_query_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/cached_posts_query_hydrator.rs) | `CacheProof/Source.lean`, `Read.lean` |
| `fetch`, `apply` | [in_network_candidate_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/in_network_candidate_hydrator.rs) | `CacheProof/Source.lean`, `Network.lean` |
| `hydrate` for visibility | [vf_candidate_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/vf_candidate_hydrator.rs) | `TimelineProof`, reused in `CacheProof/Level.lean` |
| `enable`, the `update` texts, constructor, runner, server | as in [ForYouPath](ForYouPath.md) | reused |
| Thunder's source and the late hydrator | as in [ReplyContext](ReplyContext.md) | reused |
| Redis over time | none, a model | `SideEffects.lean`, reused |

## What is stored

- **Selected and not selected.** The writer takes both lists of the runner. The second one holds what the selector left and the selected posts over the size limit. (`choice`)
- **Only a weighted score above 0.** No score, 0, a negative score and NaN drop a post, even one that was in the answer.
- **The limit.** Posts that are not only for the carousel are sorted by score, and the first `MaxPostsToCache` stay, 750 by default. Then come up to 30 that are only for the carousel.
- **One command.** `SET` with the packed posts and 180 seconds. If JSON, zstd or the blocking task fails, nothing is sent and an older entry stays. (`writer_body`, `failures`)
- **User ids** can only be on posts that the selector picked, in the answer or over the size limit. The late hydrators never see the others. (`ids_handed`)

## When it is used

- **500 posts.** The reader sets `has_cached_posts` if at least 500 posts that are not only for the carousel came back. So the earlier request needs 500 such posts with a score above 0. With `MaxPostsToCache` below 500 no entry is ever used. (`used_iff`)
- **What follows.** With the flag, `CachedPostsSource` is the only source, `in_network` is not computed, and the entry is not written again. So using an entry does not make it live longer. (`flag_decides`)
- **180 seconds from the write**, not from the request or from the last read. At 179,999 ms it is there and at 180,000 ms it is gone. The clock starts when the write lands in Redis. The runner starts that write at the end of the earlier run and does not wait for it. (`expiry`)
- **The lists can be older than 180 seconds.** The age of the entry counts from the write, and the lists were read before that. No text here limits the time between. In the model, for every delay of the write there is a run in which the entry is used 179,999 ms later. (`list_age`)
- **Failures.** An error or no answer within 300 ms, or bytes that cannot be read, give an error and no posts. No entry gives no posts. Then the sources run as usual. (`failures`)
- **Switches.** `EnableCachedPosts` is on by default. `SkipCachedPostsOnExplicitRefresh` is off by default and would skip the reader for an explicit refresh. (`reader_on`)
- **Rescore.** `RescoreCachedPostsAlways`, off by default, clears `weighted_score` of the posts that were read. It leaves both fields above alone, and the posts are still the cached ones: no other source runs and nothing is written.
- **Overlap.** If two requests with one key write at once, the write that lands last wins. That can be the older one, and it then lives for 180 seconds from there. (`older_wins`)
- **The key.** Both sides call `cached_posts_key` with the user id, the topic ids and two flags. **That function is not in the release.** Two queries with the same key get the same posts. (`same_key`) So if it gave two viewers one key, one would get the posts of the other. Nothing here shows that it does, or that it does not. The published tests write `scored-posts_{user_id}` for a query without topics. In the release only the writer and the reader call it.

## How the two requests meet

`origin` is about any history of writes to Redis: late, lost or in another order. If the text of `hydrate` gives posts, one earlier request with the same key sent exactly those, less than 180 seconds after its write landed. `ids` and `marker` put a run of Phoenix at both ends:

1. The later run used the cache, so each post of its answer came from `hydrate`.
2. Those bytes are what the text of `side_effect` sent in one earlier run `y`, which did not use the cache.
3. In `y` the writer got what the runner dispatched after the late hydrators and filters.
4. For user ids, `ReplyContext.face_from_this_request` then leads to a reply that Thunder gave to `y`. For `in_network`, the texts of the hydrator lead to the list of followed accounts of `y`. If the runtime cancelled the task of that hydrator, the post has what its source gave.

## Examples that the kernel runs

Each is a pair of whole runs through the parsed constructor and runner. Thunder gives seven posts, another source gives the rest. 500 posts are above 0 unless noted.

| Theorem | The later answer |
| --- | --- |
| `example_back` (hypothetical switch) | Post 1 has the id 20 and post 38 has 21. Both were written by the first request. All assumptions of `ids` hold, at any time until 180 seconds after the write. |
| `example_cleared` (hypothetical switch) | The same entry, but 1,000 accounts follow the viewer again: no ids. |
| `example_usual` (published defaults) | No ids. Post 1 is marked as in network and three others are not, although the later list says the opposite. |
| `example_level` (published defaults) | The later request of `example_usual` asks for post 1 at `TimelineHome` and for three others at `TimelineHomeRecommendations`. The same request without an entry does the opposite. So does a pair with 499 posts. |
| `example_short` (hypothetical switch) | 499 posts: the entry is there and not used. All fields are by the later request. |
| `example_zero` | Post 1 was selected, had an id and a score of 0. It is not in the entry. |

`changed_texts` runs edited texts: any score, only selected posts, lowest first, carousel posts counted, one hour, no followed authors. Each gives another result.

## What is assumed

`CacheProof.Setup`, `Plain` and `Marks`, and the hypotheses that the theorems name:

- **JSON and zstd** (`Carries`): if bytes that one request made can be read by another, the posts have the same user ids, author, id and parent, or the same id and `in_network`. Scores are not assumed to come back. The script checks that serde keeps the fields. Upstream has a test of a round trip for other fields.
- **Redis** (`Past`, `Honest`): only this side effect writes these keys. A write lands once, later or never. A read gives nothing, an error, no answer or what is there. Expiry is exact. The clock is one clock.
- **The key**: one function in all processes. If the critic is on, which it is not by default, its keys are not keys of posts.
- **The server** (`Cached`, `Live.Sound`): the hydrator with this name runs the text of `hydrate`, its `update` writes the query, and `CachedPostsSource` returns the field. `is_prod()` is an input.
- **The cell of the replies** (`Pair.InPhoenix`, `Fresh`), as in [ReplyContext](ReplyContext.md).
- **Other components** (`Plain`, `Marks`, `Early`, `Keeps`, `Late`): they do not change the field in question, filters drop posts and make none, and no source but the cache makes a post with user ids. The published `update`, `merge` and `apply` texts support this (`one_marker`, `ReplyContext.one_of_each`). The step from those texts to the components is by reading.
- **Library calls** return. `sort_by` is a stable sort. The order of carousel posts, `CarouselScoring`, is an input.

## What is missing

1. **Real bytes.** serde_json, zstd and Redis are not run, here or in the check. The bytes of the examples are a plain list of numbers.
2. **What the other later stages do with an old `in_network`.** `old_level` follows one of them. By a text search that the check repeats, the field is also read by six filters, the scorer files `value_model.rs` and `vm_ranker_request.rs`, `TweetTypeMetricsHydrator`, five side effects and the server, which copies it into the answer as `in_network.unwrap_or(false)`. What those do with an old value is not followed here.
3. **Requests that never end.** Only runs that ended count as writers. If a process stops before the side effect, nothing is written, but that is not modelled.
4. **The critic blob.** `writer_body` and `reader_body` cover it through the definitions they use, and the test covers it. No other theorem here is about it.
5. **The meaning of Rust.** `CacheProof.eval` is hand-written. It is compared with `rustc` and not proved. On syntax it does not know it is stuck. That includes patterns: `match` does not go on to the next arm. The parser refuses two forms that `eval` would read wrongly, an `else` after `if let` and an `async` block that changes a variable around it. No text here has them. (`no_guess`) A set of ids is a list that keeps repeats, which `contains`, its only use here, does not see.
6. **Scores that are not finite.** `+inf` is above 0, so such a post is stored. serde_json writes `null` for it, and the post comes back without a score. The JSON stand-in of the check keeps `inf`. No theorem says that scores come back.
7. **Other evaluators on the path.** The theorems about whole requests also use the evaluators of `ServerProof` and `NetworkProof/Update.lean`, which share `ServerProof.matchPat`. They go on to the next arm or to `else` only if the value certainly fails the pattern, and are stuck at a pattern they cannot compare. (`ServerProof.Refused.patterns_refused`, `NetworkProof.Refused.patterns`) They are hand-written and tested too, not proved. The theorems of the `source` claim do not use them.
8. **The kernel's part.** That the 12 texts parse to the trees is checked by the kernel. That the server's components run these texts is an assumption, listed above. So the path is not `source`.

## The check

```sh
python3 -B checks/PostCache.py DIR   # about two minutes
```

- Compares the 12 texts with upstream, and the nine edited ones with upstream plus one edit each. It also checks who writes the two fields, that serde keeps them, the published defaults, who makes keys, who reads `in_network` and the text around the items. 62 altered copies are noticed.
- Compiles upstream's writer, reader and in-network hydrator with stand-ins. In 2,448 random cases compiled Rust and Lean, which runs the parsed texts, agree on commands, results and posts. 48 cases have about 500 posts, and 26 cases use an entry. JSON, zstd, the blocking task and Redis also fail or never answer.
- Makes 18 edits of the texts. Each changes answers of compiled Rust, and Lean follows.
- Runs eleven pairs of requests inside X's own `execute_stages`, with upstream's Thunder source, both cache components, cached source and both hydrators, and a Redis with a clock. The entry and the second answer equal those of the Lean example.
- Breaks the link in six ways, such as a side effect that runs before the late hydrators, or ten minutes instead of three. Each changes a pair.
- Runs the two refused forms, and the same functions without them, in Rust. The parser gives a tree only for the latter.
- Forges proofs that an altered text parses to the published tree. The kernel rejects them.

**Agreement on finite inputs does not prove that the evaluator reads Rust correctly.**

## Attribution

The Rust text is from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), Apache-2.0. `CacheProof/Source.lean` holds excerpts and `CacheProof/Edited.lean` holds altered ones.
