# Cached posts and fresh retrieval

`PhoenixCandidatePipeline` has ten sources of posts. `CachedPostsSource` returns posts that were scored for an earlier request. The other nine retrieve posts for this one. `RetrievalRoutes.lean` proves that a request never starts both, on the path that is wired at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RetrievalRoutes.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: sources-2 is true for the published text, under the assumptions below. An independent review [closed it](#the-review).**

## The ten sources

In the order of the list. Each of the first nine also requires `!query.has_cached_posts`.

| Source | Also needs | At the published defaults |
| --- | --- | --- |
| `ThunderSource` | nothing | on |
| `PopularPostsSource` | its switch, not in-network only | request |
| `TweetMixerSource` | its switch, not in-network only | off |
| `SimclustersSource` | its switch, not in-network only, engagement signals | request |
| `PhoenixSource` | its switch, not in-network only, no topics or more than six | request |
| `PhoenixTopicsSource` | one to six topics, not in-network only | request |
| `PhoenixMOESource` | its switch or that of the video carousel, `EnableSidSource` off, no topics or more than six, not in-network only, no kill switch | off |
| `PopularVideoSource` | two switches, a request that may show the carousel, not in-network only | off |
| `SidSource` | its switch, no topics, not in-network only, engagement signals | off |
| `CachedPostsSource` | `query.has_cached_posts` and nothing else | follows the flag |

The last column is for a request without cached posts. "Request" means that it depends on the other facts in the row. With cached posts the nine are off, whatever the switches say.

## Theorems

| Theorem | Statement |
| --- | --- |
| `routes_split` | On one query, `CachedPostsSource` is on exactly if the flag is, and one of the nine is on exactly if the flag is not. So exactly one route is open, for all switches, overrides, deciders and request facts. |
| `fetch_one_route` | `fetch_candidates` does the same if `join_all` is stuck on every list that is not one route. |
| `routes_never_mixed` | The same for the whole of `execute_stages`, for each request and any other components, also if it panics or never returns. **A mixed list is never started.** |
| `started_once` | All calls of a request together start sources at most once, and then those of one route. So there is no second attempt and no way from one route to the other, whatever fails. |
| `none_answered`, `example_partial` | If all started sources fail there are no candidates, also with 499 cached posts in the query. If one answers, there is what it gave. |
| `request_route` | A finished request started one route. The flag of the query in its response names it, and its candidates are the answers of those sources. |
| `cached_candidates` | On the cache route, they are the cached posts and nothing else. |
| `cache_decides`, `request_cache` | The flag after the query stage, and so the route of a finished request, from what the cache answered. |
| `cache_switches`, `cache_defaults` | What the two switches of the cache hydrator do. |
| `cache_not_rewritten` | The side effect that stores posts is off on a cached request. |
| `each_route_is_taken` | Each of the nine is on for some request, five of them without any switch. The same request with cached posts turns it off and `CachedPostsSource` on. |
| `example_routes`, `example_misses`, `example_overrides` | The kernel runs both routes through the runner. |
| `wired_reads`, `reads_all` | The list of all values that each of the ten reads, and that nothing else matters. |
| `reader_strict` | 25 malformed or misleading source lists that the reader refuses. |
| `cached_wired_once` | No other pipeline has `CachedPostsSource`. |
| `one_query_is_needed` | Why the older reading of `enable` could not show this. |
| `other_items_can_run` | Ads and other feed items are not part of the statement. |

## How the text reaches `join_all`

1. **Which sources.** `RouteProof/Wiring.lean` holds the text that builds them, from the first `Box::new` to the end of the `vec!`. The kernel splits it into tokens and reads the ten types and their order. It takes bindings and one plain `vec![..]` of their names, and refuses everything else. `wired_eq` shows that `Activation.wiring` lists the same.
2. **When one is on.** `Activation.lean` holds the text of each `enable` and its helpers. Its oracle answers each place in a text separately, so two sources could see different values of one field: `one_query_is_needed` has both routes on. `RouteProof/Reader.lean` evaluates the same texts on a `Store`, where a field or a switch has one value. Everything else, such as a decider or `len() > 6`, stays free, also between sources. `wired_reads` lists what each text reads: the ten all read `query.has_cached_posts`.
3. **Which query.** `Wired` says that `enable`, when it comes back, gives what its text gives **on the query that `fetch_candidates` was given**. `composed_flow` shows that this is the query that the query stages left. The order of events is that of the parsed runner.

## When the cache is used

`CachedPostsQueryHydrator` sets the flag exactly if it is on and Redis returned at least 500 posts that are not `carousel_only`.

| What happens | Flag | Route |
| --- | --- | --- |
| 500 usable posts | true | cache |
| 499 usable posts, with any number of carousel posts | false | fresh |
| No key or an empty value | false | fresh |
| Redis error, no answer within 300 ms, bad zstd, bad JSON | false, the hydrator returns `Err` | fresh |
| `EnableCachedPosts` off | false | fresh |
| `SkipCachedPostsOnExplicitRefresh` on and an explicit refresh | false | fresh |
| The same refresh at the published defaults | from the cache | either |
| The hydrator panics | none | none, the request ends |

## Failures and second attempts

| What happens | Effect |
| --- | --- |
| A fresh source returns `Err` or nothing | Its list is missing. The others count. |
| All fresh sources fail | No candidates. The cached posts in the query are not used. |
| A source or `join_all` panics or never returns | No response. The sources of that one start may already run. No other start follows. |
| Redis answers with a part of the posts | Under 500 usable posts the fresh route, else the cache alone. |
| A client of one source tries a call again | Inside that source, so on the same route. |

`execute`, `execute_traced`, `execute_instrumented` and `ScoredPostsServer::run_pipeline` each run the pipeline once. The check pins that by text. A second request, for example by the app, reads the cache again and may take the other route.

## Stronger statements that are false

- **"Cached posts are only loaded on the cache route."** With 499 usable posts the hydrator still fills `query.cached_posts`, and then the fresh route runs. `example_routes` ends with 529 cached posts in the query and none among the candidates.
- **"The two routes cannot return the same post."** Nothing compares them. The only published writer of this cache stores posts of an earlier fresh request, selected or not.
- **"A cached request retrieves nothing."** It starts no other source of this pipeline. Other pipelines have sources of their own, see below. `SimclustersSource` has a cache for its lookups, and `PopularPostsSource` reads a list in memory. Both belong to the fresh route here.
- **"The cache is fresh."** The writer sets an expiry of 180 seconds, and a cached request does not write again. Nothing in the reader looks at the age of a post. That Redis honours the expiry is not proved.

## What this is not about

The statement is about the ten sources of ordinary posts. `ForYouCandidatePipeline` runs that pipeline inside `ScoredPostsSource`, and has other sources for ads, Who to Follow, prompts, pushed posts, surveys and Jetfuel frames. Their `enable` does not read the flag. `other_items_can_run` has one query with cached posts on which the five without Jetfuel are on. A pushed post can therefore appear in a feed whose other posts came from the cache.

## Assumptions

- **The flag is written in one place.** `cache_decides` assumes that no other query hydrator changes it. The check finds that a query starts with false and that outside tests only `update` of the cache hydrator writes it, that no `update` replaces the whole query, and that the pipeline has no dependent query hydrators. This is a search of the text, not a proof. The exclusion does not need it.
- **The hydrator.** The body of `hydrate` is modelled by hand as `CacheRead.result`. The check compares it with the compiled function. Its `enable` and `update` are parsed text.
- **From the list to `sources()`.** That the `vec!` becomes the field and that the accessor returns it whole is checked as text. The kernel's reader of the list knows only the forms that occur in it and refuses the rest.
- **One query, one value.** A switch read twice in one request gives the same value, and nothing changes the flag while `enable` runs. `query` is `&ScoredPostsQuery` there and the flag is a plain `bool`.
- **The runtime.** `join_all` starts the futures it is given and no others.
- **No source starts another.** `started_once` assumes that the parts of `fetch_candidates` do not start sources of this pipeline themselves. The check finds one call of `source` and one of `run` in the crate, and that none of the ten replaces `run`.
- **The meaning of Rust** is that of `Activation.lean`, `StageProof` and `HydrationProof`, which are not proved against `rustc`.

## What the check does

- Compares all embedded text, the constants 500, 300 ms and 180 s, and the facts above. 33 altered copies are noticed. The last eight run the pipeline or a source again, replace `Source::run`, wire the cached posts in another pipeline, or wrap or repeat a listed source.
- Compiles X's crate, the cache hydrator and `CachedPostsSource` unchanged, with the text of the source list and of the ten `enable` functions. The bodies of the nine other sources, Redis, the clock, zstd and JSON are stand-ins.
- Runs 4,000 requests through `execute_stages`: each cache failure, 0, 1, 499, 500 and 501 posts, each single switch and each pair, and random mixes of switches and facts. 575 took the cache route and 3,425 the fresh one. None took both. Lean runs `composed` on the same requests and gives the same flag, sources and candidates.
- Makes 11 edits to the Rust text. Each changes results, so the comparison would see it.

## The review

The review was done by someone who had not written this module. It read the ten `enable` functions, their helpers, the list of sources, the cache hydrator, `fetch_candidates`, `execute_stages` and the callers in the pinned Rust, and compared them with the definitions here. It compiled the modules again, read their axioms and replayed them through the kernel. **It found no false theorem.** It found three gaps:

- The reader of the list passed over tokens that it did not know. `vec![..].into_iter().rev().collect()` and `pick(vec![..])` would have been read as the plain list. The published text has neither. The reader now refuses them, and its answer is the same.
- `routes_never_mixed` looks at each start by itself. It did not exclude one start of each route in the same request. `started_once` does.
- That `asks` names the right field at each place had to be believed. `wired_reads` shows the names, and they are those in the Rust text.

**How the review reads the obligation.** The routes are `CachedPostsSource` and the nine sources of `PhoenixCandidatePipeline` that retrieve posts. "Mutually exclusive under the wired enable conditions" is `routes_split` for the conditions and `routes_never_mixed` with `started_once` for what the runner starts. It is not about how old the cached posts are, nor about other feed items.

The claim `one-route` closes `sources-2`. A second review checked `started_once` against the Rust and derived the panic and hang cases in Lean. The kernel examples exercised both routes. The review registry requires this theorem alongside `request_route`, which covers completed requests. This assumes no component independently starts another round of sources.

The original review also added `none_answered`, `wired_reads`, `reads_all`, `reader_strict` and `cached_wired_once`. Those additions have had no further review. The stricter reader is checked against `Activation.wiring` by `wired_eq`.

## Not covered

- What the nine sources and the services behind them return, and whether they do any work before `enable` or outside a request. `PopularPostsSource` has a background refresh.
- Later stages. Some hydrators and scorers read the flag to skip work. That is not retrieval of posts, and no theorem here is about it.
- Values that X's configuration service sends. The theorems hold for all of them.
- Two requests at the same time. One can use the cache while the other retrieves.
