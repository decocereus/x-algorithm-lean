# From a For You request to its response, through both pipelines

`ForYouPath.for_you_path` is one theorem for the whole path. Each step runs the exact Rust text of the pinned release:

| Step | Upstream | Lean |
| --- | --- | --- |
| Four For You methods | [server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs), [for_you_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/for_you_server.rs) | `ServerProof` |
| The runner, for For You | [candidate_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs) | `StageProof`, `RunnerProof` |
| Its components, limit and hooks | [for_you_candidate_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs) | `WiringProof` |
| **Its first source**: `enable`, `Source::run`, `source` | [scored_posts_source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/scored_posts_source.rs), [source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/source.rs) | `PathProof`, new here |
| `run_pipeline` | [scored_posts_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L43) | `HandlerProof/Posts.lean` |
| The same runner, for Phoenix | as above | `StageProof`, `RunnerProof` |
| Its components, limit and hooks | [phoenix_candidate_pipeline.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs) | `WiringProof` |

New here are the source and the joins. `PipelineWiring.for_you_over_phoenix` took what the source does as an input, with a free skip and free items. `ServerPath` took the components as an input. Both are now derived.

**This does not close `end-to-end-1`.** It is a conditional statement about the flow between the parts. What the 143 other components do is still an input, and no component body is verified here. Both claims are at level `source`, because the statements reach the parsed text of each function they name. Neither discharges an obligation.

## Theorems

`s : Site X` lists everything that stays open and `s.Sound` what is assumed about it.

- `for_you_path`: a request to any of the four methods. If the method comes back, it refused the request, or `build` admitted it with a query and the response shows the feed that `Delivers` describes: empty for a test user, otherwise the selected items of the two nested pipelines, with the side effects started before the response.
- `fetched`: what For You collects. First the posts that Phoenix selected, in its order and at position 0, then the carousel if its cell holds one that is not empty, then the other sources in constructor order. Phoenix gets the query as both query stages of For You left it, not the query of the request.
- `fetched_ads_only`: for a viewer with an ads-only feed there is nothing of Phoenix.
- `needs_phoenix`: if the source is on and Phoenix panics or hangs, the server gives no feed, not even one without posts.
- `source_never_errs`: the source never gives an `Err` in this release, because `run_pipeline` has no path to one. Its `map_err` is unused.
- `phoenix_effects`: Phoenix spawns its own side effects with its own response before the source gets that response.
- `wirings`: the component lists that the theorems use are what the texts of the two constructors and their `impl`s give.
- `posts`: the posts of the response are exactly those that For You selected, in that order.
- `responds`: every choice of components gives such a server (`Site.running`), and it meets `Sound` if the first source has the condition in its text. If no hydrator panics and the profile services and Jetfuel answer, `get_for_you_feed` responds. So the theorems are not empty.
- `one_request`, `other_requests`: the kernel runs requests through both pipelines, with all components of both constructors under their own conditions.
- `changes_show`, `enable_shows`: negative controls. Another query for Phoenix, two altered texts of `source` and a panic in Phoenix each change the answer. An altered `enable` breaks the assumption about it.

### Components that share state

`Site.Sound` wants each component to be one function of its arguments while a pipeline runs. Two components of Phoenix are not. [`ThunderSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L79) fills the cell `in_network_replies` of the query, and [`FollowingRepliedUsersHydrator`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/following_replied_users_hydrator.rs#L66) reads it later in the same run. That hydrator is off at the published defaults and is for viewers with at least 1,000 followers. For a request that has it on, use these theorems (`PathProof/State.lean`):

- `shared_path`: the same four methods and texts. Only the conditions of the components are fixed. Everything else about a component may depend on all earlier calls of its pipeline. The result says stage by stage which components ran, in which order and on what. The source gave the posts that Phoenix selected on the same query and then its carousel, and both pipelines spawned their side effects with their own response.
- `shared_weaker`: it covers every server that `for_you_path` covers.
- `shared_met`: every Phoenix whose conditions are fixed gives such a server.
- `shared_example`: the kernel runs a request in which that hydrator finds the cell filled. No `Works` describes this hydrator, so `for_you_path` does not cover the request.

It says less than `for_you_path`: what the stages did, and not one model that computes the feed.

`run_pipeline` also tests for test users. On this path that test never decides anything as long as no component of For You changes the user, because `for_you_server.rs` has already answered them. The check confirms it: without the test, compiled Rust gives the same answers.

## What is assumed

`Site.Sound`, in full:

- `outer`, `inner`: if a component answers, it answers as `Works` says, a fixed function of its arguments for as long as one pipeline runs. It may instead panic or never return. The functions may be others for every request and may depend on everything that the request did before.
- `join`: `join_all` keeps the order of the sources, and the first source runs its text at some moment of the request.
- `enable`: `ScoredPostsSource` is on exactly if the text of its `enable` says so. `WiringProof` leaves this one condition open where it reads a list of viewers. The text of `is_ads_only_timeline` decides it here.
- `outerSorts`, `innerSorts`: `sort_unstable_by_key` sorts.

`Site` also takes as inputs:

- `servers`, `ads`: the services behind the server, all remote answers, the clock and the switches of the ads-only feed.
- `cells`: what Phoenix left in the cells of its query. `run_pipeline` reads one, the video carousel. The structure also has the page cell of the Following feed, which this path does not use. The value may depend on every call that Phoenix made.
- `post`, `carousel`: how a `ScoredPost` and a carousel module look to the For You server.
- `outerRun`, `innerRun`: which spawned hydrators finish first and which are cancelled.

`Live.Sound`, for `shared_path`, replaces `outer` and `inner` by: a component is on exactly if `on` says so for the query. The rest is the same.

Everything that [ServerPath](ServerPath.md), [RunnerComposition](RunnerComposition.md), [PipelineWiring](PipelineWiring.md) and [HandlerQueries](HandlerQueries.md) assume about their evaluators holds here too.

**Trusted joins.** The path uses four hand-written evaluators: of the server, of the stages, of hydration and of constructors. Lean connects them through definitions such as `Site.phoenixStages` and `Site.forYouStages`, which hand the result of one to the next. That a value means the same on both sides is by reading, and by the comparison with `rustc`. The two attributes of `Source::run`, for statistics and a span, are left out.

**Checked by the script, not proved:** no source replaces `Source::run`, the source holds a `ScoredPostsServer`, production code builds one, and [server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs#L940-L949) hands it to For You.

## What is missing for end-to-end-1

The obligation asks for the output "through every enabled stage, with each remote result as an explicit input". Still open:

1. **The bodies of the components.** 31 of For You, among them `BlenderSelector` and `AdsSource`, and 112 of Phoenix, among them retrieval, `PhoenixScorer`, `VMRanker`, `TopKScoreSelector` and the filters. Existing models of some are not yet instances of `Works`. Until then remote results are inputs only inside those bodies.
2. **State that components share within one run.** `shared_path` allows it but does not follow it: a component may depend on earlier calls, and nothing says that a read gives what was written. That needs the bodies.
3. **State that the two pipelines share.** `query.clone()` in the source copies `in_network_replies`, but [five other cells](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/query.rs#L180-L189) are behind an `Arc`, so For You and Phoenix share them: `following_pagination_meta`, `ad_drops`, `video_carousel`, `video_carousel_ctr_model` and `served_post_score_infos`. `run_pipeline` also [writes the last one](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L76-L84) if `EnablePageLogging` is on, and the theorems leave this write out. By reading, no component of For You that can change the response reads one of these after Phoenix wrote it. Side effects do read them. The carousel is the input `cells`. `VideoCarouselFilter` writes it, and its body has to give it.
4. **Conversions.** This module takes `candidates_to_scored_posts` and `make_urt_timeline` as inputs. [TimelineOutput](TimelineOutput.md) runs both functions from their published text for the two For You timeline methods. Its server proof assumes that each component acts as a fixed function of its arguments during a request. [SharedTimeline](SharedTimeline.md) handles the case where one component reads reply data written by another. Both proofs stop at the input to the encoder.
5. **The calls of Phoenix.** They do not enter the history of the request. So the theorem does not say which remote calls Phoenix made, and a component of For You that runs beside the source cannot depend on them.
6. **Overlap and time.** The sources run at the same time in Tokio. Here each gives its answer at some moment, without interleaving. Deadlines inside components are part of their bodies.
7. **Numbers.** Scores are whatever the components return. `f64`, `f32` and ties are `end-to-end-2`.
8. **The meaning of Rust.** The evaluators are compared with `rustc`, not proved. That is `end-to-end-3`.
9. **Side effects.** The theorems say that each pipeline spawned its list and with which response. What a side effect does, whether it finishes, and when, is open.

## The check

```sh
python3 -B checks/ForYouPath.py DIR   # about a minute
```

- Compares the two new texts and the two reused conditions with upstream. 19 altered copies are noticed.
- Compiles the path as one Rust program: upstream's handlers, `ForYouFeedServer`, both constructors with their `impl`s, `scored_posts_source.rs`, `run_pipeline` with `candidates_to_scored_posts`, and the whole `candidate-pipeline` crate. Components, clients, Tokio and other crates are stand-ins. What the components do is made up. It depends on their type, the query and the item, so order, wiring and the query that Phoenix gets show in the feed.
- Sends 480 requests, 120 to each of the four methods. Compiled Rust and Lean, which runs the parsed texts, agree on the feed and on the side effects of both pipelines with what they receive. For the URT methods they agree on all twelve arguments of `make_urt_timeline`, with cursors, countries and switches, and on whether the encoder failed. 222 feeds have posts of Phoenix.
- In some requests query hydrators, hydrators, sources and scorers fail, a query hydrator panics or never returns, or the runtime cancels tasks of spawned hydrators. Which components are on comes from Lean, which decides it from the published text. Only the real `enable` of `ScoredPostsSource` is compiled here.
- The stand-ins of `ThunderSource` and `FollowingRepliedUsersHydrator` share upstream's `in_network_replies`. Lean without that cell gives 12 other answers.
- Makes 3 edits of `source`. They change compiled Rust, and Lean follows. It refuses 2 more that it cannot read.
- Makes 11 edits elsewhere, such as two sources in the other order in either constructor, a side effect less, a cancelled task that ends the request, or two swapped URT arguments. Each changes answers of compiled Rust.
- Forges proofs that two altered texts parse to the published trees. The kernel rejects both and accepts the real ones.

It does not compare the timeline or its bytes, a panic in a spawned task, a client that hangs, sources that finish in another order, or the bodies of components. [ServerPath](ServerPath.md) compares the URT methods, with a made-up pipeline, down to the bytes of a stand-in encoder.
