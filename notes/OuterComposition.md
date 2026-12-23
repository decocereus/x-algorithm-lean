# One For You request, with sources, filters and selector joined

[OuterComposition.lean](../OuterComposition.lean), [OuterCompositionProof/](../OuterCompositionProof), [checks/OuterComposition.py](../checks/OuterComposition.py)

Three files run parts of `ForYouCandidatePipeline` from X's text: [OuterSources](OuterSources.md) the seven sources beside Phoenix, [OuterFilters](OuterFilters.md) the three filters, and [BlenderPath](BlenderPath.md) the selector with its ads blenders. Each had an outside world of its own. [ForYouPath](ForYouPath.md) and [SharedTimeline](SharedTimeline.md) follow a request from the call to the response, and assumed that this middle part adds no post.

This file puts them into one world and one server, and proves one theorem from the request to the response. The assumption is gone.

**"All four" means the four For You methods**: [`get_for_you_feed`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs#L363), `get_debug_for_you_feed`, `get_for_you_feed_urt` and `get_debug_for_you_feed_urt`. The other eight handlers of the server, Following among them, do not go through this pipeline and are not part of this.

There are two claims, both at level `differential`. A second agent has reviewed them and no person has. See [Review](#review). **They discharge no obligation.** `end-to-end-1` stays open, since most of Phoenix is still a parameter.

## What it means for a creator

- **Only Phoenix brings ranked posts.** No other source, no filter and no blender of For You adds one or copies one. A response has at most 35, all from the one run of Phoenix that this request waited for. (`request_to_response`, `few_posts`)
- **If X's lookup of a pushed post fails, the feed can have it neither as a notification item nor as a normal post.** The feed drops the normal copy too. An answer to it, a quote, a carousel or an ad can still carry it. (`pushed_post`, `lost`, `still_there`, `still_answered`)
- **An ad can be dropped for a post that is then not shown.** X removes an ad if its account wrote one of the ranked posts. That post can still fall out later. (`lost_to_an_ad`)

This is about the published code. How often any of this happens is not in the release.

## The path of a request

| Step | Its text | What is proved here |
| --- | --- | --- |
| The method admits the request | [ServerPath](ServerPath.md) | taken from there |
| Eight sources are asked in one join | Phoenix from [ForYouPath](ForYouPath.md), seven from [OuterSources](OuterSources.md) | the seven give no ordinary post |
| `OrganicSameAuthorAdFilter`, `PushToHomeDedupFilter` | [OuterFilters](OuterFilters.md) | they get what the sources gave, and their items are the ones that the selector reads |
| `BlenderSelector` | [BlenderPath](BlenderPath.md) | it gets what the two filters kept |
| `AdAdjacentServedFilter`, then the first 48 items | [OuterFilters](OuterFilters.md) | it gets what the selector gave, and may number the items anew |
| Cards and a trace frame | [ServerPath](ServerPath.md) | each post keeps its place and every field but its frame |
| The timeline, for the URT methods | [SharedTimeline](SharedTimeline.md) | one entry for each post, in the order of the feed |

`request_to_response` says that a finished call of any of the four methods did all of this, or refused the request, or gave a test user an empty feed. `Flow` is the middle part and `Served` the whole. Both are in [OuterCompositionProof/](../OuterCompositionProof).

## Where each post is from

`few_posts` is about the feed `f` of one finished request. Either it has no posts, or all of this is about the same request:

1. For You answered, and among its calls is the join of its sources with their answers `rs`.
2. Phoenix answered `r'` to the same query. The first answer in `rs`, that of `ScoredPostsSource`, is the whole response of this run: one post for each selected candidate, and the carousel.
3. `r'` selected at most 35 candidates.
4. **Each post is in `f` no more often than there are selected candidates of `r'` that it is made of.** Posts are compared in every field but the frame, which the server may add at the end. The same holds for each ID.

So a post that Phoenix never selects is in no feed (`never_selected`). `request_to_response` also gives the accounts under each post, from the same run.

An earlier form only said that *some* list of at most 35 posts has each ID at least as often. That is true of every short list, as the list itself will do (`bound_alone`). It was a bound and no origin.

**What the count rests on.** The evaluator refuses a text that copies a post, so a copying blender has no run in Lean (`copies`). [BlenderPath](BlenderPath.md) says why. In compiled Rust such a blender does give posts twice. The check looks for that, and finds none with X's text.

**What stays open**: at which moment of the join Phoenix started, the order of the posts, and which are missing.

## Two rules for the selector

| Rule | Here |
| --- | --- |
| It gives no **ordinary post** that it did not get, and none more often | proved from its text for every server with the texts (`selector_posts`) |
| It makes no **push item** of its own | proved separately in [PushOrigin](PushOrigin.md) under its assumptions, unused here |

The first does not imply the second. [`forged_push`](../OuterSources.lean) has a selector that keeps the first and breaks the second. So `pushed_post` speaks of what the *sources* gave, and only of ordinary posts in the response.

## A lost notification

The request names post 6 as pushed. Phoenix has the posts 1 to 7. This is the response from X's texts, with the published blender. The ad 100 is by an account that wrote none of the posts.

| Lookup of post 6 | Response |
| --- | --- |
| found | **push item 6**, prompt, 1, ad 100, 2, 3, 4, 5, 7 |
| nothing, not in the answer, or an error | prompt, 1, ad 100, 2, 3, 4, 5, 7 |
| no pushed post in the request | prompt, 1, ad 100, 2, 3, 4, 5, **6**, 7 |

`lost_timeline` runs the second line of `get_for_you_feed_urt` to its timeline, and no entry shows post 6. **These are examples.** In them nothing else carries post 6. With the same failed lookup it can still be there:

| What else there is | Response | |
| --- | --- | --- |
| an ad for post 6 | prompt, 1, **ad 6**, 2, 3, 4, 5, 7 | `still_there` |
| a carousel with it | prompt, 1, 2, 3, 4, **carousel 6, 8, 9**, 5, 7 | `still_there` |
| post 7 answers it | the posts 1, 2, 3, 4, 5, 7, and post 7 has **ancestor 6** | `still_answered` |

In a timeline, the entry of post 7 is then a conversation that shows 6 and 7. That is proved for every timeline that `request_to_response` speaks of, if the post has one ancestor and it is not marked as deleted. The kernel does not run this timeline, as it cannot compute Lean's sort of the two IDs.

A quote stays too, as the filter does not look at the quoted post. The model's post has no such ID, so there is no example.

`pushed_post` is the general part: for all clients, in a finished request, every ordinary copy and plain repost is taken out, and of the sources only the one for the notification gives a push item.

A push source that gives an ordinary post instead would change nothing, since the filter takes that one out too (`edits`).

## An ad that goes for a post that is not shown

Phoenix has 35 posts. The ad 101 is by the author of post 35, so the first filter takes it out. This filter is on as published. It runs before the selector and the cut.

| Other items | Ad 101 | Post 35 | Who takes post 35 |
| --- | --- | --- | --- |
| another ad, 1 prompt | gone | **gone** | the blender: it ends at 35 posts and ads together |
| no other ad, 1 prompt | gone | there | |
| no other ad, 13 prompts | gone | there, as the 48th item | |
| no other ad, 14 prompts | gone | **gone** | the cut at 48 items |

There are two limits. The ads blenders end at 35 posts and ads together, and the runner cuts the whole feed at 48 items. The second one takes a post only if enough other items stand before it.

**Whether 14 prompts ever come is not known.** `PromptsSource` gives one prompt for each injection and has no limit, and [neither does its client](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/clients/prompts_client.rs). The service behind it is not in the release. Fewer prompts do if other modules are there. The first line needs only one other ad.

In the random requests of the check an ad went for a post that is not there in 15 of 2,412. These are not X's traffic.

## How the three fit together

- **One world.** A `World` has the outside of the selector, and the outside of the filters is defined from it. An item is an ad for the filters if the selector takes it for one. The switches are the ones that the selector gets. `has_avoid`, `should_drop_bsr_low` and `should_drop_handle` are X's texts, which filter and blender both call. An item has the kind that its source wrote (`one_world`). So the three cannot contradict each other.
- **One server.** `assembled` puts all eleven texts into any server. It stays sound, and has the texts if `Agrees` holds (`texts_fit`).
- **What a helper cannot do.** If the evaluator cannot run one of these helpers, the third filter reads `false`. That can change which posts it moves next to an ad and which ads it takes out, and no theorem here depends on that.
- **What is on.** The conditions of the three filters, of the push source and of the selector follow from their `enable`, if the store that these read holds what the query holds (`Agrees`). The selector is always on.
- **Positions.** The third filter may write new positions. The theorem follows the items through that step, and it does not say that `position` is the place in the feed.
- **Components that For You does not list.** `SharedTimeline.Passes` also speaks of those, and is false for some servers with these texts. As in OuterSources, `passes` is about the same server with a join that refuses them, which answers every request alike.
- **NetworkFlag.** The two parts of `NetworkProof.Passes` about For You follow (`network`), and so does the one about the conversion of candidates. The part about Phoenix is left.

## What is assumed

1. **`FromTexts`.** If a source, filter or the selector came back, its text gives that answer in this world. That X's server calls these texts is read from its constructor and not derived from Rust.
2. **`Live.Sound`**, `InPhoenix` and `Quiet`, as in [SharedTimeline](SharedTimeline.md): joins keep their order, components run when they are on, two components of Phoenix that share a cell are their texts, and no query hydrator writes that cell.
3. **The clients may answer anything**, also fail, panic or never come back. So nothing is said about which ads or prompts there are.
4. **Free functions**: `UserAdLoad::for_request`, `frames::plan`, `frames::eligible`, `RequestContext::parse`, the tokenizer, the keyword rules, float arithmetic, the switches.

`met` has a made-up server for which every assumption holds. `finished` is a finished request of it. Its feed has six posts, so `few_posts` names their run and does not say that there are none.

## Limits

- **Only for requests that come back.** That they do is not proved.
- **Most of Phoenix is open.** Which posts it selects, and in which order, is not part of this. Neither are the query hydrators.
- **The order of posts** is not described. The blender can move them.
- **The kind of an item in the timeline** is tied to its kind in the selector only in the example.
- **The evaluators of Rust are written by hand.** They are tested and not proved.

## What was tested

`checks/OuterComposition.py` took 134 seconds with one worker. As published it uses three.

- The 143 texts of the sources, filters and selector equal upstream. So do the sizes 35 and 48 and the order of the parts.
- X's eight source files, filters, selector and all ads blenders, `frames/` and `params/` are compiled into one program and run through X's own `execute_stages`. 2,412 requests give the same response, filtered items and other items as Lean, with order, positions and payloads. In 490 of them the lookup failed and the pushed post is neither a push item nor a post. In 41 of these an answer to it is in the response, and in 20 a carousel with it. In 131 the blender took a post and in 76 the cut. 58 are for ads only. 119 panic and 100 never end, in both.
- **No post is in a Rust response more often than the first source got it**, in all printed fields. In 183 responses a post is there twice because Phoenix gave it twice. With a blender that copies posts the count fails, as it should.
- For the situations of the tables above, compiled Rust has and misses the same posts, ads and push items as the kernel. The feeds with seven posts are the same lists.
- Eight edits of the texts, at least one in each of the sources, filters, selector and cut. Seven give the same results in both. Lean refuses the eighth, the copying blender. Of 300 requests the edits change between 9 and 249.
- The generated types, the clients, Phoenix, `RequestContext`, the tokenizer, the switches and Tokio are stand-ins. `UserAdLoad::for_request`, `frames::plan` and `frames::eligible` run in Rust alone, and Lean reads what they gave.
- The program starts at the sources. Behind `ScoredPostsSource` is a made-up `ScoredPostsServer` with random posts and a carousel. The text of that source is run in Lean by ForYouPath, and here the driver writes down what it gives. The methods, Phoenix and the timeline are compared with Rust by the checks of the other files.

`leanchecker` accepts all modules. The proofs use `propext`, `Classical.choice` and `Quot.sound`.

## Review

A second agent has read the Lean, the check and this note against upstream. No person has. The way the parts are joined held up: each step takes what the one before it gave, and early ends and errors are where Rust has them. It changed the following:

- **`few_posts` named no origin.** It said that some list of 35 posts has each ID as often. Now it names the run of Phoenix, ties it to the answer that this request's join got, and counts whole posts.
- **`request_to_response` had two runs of Phoenix** that were not said to be the same, one behind the flow and one behind the accounts. Now there is one (`FromRun`).
- **Cards**: only the IDs of posts were known to stay. Now it is every field but the frame.
- **"Missing in every form" was wrong.** It was true of the examples. `still_there` and `still_answered` have a failed lookup with post 6 still in the response.
- **The two rules for the selector** were not kept apart.
- **"Mostly the blender does it"** came from random requests and is gone.
- `finished` did not say that its feed has posts.
- `ad_for_post` now also says that the selector does not get the ad.
- The check runs X's `ScoredPostsSource`, feeds for ads only, carousels, ancestors and repeated posts, compares where the posts are from, and has the copying blender.

## Attribution

The Rust texts are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), commit `706805eb64838b32149655d53aad106794f71122`, Apache-2.0. No text is embedded here for the first time, except one altered copy of `partition_feed_items` in `Changed.lean`, which is marked as not upstream's. The proofs build on OuterSources, OuterFilters, BlenderPath, ForYouPath, SharedTimeline, ReplyContext, TimelineOutput and NetworkFlag of this repository. The check uses the stand-ins and program of `checks/OuterSources.py`, `checks/OuterFilters.py`, `checks/BlenderPath.py` and `checks/Delivery.py`.
