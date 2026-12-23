# The three filters of For You

[OuterFilters.lean](../OuterFilters.lean), [OuterFilterProof/](../OuterFilterProof), [checks/OuterFilters.py](../checks/OuterFilters.py)

For You merges ranked posts, ads, prompts and other items into one feed. Three filters act on that feed. `Bridge/Filters` and `FilterComposition` are about the filters that Phoenix runs earlier, on posts alone.

| Filter | When it runs | On in the release? | What it does |
| --- | --- | --- | --- |
| [`OrganicSameAuthorAdFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/organic_same_author_ad_filter.rs) | before the selector | [yes](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1399-L1403) | takes out ads of accounts that are behind a post from the sources |
| [`PushToHomeDedupFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/push_to_home_dedup_filter.rs) | before the selector | if the request names a pushed post | takes out the ordinary items for that post, and its reposts |
| [`AdAdjacentServedFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs) | after the selector | [no](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs#L1393-L1397) | separates ads from posts that the viewer was served before |

There are three claims. `outer-filter-texts` is at level `source`: what each text does and when it is on. `outer-filter-defaults` is at `differential`: the kernel reads the defaults from a list that was put together from `param.rs`, and the check compares them with that file. `outer-filters-in-a-request` stays at `differential`, because it assumes that the runner's calls are these texts. A second agent reviewed them against the source, and no person has. **They discharge no obligation.** `filters-1`, `filters-3` and `end-to-end-1` stay open.

## What it means for a creator

- **You post, and also run an ad.** If one of your posts is among those that the sources gave For You for this viewer, your ads are taken out. The filter runs before the selector, so the post need not be selected, sent or seen (`gone_for_nothing`). A repost of your post counts too. The post stays in the list. (`same_author_ads`)
- **Someone answers you.** Their post counts against your ad only if you are in its `ancestor_users`. X puts at most the authors of the direct parent and of the first post there, and leaves it empty if they were not loaded. So an answer need not count. (`answers_count_if_loaded`)
- **A request names your post as the pushed one.** Its ordinary items and plain reposts of it are taken out. Answers to it and quotes of it stay. This does not mean that your post is shown at the top: the item for a notification comes from another source, and if that one finds nothing, your post is in neither place. A video carousel is not searched. (`pushed_posts`)
- **Your post was not served before, and an ad is next to one that was.** If X turns the third switch on, your post can move up or down to stand between them. With the published default this does not happen. (`example_feed`)
- **The three filters remove no other post.** The third takes out ads only. The selector can leave a post out, and the pipeline keeps at most 48 items (`third`, `in_the_response`). The [server](ServerPath.md) can add cards and a trace frame after that cut.

The response is what the server sends back. Whether it arrived, was on a screen, or was read, is not in the release.

## One feed, with the switch off and on

Post 1 was served before, by account 10. Ad 100 is by account 900, ad 101 by account 10.

| Place | Published | Third switch on |
| --- | --- | --- |
| 0 | post 1 | post 1 |
| 1 | **ad 100** | **post 6** |
| 2 | post 5 | ad 100 |
| 3 | post 6 | post 5 |
| 4 | post 7 | post 7 |
| 5 | prompt | prompt |

Ad 101 is gone in both. Post 5 cannot be the one that moves, as it is next to the ad. If all four posts were served before, ad 100 is dropped and all posts stay (`all_served`).

## The gap in an earlier condition

An earlier version of `SharedTimeline.Passes` asked that each item that a filter keeps is one of the items that it got. The third filter [writes a new position](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs#L121-L125) into each kept item. An item with another position is another item, so **the condition is false for a server that runs the published text**, if there are ads at all (`never_whole`, and `whole_items_fail` for one server). It is false with the switch off too, because it did not ask whether a filter is on. A theorem that assumes it says nothing about such a server. The feed of a request differs only when the filter is on and acts.

The condition that holds is about the content without the position: each kept payload is one of those that came (`payloads_stay`). `SharedTimeline.Passes` now asks for that, for posts. `meets_passes` and `meets_no_new` prove the filter part of `SharedTimeline.Passes` and `NetworkProof.NoNew` from the three texts. What they assume about sources and the selector stays assumed. `met` gives a server that meets everything, and `finished_run` has a run that it finishes.

`Passes` and `NoNew` are assumptions about all calls that could be made. `from_sources` is about one finished run and needs neither: each payload of the response is one that a source of that run gave, if the selector of that run added none.

`Delivery.Pipeline.Draws` also speaks of whole items. It is used for Phoenix only, whose filters are others, so this gap does not touch it.

## What the third filter preserves

`third` holds for every feed, every query and every answer of the brand-safety functions:

1. Kept and removed payloads are together those that came, each as often.
2. Only ads are removed, each with its old position.
3. Every post stays, with all its fields.
4. The feed is unchanged, or each item has the number of its place as its position.
5. Served posts, prompts and other items keep their order. So do the ads that stay. Only posts that were not served can move.
6. No ad that stays is next to a served post.
7. If an ad was taken out, no ad is first or last.

**The target `filters-1` is false for this filter as it is written.** It asks that order is preserved and that kept plus removed is a permutation of the input. `third_reorders` has a feed on which both fail. The first two filters do what it asks (`first_two`). The target is not changed here. It needs a decision: name this filter as an exception, or state it for payloads without order.

## Missing and invalid IDs

- **Ads.** An ad whose author is 0 or negative is never taken out by the first filter (`unknown_author`). Author 0 of a post, and 0 for "no repost", stand for nobody.
- **The pushed post.** The server turns ID 0 of the request into no ID, and then the second filter is off (`conditions`). If 0 did reach the filter, it would take out every post that is no repost (`pushed_zero`).
- **Items without content** are kept by all three. They are neither post nor ad.

## Where the ancestors come from

By reading, not proved here: `ancestor_users` is filled by [`CoreDataCandidateHydrator`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs) from the ancestors that came with the candidate. Those are the parent and the first post of the conversation. Posts from [Thunder](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L89-L112) bring them. For posts that Phoenix retrieval finds, [a hydrator](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs#L30-L32) adds them, and its switch `EnablePhoenixOonReplies` is off by default. If the lookup of the post finds nothing, the list is empty. The reposted account is filled the same way, so it can be missing too.

## When the third filter runs

The switch must be on, the request must not be for older posts, and its context must not be pull to refresh, launch, signup, foreground truncation or gap (`conditions`).

- **It may have little to do.** By default [Phoenix drops posts that were served](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/previously_served_posts_filter.rs#L17-L22) on every request. If no post in the choice was served, this filter changes nothing (`idle`). That Phoenix leaves none is by reading and is not proved from the request on. A post that comes from elsewhere is not covered by that filter.
- **The two methods differ.** `get_for_you_feed_urt` [copies the context](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/server.rs#L427) into the query. `get_for_you_feed` does not, so there the context is empty text. What X's `RequestContext::parse` makes of that is not published. With the made-up one here, a request at launch is left alone by the first method and changed by the second (`at_launch`).
- **The timeline follows the new order.** The server passes positions to entry builders, which may use them for client events. It then assigns the entries' final sort indexes in list order. A client of `get_for_you_feed` can read the positions directly.

## The loop

The third filter repeats until no ad is next to a served post. `texts` shows that it ends, within twice the length of the feed and one round. It depends on the tests for a candidate. Without the test that a candidate was not served, the loop does not end (`Edited.endless`, for 60 rounds). The compiled filter also ran into the time limit when a post next to an ad was allowed to move, and when the side above was taken for the side below.

## How it is connected

- `texts`: X's text for each `filter`, parsed in the kernel, gives exactly the function that the other theorems are about.
- `FromText`: a filter call that came back gave what the text gives, and the filter is on if the text of its `enable` says so. **This is assumed** for the calls that the runner makes.
- `in_a_request`: the lists come from the text of `ForYouCandidatePipeline`'s constructor. For each finished request it gives the selected items, the removed items and the task of the side effects, from what the sources and the selector gave.
- `met`: a server with X's texts for the method, both pipelines, the source between them and the three filters. Its other components are made up.

## What was tested

`checks/OuterFilters.py` compares 15 texts with upstream and notices 52 altered copies. It runs 4,000 random feeds through compiled Rust, each filter alone and all three in X's `execute_stages`, and gets the same conditions, items, positions and order as Lean. Twelve more cases have their answer written in the check, among them the feed of `third_reorders`, ads of nobody, answers with and without ancestors, a pushed post that no other item stands for, and an ad that goes for a post beyond the cut. Then it makes 17 edits of the texts. Each changes what Rust does, and Lean follows. The kernel rejects a forged parse.

`OuterFilterProof/Requests.lean` has whole requests. `Timelines.lean` has those to the timeline method. **The kernel runs six of them**: the text of the method, both pipelines, the source between them and the three filters, with the third switch off, on, and on at launch. They are for one made-up server. Each needs some 4 GB of memory. Before the review all whole requests were `#guard`s, which Lean's evaluator runs and the kernel does not check. Three still are. In that server each filter is the function that its text gives on every feed (`Example.runs`), so the kernel need not run the evaluator inside the evaluator.

**The review found two faults in the evaluator.** Neither touched the published texts, and no theorem changed.

- `else` could see the names that `if let` binds, if the pattern matched and a later condition failed.
- An enum value against a constant or an alias as the pattern was taken for a mismatch. Rust may take that branch. Now it is `stuck`.

`OuterFilterProof/Refused.lean` has both, checked by the kernel, and the check runs the first kind in Rust.

## Limits

- The Lean reading of Rust is hand-written. It is tested and not proved.
- What counts as a risky post, which accounts an advertiser excludes, `RequestContext::parse`, the switches and the reading of an ad are free functions. The theorems hold for all of them. The check uses X's rules for the first two in Rust and gives Lean the answers.
- Metrics and the log of dropped ads (`ad_drops`) are left out. The check tests that the metric functions get no way to change the feed.
- `partition` is taken as one step. Integers have no upper limit in Lean, except where a position is written.
- `FromText` is an assumption about the runner's calls. `met` shows that it can hold, and not that it holds at X.
- Sources, the selector and all clients are free. X's blender is not connected here. [Its own file](BlenderPath.md) is about that.
- The whole requests are for one made-up server with four posts and two ads.
- The published defaults need not be what X runs.
