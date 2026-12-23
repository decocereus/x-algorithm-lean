# Where a push item comes from

[PushOrigin.lean](../PushOrigin.lean), [PushProof/](../PushProof), [checks/PushOrigin.py](../checks/PushOrigin.py)

A request can name a post from a notification. [`PushToHomeSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/push_to_home_source.rs) looks it up and gives one push item, `Item::PushToHome`. If the lookup finds nothing, it gives nothing. [`PushToHomeDedupFilter`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/push_to_home_dedup_filter.rs) removes the ordinary copies of the post in both cases. [OuterSources](OuterSources.md) proves this.

One question stayed open. [`BlenderSelector`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/blender_selector.rs) runs after both, and it builds a push item of its own in [`pin_push_to_home`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/blender_selector.rs#L172-L183). `OuterSources.pushed_request` does not exclude that the selector makes one up, and `forged_push` there shows a server that does. `OuterSources.lost` excludes it by assuming that the selector gives only payloads that it got.

**X's selector makes none up.** This is now proved from its text, and that assumption is gone.

There are two claims. The one about the selector is at level `source`: its theorems are stated about X's text. The one about a whole request is at level `differential`, since it assumes that the server runs the texts. **They discharge no obligation. A second agent has reviewed them, and no person has.**

## What it means for a creator

- **A failed lookup leaves nothing to stand in for your post.** If a request names it and the lookup does not find it, the feed has no push item, no normal copy and no plain repost of it.
- **It can still be there through something else**: an answer to it, an ad for it or a video carousel.
- **A timeline with ads only has no push item**, even if the lookup found the post.

This is about the published code and the items that its For You pipeline gives. [OuterComposition](OuterComposition.md) follows them into the response message. What the app shows when someone opens a notification is not in the release, and neither is how often lookups fail.

## What is proved

| The push item | In the answer of For You | Theorem |
| --- | --- | --- |
| the source gave one | if there is one, it is that one, whole, and for the post that the request names | `push_from_source` |
| the lookup found the post | if there is one, its author, parent and conversation are those that this lookup gave for that ID | `composed` |
| the lookup found nothing, or failed | none, and no ordinary copy or plain repost | `composed`, `lost`, `no_push_given` |
| the request names no post | none | `no_push_asked` |
| ads only | none, also if one came in | `ads_only` |

These rest on one theorem about the selector, `value_origin`: **whatever stands inside an `Item::PushToHome` of its result is the payload of an `Item::PushToHome` that came in.** It holds for any request, any items and any setting of the ads blender.

### From the feed back to the lookup

`push_from_source` stops at the answer of the source, and it leaves open which items count as push items. `composed` closes both gaps on the servers of [OuterComposition](OuterComposition.md). There the sources, the filters and the selector read an item in one world, and that world calls the source's item a push item. Behind each one in the feed is a lookup in the same request that asked for the named ID and found the post.

This is no empty statement. `composed_finished` has a server that meets every assumption, and a request to it that ends with one push item.

### Why this is about X's text

The evaluator of [BlenderPath](BlenderPath.md) does not stop at a forged push item. It is a value like any other. Only the last step, which reads the value back as a list of items, refuses it. A theorem about that list alone would hold for every text. So `value_origin` is about the value before that step.

Three changed texts break it (`false_when_made`):

| Changed text | What it does |
| --- | --- |
| `insert_feed_survey` | puts the survey in as a push item |
| `pin_push_to_home` | makes a push item when there is none |
| `select_ads_only` | puts each ad in as a push item |

Rust's types would refuse two of these as they stand. The evaluator has no types, so the proof has to do without them.

The same for a whole request: `forged_push` has a server that meets every other assumption of `push_from_source`, with the second changed text as its selector. The lookup finds nothing, and the request ends with a push item for the post.

### How the proof goes

- Of the 102 texts only `pin_push_to_home` names `Item::PushToHome` in an expression (`published_tidy`).
- A text that does not name it cannot make one, call by call and for any fuel (`eval_stays`).
- What reaches `pin_push_to_home` is what `partition_feed_items` put into `push_to_home` (`partition_gives`). The ads blender and three insertions run in between, and none can reach that variable (`select_gives`).

## What stays of a lost post

`still_there` runs the filter and the selector on nine items. The request names post 6.

| Item | In the feed |
| --- | --- |
| post 6 | no |
| a plain repost of it | no |
| an answer, with post 6 as its ancestor | **yes** |
| a post that quotes the author of post 6 | **yes** |
| an ad for post 6 | **yes** |
| a carousel | **yes** |

A post in this model has the account that it quotes and not the ID of the quoted post, so **nothing here is about quotes of post 6 itself**. X's filter reads neither.

## What is assumed

- **`Honest`.** Ten functions and some methods are outside the text, such as `frames::plan` and `UserAdLoad::for_request`. They must not hand over a push item that they did not get. The check reads the published return types of the ten functions and of three methods: none can hold a feed item. The types of the other five methods (`get`, `brand_safety_verdict`, `brand_safety_risk`, `contains_keyword_sequence`, `name`) and of the fields that the text reads are not in the release.
- **The server runs the texts.** When a source, a filter or the selector comes back, it gives what its text gives. `text_fits` puts the text of the selector into any server.
- **Nothing else is written as a push item** (`named`, `carousel`). In Rust the variants of `Item` do that. In this model a server may write its items in any way, so it has to be said. A server that calls nothing a push item meets this too, and then `push_from_source`, `no_push_given` and `no_push_asked` say nothing. `lost` and `composed` do not have this hole for the source's item.
- `Live.Sound`, as in [ForYouPath](ForYouPath.md).

## What is not proved

- **That a push item is there.** For ads only it is not. A text that loses it meets `value_origin` too (`unnoticed`).
- **That it is there once.** A text that puts it in twice meets `value_origin` as well.
- **Which of several stays.** The source gives one at most. If more reach the selector, the last one stays. The kernel runs one such request, and the comparison has more.
- **Runs that do not come back.** A panic of the selector ends the request.
- **That X's server is one of these servers.** This is not derived from Rust's dynamic dispatch.

The comparison tests the first three.

**ID 0.** X's server turns a pushed ID of 0 into no ID before the pipeline runs. The theorems hold for 0 all the same. If it came through, the filter would take out every post that is not a repost, since 0 is also what a post has when it reposts nothing.

## What was tested

`python3 -B checks/PushOrigin.py UPSTREAM_ROOT` runs all but the last row. It takes about 80 seconds on a busy laptop, since it compiles only the definitions that it runs. The proofs are the work of `VerifyAll.py`.

**The selector alone**, with zero to three made-up push items, which is more than the source gives:

| Test | Result |
| --- | --- |
| X's compiled filter and selector against their texts in Lean | 780 random requests: equal feeds, and equal push items inside the evaluator's value |
| The rules of push items, in the Rust answers | kept in all 780. 380 have a push item, 194 have a lost post, and 86 are for ads only with a push item in |
| 13 changed rules in Rust | all noticed, the rarest in 98 answers |
| Which of them break a rule of push items | 9. Six make up a push item, one ignores ads only, two break the filter. The other four only lose, double, move or choose a push item, and no rule is about that |
| The three changed texts, in Rust and in Lean | the same push items, and a forged one in 240 answers |

**The whole way.** X's eight sources, with the real `PushToHomeSource`, its filters and its selector are one Rust program, run by X's `execute_stages`. In all 1,500 random requests the response has a push item exactly if the lookup found the post and the timeline is not for ads only. ID, author, parent, conversation and faces are those of the lookup.

| The lookup | Requests |
| --- | --- |
| not asked | 178 |
| found the post | 566, of which 63 are for ads only |
| said that there is no such post | 183 |
| left the post out of its answer | 179 |
| answered for another post | 207 |
| failed | 187 |

In 405 requests Phoenix had an ordinary copy of the lost post, and none is in the response. Lean gives the same response for the 360 requests that it runs.

| Fault put into X's code | Requests that break the rule |
| --- | --- |
| the selector fills in a lost post, with the right ID | 647 |
| the selector always has a push item for post 6 | 805 |
| the selector drops the author | 503 |
| the source makes an item for a post that it did not find | 159 |

**The texts and the proofs:**

| Test | Result |
| --- | --- |
| The texts are the published ones | 143 texts, byte for byte |
| Where X's server builds a push item, outside its tests | the source and `pin_push_to_home`, and nowhere else |
| The proofs, with a directory for the build as a second argument | 24 modules, 17 theorems, standard axioms only, replayed by `leanchecker` |

## Limits

- The evaluator of Rust and its model of the library are hand-written ([BlenderPath](BlenderPath.md#what-is-assumed-or-missing)). That they read Rust correctly is tested and not proved.
- The clients and the generated types are stand-ins, in the Rust programs and in the servers of the examples.
- The published defaults need not be what X runs.

## Attribution

[PushProof/Changed.lean](../PushProof/Changed.lean) has six changed versions of three functions, `insert_feed_survey` and `pin_push_to_home` from `home-mixer/selectors/blender_selector.rs` and `select_ads_only` from `home-mixer/selectors/mod.rs`, of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), Apache-2.0. Each one says what was changed. The proof runs the texts in [BlenderProof/](../BlenderProof), [OuterSourceProof/](../OuterSourceProof) and `OuterFilterProof/`, which are not changed. [The check](../checks/PushOrigin.py) also changes lines of these functions, of `select` and `partition_feed_items`, and of `PushToHomeSource` and `PushToHomeDedupFilter`, in a temporary copy.
