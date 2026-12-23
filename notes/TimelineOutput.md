# Posts and timelines as they leave Home Mixer

`TimelineOutput.lean` is about `entry-3` in `Inventory/areas.json`:

> candidates_to_scored_posts and the URT conversion preserve item order and identity, including the f64 to f32 score narrowing.

**For posts this holds. For all kinds of items it depends on what counts as preserved, so `entry-3` stays open.** Nothing here discharges it.

| What `entry-3` could mean | Answer |
| --- | --- |
| Posts keep their order and ID through `candidates_to_scored_posts` | Proved from the text, for every list of candidates |
| Posts keep their order and ID through `make_urt_timeline` | Proved from the text. With overflow checks, for every request that does not panic |
| Posts keep both through the server, from selection to timeline | Proved for the texts, with the assumptions of `ForYouPath` about components |
| Narrowing keeps the order of scores | Two scores that are present and not NaN never swap. They can become equal |
| Every other item keeps its order, and its entry is made of that item | Proved for items that give an entry |
| Every item gives an entry | No. Some give none, and a cover becomes an instruction |
| Everything inside an item keeps its ID | No. A repost in a carousel is shown as its original, on purpose |

An earlier version of this file called `entry-3` false. Most of its examples lose something else than order or identity. An independent review corrected that, removed the assumption about the two functions of the server and added the comparison of whole requests. All three claims are at level `source`: the statements reach the exact text of every item that they name. That says nothing about whether the evaluator gives Rust its right meaning.

| Step | Upstream | Lean |
| --- | --- | --- |
| Candidates to posts | [scored_posts_server.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scored_posts_server.rs#L105), [`get_screen_names`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/candidate.rs) | `OutputProof/SourcePosts.lean`, `Posts.lean` |
| Feed to timeline | [`make_urt_timeline`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/mod.rs#L31) | `SourceTimeline.lean`, `Timeline.lean`, `Whole.lean`, `Panics.lean` |
| Sort indexes and cursors | [cursors.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/cursors.rs) | `Cursors.lean` |
| Each kind of item | ten marshallers in [util/urt/](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt) | `SourceItems.lean`, `SourceModules.lean`, `SourceAds.lean`, `SourcePrompts.lean`, `Items.lean` and one file for each kind |
| Behind the For You path | [ForYouPath](ForYouPath.md) | `Joined.lean`, `Linked.lean` |

Lean parses 49 upstream functions and constants from their exact text and runs them. The results are then shown equal to the models in `Entry.lean`, which were written by hand and until now only compared with Rust.

## What gets lost

- **Differences between scores.** `scores_tie`: 1 and the next larger `f64` both become the `f32` 1. The posts stay in place with their IDs. A client that sorts by the score it received could not restore their order. `scores_at_the_edge`: the largest finite `f64` becomes infinity and the smallest positive one 0. NaN stays NaN.
- **That a score was missing.** `missing_values`: `unwrap_or(0.0)` gives 0. After a post with score -1 the list of scores then rises, but the list of posts does not change. Whether such a list comes up depends on the selection, which is not read here.
- **Items without an entry.** `dropped`: people without a response, an empty carousel, a prompt that cannot be decoded, a cover and an unset item. None is a post, and the entries around them do not change.
- **The repost in a carousel.** `originals`: `as_source_tweet` shows the original. Upstream has a test for that. The carousel itself keeps its place and ID.

**Equal items get equal entry IDs** (`same_id`), such as a post twice in a feed or two surveys. The ID is a function of the item, so identity is kept. It is just not unique.

**Cursors near the ends of `i64`** (`overflow`) make a build with overflow checks panic. A build without them wraps, and the third post gets a higher sort index than the first, although the list order stays. The first sort index comes from the client's cursor, so this takes a client that makes one up. We do not know how the released binary is built.

Which of these can come up behind the published server, from reading and not from a proof:

| Case | Behind `for_you_server.rs` |
| --- | --- |
| Empty carousel | No. `run_pipeline` builds a carousel only from videos |
| People without a response, or two modules of people | No. `who_to_follow_source.rs` gives at most one module, with a response |
| Repost in a carousel | Not excluded. `is_carousel_video` leaves out replies, not reposts |
| Cover, or a prompt that cannot be decoded | Depends on an unpublished service |
| A post twice in one feed | Depends on filters that are not read here |

## What holds

**Posts**

- `posts_text`: the text gives one post for each candidate, in the same order. Each is made of its candidate alone, and all 30 fields are stated.
- `posts_keep`: count, post ID, author and ancestors stay, at each place in the list.
- `scores_keep`: if every candidate has a score, none is NaN, and the scores descend, then the scores of the posts descend too. They may become equal, but never swap.
- `composed`: `make_urt_timeline` gets the posts that `candidates_to_scored_posts` made of any candidates. Between the cursors, the timeline has one entry for each candidate, in the same order and with its ID. Scores may be equal, missing, infinite or NaN.

**Timelines**

- `timeline_text`: if a request `Works`, the entries of the text are those of the model, one for one: entry ID, sort index, posts, conversation, frame and cursor.
- `timeline_keeps`: each post of the feed has one entry, in feed order. The sort indexes fall by one from the top cursor to the bottom cursor. The field `position` of a feed item has no effect.
- `items_keep`: every item that gives an entry has its own, in feed order, made of that item by `renderItem`. The only other thing it takes from the feed is the last post before it, after which a heads card is named.
- `ids_recovered`: post IDs from 2^63 on turn negative, but no two `u64` IDs become equal.
- `works_of`: a request works if its first sort index is within 2^62 of 0 and the encoder takes both cursors.
- `timeline_panics`: with overflow checks, the text panics for every other request. So `Works` is exact there.

**Behind `ForYouPath`**

- `phoenix_items`, `phoenix_tweets`: Phoenix hands For You one post for each candidate it selected, in its order, and then the carousel.
- `server_posts`: the posts of the server are those of the text, for every query and all candidates.
- `answered`: a URT method that comes back refused the request, or the text of `make_urt_timeline` gave a timeline for a feed, and the method answers with that timeline, encoded. The posts of the feed are those that For You selected, in that order. With overflow checks, `u64` IDs and fewer than 2^63 items, each has one entry in that order, and the sort indexes fall. Without overflow checks the request has to work.
- `panics`: if the text of `make_urt_timeline` panics, so does the method.
- `arguments`: the arguments that the server passes are those that the timeline theorems are about.

**None of this is empty.** `assumptions_met`: every choice of components gives a server that meets the assumptions, if the first source is on where its text says so. In `one_request` the kernel runs a request from the method through both pipelines and both conversions, and one whose cursor makes it panic. `every_kind` has a timeline with every kind of item. `edits_show` has four edits of the texts that change the result.

## Four orders that are easy to mix up

1. **Selection.** The order that Phoenix selected, and then the order that For You selected. The theorems start from these. They do not say that Phoenix's order survives the blender of For You.
2. **List order.** The order of entries in the timeline. It is the order of the feed, without the dropped items and with a cursor at each end.
3. **Sort index.** It falls by one for each entry. A conversation, a pushed post with its parent, a carousel and people are one entry each, whose content has its own order.
4. **Pages.** The first sort index of the next page comes from the cursor that the client sends back. The theorems are about one request. They do not compare two pages.

The published source does not say which of these a client uses.

## What is assumed

**Nothing is assumed about the two conversions.** `ForYouPath` has them as functions without a stated meaning. An earlier version assumed `Reads.Faithful`: that they give what the texts give, wherever the texts give something. `OutputProof/Linked.lean` now builds the server from the texts, for any components, clients and services, and `linked_faithful` proves that condition. What is left:

- **`Site.Sound`**, from `ForYouPath`: while a request runs, each component is a function of its arguments. For `FollowingRepliedUsersHydrator` that is false, as [ForYouPath](ForYouPath.md) says.
- **Where the panic goes.** The functions of `ForYouPath` always give a value, so `settled` adds the panic of `make_urt_timeline` around the method. The call is the last one before the encoder. If the text panics, the method does.
- **How values are read.** `Rest.reads` and `candV` say which value of one evaluator stands for which of the other. That was checked by reading and by the runs below, not proved.

These come in as parameters (`Rest`, `Outside`, `PostNeeds`), and the theorems hold for every value of them:

- the clock behind `current_time_to_id`, the text of a cursor and the decoding of a prompt
- navigation, the new-posts pill, feedback and client events
- survey strings, translated strings, colours, images, rich text and callbacks
- `safety_label_to_proto`

They are assumed to return and not to panic. For the two functions of `under_the_hood.rs`, `posts_text` assumes what they return.

## Patterns

A `match` or `if let` leaves out an arm only if the value certainly fails its pattern. If the evaluator cannot compare the two, the run is `stuck` and no theorem speaks of it. Until 2026-12-23 it went on to the next arm, which was also wrong for `true`, for strings and for `|`. The texts have none of these.

- **Compared:** `None`, `Some`, `Ok`, `Err`, variants without data or with one payload, Booleans, unsigned literals, strings, pairs, `|`, and these inside each other.
- **`stuck`:** constants, a variant under an imported name, an alias or `Self`, slices, structs and longer tuples. `FeedItemKind` is the one alias it knows. As in [ServerPath](ServerPath.md#patterns), only the spelling of a name says whether it may be a constant.
- **The input model changed.** Previously, Lean accepted arbitrary strings for a recommended account's `context_type` and a relevance prompt's `display_type`. The new types (`Context` and `Display`) represent each case that the Rust code names. The remaining values share one `other` case because Rust handles them with the same wildcard branch.
- **The prompt constants are an assumption.** The [Rust code](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/prompt_marshaller.rs#L214-L218) matches the input type it calls `FlipRelevanceDisplayType`. The model assumes its `NORMAL`, `COMPACT` and `LARGE` constants have distinct numeric values. X did not publish their definitions. The proofs leave the resulting display field unspecified.

`Refused.lean` has examples of both kinds, `arm_unread` and `if_let_unread`.

## What stays open

- **Unpublished types.** The crates for URT and prompts are not in the release. The names of fields and constructors come from their uses.
- **Bytes.** `serialize_binary` and the encoding of a cursor are not published. The theorems end at the value that goes into the encoder.
- **Content.** For ads the theorems state the entry ID and place, not the content. For people and prompts they state only that there is one entry. For posts, conversations, frames and carousels they state which posts are shown.
- **NaN.** Lean gives one fixed NaN. Rust does not fix its payload. The check asks only for a NaN.
- **`FilteredReason`.** Its conversion is taken as the identity.
- **Iterators.** Lean runs a chain stage by stage, and Rust item by item. For the closures in these texts the result is the same.
- **The Following feed.** `make_urt_timeline` is covered for every request type. `reverse_chron_posts_source.rs` and `reverse_chron_following` have conversions of their own and are not covered.
- **The meaning of Rust.** `OutputProof/Semantics.lean` is written by hand and compared with `rustc` on finite inputs. That is `end-to-end-3`.

For `end-to-end-1`, this gives both conversions, item 4 in the list of [ForYouPath](ForYouPath.md), the meaning of their texts. The other items of that list are unchanged.

## The check

```sh
python3 -B checks/TimelineOutput.py DIR   # about a minute
```

- Compares the 49 texts with upstream, and the lines around them that fix their meaning, such as imports. 82 altered copies are noticed.
- Compiles upstream's `scored_posts_server.rs`, `under_the_hood.rs` and marshallers into one program, with overflow checks and without. Unpublished crates are stand-ins. So are `feedback.rs`, `navigation.rs`, `new_tweets_pill.rs` and `controller_data.rs`.
- Runs 490 lists of candidates and 393 timelines in compiled Rust and in Lean, which runs the parsed texts. They agree field by field. The cases include ties, NaN, infinite and missing scores, every kind of item, repeated items, prompts that cannot be decoded and sort indexes near the ends of `i64`. The check fails if one of 26 listed situations is never reached.
- 41 timelines panic in both. 24 of them give a timeline without overflow checks, and Lean gives the same one.
- 16,593 values are open in Lean, such as client events. There the check accepts whatever Rust gives.
- Makes 18 edits of the texts, among them reversed posts, the author's ID as post ID, another cast, rising sort indexes and a carousel that keeps reposts. Each changes answers of compiled Rust, and Lean follows on all 2,072 cases.
- Runs the 11 functions of `patterns_read` on their 31 values in compiled Rust, with the listed answers. For 11 patterns where Lean is stuck, Rust takes the first arm.
- Makes 7 more edits that the parser must refuse. It also forges a proof that an edited text parses to the published tree. The kernel rejects it and accepts the real one.
- **Sends 420 requests through the whole server.** The program of [ForYouPath](ForYouPath.md) has upstream's handlers, both pipelines, the source between them, `run_pipeline` and both conversions. Here its components make posts and items of all kinds. The reply is compared, so the timeline is the one that this program made of its own posts. Lean runs the server of `answered`. 212 replies are timelines and agree entry by entry: entry ID, sort index, posts, conversation, frame and cursor. The others are feeds with scores, refusals and 45 panics, 8 of them in `make_urt_timeline`.
- Makes 5 edits on that path. Each changes replies of compiled Rust. Lean follows the four that are in the two texts. The fifth makes `for_you_server.rs` pass the feed from last to first.

In the whole server, components, clients and the encoder are stand-ins, and so are the marshallers of ads and prompts. No component makes an ad, no task is cancelled and nothing hangs. The part before it runs upstream's own ad and prompt marshallers.
