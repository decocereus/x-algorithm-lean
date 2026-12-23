# The seven other sources of For You

[OuterSources.lean](../OuterSources.lean), [OuterSourceProof/](../OuterSourceProof), [checks/OuterSources.py](../checks/OuterSources.py)

`ForYouCandidatePipeline` has [eight sources](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/for_you_candidate_pipeline.rs#L267-L285). [ForYouPath](ForYouPath.md) follows `ScoredPostsSource`, which brings the ranked posts. The others were an assumption: `SharedTimeline.Passes.others` and `NetworkProof.Passes.own` say that they give no ordinary post. This proves it from their text.

| Source | Gives, if its client answers | Position | Gives an `Item::Post`? |
| --- | --- | --- | --- |
| [`AdsSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/ads_source.rs) | one `Ad` for each ad, in the order of the answer | 0 | no |
| [`WhoToFollowSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/who_to_follow_source.rs) | one module with the first one to three users, or nothing if there are none | 0 | no |
| [`PromptsSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/prompts_source.rs) | one `Prompt` for each injection, in order. An error if one cannot be serialized | 0 | no |
| [`PushToHomeSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/push_to_home_source.rs) | one `PushToHome` for the pushed post, or nothing if it is not found | 0 | no |
| [`JetfuelFrameSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/jetfuel_frame_source.rs), [`JetfuelDirectFrameSource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/jetfuel_direct_frame_source.rs) | up to eight `Frame`s each. An error only if a fetch failed and no frame is left | 0 | no |
| [`FeedSurveySource`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/feed_survey_source.rs) | one `FeedSurvey` | 12 | no |

If a client fails, the source gives an error and the pipeline goes on without its items. Two failures do not do that: without the reply service the pushed post comes without the faces of repliers, and one failed frame does not take the others with it. If a client panics or never answers, so does the source, and then the join of all sources (`taken_down`).

An ad can be a promoted post, but it comes as an `Ad` and not as a `Post`. So "gives no post" here means: no item of the kind that ranked posts have.

There are two claims. The one about the texts is at level `source`, the one about whole requests at level `differential`. **They discharge no obligation.** `sources-1` and `end-to-end-1` stay open. [Review](#review) says who has looked at them.

## What it means for a creator

- **Six of these seven sources cannot bring your post back.** They only bring ads, account suggestions, prompts, cards and a survey. Ranked posts come from `ScoredPostsSource` alone.
- **If a request names your post as pushed and X's lookup of it fails, the feed can lose the post.** The feed drops its normal copy and plain reposts of it, and nothing replaces them.
- **A reply, a quote or an ad can still carry it.** The filter leaves these alone. A reply that was ranked is shown under the post that it answers.

This is about the published code. It says nothing about how often a lookup fails, what a push notification opens, or reach.

## A failed push can take a post out of the feed

The source for a pushed post and the filter against its copies are on under [the](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/push_to_home_source.rs#L19-L21) [same condition](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/push_to_home_dedup_filter.rs): the request names a post (`same_enable`). The filter does not look whether the source gave anything. So for a request that names post 6:

| The lookup of post 6 | The source gives | Ordinary copies of post 6, and plain reposts | Theorem |
| --- | --- | --- | --- |
| finds it | one `PushToHome` item | removed | `push_decides`, `pushed_request` |
| does not have it, or leaves it out of the answer | nothing, and no error | **removed all the same** | the same |
| has an error for it | an error, so nothing | **removed all the same** | the same |
| panics or never ends | the source does the same | there is no answer to the request at all | `unanswered` |

- **No fallback.** None of the other six gives a push item, and none of the seven an ordinary post (`pushed_request`, `others`).
- **After a lookup that does not find the post**, the answer has no push item, no ordinary copy and no plain repost of it, even if the ranking had brought it (`lost`). `finished_run` is such a run of a made-up server, by the text of the runner and checked by the kernel.
- **The selector matters.** `pushed_request` assumes that the selector creates no ordinary posts. A selector could satisfy that rule and still create a notification item, as `forged_push` demonstrates. Here `lost` and `push_items` assume that every selected item carries a payload the selector received. [PushOrigin](PushOrigin.md) checks notification items directly against X's selector and states what it needs from external helpers.
- **Found is not yet shown.** In a timeline for ads only, X's selector [takes the ads alone](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/selectors/blender_selector.rs), so a push item is left out too.

**Post 6 may still be there in another item** (`early_stays`, `still_there`):

- An answer to it stays. If post 6 is among its ancestors, the timeline has [both in one conversation](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/urt/convo_marshaller.rs), post 6 above.
- A quote of it stays, and so does a video carousel that has it.
- An ad for it stays, unless the first filter takes it out for its author.

What else this does not say:

- **How often it happens.** The lookup asks another service, and its failures are not in the release.
- **What the viewer sees.** The app may show the post in another way when a notification is opened. Clients and delivery are not in the release.
- **ID 0.** The server turns it into no ID, and then both the source and the filter are off. With the ID 0 in a query, the filter would take out every post that is no repost (`OuterFilter.zero_id`). The comparison has such cases.

A fallback in the source alone would change nothing. `Edited.lean` has a push source that gives an ordinary post if the lookup finds nothing, and the filter takes that one out too (`edited`).

## What a fix to `Passes.others` needs

**As it is written, `SharedTimeline.Passes.others` cannot be proved from the texts.** It quantifies over every list `ks` of components, also of those that For You does not list. `unwired` has a sound server, with exactly these texts in its seven sources, for which it is false: one unlisted component would give a post if it were asked. Nobody asks it.

The change is one condition, `∀ k ∈ ks, k ∈ forYou.sources`. `others` proves that form. This file does not edit `SharedTimeline`, so it goes around:

- `onlyWired s` is the server `s` whose join refuses unlisted sources. `only_server` proves that the two answer every request alike.
- `passes` gives `Passes (onlyWired s)` from the texts, `Live.Sound` and the parts on filters and the selector (`After`).
- `from_request` has the conclusion of `SharedTimeline.from_request` about `s` itself. The assumptions about sources are gone. `FromText` is in their place.
- `after_texts` gives `After` from the texts of [the three filters](OuterFilters.md) and of [the selector](BlenderPath.md). `every_text` says that all these texts fit into one server. So `from_request` then assumes nothing of a source, a filter or the selector but its text.
- `answers`, that the join has one answer for each source, already follows from `Live.Sound`.
- `own` proves `NetworkProof.Passes.own`, which is about listed sources as it stands.

## What is assumed

- **`FromText`.** If the join got an answer from one of the seven that For You lists, the text of that source gives it, inside the text of `Source::run`, for some answers of the clients. `push_decides` says that these cannot hide how the lookup went. It says nothing about a join that panics or never ends. `withTexts` puts the texts into any server, so it can hold, and `met` has a server for which all assumptions hold at once.
- **The clients are arbitrary.** Each call may answer anything, fail, panic or never come back. `never` also covers a task that is dropped while it waits. Two equal requests for a frame may have different answers, and each call may depend on all calls before it (`texts_from`).
- **The join of `withTexts` runs one source after the other**, so `unanswered` is about that join. In Rust they run interleaved. If one source hangs and a later one panics, `join_all` panics and this join may hang. Both give no answer. `FromText`, `pushed_request` and `from_request` hold for any join that keeps its order.
- **What For You still assumes in `from_request`**: `Live.Sound`, the two bodies of Phoenix that share a cell (`J`), and that no query hydrator writes this cell (`Quiet`).
- **Free functions**: `frames::eligible`, `occurrences`, `resume_index`, the serializer, `get_viewer`, the decider, `RequestContext::parse` and `feed_cursor_direction`. A panic inside these is not modelled.

The types of the requests are not in the release. Where the text fills them with `..Default::default()`, Lean records that and no more. Two collection types in the request for prompts are read as lists.

## What was tested

`checks/OuterSources.py` runs in about 50 seconds.

- 25 texts equal upstream, and 68 altered copies are noticed. It also reads which variants of `Item` each file writes outside its tests, and the order in the constructor.
- 6,000 random cases go through upstream's files, compiled with stand-ins for the clients and the generated types, and through Lean. Each source alone gives the same requests, items, errors, panics and endless calls. All eight sources with their own `enable` and the first two filters, in upstream's `execute_stages`, give the same kept and removed items. In 281 of these no push item came and a copy was removed. In 38 of those an ad for the post stayed.
- 25 edits of the texts, in two programs, give the same results in both. Each edit alone changes some case. One is the fallback of `edited`, with which `Passes` is false. `Edited.lean` also has ads as posts, which only Lean runs.
- The kernel rejects a forged parse of two altered texts.

`Requests.lean` has whole requests to `get_for_you_feed` as `#guard`s. Lean's evaluator runs those and the kernel does not check them, so no theorem or claim rests on them. The runs in `Finished.lean` and `Controls.lean` are theorems. `Refused.lean` has what the evaluator must not guess: a pattern that may be a constant or an alias, a closure that writes to a variable around it, and an unknown function are `stuck`.

## Review

A second agent has read the seven sources, the Lean and this note against upstream. No person has. **It found no error in what the seven texts give**, and no source of the seven gives an `Item::Post`. It changed the following:

- **`pushed_request` was read as more than it says.** Its condition on the selector is about ordinary posts, so it does not exclude a push item from the selector. `forged_push` shows one. `push_items` and `lost` were added, with the condition that does.
- **"In no form" was wrong.** The note said so of post 6 after a failed lookup. An answer that has it as an ancestor stays, and so do quotes, carousels and ads (`early_stays`, `still_there`).
- **`FromText` asked too much.** It also spoke of a component that For You does not list, if its type had the name of a source. Now it is about the listed ones. `FromText.got` can be used as before.
- **How the lookup went** was only known for some clients that fit the answer. `push_decides` holds for all that fit.
- **A lookup that panics or never ends** was only an example. `unanswered` is for every server of this form.
- `finished_run` did not say that the query still names the post after it was hydrated. Now it does.
- `after_texts` and `every_text` connect the text of the selector.
- Three edits were added to the comparison. One reaches a branch of `JetfuelDirectFrameSource` that no published request can reach.
- The first claim went from `differential` to `source`, by the rules of [VERIFICATION.md](../VERIFICATION.md).

## Limits

- The Lean reading of Rust, `OuterSource.eval`, is hand-written. It is tested and not proved.
- A future is evaluated where it stands. That is right because each one here is awaited.
- An iterator is evaluated at once and to its end. That is right because no closure in one here panics or changes anything.
- Two names of `EntityIdType` count as two types.
- `#[async_trait]` and the attributes of `Source::run` for statistics and tracing are not in its text here.
- When a source is on is in [Activation.lean](../Activation.lean). Here only the condition of the push source is used. The check takes the others from compiled Rust.
- Logs and metrics are left out.
- The published defaults need not be what X runs.

## Attribution

[Source.lean](../OuterSourceProof/Source.lean) holds the text of 22 items from nine files of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), Apache-2.0: the seven source files above, `home-mixer/frames/request.rs` and `home-mixer/params/config.rs`. [Edited.lean](../OuterSourceProof/Edited.lean) has two of them with one change each, marked there. The files have no copyright header upstream.
