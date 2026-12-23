# From the stored history of served posts to keep or drop

When X's server puts posts into a response, it stores their IDs. The next request looks them up, and [one filter](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/previously_served_posts_filter.rs) drops posts whose IDs were stored a moment ago. [QueryFields](QueryFields.md) proved what this filter does *given* the output of two helpers. `ServedHistory.lean` runs these helpers too, by their published text. So the decision follows from the raw history.

**The result**, for For You and Ranked Following, at the published on/off conditions: a post is dropped by this filter exactly if the post itself, its original (if it is a repost) or its direct parent (if it is a reply) is among the newest 100 IDs that were stored in the last 10 minutes, for the same viewer, the same feed and the same platform. If the lookup fails, the list that the client sent decides instead.

*Served* here means that an ID is in this history. It does not mean that the post reached the phone or that anyone looked at it. The pipeline [stores the IDs beside the response](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/candidate_pipeline.rs#L527-L540) and does not wait for either. Posts that a viewer saw are handled by other filters.

Seven of the eight claims are at level `source`, the published settings at `differential`. A second agent reviewed all of them against upstream. It added the limit around a repost, the direct run of `for_request` and tests, which nobody else has reviewed. No person has reviewed any of it. The claims discharge no obligation.

| Text | Upstream | Lean |
| --- | --- | --- |
| `recently_served_ids`, `is_module_eligible`, `other_platform_recent` | [served_history_query_hydrator.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/query_hydrators/served_history_query_hydrator.rs) | `HistoryProof/Recent.lean`, `Eligible.lean`, `Others.lean` |
| `build_post_entries`, `build_tweet_entry`, `nonzero` | [update_served_history_side_effect.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/update_served_history_side_effect.rs) | `HistoryProof/Write.lean`, `Limit.lean` |
| `for_request` | [served_history_client.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/clients/served_history_client.rs) | `HistoryProof/Feed.lean` |
| Eight switches | [param.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/params/param.rs) | `HistoryProof/Facts.lean` |
| `hydrate`, the pipelines, `filter`, `related_post_ids_iter` | as in [QueryFields](QueryFields.md) | `FieldProof`, `WiringProof`, `Bridge`, reused |

## What this means for someone who posts

These hold for this filter in this release, not for reach in general.

- **The block is short.** At most 10 minutes, to the millisecond. After that this filter no longer holds the post back. (`window`, `after_serving`)
- **It can be shorter.** Only the newest 100 IDs count. A repost takes two places, a repeated post takes one each time, and ads take places too. Older responses are lost first, and within one response the later items. (`listed`, `stored_order`, `reposts_fill`)
- **It is per viewer.** One viewer being served your post does not affect another viewer. This is in the key of the storage, which was read and tested but not proved.
- **A repost usually takes its original with it.** If the original is listed, its reposts are dropped. If a repost and its original are both listed, so are the original and all its other reposts. (`relatives`)
- **But not always.** The repost's own ID comes first and that of the original second. If the limit falls between them, only that repost is dropped. The original, its other reposts and its direct replies pass this filter, unless another listed ID blocks them. (`repost_split`, `cut`, `cut_in_feed`)

  | Newer IDs in the list | Dropped because of the repost |
  | --- | --- |
  | up to 98 | the repost, the original, its other reposts, its direct replies |
  | 99 | the repost alone |
  | 100 | nothing |

- **Direct replies go with the post.** While a post is listed, a reply straight to it is dropped as a candidate. A reply to that reply, a quote and your other posts are not. (`relatives`)
- **A served reply also counts for its parent and the root, not for the whole thread.** The IDs in its `ancestors` are stored with it. For posts in For You and Ranked Following the release fills these with the parent and the root, both for posts [from accounts the viewer follows](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L89-L95) and, if `EnablePhoenixOonReplies` is on (its default is `false`), for [replies from other accounts](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_hydrators/phoenix_reply_ancestors_hydrator.rs#L79-L86). In a longer thread the posts between are not stored. Without `ancestors` only the reply is, and the parent can still come. (`after_serving`)
- **One response can be too long for the list.** 35 replies with two ancestors each are 105 IDs. The last two replies are then not listed, although they were just served. (`long_page`)
- **A quote is separate.** The server does not store which post was quoted, and the filter does not look at it.
- **Video carousel.** A post that was served only in the carousel is not listed, so this filter lets it come again as a normal post. (`shown_ids`)

How often a session reaches 100 IDs within 10 minutes is not known from the release.

This is not advice to repost or to time posts. The filter only removes. A post that it keeps still has to be found, ranked and selected, and other filters look at it as well.

## What changes the behaviour

| Setting | Published default | Effect |
| --- | --- | --- |
| `ExcludeServedTweetIdsDuration` | 10 minutes | the window |
| `ExcludeServedTweetIdsNumber` | 100 | the limit |
| `EnableCrossPlatformServedIds` | `false` | with `true`, the histories of Android, iPhone and web count too |
| `EnableUrtMigrationComponents` | `true` | storing and looking up at all |
| `EnableServedFilterAllRequests` | `true` | with `false` the filter runs only for some requests for older posts |
| `WhoToFollowFatigueHours`, `FeedSurveyFatigueMinutes`, `VideoCarouselFatigueMinutes` | 30 h, 1,440 min, 60 min | when such a module may come again |

`published_settings` reads these from the release. **What X runs with is not in it.**

- **Another platform, not another device.** The key has a platform and no device. At the default, what an Android phone was served does not count on the web. Two phones with the same platform share one history. Which app belongs to which platform is decided by `app_id_to_served_history_id`, which is not in the release. So nothing is said about a tablet, for example.
- **Another feed.** Ranked Following and Following each have their own history. All other request types share that of For You. This also holds with the switch for other platforms on: it reads the same feed there. (`feeds_apart`)
- **Modules.** They may come again exactly at the end of the interval, or if the history has none. Only this platform counts, also with the switch on. (`module_eligible`)

## When something fails

- **This platform's lookup fails:** the list that the client sent is used in its place. (`history_decides`)
- **A record that cannot be read** is left out with a warning in the log, and still counts for the 100 responses of an answer. The check runs this.
- **Storing fails or is late:** the response goes out anyway. The next request then does not find these IDs.
- **Another platform's lookup fails:** it counts as empty. The request goes on, and only a metric shows it. (`failure_is_silent`)
- **A response without a time** is ignored. One with a time in the future counts. The client takes the time from the key of the record, which is the time of the request that stored it.
- **Overflow.** The start of the window leaves `i64` only for times hundreds of millions of years away. Then a checked build panics and a release build wraps. The theorems name the exact range.
- **IDs from 2^63** go through `i64` as negative numbers and come back unchanged. (`HistoryProof.u64_back`)

## Read, not proved

- An answer of the storage holds at most 100 responses, newest first. A 101st is lost even inside the window. The check runs this.
- After a request that found more than 50 responses, [upstream deletes](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/side_effects/truncate_served_history_side_effect.rs#L23-L58) the 51st to the last of them, however new they are. More than 50 responses in 10 minutes therefore also shorten the list. The check runs this.
- Nothing in the release says how long the database keeps a record. `put` gives no lifetime. If records expire sooner than after 10 minutes, the block ends then.
- Whether the database includes a record exactly at the start of the window, for other platforms, is not in the release. If not, that one record is missed. The check runs both.
- `served_ids` has other readers: the [ads filter](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ad_adjacent_served_filter.rs#L59), a metric, and [Phoenix retrieval](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/phoenix_source.rs#L73), which sends it along only if `PhoenixRetrievalExcludeSeenPosts` is on. Its default is `false`.
- [SideEffects](../SideEffects.lean) has models by hand of the storage, such as two responses at the same millisecond. They are not repeated here.

## What is assumed

- The Lean meaning of Rust in `Bridge`, and in `HistoryProof/Link.lean` the iterator methods that it lacks. They are tested against `rustc`.
- As in `QueryFields.served_decides`: components do what their texts give (`Follows`, `Says`), and enable conditions have their defaults. `history_applies` shows that this can hold.
- The storage returns what was stored. Thrift, the database and `app_id_to_served_history_id` are not in the release.
- `join_all` and `await` give the answers in order. A scan of another platform that never ends is not covered.
- Constants of `EntityIdType` are compared by name, because their numbers are not in the release.
- The meaning of `match` in `HistoryProof/Feed.lean`: the first arm that fits. It covers variants without data and `_`, and refuses the rest. The parsed text is not rewritten. The check compares all five request types and two edited texts with `rustc`.

## How it was checked

`python3 -B checks/ServedHistory.py DIR` takes about 45 seconds. It

- compares all 13 texts with upstream, and notices 60 altered copies,
- compares the variants of `RequestType` and `TimelineType` with upstream,
- compiles five whole files of upstream with stand-ins for unpublished crates, and compares them with Lean on 4,007 histories, 1,500 answers of other platforms, 500 stored posts and 3,005 stories from storing to filtering. The stories include 98, 99 and 100 IDs before a repost, and the response with 105 IDs,
- compares `for_request` and the key for every request type, 32 answers with records that cannot be read or have a short key, and 9 histories after the deletion,
- repeats this without overflow checks,
- makes 25 edits of the Rust, all of which change the result. For the two of `for_request`, Lean runs the edited text and agrees,
- has the kernel reject a forged proof about an edited text.

In Lean, `edited_window` is a text with `>` for `>=`, and `edited_feeds` has two texts of `for_request` with other arms. Each gives another answer.
