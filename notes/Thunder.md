# Thunder: what is proved

Thunder is the service that returns recent posts from accounts a viewer follows. `Thunder.lean` covers its post store, request service, Kafka feeder and Kafka consumer at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. It builds on [`Retrieval.lean`](Retrieval.md), which modelled single inserts, deletes and reads.

```sh
python3 -B checks/Thunder.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 20 seconds.

The theorems are about a model written by hand from the Rust. X's own files are also compiled and run, both on fixed cases and against the model on random cases. That is testing, not proof. Nothing here shows how the deployed service behaves.

## Result

**The obligations do not hold as written.** Thunder can return a post twice and can leave out a recent post that it should return. Both need an author past a limit, or a race at startup.

For an author within the limits, the model proves the store exact and gives every reason a post can be missing. *Within pace* below means at most 5,000 posts on each of an author's three timelines (originals, replies and reposts, videos) created in any 48 hours, 10 minutes and 5 seconds.

| Obligation | What is proved in the model | Where it fails |
|---|---|---|
| thunder-1, the store | `reach_exact`: within pace, no post is lost, listed twice or missing from a timeline it belongs on. `reply_nodup`: no repeats in a reply. | Video overflow, repost redelivery |
| thunder-2, the reply | `reply_sound`: always newest first, within size, and only from followed, unblocked accounts. `reply_newest`: exactly the newest posts when no per-author limit applies. | 500-post scan limit, per-author limits |
| thunder-3, events | The same results for any order, repeats or lateness, including deletes that arrive first. `concurrent_read_sound`: a read during writes returns no deleted post. | Startup race, events that wait in a buffer |

All three stay open in `Inventory/`, because a hand-written model cannot close an obligation.

## Findings

All of these were reproduced in X's unedited Rust with its published limits. `finalize_init`, the feeder and the consumer ran on a small stand-in for `tokio`.

| Behaviour | Reproduced case | Lean |
|---|---|---|
| **A full video timeline hides an original post.** Dropping a post from the video timeline deletes its stored content everywhere. | An author posts one video, then reposts 5,000 videos, one every 34 seconds. At the 5,000th, the original leaves the ordinary feed reply. Sending it again does not help. | `video_overflow_hides`, for any cap |
| **A redelivered repost is returned more than once.** The overflow removes its content but not its timeline entry. Once its source is deleted, redelivery adds another entry. | One reply listed the same repost three times. | `redelivery_repeats`, for any cap of 2 or more |
| **Posts that cannot be shown use up the scan.** Thunder takes an author's newest 500 entries that are neither expired nor excluded, then drops deleted posts and disallowed replies. | 499 replies to an unknown post leave an earlier repost visible, and 500 hide it. Likewise, 500 deleted originals hide the one that remains. | `scan_starves`; `omission_explained` lists all three causes |
| **A late post during startup can blank an author.** Startup sorts the timelines, then turns on sorted inserts, while consumers keep running. A late post stored in between goes on the wrong end. When it expires, reads stop at it, and trimming does not remove it. | An author's ten newer posts vanished. Only posts written later came back. The same late post after startup hid nothing. | `startup_race_blanks`, `stale_tail_stays` |
| **Events can wait with no time limit.** After startup, each consumer thread applies events only once it holds 1,000. | A deletion followed by 998 events had no effect ten hours later. The next event applied it. | `small_batches_wait`, `poll_spec` |
| **Deleting a quoted post removes the posts that quote it** from Thunder. The feeder turns the event into a deletion of the quoting post. This may be intended. | Yes | `quoted_delete_removes_quoter` |

Other limits, also run at published values:

- Only the first 10,000 excluded posts and the first 10,000 distinct followed accounts are read. A blocked account still uses one of those places.
- A positive `max_results` is not capped by the service.
- Video requests ignore the caller's per-author limits. Other requests can only lower them.

### How likely are they?

- **Overflow** needs more than 5,000 video posts and video reposts from one account in about 48 hours, roughly one every 35 seconds. A repost counts as video if it carries one or if Thunder holds its source video when it arrives. The store accepts that rate. Whether X lets an account post that fast is outside the release and was not verified.
- **The repost repeat** needs that overflow, then the deletion of the source, then a redelivery. Redelivery is real: the feeder commits its position only after a whole batch is sent, so one failed send repeats the batch. The check runs that case.
- **The scan limit** needs only 500 entries in 48 hours, about one every 6 minutes.
- **The startup race** needs a post to arrive late in a short window. Its effect starts when that post expires, so it matters only if the post was already old.
- **The buffer wait** depends on traffic. A busy topic fills 1,000 quickly, and a quiet one does not.

### What reaches the feed

This part was read in the source, not run or proved here.

- **Repeats do not reach the viewer.** `DropDuplicatesFilter` is the first filter in [Home Mixer's post pipeline](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L480). What remains is lost space: each copy uses one of the author's 30 reply and repost places, and one place in the reply. `repeat_costs_a_place` proves only that removing repeats makes the list shorter.
- **Hidden posts are not restored by later steps.** Another source may still supply the same post.
- **The feed does not use the video path.** [`thunder_source.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/thunder_source.rs#L30) always sends `is_video_request: false` and no per-author limits. The video timeline still affects the feed through the overflow.
- Thunder is skipped when cached posts are used.

## Theorems

Names are in `ForYou.InNetwork`.

| Area | Result |
|---|---|
| Trimming | `trimStore_spec`: the exact effect of one trim on every timeline. `popped_expired`: within the cap, only expired posts go. `trim_round`: any five consecutive trims cover every author. |
| Any history | `reach_base`: invariants for every sequence of inserts, deletes, startups and trims, with any order and repeats. A deleted post never comes back, even after its deletion record is trimmed. |
| Exact store | `reach_exact`, for an author within pace. Other authors are unrestricted. |
| Replies | `reply_sound`, `reply_per_author`, `reply_nodup`, `omission_explained`, `reply_newest`. The first four cover video requests. The first three cover any timeout. |
| Startup | `bury_reach`: the final cleanup changes nothing if steps are atomic. `catchup_race_resurrects`: why it is needed when they are not. |
| Interleaving | `concurrent_read_sound` and `finished_delete_wins`: a reader takes one timeline, then looks up each post while single-lock writes run. The reply need not match any one moment. `delete_micros` splits a delete into those writes. |
| Intake | `poll_spec`: events are neither lost nor reordered, and fewer than one batch waits. `original_has_no_parent`: skipping the reply rule for originals is safe. |
| Feeder | `skipped_delete_harmless`: a deletion skipped as too old is for a post the store would refuse anyway. |

## How it is tied to the source

The check requires 13 Thunder files to match their SHA-256 hashes. It rejects compiler warnings, `sorry`, `native_decide` and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

| Source | Evidence |
|---|---|
| [`post_store.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs) and [`thunder_service.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/thunder_service.rs), whole files | 2,000 random histories against the model: startup, inserts, repeats, deletes, trims, timeouts, and feed and video requests. Limits are lowered so cases reach them. |
| [`tweet_events_listener.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/kafka/tweet_events_listener.rs), whole file | 500 random batches against `feeder` |
| [`tweet_events_listener_v2.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/kafka/tweet_events_listener_v2.rs) and `kafka/utils.rs`, whole files | 500 random poll sequences against `poll` and `normalize`, on one partition and one thread |
| The same files with the published `config.rs` | 27 fixed cases, including every finding above |
| `main.rs`, `kafka_utils.rs`, `args.rs` and `schema/tweet_events.rs` | 18 passages are present, in order within each file. Not run. |

Stand-ins replace `dashmap`, `tokio`, `tonic`, `governor`, `anyhow`, protobuf types, Thrift types, Kafka and Strato. The clock is replaced so that hours pass instantly.

Three tests were run once and are not part of the check:

- **Mutations.** 22 single changes were made to copies of the Rust. The check catches 18. The other four change only memory use or repeat a later test, so by reading they cannot change a reply. An earlier version missed three more, and the random cases were widened to catch them.
- **X's own tests.** All 10 in `post_store.rs` and `thunder_service.rs` pass with the real `dashmap` 6.1.0 and `tokio`.
- **Real threads.** For 20 seconds, three writers, a trimmer and four readers shared one store on the real `dashmap` and `tokio`. In 389,457 replies there was no repeat, wrong order, wrong content, expired post or post whose deletion had already finished. This cannot rule out a rare race.

## Assumptions

- **Data.** A post ID always arrives with the same content. A post is deleted no earlier than it was created. No author has ID 0 and nobody follows 0. IDs are not negative.
- **Numbers.** Times and IDs are unbounded integers.
- **Clock.** It never goes backwards. `skipped_delete_harmless` also assumes the feeder's clock is not ahead of the store's.
- **Trimming.** Each author is trimmed at least once per `gap`. The published schedule gives 10 minutes, but it skips missed ticks, so a stalled process can exceed that.
- **Atomic steps.** `Reach`, and every reply theorem built on it, treats each insert, delete, startup sort, trim and read as one step. Only `concurrent_read_sound` and `finished_delete_wins` allow interleaving, and they promise less.
- **Writer order.** The interleaving theorems need a post's content to be written while no deletion record exists. After startup a one-permit semaphore ensures this between batches. During startup nothing does.
- **Libraries.** Rust's unstable sorts are trusted. Equal times may come out in any order.

## Not covered

- That inserts and trims split into the single-lock writes of `Micro`. This was read, not proved. Only deletes are.
- Freedom from deadlock and the memory ordering inside `DashMap`. In the source, timeline locks are taken before content locks and never the other way round. This was read only.
- Kafka itself: partition assignment, rebalancing, retention, ordering between partitions, and offset commits beyond the one replay case. Several consumer threads running together were not run.
- Whether startup's caught-up signal means every partition is complete. A thread signals once its total lag is below 1,000 per partition.
- Protobuf and Thrift decoding, gRPC, the rate limiter's timing, the Strato follow list, metrics, and the HTTP and gRPC servers.
- Malformed upstream events. The feeder calls `unwrap` on several fields.
- Production settings, traffic and how often any finding occurs.
