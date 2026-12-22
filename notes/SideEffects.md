# What one request leaves for the next

`SideEffects.lean` models what Home Mixer writes after it has a response, and what a later request reads back. It joins those writes to `RequestFlow.lean`, which until now let the cache and the served history hold anything. Its 87 theorems are about xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/SideEffects.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library, and takes about a minute.

**The definitions are written by hand from the Rust.** The theorems are about those definitions and say nothing about what X runs in production.

## The two obligations

Both stay open in `Inventory/areas.json`, because only a source-level claim can close one.

| Obligation | Result here |
| --- | --- |
| `side-effects-1`: the writes establish the state the next request assumes | **False as stated**, even when every write succeeds. True under the conditions below. |
| `side-effects-2`: no side effect can change a response already returned | **True in the model**, given safe Rust's ownership rules and a text search that finds no side effect writing shared data. |

## The stale in-network flag

`RequestFlow.cached_unfollowed_author` starts from a cache with 500 posts by one account that the viewer has since unfollowed. All 35 returned posts are still marked in-network. Can an earlier request leave such a cache?

**That exact cache, not from an in-network-only request.** Thunder returns at most 50 originals and 30 replies per account. So such a request stores at most 80 posts by one account (`cached_author_cap`), and a usable cache needs at least seven accounts (`usable_needs_seven_authors`). This assumes the published limits and the carousel off, as published. A general request also reads sources whose answers are arbitrary here, so the bound does not cover it.

**The stale response, yes.** `stale_result_reachable` runs two requests. The viewer follows ten accounts, and Thunder returns 50 posts from each. The first response shows 35 posts by account 1, and 500 posts are stored. The viewer unfollows account 1 and asks again a minute later. The first request's two writes are independent, so the second response depends on which landed:

| Cache write | History write | Second response |
| --- | --- | --- |
| landed | lost | the same 35 posts by account 1, all marked in-network |
| landed | landed | 15 more posts by account 1, still marked in-network, then 20 by account 2 |
| lost | landed | nothing by account 1 |

`thunder_can_answer` shows that the Thunder model can give both answers used in the run.

**The exact condition.** If a request uses the cache, a post by someone else is marked in-network without being followed now if and only if the account was followed when the *storing* request read the follow list (`stale_iff`). Without a usable cache there is no stale flag (`fresh_not_stale`).

`flag_lags_follow_list` states this over time, for any number of earlier requests in any order. For every in-network post from the cache there are two times:

- `t`, when an earlier request read the follow list and the account was on it, or was the viewer.
- `written`, when that request's write landed: at or after `t`, and less than 180 seconds before now.

So the age of the flag is 180 seconds **plus** the time from the follow read to the write. The source puts no overall limit on the second part.

## The cache over time

| Result | Theorem |
| --- | --- |
| Only posts with a positive weighted score are stored, up to 750, plus up to 30 carousel-only ones. | `toCache_mem`, `toCache_count` |
| The next request can use the entry exactly when 500 stored posts are not carousel-only. | `usable_iff` |
| Every cached answer is the work of one request that had no usable cache. Cached responses are never stored again. | `answer_origin` |
| Reading does not extend the 180 seconds. | `reads_do_not_renew` |
| The newest request need not win. If an older request's write lands last, its posts are used and get a new 180 seconds. | `late_write_wins` |

## Served history

A response writes one record under its request time. The next request scans the newest 100 records, keeps those from the last 10 minutes and takes the first 100 post IDs.

**When it works.** `shown_post_not_repeated`: no post from an earlier response is in this one if

1. the record landed and the scan returned it,
2. it is at most 10 minutes old,
3. fewer than 100 records are newer, and
4. its IDs, together with all newer IDs, number at most 100.

Writes from different milliseconds can land in any order (`puts_commute`), and a record stays until something writes or deletes at its own time (`record_survives`).

**When it fails although every write succeeded:**

| Case | Effect | Theorem |
| --- | --- | --- |
| 35 replies with two ancestors each write 105 IDs | the last two posts are returned again by the next request | `cap_repeats_posts` |
| Newer responses already hold 100 IDs | nothing in the record is known, however recent | `served_ids_forgotten` |
| Two requests in one millisecond | one record erases the other | `same_time_overwrites` |
| One request a minute | Who to Follow is meant to pause for 30 hours and may return after 52 minutes, because only 50 records are kept | `fatigue_lost` |

The cap counts IDs, not posts. A reply writes its ancestors too, so ordinary replies use it up faster.

## Other state

- **Past request times.** Two overlapping requests each write a list they read earlier, so one time is lost (`overlapping_stamps_lose_one`). Nothing else in the release reads these times.
- **Frames.** A served frame is hidden for exactly its window. A failed read also hides it (`frame_window`).
- **Accounts on a device.** The time is not refreshed within six hours, so an account is remembered for at least 42 hours after use, not always 48 (`device_account_visible`, `device_account_missed`).
- **Kafka, metrics, page logs and teacher scores** have no reader in the release. Ad history goes through a crate that is not in it.

## The returned response

`execute_stages` clones the final posts, starts one background task and returns its own copy without waiting. The task's result is dropped, so a failed write cannot turn a response into an error.

The query is shared, and six of its fields can change behind a shared reference. After side effects start, the server still reads one of them, the video carousel, to build the reply. `reply_unchanged` proves that the reply is the same wherever that read falls, if the cell is already full or no side effect sets it. `empty_cell_is_exposed` shows the condition is needed: the types alone would allow a side effect to fill it.

The check lists every use of the six fields in Home Mixer. Side effects only read them.

## What this rests on outside the release

- **Redis.** `SET` with an expiry replaces the value and its lifetime. `GET` returns the last committed value until then. No failover, replica lag or early eviction is modelled.
- **Manhattan.** A put replaces the record at its key, and scans run in key order. The source asks for `SoftDcReadMyWrites`. What that promises across machines is not in the release, so condition 1 above is an assumption.
- **The cache key.** Writer and reader pass the same four values: viewer, topics, in-network flag and video exclusion. The function itself is not published. If it ignored the in-network flag, a general request could fill the cache of an in-network-only one.
- **JSON and zstd.** `stored` drops the skipped fields that the model has and turns numbers that are not finite into nothing. Exact recovery of every other number is assumed.
- **Tokio.** Tasks may run in any order or not at all. A panic in one side effect can stop the others in its pipeline. The model covers this as lost writes.
- **`is_prod()`** is taken as true. If it is false, neither the cache nor the history is written.
- **Clocks.** The cache uses one clock. History uses request times from different servers.

## What is still open

1. **Rust to Lean.** There is no proved translation. The side-effect code is tested, not proved.
2. **The two-request run** uses made-up posts, scores by position and a blender that changes nothing. It shows that something can happen, not how often. Its Thunder store is given directly, not built by inserts. The 35 replies in `cap_repeats_posts` stay within Thunder's limit per account but are not shown to come from a store.
3. **`cached_author_cap`** covers in-network-only requests with the carousel off.
4. **Cross-platform history** is off by default and left out. So are the optional critic blob and rescoring of cached posts.
5. **Response immutability** depends on a text search of the release for writes. Code in external crates is not searched.
6. **Other feeds.** Following and Ranked Following have their own history partitions. Only For You is joined to a response here.

## How it is tied to the source

- 22 files must match their SHA-256 digests.
- X's own code for choosing posts to cache, writing and trimming history, reading served IDs and module pauses, past times, the device refresh and the frame rule is compiled and run on 3,100 random cases beside the Lean definitions. This is testing, not proof. The query, thrift, proto and client types are stand-ins, and a sorted map stands in for Manhattan.
- Sixteen switch defaults, seven constants, the cache-key arguments and both lists of side effects are read from source.
- The order of steps in `execute_stages` is matched as text.
