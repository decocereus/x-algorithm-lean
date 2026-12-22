# Candidate delivery: what is proved

`Delivery.lean` follows a candidate from the sources to the finished list, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. It covers the pipeline engine, top-50 selection, conversation dedup, the video carousel, all seven ad blenders, the feed modules, the final cuts and the paging cursors.

```sh
python3 -B checks/Delivery.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about a minute on an idle machine.

The theorems are about Lean definitions written by hand from the Rust. The same definitions are then run against X's compiled code on random inputs. That is testing, not proof. Nothing here says which settings X runs in production.

[`Inventory/claims/Delivery.json`](../Inventory/claims/Delivery.json) registers the evidence function by function. It closes no obligation.

## Main results

| Result | Lean |
|---|---|
| **Nothing is invented or lost inside the engine.** If each stage keeps ids and each filter and selector only divides its input, every fetched candidate leaves as selected, not selected or filtered, exactly once. Two published selectors fall short of this, as noted below. | `conservation`, `provenance` |
| **Task order does not matter.** Spawned hydrators give the same result in every completion order. | `spawned_schedule_independent` |
| **A scorer reply of the wrong length changes nothing.** | `scorer_length_mismatch` |
| **Selection is a true top 50.** No rejected post outscores a selected one. The fast sort for large lists agrees with the plain one. | `takeTop_optimal`, `index_branch_correct` |
| **Phoenix returns at most 35 posts, one per conversation.** None is flagged for a visibility drop. A post with no visibility result is kept. | `phoenix_output`, `convo_keeps_best` |
| **A carousel has three to five distinct videos or is absent.** None repeats media from the 35 posts below it. | `carousel_contract`, `carousel_disjoint_from_feed` |
| **The default ad blender keeps its rules on every input and user load.** Neighbours are compatible, at least three posts separate ads, ads stay in order, and each ad is shown or reported once. | `slotSpread_spec` |
| **No blender can panic or duplicate an item.** For `least_movement` this covers assembly, not the search before it. | `blender_total` |
| **The served-post filter always finishes.** No remaining ad touches a served post. It removes only ads and keeps good neighbours good. | `adjacentServed_spec` |
| **For You, from source replies to feed.** At most 48 items. Each post came from an enabled source and passed selection, the visibility filters and dedup. | `home_end_to_end`, `forYou_end_to_end` |
| **Ranked Following** has at most 38 items. Its final cut removes nothing when at most 35 posts arrive. | `rankedFollowing_end_to_end` |
| **Following** has at most 112 items and keeps posts in order. Every post that passes the conversation filter is shown while posts and ads total at most 110, with at most one prompt. | `following_end_to_end` |
| **Following pages neither skip nor repeat before blending**, given the conditions below. Posts that ads or prompts push off the page are not counted. | `next_page`, `scroll_complete` |

These are not proofs about the wired feed from request to response. The pipeline theorems start from whatever the sources returned and stop at the item list. They exclude ads-only timelines, which are off by default.

`home_end_to_end` accepts any sources, filters and scorers. It asks that hydrators and scorers keep post ids and that filters return a subset of their input. Nobody has yet proved those three facts for X's full stage lists.

"Good neighbours" covers five of the seven blenders. `safe_gap` checks only the risk verdict, and `least_movement` is discussed under gaps.

## Findings

These hold in the model with the published constants. The two marked as examples are unnamed `example`s in Lean, so the claims file cannot cite them.

| Behaviour | Lean |
|---|---|
| **An ad can push the top post down.** In a five-post feed with one ordinary ad and a medium-risk top post, the default blender puts two safer posts above it. The post is still shown, in third place. | example in section 11 |
| **Following can skip posts while scrolling.** `FOLLOWING_ADS_TOP_K = 9` reserves space for ads, but no code in the release applies it to the ads returned. If 101 posts survive and 20 ads are placed, 11 posts fall off the page. The next page starts below all 101. | example in section 11 |
| **A full For You page can lose its last item.** The selector can build 49 items for 48 places: 35 posts, three prompts, eight frames, Who to Follow, a pushed post and a survey. With two prompts or fewer, 35 posts always fit if the served filter is off. | `fullFeed_overflows`, `forYou_fits` |
| **A page can repeat.** If filters remove a whole Following page, the bottom cursor repeats the same request. | `stalled_cursor` |
| **A hidden carousel video can remove a post.** Dedup counts its missing score as zero, so it beats a post with a negative score. It then leaves the feed. This cannot happen when no extra outscores a post and the carousel does not take videos from the feed. | `extra_can_erase_post`, `extras_never_displace` |
| **`safe_gap` ignores advertiser exclusions.** It can put an ad beside an account that the advertiser excluded. | `safeGap_ignores_exclusions` |
| **Three blenders lose ads silently.** `partition_organic`, `time_gap` and `safe_gap` report no drop reasons. | by definition |

How far the two capacity findings reach, from reading the source:

- **Ads in Following.** `AdsSource` forwards every ad it receives, and its request sets no count. The ad service is not in the release and may apply its own limit. A full page of 101 surviving posts loses posts once ten ads are placed. Shorter pages tolerate more. A fresh load without a cursor asks for the newest posts again, so a skipped post can still return that way.
- **49 items.** The Lean input repeats one pinned soccer frame eight times. The published `frames::requests` asks for a pinned frame once. Eight distinct frames need one request that names the soccer, NFL and MLB topics, with their switches on. A home request gets at most one frame, so it needs ten prompts to pass 48. Frames and surveys are off by default. The release sets no limit on prompts.

Also from reading the source, without a theorem:

- Some items leave without a record. The feed selectors log a lost post as a blank placeholder and drop surplus modules. The top-50 selector lists each carousel extra twice, once as selected and once as not selected. `selectTopK_accounting` covers its other posts.
- The For You server adds head cards and a trace frame after the pipeline, so a response can exceed 48 items.
- An unset safety verdict counts as risky in Following and as safe in the other blenders. `ReverseChronPostsSource` turns a missing verdict into medium risk before that point.
- The same-author ad filter does not look at the author of the pushed post.

## What the check does

1. Compares the SHA-256 of 63 upstream files with the pinned release. The compiler's own file list must be covered.
2. Reads the five pipeline files and compares their sources, filters, selectors and size limits with the model. It confirms that nothing overrides `finalize` or `result_size_for`.
3. Compiles the Lean file with warnings as errors and lists the axioms of every declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
4. Compiles X's files unmodified: the whole `candidate-pipeline` crate, `ads/`, `frames/`, `params/`, `selectors/`, six filters, the cursors, the carousel and the Night Owl source.
5. Runs 25,200 random cases through both and requires identical output, except for `least_movement`, whose output is tested against the placement rules. No case has more than 14 ads, so the 20-ad example ran only in Lean.
6. Changes one Rust rule at a time, 37 in all, and requires a difference each time.

## What is not covered

**Outside the release.** Night Owl, the ad index, Phoenix, visibility filtering, prompts and Jetfuel are inputs. The proofs hold for any reply. Nothing is known about the replies themselves. `scroll_complete` assumes that:

- Night Owl returns the newest 101 matching ids below the cursor. The client asks for 101 and gives the search 300 ms, so a partial reply would break this.
- The set of posts does not change while scrolling. The query also has a 365-day limit that moves with the clock.
- Each post is kept or removed independently of its page. Retweet dedup within a page breaks this.
- No page is filtered away entirely.

It also stops before the conversation filter and the blender, so it does not rule out the skipped posts above. Following fetches nothing for a viewer who follows nobody.

**Async.** The Rust engine runs on a small single-threaded executor that finishes tasks in a hostile order. Tokio, deadlines, cancellation, panics inside tasks, detached side effects and shared state (`OnceLock`, `Mutex`) are not modelled.

**Numbers.** Scores are exact rationals. NaN, signed zero, float rounding, `f64` to `f32` conversion and integer overflow are outside the proofs. Test scores are multiples of 1/4, so the tests do not probe rounding. The hash that thins ads is an arbitrary function in the proofs.

**Partly covered**

- `least_movement`: the search is not modelled. For any plan it returns, the proof covers length, duplicates and missing items. Good neighbours and spacing are only checked on X's output, in 1,200 cases.
- `*_candidate_pipeline.rs` and the servers are not compiled. Their stage lists are compared as text, and an equivalent pipeline is built from X's real stages.
- The conversion from candidate to feed post is any function that keeps the id. `ReverseChronPostsSource` is compared as text.
- The tokenizer is replaced by whitespace words. Multi-word ad keywords are not tested.
- Page-score ad tiers, carousel embedding dedup and the learned carousel model are not exercised.
- Query hydrators, caching hydrators, tracing and metrics have a model or a stand-in only.
- Turning the final list into timeline entries is not covered, apart from cursors and sort order.
- Feature switches and request parsing are inputs.
