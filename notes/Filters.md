# Filters: what is proved

`Filters.lean` models every file in `home-mixer/filters` at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. It also covers the shared filter runner and the filter order in all six Home Mixer pipelines.

```sh
python3 -B checks/Filters.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes 15 to 60 seconds, depending on what else the machine is doing.

The theorems are about a Lean model written by hand from the source. The check also compiles X's 36 filter files unmodified and compares them with the model on 6,051 requests. That is testing, not proof. Nothing here says how the deployed system behaves or which switch values X uses.

## Findings

"Rust run" means X's own filter code was run on the case and gave the proved result.

| Behaviour | Lean | Rust run |
|---|---|---|
| **A repost by someone you muted can remove the original post.** On For You, Ranked Following and Scored Posts, duplicates are removed before mutes are checked. If the muted repost is retrieved first and is not known to be out of network, it stands for the post, then the mute removes it. In the other order the original passes these filters. Whether it is then shown depends on scoring and visibility ([details](FilterComposition.md#the-muted-repost-by-surface)). In general, if the first copy fails any later filter that judges posts one at a time, every copy is gone. | `muted_repost_erases_original`, `representative_decides` | Yes |
| **Following keeps the original.** Its duplicate filter keeps every native post wherever reposts of it appear. If only reposts are present it keeps one, and a later visibility drop can still lose both (`FilterComposition.following_loses_repost`). | `following_native_kept`, `following_keeps_original` | Yes |
| **This filter checks mutes only for the account that posted.** Reposted and quoted authors are not checked against the mute list. Blocks cover all three. The visibility service has its own mute rule, which also covers reposted authors when it answers. | `muted_original_author_passes`, `blocked_everywhere` | Random cases |
| **Asking for a seventh topic lets unlabelled posts in.** With one to six topics a post without labels is dropped. With seven or more it is kept. | `seventh_topic` | Yes |
| **Snoozing any topic removes every unlabelled post.** | `snoozed_topics`, `topics_need_labels` | Random cases |
| **The two holdouts are not independent.** They hash the same post and viewer, so together they remove the larger share, not a second sample. | `holdouts_nest` | Random cases |
| **A post with zero views fails every per-view engagement rule**, including "at most" rules. A post with unknown views passes. | `zero_views`, `absent_counts_pass` | Yes |
| **A misspelled engagement rule turns the check off.** If the list is not empty but nothing in it parses, every post passes. | `malformed_conditions` | Random cases |
| **An ad can be removed because of a post that is then removed.** For You drops ads by an organic author before it drops the copy of a pushed post. Swapping the two filters keeps the ad. | `feed_order_matters` | Yes |
| **A NaN score cannot lose its conversation slot.** Nothing compares greater than NaN. | `nan_and_missing_scores` | Yes |
| **A larger budget can shrink one source's share.** Raising 2,800 to 2,801 can move the leftover slots. | `extra_slot_can_hurt` | Model only here. `check.py` runs it in Rust |
| **The backup "already seen" filter does nothing.** The pipeline builds the hydrator that would fill its list and never registers it. | `backup_filter_inert` | Wiring checked in source |
| **One filter is dead code.** `popular_topics_author_dedup_filter.rs` is not declared in `filters/mod.rs`, and no pipeline uses it. | `topic_author_unique` | Compiled separately |

## What holds at the end of each path

`mid` stands for scoring, selection and late hydration. The theorems let it reorder and drop posts and change the fields that `settled` or `followingView` hides, for any candidate list, settings, service answers and budget.

[`FilterComposition`](FilterComposition.md) proves that condition for the published stages of the three post pipelines and applies `scored_posts_contract`, `phoenix_scores_contract` and `following_posts_contract` to them. `settled` hides everything those stages write, including the video-open prediction that `PhoenixScorer` replaces. An earlier version kept that prediction, which made the condition false.

| Path | Theorem | Guarantee |
|---|---|---|
| For You, Ranked Following and Scored Posts share this inner pipeline | `scored_posts_contract` | At most the requested number. No repeated post, original post or conversation. Every post has a known author who is not the viewer, is at most 48 hours old, and passes the reply, subscription, seen, served, mute, block, video, topic and visibility rules, plus whichever optional filters are on. |
| For You feed | `for_you_feed` | No ad by an organic author among the inputs. No copy of the pushed post, except one the blender adds. If the ad-adjacency filter is on, no ad touches an already served post. |
| Ranked Following feed | `ranked_following_feed` | The same rule for ads by organic authors. It has no other feed filter. |
| Following posts | `following_posts_contract` | Reply-chain and visibility rules hold, authors known to block the viewer are gone, and no non-empty text, quote or ancestor text matches a muted keyword. If the input IDs are distinct, no post or original repeats. |
| Following feed | `following_feed` | With distinct IDs, at most one reply per conversation root, the one with the highest ID. |
| Phoenix Scores | `phoenix_scores_contract` | Only a known author and the budget. It has no age, block, mute, visibility or duplicate filter (`phoenix_scores_repeats`), so those are left to the caller. |

The Following posts pipeline has no age, seen, served, topic, subscription or network filter of its own. It also never loads the viewer's mute and block lists, so the viewer's own mutes and blocks count there only through the visibility answer.

## Other results

- **Runner.** Nothing is lost: survivors plus the removal log are the input (`runner_conserves`). Filters that judge posts one at a time can be swapped (`gates_commute`). Duplicate removal and conversation removal cannot.
- **Duplicates.** The first copy is kept and collects the retrieval sources of all later ones (`dedup_merges_sources`). `orders_agree` gives a condition under which filtering before or after duplicate removal makes no difference.
- **Served-type allocation.** For any list and budget, exactly min(budget, candidates) posts survive (`fair_share_size`). Each source gets its proportional share rounded down or up, taken from the front (`quota_rule`, `quotas_spec`). It runs last, so no slot goes to a post another filter removes (`phoenix_pool_size`). It is skipped with cached posts, no history or the kill switch (`allocation_bypassed`).
- **Conversations.** One post per conversation, and no other post in it scored higher (`conversation_contract`).
- **Ad adjacency.** The loop always stops within twice the feed length. It never loses a post, and it removes only ads (`settle_done`, `ad_adjacent_contract`).
- **Video carousel.** Empty, or three to five videos with no shared media (`carousel_size`, `carousel_distinct`). At published defaults it never takes a post out of the main list (`carousel_default_keeps`).
- **Defaults.** Of the 22 filters before scoring, six are off at published defaults: zero-like codivert, both sensitive-content filters, the engagement floor and both holdouts (`default_pipeline`).

## How it is tied to the source

1. 60 source files must match their SHA-256 hashes.
2. All 42 filter entries in 12 stages are read from the pipeline files and compared with the order in Lean.
3. The check finds the fields that scorers and late hydrators write and compares every one the model keeps with what the theorems treat as changeable. That includes `phoenix_scores`, kept in Lean as `openScore`, which an earlier version skipped. It then stops hiding each written field in turn, 16 in all, and must reject every one. Three written fields reach the theorems only through arbitrary functions and are listed by name: weighted scores, immersive scores and video embeddings.
4. X's filter files, `param.rs`, `config.rs`, ad rules, carousel and conversation code compile unmodified. Published defaults therefore come from X's file, not from a copy.
5. Rust and Lean must agree on which filters run, on the kept list, on the removed list and on the carousel, all in order. Each filter runs alone 120 times, and each non-empty stage 160 times. A third of the stage runs use published defaults. All 119 topics, plus one unknown ID, are tried against every label.
6. Eleven proved counterexamples are run in Rust.
7. No compiler warnings, `sorry` or `native_decide`. Axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

As a separate trial, 29 deliberate mistakes were put into the model one at a time. The comparison caught 27 at first. The other two led to a better division stand-in and more reply cases, and are now caught. That trial is not part of the check.

## Limits

- **Matching is not equivalence.** The Lean definitions agree with the Rust on finite inputs. No proof connects the two languages.
- **Unpublished crates are stand-ins.** This covers post-ID timestamps, bloom filters, tokenizing and keyword matching, author rules, the decider, request-context parsing and protobuf types. The theorems hold for any behaviour of the clock, bloom filters, tokenizer and author rules, but the check exercises only simple versions. Real bloom filters have false positives, which can only remove more posts (`bloom_monotone`).
- **Numbers.** Stored floats are exact rationals plus NaN and the infinities. Division and integer-to-float conversion are arbitrary functions in the theorems and exact in the check. Carousel ranking and video similarity are also arbitrary functions. Rust integer overflow in engagement sums is not modelled.
- **The middle of the pipeline is an assumption.** The end-to-end theorems assume that scoring, selection and late hydration do not invent candidates or change a field that the view keeps. For the three post pipelines, `FilterComposition` proves what is needed. For the feeds built around them it is still an assumption. The blender may add items, and the feed theorems say so.
- **Not modelled.** Metrics, logging, tracing, ad-drop records, feed item positions, memory use, timeouts and failed hydration calls. A missing answer is modelled, and most filters let it through (`missing_data_passes`).
- **Switches.** The model covers any setting of 36 parameters. Which values X serves, and to whom, is not in the release.
- **Upstream of the filters.** Whether labels, topics, safety verdicts and network flags are correct is outside this module.
