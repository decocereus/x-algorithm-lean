# Reranking after the value model

[Reranking.lean](../Reranking.lean) models what happens to post scores after the value model, and the Home Mixer scorers around it, in [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122). It has 86 theorems. [checks/Reranking.py](../checks/Reranking.py) compares the same Lean programs with the pinned Rust.

```sh
python3 -B checks/Reranking.py /path/to/x-algorithm
```

This is not a proof that the Rust is correct. The Lean programs were written by reading the Rust. The comparison is evidence on finite inputs.

## Findings

These follow from the published code and defaults. They are not observations of production.

**Ties can undo a decoder pick.** The theorem `page_decode_serves_order` proves that each score in the chosen order is at least as high as the next one. That allows ties. In a [two-post example](../PageProof/Examples.lean), the decoder picks post 2 first. Both scores are 2, so the selector keeps post 1 first. [PageRerank](PageRerank.md) follows both optional scorers through selection. Both are off by default.

**Server flags come first.** The ranker binary starts with `--dpp-enabled` and `--config-sync-enabled` off and no debias artifact. Without config sync it reads no feature switches, so dedup and debias do not run. The switch defaults below, such as theta 0.65 and debias on, matter only if the server is started with those flags. This release does not show how X starts it.

1. **A post that DPP or dedup drops is returned with score 0, not removed.** Home Mixer then sorts all posts and keeps 50. The dropped post is kept exactly when the posts with a positive score, plus the zero-score posts before it in the input, number fewer than 50. It always beats a negative score. In a pool of 50 or fewer nothing is cut. Later visibility filters and the final 35 can still remove it. A post that the reply leaves out is different: it keeps its local score. `removed_post_selected_iff`, `zero_score_selected_iff`, `zero_score_extremes`, `distinct_ids_take_reply`
2. **Cold start never lifts a post in a pool of 15 or fewer.** The published slot range 15..16 has one value, so a lift raises a post to the 16th best score. That ties it with the post already there, and input order breaks the tie. If every post at that score comes earlier, the lifted post is not in the top 16. If every one comes later, it is. This is Home Mixer's own score. The ranker applies its own lift. `small_pool_no_lift`, `default_slot_fixed`, `lift_tie`
3. **With one or two eligible posts the cold-start draws do nothing.** The better scored post is lifted, and between equal scores the later one. With more, the sampler keeps the two best draws and takes the better scored of them, so the post ordered last is never lifted. That post can have the same score as another. `thompson_without_room`, `thompson_tie_prefers_later`, `thompson_skips_the_last`
4. **The published debias setting covers eight heads: fav, reply, retweet, quote, click, share, share_copylink and share_dm.** The other 15 heads, such as dwell, video view and photo expand, are used as predicted. `published_heads`, `published_unlisted_heads`, `published_head_recentered`
5. **The built-in list that names `bookmark` is only a fallback for an empty setting.** The published setting is not empty, so it is not used. The ranker's record has no bookmark field, so there is no bookmark prediction to recenter or to leave alone. Home Mixer has one but does not send it. The fallback would also add seven heads and drop share_copylink and share_dm. `fallback_heads`, `bookmark_has_no_field`
6. **One bad entry in a per-head debias setting turns debias off for every head.** A missing colon, a value that is not a number, a value that is not finite or a negative clip is enough. Only the last value given for a head counts, but it must be a number either way. The entry can name a head that is not listed or does not exist. The ranker counts these as `invalid_params`. `malformed_entry_disables`, `invalid_strength_disables`
7. **If the xDS call to the ranker fails, Home Mixer does not try DNS.** The switch that allows it is off by default. Every post is then served with local scores. `rank_path_order`, `total_failure_serves_local`
8. **A missing user history clears a post's Phoenix predictions, while a failed call keeps them.** This matters only for posts that already had predictions, as when cached posts are rescored. `phoenix_failure_or_no_history`
9. **Two posts with the same usable embedding cannot both survive default greedy DPP**, in exact arithmetic. The sliding window has no such rule: it always fills its quota. A repost and its source share an embedding, but Home Mixer's repost filter leaves only one of them before scoring. `twins_not_both`, `window_fills`

`merge_spec` also covers a tweet ID that appears twice: the second copy would keep its local score. Home Mixer drops duplicate IDs before scoring and that filter has no switch, so its feed pipeline does not reach this case.

### Corrections to the first version

- It said the default debias list names `bookmark` and that the bookmark prediction is never recentered. Findings 4 and 5 replace this.
- It gave a repost and its source as an example of DPP twins, and the duplicate ID as a finding. Neither reaches the scorers in the published pipeline.
- It said the lowest scored eligible post is never lifted. Findings 2 and 3 add the ties.
- It left the cap on theta untested. The check now covers it.

## What the theorems cover

"Any" means every `Num`, so the result includes `f64` rounding, NaN and infinities. "Order" also needs a total `total_cmp`, which is proved for `Float`. "Exact" means an ordered field with no rounding.

| Stage | Upstream code | Theorems | Level |
| --- | --- | --- | --- |
| Greedy DPP | `dpp.rs` `greedy_dpp`, `rescore` | `greedy_valid`, `greedy_budget`, `rescore_picks`, `kernel_symm` | any |
| | | `scan_max`, `greedy_is_cholesky`, `copies_never_follow`, `twins_not_both`, `top_post_first` | exact |
| Sliding window | `dpp.rs` `window_greedy`, `cosine` | `window_fills` | any |
| | | `window_gain_bounds`, `window_twin_gain_zero` | exact |
| Theta | `dpp.rs` `rescore` | `theta_saturates` | any |
| | | `theta_bounds` | exact |
| Served order | `dpp.rs` `serve` | `serve_reassigns`, `serve_default_keeps_scores` | any |
| | | `served_scores_descend`, `unstable_sort_harmless` | exact |
| DPP request | `dpp_model.rs` | `dpp_zeroes_the_rest`, `unscored_gets_zero`, `window_history_recent` | any |
| Dedup | `content_dedup.rs` | `dedup_keeps_or_drops`, `dedup_survivors_disjoint` | any |
| | | `dedup_reason` | order |
| Demotion | `negativity_demotion.rs` | `demotion_spec` | any |
| | | `demotion_only_lowers` | exact |
| Critic | `critic.rs` | `critic_touches` | any |
| | | `critic_off`, `critic_zero_sum`, `critic_prefers_higher` | exact |
| Stage order | `scoring/mod.rs` `rank` | `removed_stays_removed`, `rank_aligned`, `removed_ends_at_zero` | any |
| User debias | `debias.rs`, `debiased_probability` | `debias_scope`, `published_heads`, `fallback_heads`, `bookmark_has_no_field`, `published_unlisted_heads`, `published_head_recentered`, `recenter_passes_extremes` | any |
| Debias settings | `debias.rs` `csv_list`, `head_values`, `from_params` | `malformed_entry_disables`, `invalid_strength_disables` | any |
| | | `debias_closed_form`, `recenter_stays_probability`, `recenter_direction`, `recenter_keeps_order`, `recenter_identity`, `shift_clipped` | exact |
| Cold start | `author_cold_start.rs` | `cold_start_outcome`, `cold_start_gates`, `small_pool_no_lift`, `default_slot_fixed` | any |
| | | `thompson_without_room`, `thompson_pick_drew_well`, `thompson_skips_the_last`, `thompson_tie_prefers_later` | order |
| | | `lift_reaches_slot`, `lift_tie`, `posterior_counts` | exact |
| Page decode | `page_decode_rerank_scorer.rs` | `page_decode_permutes`, `page_decode_assigns` | any |
| | | `page_decode_serves_order` | exact |
| Page exploration | `page_rl_exploration_scorer.rs` | `explore_permutes`, `explore_leaves_the_rest`, `explore_skipped` | any |
| | | `choose_is_inverse_cdf`, `slot_propensities`, `slot_odds` | exact |
| Reply merge, history | `vm_ranker.rs`, `vm_ranker_request.rs` | `merge_spec`, `distinct_ids_take_reply`, `ranker_failure_keeps_local`, `dpp_history_spec` | any |
| Scorer stage | `candidate-pipeline/scorer.rs` `run`, `update_all` | `scorer_errors_change_nothing` | any |
| Immersive video | `immersive_video_scorer.rs`, `video_carousel.rs` | `immersive_step_spec`, `immersive_runs_once`, `immersive_off` | any |
| Phoenix | `phoenix_scorer.rs` | `cluster_choice`, `phoenix_failure_or_no_history`, `inline_ranking_shared` | any |
| VMRanker fallback | `vm_ranker.rs` `score`, `rank`, `local_scores` | `rank_path_order`, `total_failure_serves_local`, `cached_scores_shadow_values` | any |
| Final cut | `candidate-pipeline/selector.rs`, `top_k_score_selector.rs` | `selected_iff`, `zero_score_selected_iff`, `zero_score_extremes` | exact |
| Ranker to cut | the stages above, composed | `removed_post_selected_iff` | exact |

**Randomness.** The slot choice, the Thompson draws and the exploration draws are arbitrary functions. Theorems about them hold for every seed. Service replies are arbitrary in the same way. `choose_is_inverse_cdf` adds that a uniform draw picks each post with the propensity the code reports. The Beta sampler itself is not modeled. `posterior_counts` covers only its parameters. The random unit vector for a missing embedding is an arbitrary function too.

**Hypotheses.** `top_post_first` needs an unseeded greedy run in which the first post has the largest kernel entry. `critic_zero_sum` and `critic_prefers_higher` are about the adjustment formula. The source then raises each score to at least 1e-6, which can change the sum or make two posts equal. Exact theorems state what they need of `exp`, `ln`, `sqrt`, `pow` and negative infinity. For example, `ExpLaws` says that exp is positive and monotone, turns sums into products, and inverts ln on positive numbers. The real functions satisfy these. That step is not proved here because the repository uses only Lean's standard library.

## What the check runs

- It checks SHA-256 digests of 31 upstream files before using them.
- It confirms facts that no fixture shows: the heads that have a field, the absence of bookmark in the ranker's record and in Home Mixer's request, the three server flags above, and the order of the duplicate filters and scorers in the pipeline.
- It compiles these files unmodified. From vm-ranker: `dpp.rs`, `helpers.rs`, `params.rs` and six `scoring/` files. From home-mixer: the cold start, page decode, page exploration, immersive video, Phoenix, Phoenix ranking and VMRanker scorers, `top_k_score_selector.rs`, `video_carousel.rs` and the parameter files. From candidate-pipeline: `scorer.rs` and `selector.rs`. Small stand-in crates supply types, silent metrics, scripted replies and scripted random draws. Switch defaults come from the upstream parameter files.
- It extracts four pieces of code by text: `debiased_probability`, the reply merge block, `dpp_history` and `reuses_cached_scores`.
- It runs 19 upstream unit tests from `dpp.rs`, `dpp_model.rs` and `negativity_demotion.rs`.
- It runs Rust and Lean on seeded inputs and compares the bits of every number.

| Group | Cases | Values | Identical |
| --- | --- | --- | --- |
| rank (dedup, demotion, critic, DPP) | 912 | 11,938 | 11,938 |
| debias, including settings as text | 900 | 20,700 | 20,700 |
| cold start | 1,200 | 14,805 | 14,805 |
| page decode and exploration | 800 | 8,720 | 8,720 |
| reply merge | 200 | 1,519 | 1,519 |
| DPP history | 300 | 396 | 396 |
| service: Phoenix, immersive video, VMRanker, cut | 1,500 | 629,608 | 629,608 |
| scorer stage | 200 | 538 | 538 |

A service case runs one request through all four steps, with the real scorers calling scripted clients. The cases reach every cluster rule, every order of ranker calls, the cached critic, cold-start lifts and cuts that fall among zero scores.

Results are from rustc 1.97.1 and Lean 4.37.1 on arm64 macOS. Debias and page values may differ by up to 1e-12 on other platforms, because `exp` and `ln` come from the system math library. All other values must match exactly.

To test the check itself, 90 single edits were made to the Lean programs, one at a time: 61 to the parts that are new or changed and 29 to the older ones. The comparison caught 89. They include removing or moving the cap on theta. The other edit cannot change a result: it alters the first DPP row only when the first variance is at most 1e-6, and then nothing else is picked. Two of the 61 were missed at first, and the fixtures were extended to catch them.

## Not covered

- The value model, its class factors and head selection. Scores enter as inputs.
- The critic and debias networks, and the features built for them. Their outputs are inputs. So is the outcome of reading the viewer's history.
- How Home Mixer builds its requests to Phoenix and the ranker, apart from `dpp_history`. The check replaces `vm_ranker_request.rs` with a stand-in there. Engagement labels, post topics and the debias payload are also left out.
- The value model inside the service cases. A stand-in uses the favorite prediction as the value.
- The Phoenix client. How it turns a reply into predictions, or handles a post missing from the reply, is not in this release's scorer files. One head stands for the rest. Cluster names are parsed by a stand-in.
- Network calls, timeouts, retries, caches, the semantic ID client and metrics. A failed call is an input.
- Carousel extras that the selector may append after the cut. The switch for them is off by default. The filters after the cut are not modeled here.
- Page decode and exploration after a dropped post. `removed_post_selected_iff` assumes both are off, as published.
- Rounding in the exact theorems. Rounded `f64` DPP may pick differently in close cases.
- NaN scores in sorts that use `partial_cmp`. Lean uses a stable merge sort, while Rust's order for incomparable values is unspecified and may panic.
- The SIMD dot product for vectors of 32 or more entries. Fixtures use four.
- Production settings, model weights and any effect on real posts.
