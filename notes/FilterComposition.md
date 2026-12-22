# FilterComposition: what happens between the filters

`Filters.lean` assumes that scoring, selection and late hydration only reorder, drop or annotate posts. `FilterComposition.lean` writes those stages out and proves it for the three Home Mixer pipelines that rank or list posts, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/FilterComposition.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes 30 seconds to two minutes.

The theorems are about a model written by hand. Model scores, service answers and carousel ranking are arbitrary functions, so the guarantees hold for all of them. The check runs X's stage code beside the model on 510 random pipelines. That is testing, not proof.

## Guarantees, with no assumption about the middle

| Post list | Theorem | What holds |
|---|---|---|
| For You, Ranked Following and Scored Posts | `scored_posts` | At most 35 posts. No repeated post, original or conversation. Every post passes the enabled rules in `Eligible` and the verdicts it carries. |
| Following | `following_posts` | At most 101 posts. Reply-chain, muted-word and returned visibility verdicts hold. No author known to block the viewer. With distinct input IDs, nothing repeats. |
| Phoenix Scores | `phoenix_scores` | The size limit and a known author. It has no mute, block, age or visibility filter. |

Two more hold for the first row:

- Every returned post ranked in the first 50, not counting carousel-only posts (`only_the_top_fifty`). Nothing from below the cut fills a gap.
- With the carousel off and a real score on every post, the response is in score order (`response_in_score_order`).

## How the contracts connect

`XFilters.scored_posts_contract` and `phoenix_scores_contract` hold for any middle that satisfies `Selects settled mid`. `phoenix_mid_selects` and `phoenix_scores_mid_selects` prove that for the published stages, and `scored_posts` and `phoenix_scores` apply the two contracts to them. `phoenix_scores` also says each result comes from an input post.

An earlier `settled` treated the video-open prediction as fixed. `PhoenixScorer` replaces it, so the condition was false and neither contract applied. `settled` now hides that field, and `judged` is only another name for it. `settled_view_fails` keeps the old projection as `settledKeepingPrediction` and proves that it fails on both paths. `checks/Filters.py` now compares this field too.

## The muted repost, by surface

Someone you muted reposts a post by someone you follow. Both copies are retrieved, the repost first.

| Surface | The original | Posts by the muted account |
|---|---|---|
| **For You, Ranked Following, Scored Posts** | **Lost.** No score or service answer brings it back (`muted_repost_lost_everywhere`). If the original is first, it reaches scoring and can be shown. See the note below. | Removed by a Home Mixer filter and again by visibility. |
| **Following** | **Kept**, in either order. | Removed only by visibility (`following_mutes_rest_on_visibility`). Home Mixer loads no mute or block list for this feed. |

- The two orders are not proved equally broadly. The loss holds for every service answer. That the original survives when it comes first is proved for this example with services that return nothing (`original_first_survives`). A visibility answer can still drop it (`original_first_can_be_dropped`). Other posts can also push it past the cut.
- The loss needs a repost that is not known to be out of network. An earlier filter removes the others, and then the original is safe.
- For You and Ranked Following add blending and feed filters after this list. Those are not covered here. They could show a pushed copy.
- Following can lose a post another way. If the list holds two reposts and not the original, it keeps the newer one. If that author is muted, visibility drops it and both are gone (`following_loses_repost`).
- Both timeline levels have rules for muted and blocked authors. The example in `muted_author_reposted` supplies an answer that also checks the original author. Home Mixer can check the original separately. The ranking service itself does not merge the two verdicts. The check reads the rule lists without running them.
- In `visibility_fails_open`, an otherwise eligible post survives the modeled stage when no visibility action reaches the filter. A successful service reply that omits the requested ID is different. The client supplies `NotEvaluated` and the filter drops the post. See [the cases for missing answers](Visibility.md#when-an-answer-is-missing).

## Other counterexamples

- **One conversation can use up the cut.** Fifty high-scoring replies in one conversation leave one post. The post ranked 51st is not brought back (`one_conversation_fills_the_cut`).
- **A carousel video can erase a conversation.** With the carousel on, a carousel-only video enters with no score, which counts as 0. It beats a reply scored below 0 in the same conversation, then the carousel filter removes the video too (`carousel_extra_erases_conversation`). The carousel is off at published defaults.

All of these run in Rust with the same result, 22 cases in total. Each shows that something can happen, not how often.

## How it is tied to the source

1. 89 source files must match their SHA-256 hashes. 60 of them are the ones `checks/Filters.py` pins.
2. The order, runner type and modelled field writes of all 20 scorers and late hydrators match the Lean lists.
3. X's `execute_stages`, `score`, `run_hydrators`, `select`, both selectors and the filters run together. So do the bodies that write each answer, for the components whose writes the model keeps. Scripted answers include errors, missing answers and lists of the wrong length.
4. The query loaders for Following, the empty stages, the size limits and the visibility rule lists are read from source by text.
5. No compiler warnings, `sorry` or `native_decide`. Axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

As a separate trial, 18 deliberate mistakes were put into the model one at a time. The comparison caught all of them. That trial is not part of the check.

`VerifyAll.py` lists every Home Mixer file as opened by this check, because the check scans them all for code that fills the mute and block lists. Being opened is not evidence about a file.

## Limits

- **The start is hydrated posts and a hydrated request.** Retrieval, query loading and earlier hydration are not covered. If the mute lookup fails on the Phoenix path, the list is empty and the filter passes everyone.
- **Outer feeds.** [FeedComposition](FeedComposition.md) connects the For You blender to the response model. The corresponding connections for Ranked Following and Following remain open.
- **Nine of the 20 components are outside the model.** They set only fields it does not keep. This rests on a text scan, and those components are not run.
- **Execution.** `async`, concurrency, timeouts, caching, tracing and stats are removed or replaced by text before the Rust is compiled.
- **NaN scores.** Lean allows any order when a score is NaN. The random runs exclude NaN. Rust may panic on an inconsistent sort order, and that is not modelled.
- **Component answers.** What Phoenix, VMRanker, visibility and the other services return is not checked here.
- **Stand-ins.** Unpublished crates are replaced as in [`Filters.md`](Filters.md#limits).
