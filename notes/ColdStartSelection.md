# Author cold start

`home-mixer/scorers/author_cold_start.rs` can raise the score of one post by a small account. `ColdStartSelection.lean` proves what a call of `apply_with_decisions` returns, by running the text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ColdStartSelection.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes one to two minutes on a busy 12-core machine. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: nothing here closes `home-scoring-2`. [ColdStartTrace](ColdStartTrace.md#the-review) does, for the recorded rank.** Two of its three parts hold here, under the assumptions below: at most one post, and only one that meets every gate, at an age from some clock tick. The third part, "assigns the stated lift rank", can mean two things. It is true of the recorded number, and the target is closed in that sense. **It is false of the place where the post ends**, see [The rank is a target](#the-rank-is-a-target). A second reviewer checked the statements, the parser and the comparison with Rust. The claims about functions are at `source` level, the one about defaults is `differential`, and `ranker_repeats` is `model`.

## What it means for a creator

These are the declared defaults. X can run other values.

- **At most one post per call.** All small accounts in a viewer's pool compete for one lift.
- **The lift is small and has a ceiling.** It raises a post to the score of the 16th best post in the pool, never higher. A post that already scores more keeps its score.
- **A post that already ranks well can use the lift up.** If the best post in the pool passes and is picked, the code records a lift and nothing moves. A lower post that also passed then gets nothing.
- **With one or two passing posts, chance plays no part in this choice.** The one with the higher score is picked.
- **With three or more, a random draw comes first.** It uses likes and views on Home and keeps two posts. The one with the higher score is picked. More likes, up to the number of views, make a high draw more likely, but do not settle it. That is a known property of the Beta distribution and is not proved here, and no probability was worked out.
- **Views matter even for a single post.** At 200 views on Home it no longer passes. Likes are also read by other steps, so none of this says that they do not matter elsewhere.
- **A small pool changes nothing.** With 15 posts or fewer the code does not look. With 16 or 17 it can record a lift, but no score changes.

### The gates

All must hold.

| Gate | Passes | Fails |
| --- | --- | --- |
| Original post | not a reply or repost. Quotes are not checked | reply, repost |
| Followers | 50,000 | 50,001, or not known |
| Views on Home | 199 | 200, or not known |
| Age | exactly 2 hours | one nanosecond more, or not known |
| Place among nonzero scores | before the cutoff, 0.97 times their number, rounded down | after it, or a score of exactly 0 |
| Language | in the viewer's list, or the post has no code | a code that is not in the list |
| Author group | everyone | nobody at the defaults |

The language gate is open if the viewer's list is missing or holds only codes for posts without text. Aliases such as `en-gb` are read in any case. Other codes are not: `EN` fails for a viewer with `en`.

**Passing every gate does not promise a lift**, and a lift does not promise that the post is shown. The ranker, the final cut and later filters come after it.

## The rank is a target

| Example at the defaults | Before | Recorded | After |
| --- | --- | --- | --- |
| `raised_still_17th` | 17th, score 84 | index 15 | score 85, still 17th |
| `raised_to_16th` | 17th, score 84 | index 15 | score 85, 16th |
| `lifted_from_first` | 1st | index 15 | 1st, no change |

Index 15 is 16th place. In the first two rows the scores are the same. The raised post ties with the one it aimed at, and the order of the list breaks the tie.

These places are those of X's own sort. `sorted_places` runs the parsed `Selector::sort` on the scores that come back, and the check runs X's compiled `selector.rs` on them. Both use the scores of this step. If the ranker answers, the selector sees its scores instead. With 18 posts all of them fit in the 50 places that `TopKScoreSelector` has, so the examples are about order and not about being shown.

`order_after` says what does hold. After a lift with rank `r`, at most `r` scores are higher. Either no score moved, or more than `r` scores were higher before and the post now has exactly the score that was at place `r`.

## Theorems

| Theorem | Statement |
| --- | --- |
| `contract` | The call returns. At most one post is lifted, it passed every gate, its rank is in the drawn range, and its score is the larger of its own and the target. No other score changes. If the code looked and lifted nothing, no post passed. |
| `gates_iff` | The gates, for any switch values. |
| `lift_answers`, `rank_small` | `lift_to_rank` gives the rank for the lifted post and `None` for every other index. The rank fits in `u32`. |
| `order_after` | What the lift does to the order. |
| `not_the_rank`, `not_the_rank'` | The post can end before or after the recorded rank. |
| `defaults_table`, `published_rank`, `published_arm` | The defaults, from the parsed `param!` items. They give index 15 and no author group. |
| `small_pool` | At the defaults on `f64`, 17 posts or fewer keep every score. |
| `edges`, `languages`, `zero_out` | The edges in the table above. |
| `sorted_places` | X's parsed `Selector::sort` gives the places in the table of examples. |
| `two_ignore_draws` | One or two posts pass. For given scores and ages the best one is picked, for every sampler. |
| `better_post_takes_it` | An example of that: the best post takes the lift and the 17th gets nothing. |
| `likes_can_decide`, `draw_decides` | Three posts pass. With one sampler a post with early likes is raised. With another the best post, which has none, is picked. Both samplers are fixed functions and not Beta samples. |
| `ranker_repeats` | The ranker's own cold-start step gets the same result from the same scores and ranks. |

## Is it on, and does it reach the feed?

- **Declared:** `EnableViewerColdStart` and Thompson sampling are true. The viewer is in neither test group, so there is no author group gate. A topic request skips the step.
- **Conditional:** `contract` and `order_after` hold for every value of the switches.
- **Live:** not known. X's deployed switches, its experiments, how large pools are and how often a post passes are not in the release.
- **Which score is used:** Home Mixer computes the lift on its local scores and sends the rank along. If the ranker answers, its scores replace the local ones. It repeats the lift only when it computes the value model, which needs config sync, and then aims at the rank in its own list. Without an answer the local scores stay.

## How the text is run

1. `ColdProof/Source.lean` holds 35 items, cut from three upstream files. The kernel parses each one with `ScoringInputs.readItem`. See [the parser](#the-parser).
2. `ColdProof/Semantics.lean` says what each piece of Rust means. Anything without a meaning is `stuck`, so it cannot be proved to return.
3. `ColdProof/Model.lean` writes the result out. The other `ColdProof` modules prove that running the text gives it, from `readable_by_viewer` up to `apply_with_decisions`.

A counter goes up with each clock reading and random draw. Each reading can depend on it, so two readings in one call may differ.

## The parser

`ScoringInputs.readItem` has the lexer and grammar of `Bridge.parseItem`. It differs in two ways: it reads `(a >> b)` on two names as `a.shr(b)`, and it skips the filter `Bridge.accepts`, which protects a different evaluator. For these 35 items a review found:

- No item contains a shift. For 30 of them `Bridge.parseItem` gives the same tree. It refuses the other five (`viewer_languages`, `author_corpus`, `sample_reward`, `pick_thompson`, `apply_cold_start`) only because of that filter.
- Each of the 2,413 tokens was deleted, and each name, number, string and truth value was changed, one at a time. The tree stays the same only for the `R: Rng + ?Sized` bounds, `pub` and `pub(crate)`, the types in `HashMap::<u64, AuthorCorpus>::new()`, `&` in patterns, trailing commas, commas between `match` arms (Rust needs some of these, the parser does not), and the public key of each switch.
- So **no theorem depends on the key of a switch**, such as `rust_home_mixer_cold_start_slot_min`. Only the comparison of text does.
- The review found that the shared parser could mistake a separate statement after a `match` for a call or an index. [Regression proofs](../Bridge/Refused.lean) cover the fix. None of these 35 excerpts changed its parse tree.
- **The evaluator does not look at the type of `collect`.** It keeps a `HashSet` as a list, which is right for `contains` and would be wrong for `len`. This file only uses `contains`.

This was a review by hand and by test. The parser is not proved to follow Rust's grammar.

## Assumptions

- **The meaning of Rust** is a definition. It is compared with `rustc`, not proved against it.
- **Inputs of any value:** the clock, the drawn place, Beta samples, whether `Beta::new` accepts its parameters, and the author rules. Nothing is proved about how likely a draw is.
- **Assumed of them:** `random_range(lo..hi)` stays in its range, `total_cmp` is a total order and `as usize` fits in 64 bits. The last two are proved for Lean's `Float`.
- **Shape:** as many scores as posts, as in the caller in `vm_ranker.rs`, and follower counts in `i32`. Uneven lists can panic in both Rust and Lean.
- **Numbers.** `order_after` and `small_pool` need finite scores. Lean has one NaN, so NaNs with a sign or payload are not covered. [Rust's `f64::max`](https://doc.rust-lang.org/std/primitive.f64.html#method.max) can return either input when comparing positive and negative zero. The standalone arithmetic sample omits these pairs. All requests using the published code still require bit-for-bit agreement.
- **Not in the release:** `duration_since_creation_opt`, the feature-switch client, the author rules and the metrics receiver are stand-ins. So are `rand` and `rand_distr`, whose real code was not run.
- **Treated as having no effect:** metrics, their labels and the count of tracked ids.
- **Age** in this proof comes from some clock tick. [ColdStartClosure](ColdStartClosure.md#the-review) places it within the call, and [ColdStartTrace](ColdStartTrace.md#which-reading-belongs-to-which-post) proves that it is the reading made for this post. A post that fails an earlier gate gets no age check.

## What the check does

- Compares all 35 items with upstream and notices a changed character in each.
- Compiles X's `author_cold_start.rs` and `param.rs` without edits and gives rustc and Lean the same 1,040 random requests. They agree on every score bit, lift, answer of `lift_to_rank` and number of readings. 399 lifted a post and 11 panicked in both.
- Compares 623 rows of `f64` arithmetic and casts.
- Makes 25 edits to the Rust text. Each changes some of 4,000 results in rustc. Lean gives the new results too, on up to 40 requests for each edit.
- One edit initializes unranked positions to zero, allowing a zero score to receive a lift. If the two inputs to `max` are opposite signed zeros, the check accepts either sign from Rust for that lifted score alone. Lean must return the first operand. The check keeps the request and compares every other score, the chosen post, the target rank and the clock readings exactly.
- Gives four of these edits to the proofs, which fail in the module about the edited function.
- Gives five texts outside the fragment to Lean, which refuses them or gets stuck.
- Runs the six examples through X's compiled code, Lean and X's compiled `selector.rs`. Scores, lifts and places are those of the theorems.
- Tries 300 sets of draws in X's compiled code. With two passing posts there is one result, and with three there are two.

X's unit tests in the same file were not run. They need crates that are not in the release.

## How it relates to Reranking.lean

`Reranking.lean` has an earlier model of cold start, written by hand over an ordered field. This module runs the text itself, on `f64` and any other number format, and includes the switches, the language gate and `lift_to_rank`. The two are not proved equal.

`ColdProof/Source.lean` contains text from xai-org/x-algorithm under the Apache License 2.0.
