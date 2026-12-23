# The two page rerankers

Two scorers run after the ranker and before the top-K selection: `PageDecodeRerankScorer` puts posts that the decoder picked on top, and `PageRlExplorationScorer` shuffles the best posts at random. `PageRerank.lean` follows the published text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/PageRerank.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about a minute and a half. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status: `home-scoring-4` stays open.** It says: "Page decode and page RL rerankers permute candidates as specified when enabled." The release has no written specification, and the plain readings are false:

| Reading | Result | Theorem |
| --- | --- | --- |
| The list of posts is permuted | False. It never moves | `not_in_memory` |
| The selected order is the chosen one | A tie can change the order for either scorer | `decode_order_lost`, `explore_order_lost` |
| The first 50 eligible posts in the chosen order take the 50 main places | A tie across the cutoff can change which posts advance for either scorer | `membership_lost` |
| The first 50 eligible posts take the 50 main places if no tie crosses the cutoff | True | `who_is_selected` |
| The selected order is the chosen one, if no two scores are equal and no post is carousel-only | True | `selected_if_distinct` |
| The scores are permuted, and the selected order is the chosen one except for ties | True | `rerankers` |

The original target stays open. The proofs below distinguish what happens to the scores, the order and the set of posts selected. Eligibility here excludes posts reserved for the video carousel.

## What it means for a feed

- **Both are off by default.** Then they change nothing (`off_by_default`). X can run other values.
- **The scorers trade scores, not places.** The posts are given the scores that are already there, highest first, in the chosen order. The selector then sorts by score and takes 50.
- **Ties undo the choice.** If a picked post and another post end up with equal scores, the one that is earlier in the list goes first. With more than 50 posts, the picked one can be left out. This holds even for the decoder's first pick.
- **No post is lost by the scorers.** The posts, their ids, their order in memory and the set of scores stay the same.
- **Only one of them acts.** If page decode is on and any post has a slot, exploration does nothing.

**Selected is not shown.** `select` returns up to 50 posts, and copies for the video carousel after them. Then come the hydrators and five filters after selection, the cut to 35, and the For You mixer, which adds ads and modules. None of that is covered here. So the theorems say who is selected and in what order, and not what a person sees.

## The chosen order

`decode_order`: the posts with a slot first, lower slots before higher ones and equal slots in list order. Then the others by score. Without any slot the order is that of the scores.

`explore_order`: the first `topK` posts by score, in the order in which they are drawn. Then the others by score. With fewer than two posts to draw from nothing happens. It holds for every sequence of draws. `rest_untouched` says that the posts below `topK` keep their scores.

`recorded`: each drawn post gets the weight it had over the total weight at that moment. All others get none.

## Who is selected

`who_is_selected` considers the posts competing for the main list. The selector ranks them by their reassigned scores and breaks ties in input order. If one of the first 50 eligible posts in the chosen order misses the cut, a post from outside that group must have the same score and an earlier input position. The assumptions below include the absence of NaN scores.

`membership_lost` has three pages of 51 posts with ordinary scores. Compiled Rust selects the same posts on each:

| Scorer | Page | Chosen among the first 50 | Selected |
| --- | --- | --- | --- |
| Page decode | Post 51 has slot 0. The two lowest scores are equal | 51, 1 to 48, 50 | 51, 1 to 49 |
| Page decode | Every score is 1. Post 51 has slot 0 | 51, 1 to 49 | 1 to 50, without the only pick |
| Exploration, temperature 0.2 and `topK` 64 | The two lowest scores are equal, and post 51 is drawn before post 50 | 1 to 49, 51 | 1 to 50 |

With 50 contenders or fewer all of them are selected, so ties can change only their order.

## Inside a request

`published_place` reads the constructor of the Phoenix pipeline: five scorers, page decode and exploration last and in this order, then `TopKScoreSelector`, and a limit of 35.

`in_request` starts from the parsed `execute_stages`. In every request that comes back, the first three scorers left some list. If that list has no NaN score, the runner asked both parsed `enable`s, ran those that were on, and gave `select` what `rerankers` describes. All other components are arbitrary. This replaces the hand-written gate `World.decodeTurn` for the published pipeline. `Selector::run` is still taken to be a call of `select`.

## Slots

A slot is taken as given. This was read in the source, not proved:

- `PhoenixScorer` sets it from the decoder's reply, by the id of the original post. A post and its repost could get the same slot, but two filters before the scorers drop such pairs.
- If the Phoenix call fails, the slots stay as they were. If the request has no scoring sequence, they are cleared.
- With cached posts and no rescoring, `PhoenixScorer` is off, so a cached post keeps the slot it was stored with.

## Edge cases

| Case | What happens | Where |
| --- | --- | --- |
| Missing score | Ranks last, level with negative infinity | `edge_cases` 1 |
| Missing score, exploration | Drawn as if it were 0, so it can beat a negative score | `edge_cases` 4 |
| A picked post that is for the carousel only | Takes the top score and gets none of the 50 places | `edge_cases` 2 |
| NaN | The sort may panic. If it does not, every post and score is still there, in some order | `decode_stage`, `explore_stage`, `edge_cases` 3 |
| Positive infinity, exploration | All weights are NaN. The best post ends up last of the pool whatever is drawn, and the recorded numbers are NaN | `edge_cases` 5 |
| Only negative infinity left to draw | The weights are NaN too, and so are the recorded numbers | `edge_cases` 7 |
| A draw of exactly 0 | Takes the first post even if its weight is 0 | `edge_cases` 6 |
| Temperature NaN, 0 or negative | Counts as 1e-6 | `PageProof.Examples.temperatures` |
| Repeated or very large slots | Slots are only compared, so any number works | `PageProof.Examples.slots_run` |
| Repeated or unknown ids | Neither scorer reads an id | `rerankers` |
| `topK` of 0 or 1 | No draw, and every recorded probability is cleared | `explore_order`, `explore_stage` |
| Cached posts | One metric label changes. A second decode changes no score if no two scores are equal | `cache_changes_a_label`, `decode_twice` |
| A metric call panics | The scorer panics | `decode_stage`, `explore_stage` |

In the model a scorer panics only for a NaN or a metric. Real Rust has one more cause: `rand::rng()` panics if the system gives it no seed.

The check also runs made-up pages with NaN scores. Some panic in compiled Rust and some do not. The count depends on how the pages are made and says nothing about production. Whether NaN reaches these scorers there is not known.

## What is assumed

- **The Rust meaning** is written by hand and compared with rustc on samples. It is not proved. A form it does not know is `stuck`, and the theorems exclude that.
- **The sorts keep their documented contracts.** `sort_unstable_by` and `select_nth_unstable_by` give a sorted or split permutation if the order is total. Otherwise they may panic or give any permutation.
- **`exp` and the draws are arbitrary**, and the generator always gives a number. So nothing is said about how likely an order is, or that the recorded number is the probability of the draw.
- **Numbers.** Comparison is a total order on what is not NaN. `Examples.laws` proves that for the binary64 model.
- **Links.** Which function a call goes to is written by hand. `Cast` in `PageProof/Linked.lean` says that the runner's questions to the two scorers and the selector are answered by their parsed texts. `staged_cast` proves that this can be met.
- **Requests.** `rerankers` takes the switches of the scorers and the request of the selector separately. `in_request` uses one request for both.
- **Lazy iterators run at once.** `decoded_on_top` builds its order lazily. The model builds the list first. Its closures only read.
- **`fuel`** bounds how far the model follows a `while`. It is not in Rust. `Setting` asks for more than there are posts.

## What is not covered

- The decoder that gives the slots, and `page_decode_params`, which builds its request.
- Everything after the selection.
- Whether the shuffle has the intended distribution. [Reranking](Reranking.md) has theorems about that for a model in exact arithmetic.

## The check

1. 23 texts equal upstream byte for byte, and the lines around them are pinned. 84 altered copies are noticed. The 21 texts of the selector are compared too.
2. Upstream's two scorer files, `scorer.rs`, `selector.rs` and the selector are compiled without edits, with stand-ins around them. The 7 tests of the two scorers pass.
3. 800 random pages of up to 12 posts give the same scores, probabilities and selected posts, bit for bit, in Rust, in the parsed texts run by Lean, and in a Python version of what the theorems state. 400 pages of 40 to 199 posts are compared between Rust and Python only.
4. 14 requests with the scores and slots of `PageProof/Examples.lean` give the same order in Rust, and the three pages of `PageProof/Cut.lean` the same selection.
5. Six edits change compiled Rust, and Lean follows each.
6. The parser refuses four texts and reads each of them without the refused form. The kernel rejects a forged parse.

The stand-ins replace metrics, logging, the random generator and the message types. Lean's `Float.exp` and Rust's `exp` both call the C library, so agreement on `exp` is not independent. The kernel examples use a rounded `exp`.

The reviewer also deleted, doubled, renamed or swapped every token of the embedded texts, 4736 edits in all. 3859 have no tree and 764 have another one. The other 113 do not compile or change no behavior: an extra `;`, a comma at the end, a `&`, the type of a closure argument, the bound on `R` and `pub(crate)`. This was run once and is not part of the check.

The parser drops the label of `break 'a`. It refuses a loop with a label, so no text that compiles is read wrongly for that reason.

## Review

A second agent read the statements against the Rust source and changed these points. No person has reviewed them.

- "Shown" is now "selected", since three more steps come before the feed.
- `who_is_selected`, `membership_lost` and `in_request` are new. Before, the examples had at most four posts and could not show that ties change who is selected.
- The causes of a panic are said to be those of the model, and the count of NaN pages that panicked is no longer given as a rate.
- Negative infinity can also make the recorded numbers NaN.

The reviewer's own additions, `PageProof/Cut.lean` and `PageProof/Linked.lean`, have been read by nobody else.

## Files

| File | Content |
| --- | --- |
| `PageProof/Syntax.lean`, `Source.lean`, `Normal.lean` | the parser, the texts, and their trees |
| `PageProof/Model.lean`, `Context.lean` | the orders and scores that the theorems name, and the outside |
| `PageProof/Sorts.lean`, `Decode.lean`, `Draw.lean`, `Sample.lean`, `Explore.lean`, `Score.lean` | the parsed texts compute them |
| `PageProof/Stage.lean`, `Shown.lean`, `Cut.lean` | the scorer stage, the selection after it, and who is selected |
| `PageProof/Linked.lean` | the same inside the parsed pipeline |
| `PageProof/Kernel.lean`, `Examples.lean`, `Changed.lean` | kernel runs, and edited texts |

`OutcomeProof` has `Scorer::run` and the `update` texts, `TopKProof` has `select`, and `StageProof`, `RunnerProof` and `WiringProof` have the pipeline. The Rust texts are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122), under the Apache License 2.0.
