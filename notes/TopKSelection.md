# What the Home Mixer selector returns

`TopKScoreSelector` in `home-mixer/selectors/top_k_score_selector.rs` has its own `select`. It sets aside the posts that are for the video carousel only, sorts the rest, keeps 50, and appends copies of videos for the carousel. `SelectorOrder.lean` covers the sort. `TopKSelection.lean` covers the rest of `select`, the functions it calls in `video_carousel.rs`, and `Selector::run`, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/TopKSelection.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library, and takes one to two minutes. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

With no NaN score among the posts that compete for a place, the result is this.

**`selected`** starts with the 50 best posts, or all of them if there are fewer. Highest score first. Ties are in input order, also between posts that are equal as values. A missing score counts as negative infinity.

If the carousel is on, extras follow. They are the best eligible posts of `non_selected`, by carousel score, then by video-open prediction, then by place. Each is a copy with `video_carousel_extra` set. There are as many as the limit allows, 30 by default.

**`non_selected`** has the other competing posts in the same order, then the posts for the carousel only, in input order. Those lose their `score` and have `carousel_only` set. No other field changes.

| Theorem | Statement |
| --- | --- |
| `select_source` | The parsed `select` returns `pick`, for any posts, request, candidate size and library sorts that keep their contracts. |
| `select_contract` | The parts of that result: counts, accounting, order, and where extras come from. |
| `select_order` | Ties and missing scores by input position. |
| `select_nan` | With a NaN among competing posts: a panic, or the same result for some order of them. |
| `run_source`, `run_result` | The parsed `run` returns the result of `select`, or panics in a statistics call. |
| `run_any` | The same for any `select`. |
| `select64` | `select` and `run` on `f64`, with infinities and both zeros. |
| `select_counterexamples`, `blending_1_false`, `blending_1_false64` | What the parsed `select` does not guarantee. |
| `select_composition`, `select_response`, `composition_needs_flags` | How it fits `FilterComposition.lean`, and when it does not. |
| `limit_source`, `score_source`, `switches_source`, `posts_source`, `rank_source`, `length_source` | What each smaller function computes. |

`TopKProof/Facts.lean` has more facts about `pick`: `counts`, `cleared`, `kept`, `extras_length`, `extras_best`, `first_best`, `few_all`.

## What is not true

The first four are proved for `pick`, and for the parsed `select` in `select_counterexamples`.

- **The two lists are not a partition of the input.** The original of an extra stays in `non_selected`. So one post in can be two posts out. No view of the posts makes them equal collections: `not_a_partition`. What holds is that the first 50 and `non_selected` together have each post once, with carousel-only posts cleared: `select_contract`.
- **`selected` can have more than 50 posts**: `more_than_fifty`. At most 50 and the number of extras.
- **The highest score can be left out.** A post for the carousel only does not compete, and loses its score: `highest_dropped`.
- **A selected post need not have a score.** If fewer than 50 compete, all are selected: `missing_selected`.
- **`selected_count` and `non_selected_count` do not add up to `input_count`** when there are extras: `recorded`.
- **`result_empty` is counted when only `selected` is empty.** `is_empty()` is false for the same result: `empty_counted`.

## Statistics

`run` calls `name`, `type_name_of_val` and `ComponentStats::begin`, then `select`, then `finish_with_input`, `Span::current`, two `record` and `stat`. `stat` asks for the receiver. If there is one, it calls `observe` with the number of selected posts, and `incr` if that is zero. Each call is a parameter that may panic and may return anything, but the same for the same arguments. Within one run only `name` is called twice with the same ones. The theorems are equations, so they fix the order and the arguments.

Nothing these calls return reaches the result. A panic in one stops `run`, also after `select` has finished.

## Models elsewhere

- **`Delivery.lean`.** `select_delivery`: the parsed `select` returns what `Delivery.phoenixSelector` does, so `selectTopK_shape`, `selectTopK_accounting` and later theorems apply. `Delivery` uses rationals and has no NaN, infinities or negative zero. So the numbers must be readable as rationals without changing a comparison. `reads_float` gives a condition on `f64`: scores present are finite, and carousel numbers that are equal have the same sign of zero. `delivery_met` is an instance.
- **`Filters.lean`.** `select_filters`: the hypothesis `XFilters.Selects` of the filter contracts holds under any view that hides the three fields that selection writes. NaN is allowed.
- **`FilterComposition.lean`.** `select_composition`: the parsed `select` panics, which takes a NaN score, or returns what `topKSelect` and `unselected` give. See below.

### `FilterComposition.topKSelect`

That model leaves three things to arbitrary functions in `Services`: which posts were retrieved for the carousel only, the order of carousel videos, and the order that a NaN score leaves. Its theorems hold for all of them. `TopKProof/Composed.lean` picks them for one request, from the flags of its posts, the parsed ranking and the order that `sort` left. The scorers and hydrators stay those of any given `Services`. With that choice the two results are equal, field by field of the candidate in `Filters.lean`. NaN, infinities and both zeros are allowed.

`select_response` puts this into the pipeline. Take the posts that the modelled filters and scorers leave, run the parsed `select`, then the modelled hydrators, late filters and cut. The result is `scoredPosts` for some services. So every theorem about `scoredPosts` holds for it.

**It is not an equality with one fixed model.** `composition_needs_flags` shows what fails without a condition. Take two posts with the same ID and fields, one with `carousel_only` set. The model's candidate has no such field, so it cannot tell them apart and selects both or neither. The parsed `select` selects one. No services, query with the carousel off, or reading of the other fields repairs that. Posts with different IDs are safe, and `DropDuplicatesFilter` runs first, so `select_response` needs no such condition.

What is left open:

- The other stages of that pipeline are models written by hand.
- The model does not show that a cleared post gets `carousel_only`. `select_contract` does.
- `Services.rank` allows any order of the videos. The parsed order is one of them, so the model says less than `select_source`.

## Assumptions

**The meaning of Rust.** `Bridge/Semantics.lean` and `SelectorProof/Context.lean` define it. `TopKProof/Context.lean` adds three things. The check compares them with rustc on samples. They are not proved.

- A `match` on enum variants without data is a chain of `==`. `pb::ServedType` is not published, but published code casts it to `i32` and derives `Copy` and `PartialEq` around it.
- `allowed_source(query)` returns a closure. It is a value that holds the variables of the function. A call runs the body with them.
- `format!("{}.run", name)` joins two strings. No other template has a meaning.

**The parser.** `Bridge.parseItem` refuses `select`, `allowed_source`, `top_videos_by_carousel_score` and `stat`. `TopKProof/Syntax.lean` accepts them:

- `move |x| body`, only right before a `}`, and `format!` with a literal template that names no variable.
- An unknown method on a parameter `x: &T`, inside a closure. Rust does not let it change the value.
- A call of a local that was made by one function call, is not `mut`, is not bound again, and was given no `&mut`.

A review found two holes in the last two rules, now closed. With `mut x: &[u8]`, a method of `&[u8]` can move `x`. And a closure made from `&mut n` can write `n`. No embedded text used either. `TopKProof/Refused.lean` proves that the parser refuses such programs, and the check compiles them and sees the effect.

The rules cannot see interior mutability. For this code it does not matter. `TopKScoreSelector` has no fields, so `&self` holds nothing. `ScoredPostsQuery` has a `OnceLock` with the click model, which another task may fill during the call. `from_query` reads it once and `score` uses that copy. The check pins both texts.

**Carousel scoring.** `CarouselScoring::from_query` and `score` are parameters. `score` must give the same number each time for a post and have no side effect. The formula, the click model and the value model in it are not proved here. The number may be NaN: `total_cmp` orders it, and the sign of the NaN decides where.

**The sign of a NaN carousel score is open.** `0 * infinity` is a NaN. The Rust documentation, under "NaN bit patterns" of `f64`, says that a NaN from arithmetic has a non-deterministic sign. `total_cmp` puts a negative NaN below every number and a positive one above. So two builds of the same code may choose different extras. In a CI run on x86-64 the order was the one for negative NaNs from `0 * infinity`. On an ARM Mac it was the one for positive NaNs.

- `select_source` holds for any type of numbers whose comparisons keep the stated laws, and for any `score`. So it gives an answer for each choice of signs, and does not say which one a machine takes. That the bits of `f64` keep those laws is not proved here.
- `select64` is about Lean's `Float`, which has a single NaN. It cannot express two NaNs of different sign, or with a payload. For a `score` or a video-open prediction that is NaN, it says what happens when all of them are the positive NaN.
- "The same number each time" is an assumption for NaN. The same documentation lets one operation give different signs on two runs. A `score` that did so would break the order that `sort_by` needs. The check looks for it, on samples.

**The library sorts** keep their documented contracts, as in [SelectorOrder](SelectorOrder.md). **Rounds** of the evaluator's `while` must be more than the number of posts.

## What the check does

- Compares 21 embedded items and 10 other pieces of text with upstream byte for byte. 73 altered copies are rejected.
- Compiles `top_k_score_selector.rs`, `video_carousel.rs`, `selector.rs`, `util.rs` and the params files unchanged. Everything else is a stand-in: posts, the request, feature switches, statistics, the protobuf enum and both models.
- Runs the 9 tests of the selector. All pass.
- Compares `run` with the theorems on 89 requests: ties, missing scores, infinities, signed zeros, up to 130 posts, each switch both ways, each reason not to be an extra, and NaN on posts that do not compete. It also checks that no other field of a post changes.
- Compares the statistics calls with the theorems, and makes each one panic in turn.
- Compares 4 more requests about infinite and NaN carousel scores. Two of the 93 requests rank posts with a NaN carousel score, 6 and 5 of them. In the others there is one answer.
- Has the compiled `CarouselScoring::score` print its bits for each post, before and after `run`. They must be the exact number that the formula gives in Python, or a NaN without payload where Python gets one. The compiled `run` must then return the one answer for those bits. The sign that Python gets is not used.
- Runs the parsed `run`, `select` and `sort` in Lean on the same requests, with the same results. The numbers are the bits of `f64`, not `Float`. Lean works out each carousel score. For a NaN it takes the sign from the input, and it must give the right answer for all 64 and 32 choices of signs. It gets no output of the compiled code. If a sign is missing, or given for a score that is a number, it must stop.
- Compares `total_cmp`, the order in Lean and the one in Python on 14 bit patterns, with NaNs of both signs and with payloads.
- Gives its own comparison 4856 wrong lines: the answer for other signs, another number, a NaN for a number, a number for a NaN, a payload, extras in another order, missing or twice. All are refused.
- Tries 84 requests with NaN among competing posts. With rustc 1.97.1, 35 panicked. The others kept every count.
- Compiles three programs that the parser refuses, and sees the effect that their trees would hide.
- Makes 20 edits to the Rust. Each one changes the compiled result, on requests with one answer, and breaks the proof about that function. The same proofs compile on the unedited text.

It does not compile `TopKSelection.lean`, which needs `MachineBridge.lean`. `VerifyAll.py` does.

## Not covered

- The attributes on `run`: `receive_stats` and `tracing::instrument`. They are macros, and `receive_stats` is not published. The check replaces them with nothing.
- The step of `candidate_pipeline.rs` that calls the selector, and its `enable`.
- How `score`, `carousel_only`, `retrieval_sources` and the predictions get their values.
- `VideoCarouselFilter`, which later removes extras and builds the carousel.
- The blenders, which have their own `select`.
- Which sign a NaN carousel score has, and so which extras a request with an infinite prediction gets. Whether such a prediction occurs is not known.
- NaNs with a payload among the predictions. The check only compares how they are ordered.
- Memory.

## Evidence level

`Inventory/Audit.lean` lists `TopKProof.parseItem`, so claims about `select`, `allowed_source`, `top_videos_by_carousel_score` and `stat` are at `source`. That means that the theorems are about trees that the kernel parsed from the exact text. The meaning of Rust above is still trusted. Facts about `pick` alone are at `differential`. `CarouselScoring` is not claimed.

## Obligation selection-blending-1

**False as written, and open.** It says: "TopKScoreSelector returns the 50 highest finite scores in order plus bounded carousel extras." `blending_1_false` refutes a weaker reading of it for the parsed `select`: that the first part has 50 posts with finite scores, or as many as there are. `blending_1_false64` does so on `f64`. There are two separate reasons, both with the carousel off:

- A post for the carousel only has a finite score and is not selected.
- One post without a score is given, and it is selected.

Nothing here discharges it, and no other sentence is offered in its place. `select_contract` and `select_order` say what holds.
