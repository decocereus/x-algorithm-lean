# One request through all five scorers and into the selection

The Phoenix pipeline lists five scorers, runs the enabled ones and selects up to 50 posts for the main list. `FiveScorers.lean` follows one request through those steps in the published text of xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/FiveScorers.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. On GitHub's standard runners it took 3 min 17 s on ARM64 and 4 min 55 s on x86-64. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status.** Reviewed by agents, and by no person. See [The review](#the-review). Nothing here closes an obligation. The comparison was changed after a run on x86-64, see [the sign of a NaN](#the-sign-of-a-nan-carousel-score). **The changed check passes on Linux x86-64 and on Linux ARM64**, in [one run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51437841388) of commit `c99a094a` with Lean 4.37.1 and Rust 1.97.1. The counts below are from that run and are the same on both.

**The kernel job passes too**, in [a run of its own](https://github.com/decocereus/x-algorithm-lean/actions/runs/51442212798) of the same commit on Linux x86-64. Lean compiled `FiveScorers.lean` and the 185 modules that it imports, `leanchecker` replayed each of them, and the audit found only Lean's three standard axioms. The 33 claim files of these modules name theorems that exist. In the run of the comparison the kernel job had failed, only because it also read 49 claim files of modules that it had left out.

**What that job does not show.** It does not read X's source, so it did not test whether the claims below reach the text that they cite. That was tested before, on a Mac with the same Lean files, see [The review](#the-review). It is no run of the whole repository: a full `VerifyAll.py` with the source has not run on GitHub for this part. The `gaps` of the three claims were reworded after both runs, and nothing else in them.

## What was missing

| Module | Covers | Left open |
| --- | --- | --- |
| `PredictionAttach.lean` | `PhoenixScorer`, `ImmersiveVideoScorer`, `VMRanker` | The last two scorers |
| `PageRerank.lean` | `PageDecodeRerankScorer`, `PageRlExplorationScorer`, `select` | Where the list and its slots come from |
| `TopKSelection.lean` | `Selector::run` | The list that it gets |

These use different Lean types for a post and for the outside. Here there is one of each. `FiveProof.Whole` is a post with every field that any of these texts reads or writes, and all others with any value. `FiveProof.Outer` is the outside. The parsed loop runs on that, and the parsed `Selector::run` gets the value that the loop returned. **No theorem assumes that a handoff between these stages works.** `PageProof.Cast` and `PageProof.Works` are not used.

## Listed is not the same as run

The constructor lists five scorers (`constructor_order`). A request runs those whose parsed `enable` says yes (`who_runs`), and the others leave the list alone. The general theorems hold for every setting of the switches.

**With the published defaults only `PhoenixScorer` and `VMRanker` can run.** `EnablePageDecodeRerank` and `EnablePageRlExploration` are `false`. The immersive scorer needs `EnableVideoCarousel`, which is `false`, and a weight for immersive scores, and both of those are 0. `PhoenixScorer` is skipped too if the query reuses cached scores or a kill switch is set. The default is what the code uses if the feature service sets nothing. What production sets is not in the source.

So the runs below have made-up switches. `all_five_run` and `all_five_and_a_draw` are the ones in which all five `score` bodies run.

## What holds

**For every answer from outside, a request that returns was made step by step** (`one_request`). It may also panic or wait forever. It never leaves the part of Rust that the evaluator knows. `request_to_selection` puts this and the next two points in one statement about running the texts.

**What reaches the selection** (`what_reaches_the_selection`):

- The same posts at the same places, with their ids and the ids of their originals.
- The predictions with `video_open_score`, `page_decode_slot`, the attached ranking and the six other fields of `PhoenixScorer`, as that scorer left them. No later scorer changes them.
- The scores that `VMRanker` left, bit for bit, but dealt to other posts by the last two scorers.

**Who is selected** (`who_is_selected`), if no score is a NaN: the order that the page scorers choose decides, except that posts with equal scores go by their place in memory. If a post is among the first 50 of that order and gets no place, a post with an equal score that is earlier in memory has it. If all scores are equal, the page scorers do not matter for the 50 places (`level_page`).

**Carousel-only posts get none of the 50 main places.** The selector checks the `carousel_only` flag and retrieval sources. A post whose only source is popular videos is reserved for the carousel. Three switches determine whether the MoE source also counts as a carousel source.

`only_popular_source` gives the selector a popular-video-only post with the carousel off. It gets no place. The [published source](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/popular_video_source.rs#L24-L30) itself requires the carousel to be enabled and a fresh request. The example tests the selector in isolation and does not establish that this input reaches it under the defaults.

**It returns** if everyone who is asked answers, no metric panics, and no score that the first three scorers leave is a NaN (`comes_back`). An error is an answer.

**Inside a request** (`in_request`), for every finished run of the parsed `execute_stages` with the components that the parsed constructor lists:

- The hydrators made the query, and the sources, hydrators and filters made the list `kept` that the scorers got (`Arrives`). The loop made `scored` of it, and the selector made `sel` of that. The response has the first 35 posts that the later stages leave.
- **If** `kept` are posts in the encoding of `Whole` and the query has the switches, `scored` and `sel` are as in `one_request`. No theorem says that the published sources, hydrators and filters leave such a list. `pipeline_assumptions_hold` proves it for one run, whose only source is made up.

The five scorers and the selector answer the runner with their own parsed texts. That is how `Outer.live` is defined, and not an assumption. All other components are arbitrary.

## Requests that the kernel runs

Post 9 is a repost of 1 and has the lowest score of its page. Phoenix picks 1 first. "On" are the scorers whose `enable` says yes: **P**hoenix, **I**mmersive, **V**MRanker, page **D**ecode, **E**xploration.

| Request | On | Selected | Theorem |
| --- | --- | --- | --- |
| All five, with a slot | P I V D E | 9, 3, 2 | `all_five_run`, `through_the_pipeline` |
| All five, and Phoenix picks nothing, so the exploration draws | P I V D E | 3, 2, 9 | `all_five_and_a_draw`, `through_the_pipeline` |
| All five less one, for each of the five | four of them | See the theorem | `each_scorer_matters` |
| The ranking comes with Phoenix's answer | P V D | 9, 3, 2 | `repost_selected_first`, `through_the_pipeline` |
| The same without the page decode | P V | 2, 3, 9 | `repost_selected_first` |
| `PhoenixScorer` looks a repost up under its own id | P V D | 3, 2, 9 | `edits_and_order` |
| `VMRanker` after the page decode | P V D | 2, 3, 9 | `edits_and_order` |
| The page puts 2 before 9, and both have the same score | P V D | 9, 2, 3 | `equal_scores` |
| Exploration draws 3 first | P V E | 3, 2, 9 | `explored` |
| 9 is for the carousel only, by its flag or by its only source | P V D | 3, 2 | `carousel_only`, `only_popular_source` |
| Phoenix fails | P V D | 9, 2, 3, by the ranker | `other_ends` |
| Phoenix never answers | P V D | Nothing | `other_ends` |
| The attached ranking has a NaN | P V D | A panic in the selector | `other_ends` |
| 51 posts with one score, and Phoenix picks 51 first | P V D | 1 to 50, and 51 is left out | `first_pick_left_out` |

**The page of 51 posts** is a theorem and also a run of compiled Rust. The kernel evaluates only the parsed first three scorers on the 51 posts. The rest follows from `comes_back` and `level_page`. To evaluate the sorts on 51 posts as well took too much memory.

In `all_five_run` the exploration finds a slot. So its `score` runs, draws nothing, and `update` writes an empty probability over the old one. In no request do both page scorers deal scores: a slot stops the exploration, and without one the page decode does nothing.

`assumptions_hold` and `pipeline_assumptions_hold` show that the assumptions of the theorems can be met, also with all five on. The answers, switches and draws are made up. `exp` is a rough stand-in in these runs, and the check uses the real one.

## What the check compares

Upstream's five scorer files, `author_cold_start.rs`, both files with the traits, `top_k_score_selector.rs`, `video_carousel.rs` and the parameters are compiled whole. The pipeline's `score` and `select` and the constructor's list of scorers are cut from their files. Services, clock, draws and message types are stand-ins that each request scripts.

1,171 requests run in both. They are not all comparable:

| Requests | Result |
| --- | --- |
| 1,102 | **Exactly equal**: the posts after the five scorers with every compared field, `selected`, `non_selected`, the carousel scores, the calls with their order, and the end. 1,055 returned, 31 never ended and 16 panicked, in both programs. 177 have a NaN somewhere. If a carousel score is a NaN, Lean was given its sign, see [below](#the-sign-of-a-nan-carousel-score). |
| 69 | **Not comparable, and not counted as agreement.** A NaN score made the comparison of a sort inconsistent. The library then promises nothing. Lean stops at that sort each time. This Rust (1.97.1) returned 59 times and panicked 10 times, on both machines. |

In the 69, both programs came to the same sort with the same posts and the same calls. After it, Rust lost no post, and only dealt the scores again. That is checked too, but it is not the agreement of the first row.

**A NaN in a request is no excuse for a difference.** `agree` looks at the scores that Rust gave to each sort and tests whether upstream's comparison orders them. If it does, the answers must be equal, NaN or not. The page scorers also compare places and the selector does not, so 4, NaN, 2 is in order for the first and not for the second. The number 69 is pinned, and the check fails if it changes. 21 made-up differences, among them a stop without cause, a lost post, a changed score and extras in the order of another NaN, must be refused.

### The sign of a NaN carousel score

After the 50 places, `select` adds copies of videos for the carousel, sorted by `CarouselScoring::score` with `total_cmp`. That score can be a NaN: it multiplies the prediction `video_open_score` by weights and other predictions, and `-infinity * 0` is a NaN. Rust leaves the sign of such a NaN open, and `total_cmp` puts a negative one last and a positive one first. [TopKSelection](TopKSelection.md) has the same case.

**The first version of the check failed on this on x86-64.** The first 707 requests had passed. Then came one where post 17 has the carousel score 0.75 and post 11 a NaN. Compiled Rust gave the extras 17, 11, which is the order for a negative NaN. Lean gave 11, 17, because its `Float` has a single NaN, which counts as positive. The check had passed on an ARM Mac, where the NaN of `0 * infinity` is positive. The log does not print the sign, so for this request it follows from the order. The posts after the scorers, `non_selected`, the calls and the 50 places were equal. The model needs no change: in the theorems `score` is any function, on any type of numbers whose comparisons keep the stated laws.

What the check does now:

- The numbers in the Lean program are the bits of `f64`, and no longer `Float`.
- Rust prints the bits of the carousel score of every post. Lean works out each score itself, and the bits must be equal. Where Lean also gets a NaN, and only there, it takes the sign from Rust. It stops if a sign is missing or is given for a number. So a wrong number, or a NaN on one side only, is still a difference.
- With those signs the whole answer must be equal, with the order of the extras. No tolerance, no list of machines and no request left out.
- Python sorts the extras again by the bits that Rust printed. Rust must have chosen the same ones, also in the requests of the 69 in which it returned.
- Each request that ranks a NaN goes through Lean again with both signs, whichever this machine makes. So a run on one machine also tests the order of the other.
- A NaN with a payload is refused. No NaN in a request has one.

These are not part of the 69. There the comparison itself is inconsistent and nothing is promised. Here each choice of signs has exactly one right answer, if the sign of a post stays the same during the request.

**What the run showed.** 7 of the 1,102 requests rank a NaN carousel score, and in 2 of them the extras depend on its sign. Rust's NaNs were all positive on ARM64. On x86-64 there were negative and positive ones. Lean gave the right answer for both signs in all 7, on both machines.

Three things are different here, and only the last two are results:

- **The sign is an input.** Lean gets it from what Rust printed. So the check does not say which sign a machine makes, and Lean does not predict it.
- **The score is compared.** Lean works out by itself whether it is a NaN, and all bits if it is not.
- **The whole answer is compared**, given those signs.

Two limits:

- `rank` calls `score` again in each comparison of the sort. The theorems take `score` as a function, so a post has one sign for the whole request. Rust's documentation does not promise that. The check prints each score once, and `ruled` would show a sort that went by other signs only if the extras came out differently.
- When Lean runs again with both signs, all NaNs of a request get the same one. Mixed signs are compared only where the machine made them.

Also:

- All five `score` bodies ran in 58 of the 1,171 requests. In 36 of those the page decode dealt, and in 13 the exploration drew. This is what Rust reported that it entered. It is a count of what was reached and not of agreement: some of the 58 may be among the 69, and the check does not print how many. The script fails if a situation is never reached.
- 16 requests with the inputs of the theorems give what the theorems say. Rust reports which scorers it entered, and in "all five run" these are all five.
- 13 edits of the texts and of the order of the scorers change compiled Rust, and Lean follows each. To swap the last two scorers is not among them, because it changed nothing on the requests tried.

## Limits

- **The meaning of Rust is written by hand.** It is compared with rustc on samples and not proved. So are the links between functions.
- **The stand-ins are not upstream.** Phoenix's answer, the value model, the ranker, the feature switches and the message types are not run. In the comparison the cold start is off, there is no xDS client and no cached critic.
- **NaN.** The library may panic or give any order. The model has the panic only. So nothing is said about what is selected if a NaN score gets to a sort.
- **No attached ranking on arrival.** `new` says so in each theorem. Upstream marks the field `#[serde(skip)]`. That was read, not proved.
- **The list after the filters** is a condition of `in_request`, as above.
- **The carousel.** `CarouselScoring::from_query` and `score` are parameters. They matter for the copies after the 50 places. A post must have the same carousel score each time in a request, also the same sign if it is a NaN. If a score is a NaN, which copies are taken can depend on the machine, and no theorem says which. Two of the weights also decide whether `ImmersiveVideoScorer` runs, and those are taken from the text as in `PredictionAttach.lean`.
- **`Selector::enable`** is the default of the trait, `true`. `in_request` assumes it. It was read, and the check pins it.
- **Metrics and spans** are arbitrary answers or panics. Which metric is recorded by the last two scorers is in `checks/PageRerank.py`.
- **Selected is not shown.** Later filters, the cut to 35 and the For You mixer follow.

## The review

A third agent read the changed check and the logs of the run on Linux, and the statements in `FiveScorers.lean`. It did not go through the proofs. It changed no code, and added the limits on signs and on the count of 58 above. A fourth agent read the logs of the kernel job that passed and updated the status. It read no proofs of this part.

Before that, a second agent read the five scorers, the runner and the selector next to the model and found no difference between them. It did find these faults in the first version, and changed them:

- The three claims said `source` before anyone had checked that. They were set back, and then each cited item was tested with the audit and the claim rules of `VerifyAll.py`. All 35 are reached by the statement of a theorem. The general theorems of the second claim were not about running a text by themselves, so `request_to_selection` was added.
- The first check said that 1,063 requests end the same way. **52 of those did not**: Lean had stopped and Rust had returned. It also accepted any stop of Lean if the request had a NaN anywhere, even one that no sort sees.
- The run that was described as going through all five scorers had two of them off. The runs with all five are new, and so are `who_runs` and `each_scorer_matters`.
- `nan_run` said that the request stops at the first sort. It passes both page scorers and stops in the selector.
- `level_page` needed one bit pattern for all scores. Now equal is enough, so `0.0` and `-0.0` count. The 51 posts were a Rust run only, and are now a theorem.
- `in_request` did not say where its list comes from. `Arrives` does.
