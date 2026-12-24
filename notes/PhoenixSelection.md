# From the hydrated posts to the Phoenix result, in one run

Two results stop in the middle of a request. [PartitionFilters](PartitionFilters.md) goes from the hydrated posts to the scorers and the selection. [LateSelection](LateSelection.md) goes from the scorers to the 35 posts of the result, but takes the list before the scorers as given, and some of its theorems need different ids. `PhoenixSelection.lean` says both about the same finished run of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/PhoenixSelection.py /path/to/x-algorithm   # needs neither Lean nor Rust
```

**Status: the proofs and the check pass. No person has reviewed the work.** Run [51482257809](https://github.com/decocereus/x-algorithm-lean/actions/runs/51482257809) on Linux checked commit `8ee01dff` with Lean 4.37.1 on 24 December 2026. After it only this note and the `gaps` of the claims changed. The claims are at `model` and close no obligation. Agents have reviewed the statements.

| Part | Result |
| --- | --- |
| `PhoenixSelection.lean` and the nine files of `PhoenixSelectionProof` | Compiled, audited for axioms and replayed by the kernel, with everything they import. No axioms besides `propext`, `Classical.choice` and `Quot.sound`. The 7 public theorems are in 3 claims |
| Source and Python | Passed. 46 altered copies are refused, and 10 altered pipelines give something else. This check runs neither Lean nor Rust |

The kernel job ran from 01:25 to 02:00 UTC and covered 225 modules and 33 claim files: this file, [ActivePhoenix](ActivePhoenix.md) and their imports. It is not a run of the whole repository. It did not read upstream (`--no-source`), so it gives no coverage result.

In [the run before](https://github.com/decocereus/x-algorithm-lean/actions/runs/51476517819), on commit `015bd385`, the two `Met` files did not compile, because a step in `picks` was left over after the goal was closed. The step was removed. No statement changed.

## The result

`request_to_response` has one run in it, `done`. From it come one query `q₂` and one list for each stage:

| List | What made it | What the theorem says of it |
| --- | --- | --- |
| `hydrated` | Sources and hydrators | Given: these are well-formed posts `ws₀`. Copies are allowed |
| `kept` | Those of the 22 filters that are on | These are posts `ws`, some of `ws₀` in their order, **with no id and no original twice**. They equal posts of `ws₀` in every field except `retrieval_sources`, which the two filters for copies merge |
| `scored` | The scorers that are on, of five | The same posts, `final`, with the scores of `Passed` |
| `sel` | `select` | `order` has the rivals, by score if none of their scores is NaN. The first 50 are selected, and perhaps copies for the video carousel |
| `post` | The late hydrators that are on | Given: these are posts `hs` with the declared fields. The ids, scores and places are those of `sel` |
| `gone` | Five filters | What `Rules.after` says |
| response | The cut to 35 | `R.result`, with all that `Answered` says |

`Answered` says of the posts of the response:

- **No refill.** There are 35, or all selected posts that the late filters did not remove.
- **No id, no original and no conversation is there twice.**
- Each has one of the first 50 places, and comes from a post of `ws₀` that the early filters kept.
- **A post with a later place does not come back**, and no other repost of its original does.
- An id or an original of which the early filters kept no post is not there. That of a removed copy can be: in `copies_stay_out` 30 is removed, and 2, which reposts the same post, is in the response. A post for the carousel only is not there, by its id. Its original is not mentioned.

`ws₀` may have copies. That ids are different is not an assumption at any place. The early stage proves it for `ws`, and it is carried through the scorers, the selection and the late filters.

## How the halves meet

1. **The names** (`Stack.lean`). The runner's questions to a filter are answered by type name, from three tables. The kernel reads the 22 and 5 names from the parsed constructor and finds 27 different ones. `VideoFilter`, `AncestorVideoFilter` and `VideoCarouselFilter` are three filters. So the late table can be inside or outside the other two, and `stack_late` says that the components are equal.
2. **One run** (`Request.lean`). `EarlySelectionProof.in_request` is applied to `done` once. The five scorers and `select` are inside it. `LateSelectionProof.in_request` is not applied to `done`, because it would bring a second query and a second list of kept posts, and nothing would say that they are the first ones. Its last part is stated for given lists instead (`Tail.lean`), and gets the lists of the same run.
3. **The posts** (`Places.lean`). The rest is about lists.

## Two made-up requests

The kernel runs the parsed `execute_stages` on both. All 22 early filters are on. `conditions_hold` says that every condition of the theorem holds for them.

- `fifty_one_posts`: 51 posts with 51 ids and 51 originals. The early filters keep all, `select` takes 50, and the visibility filter removes 19. **The response has 31 posts.** Post 51 is not in it.
- `copies_stay_out`: seven posts. 2 and 30 repost the same post, and 30 has the best score. 2 is earlier in memory, so 30 is removed before the scorers. The response has 1 and 2, and 33 places stay empty.

**Neither is an example of active scoring or of live reach.** All five scorers are off in both, by the switches in `Cases.lean`. No theorem here states that. The answers to the early filters are supplied, and the visibility service is simulated. So `conditions_hold` shows that the conditions can hold together with the scorers off. It does not show it for a request with a scorer on. [ActivePhoenix](ActivePhoenix.md) does, for made-up requests with Phoenix and the ranker on.

What is made up: the posts, their scores, and all answers. That the early filters are on is written down, and for 19 of them it is not what their `enable` says about this request. Their texts run in the reading of `PartitionFilterProof`, with written answers: only `AuthorSocialgraphFilter` removes posts, those of one author.

## What is assumed

- The run finished. One that panics, never ends or gets stuck in the interpreter is not covered.
- The hydrated posts have the encoding of `Whole` and the fields of `Typed`, and no attached ranking.
- After the late hydrators the posts have the fields that the late filters read, with their types. These hydrators write only what their texts write (`Published`).
- The switches are in the feature table with their types (`Replies`, `Fits`, `RankSetting`, `Asks`). `Fits` and `RankSetting` also have the laws of the numbers and the contracts of the sorts, and `Fits` has two bounds: fewer hydrated posts than the loops of the model have room for, and fewer than 2^64.
- Each `enable` gives one answer in a request, and that of the selector is true (`Conditioned`, `selects`). For the scorers, the late filters and three early ones it is the answer of the parsed text.
- `select_videos` returns posts and does nothing else (`Picks`).
- `Filter::run` around an early filter passes the result on, panics or never returns (`Wrap`).
- The interpretation of Rust is written by hand, as in the two halves. Comparisons on samples are not a proof about Rust.

## What is not claimed

- That all 22 early filters ran. One whose `enable` says no is skipped. The three that decide about copies and out-of-network posts are always on.
- **Which posts the 19 early filters keep.** Their answers are arbitrary. Their calls are not in the history.
- That a request on X reaches such a state, how often posts are removed, or what a reader's feed looks like. The server and the For You pipeline come after this response.
- Anything about the sources, the hydrators' values, the predictions or the visibility service.
- `retrieved_candidates` and `filtered_candidates` of the response. The posts that were removed are in `Steps`, and the statement does not say that the response has the same ones. `non_selected_candidates` is not in the response, so what the theorem writes for it has no content.
- **When the stages ran.** `Steps` says that each loop is a part of the calls `t` of this run and starts with the list of the stage before it. It does not say that these parts follow each other in `t`, or at which moment of the request the late hydrators wrote. The proof takes them from the one run, but the statement leaves it out.
- `conditions_hold` states what follows from the conditions and does not list them. That each of them holds is in its proof (`Met.lean`).
- The order of the response. With scores that are not NaN, `Selected` has the order of the places. `LateSelection` has more about it.
- A comparison of a whole request with compiled Rust. There is none.

## What the check does

1. It runs the text comparisons of `EarlySelection`, `PartitionFilters` and `LateSelection`. It compares the names in `Stack.lean` with both lists of the constructor, the 50 and the 35 with upstream, and the order of `execute_stages` with that of `Steps`.
2. It reads the statement of `request_to_response`. It must have one run, one set of components, and exactly the 16 assumptions that are written in the check.
3. A small copy of the pipeline in Python must give the lists of the two requests.
4. 46 altered copies must be refused, each for its own reason. Among them are a missing filter, a filter with the name of another one, 51 places, assumed different ids, a second run, a second list of kept posts and a dropped conclusion. 10 altered pipelines, for example one with a refill, must give other lists.

It reads the statement as text. It does not see an assumption that is hidden in a definition of another file, and it cannot tell whether a proof is right.

## Files

| File | Content |
| --- | --- |
| `PhoenixSelection.lean` | The statements |
| `PhoenixSelectionProof/Stack.lean` | The 27 names and the one set of components |
| `PhoenixSelectionProof/Tail.lean` | From the selection to the end, for given lists |
| `PhoenixSelectionProof/Places.lean` | `Answered` |
| `PhoenixSelectionProof/Request.lean` | `Steps`, and the theorem about one run |
| `PhoenixSelectionProof/Cases.lean`, `Met.lean` | The two requests, and that the conditions hold |
| `PhoenixSelectionProof/Copies.lean`, `Fifty.lean`, `Counts.lean` | What the kernel runs |

No upstream text is copied here. The texts are in the files of the halves, with their attribution.
