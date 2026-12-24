# A request that Phoenix and the ranker score, in one run

[PhoenixSelection](PhoenixSelection.md) is about one finished run of the parsed `execute_stages`, from the hydrated posts to the response. In its two made-up requests all five scorers are off, and the posts come with scores. So they leave a question open: can its conditions hold while something is scored? `ActivePhoenix.lean` answers it with one small request to [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ActivePhoenix.py --text /path/to/x-algorithm   # needs neither Lean nor Rust
python3 -B checks/ActivePhoenix.py /path/to/x-algorithm          # needs rustc too
```

**Status: the proofs and the check pass. No person has reviewed the work.** Run [51482257809](https://github.com/decocereus/x-algorithm-lean/actions/runs/51482257809) on Linux checked commit `8ee01dff` with Lean 4.37.1 and Rust 1.97.1 on 24 December 2026. After it only this note and the `gaps` of the claims changed. The claims are at `model` and close no obligation. Agents have reviewed the work.

| Part | Result |
| --- | --- |
| `ActivePhoenix.lean` and the five files of `ActivePhoenixProof` | Compiled, audited for axioms and replayed by the kernel, with everything they import. No axioms besides `propext`, `Classical.choice` and `Quot.sound`. The 9 public theorems are in 3 claims |
| Texts, the copy in Python, 32 altered files, 13 altered pipelines | Passed |
| The six requests in three compiled Rust programs, joined by Python | Passed. The reports are those of the theorems, and Phoenix and the ranker were asked as `services_asked` says |
| Six edits of the Rust | Passed. Each gives another report for the request that the check names |

The kernel job ran from 01:25 to 02:00 UTC and covered 225 modules and 33 claim files: this file, [PhoenixSelection](PhoenixSelection.md) and their imports. It is not a run of the whole repository. It did not read upstream (`--no-source`), so it gives no coverage result.

In [the run before](https://github.com/decocereus/x-algorithm-lean/actions/runs/51476517819), on commit `015bd385`, the two `Met` files did not compile, because a step in `picks` was left over after the goal was closed. The step was removed. No statement changed.

## The request

**This example uses a combination of switches that a single published query cannot supply.** The [early video filter](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/video_filter.rs#L7-L10) and the [later ancestor video filter](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/filters/ancestor_video_filter.rs#L7-L10) both read `query.exclude_videos`. The [example](../ActivePhoenixProof/Cases.lean#L98-L104) forces the early filter on and [leaves the later filter off](../ActivePhoenixProof/Asked.lean#L15-L19). It demonstrates how the scoring and conversation rules interact under those inputs. Whether a real request can produce the same outcome is a separate question.

Seven posts arrive, and none has a score. `PhoenixScorer` and `VMRanker` are on, because their parsed `enable` says yes to this query (`scorers_are_on`).

| Post | What it is | Phoenix predicts | Row of the ranker | What happens |
| --- | --- | --- | --- | --- |
| 2 | Repost of 900 | 0.125, for 900 | 0.5 | Second in the response |
| 1 | A post | 0.25 | none, which is artificial | Gets its local score, 0.25. The conversation filter removes it, because 3 has a better score |
| 30 | Another repost of 900 | | | Removed before the scorers |
| 1 | The same post again | | | Removed before the scorers |
| 5 | Repost from outside the network | | | Removed before the scorers |
| 3 | Reply to 1 | 0.0625 | 0.875 | **First in the response** |
| 4 | From outside the network | 0.5 | 0.75 | Second by score. The visibility filter removes it |

`scored_in_one_run` has the calls to both scorers and to the selector, with the posts that each got, and the response. All of it comes from one evaluation of `executeStages`: the calls from its history, and the response from its value.

1. `PhoenixScorer` gets 2, 1, 3, 4 without predictions.
2. `VMRanker` gets the same posts with predictions.
3. The selector gets them with scores.
4. **The response is 3, 2.**

`conditions_hold` and `this_request` say that this is a run that `request_to_response` is about. The posts of its conclusion are those that the run returned. The two theorems state that conclusion and do not list the conditions. That each of them holds is in the proof (`Met.lean`).

## One input changed

`one_input_changed` runs the whole pipeline again with one other input, and in the last row with both scorers switched off. The posts stay the same.

| Change | Response |
| --- | --- |
| None | 3, 2 |
| Phoenix predicts 0.9375 for 1 instead of 0.25 | 1, 2 |
| The ranker gives 3 the score 0.125 instead of 0.875 | 2, 1 |
| The ranker does not answer, and the local scores count | 1, 2 |
| `EnableRanking` is off, and no post has a score | 2, 1 |
| No scorer is on | 2, 1 |

**The unchanged request alone does not test the sort.** With the lowest score first, its response would be 3, 2 as well, and the same posts would be removed, because the conversation filter puts 3 where 1 was. The second and third request do show that the highest score comes first. Likewise the unchanged response has the same ids if Phoenix is left out. The predictions show in the calls, and in the ids of the second and fourth request.

## What is given, and what is computed

Given, and made up:

- **The posts**, with what the hydrators write to them.
- **What Phoenix predicts** and **the rows of the ranker**. The scores that 3, 4 and 2 end with are these rows. A real ranker computes them, and nothing here does.
- **That the ranker's reply has no row for 1.** This is artificial. The published `ranked_candidates` in `vm-ranker/scoring/mod.rs` gives a row for each post that it gets, with that post's own id. `VMRanker` has a branch for a missing row, and the example uses it to let a local score reach the response.
- **The value model.** The stand-in gives a post the `video_open_score` that `PhoenixScorer` wrote, so a local score is the prediction again. Upstream's is a weighted sum of many predictions.
- **The verdict of the visibility service**, `Drop` for 4 and nothing for the others, and a model of the hydrator that writes it. The filter is parsed, but which post it removes follows from the verdict.
- **The answers of 19 of the 22 early filters**, and that all 22 are on. These 19 remove nothing here, because the answers say so.
- One source that returns the seven posts. No early hydrator is on.
- **The switches.** The ones that the check lists have the published values, except `EnableViewerColdStart`: it is published as on, and is off here, because its sort does not run in the kernel. So no score has a cold-start lift. The decider that switches Phoenix off is not set.

Computed by the parsed texts, in the one run:

- That `PhoenixScorer` and `VMRanker` are on and the three other scorers are off.
- Which prediction and which row each post gets. A repost gets the prediction of its original and the row of its own id. 1 gets the local score.
- What is written to each post, and that `VMRanker` sees what `PhoenixScorer` wrote.
- What `DropDuplicatesFilter`, `OONRetweetReplyFilter` and `RetweetDeduplicationFilter` remove before the scorers.
- The order by score, and what the late filters remove. The conversation filter compares the scores.
- The response.

`conditions_hold` assumes that the run gave a report and that there are fewer than 999 posts, for which the loops of the example have room.

No condition of `request_to_response` turned out to need scorers that are off.

## What is not claimed

- That a request on X looks like this, or what the real services answer.
- Anything about the immersive scorer, page decoding or the exploration. They are off. [FiveScorers](FiveScorers.md) has examples with them.
- **That the history of the whole run has the requests to the services.** The model drops them when it runs a scorer inside `execute_stages`. `services_asked` therefore runs the scorer stage alone, once more for each of three requests: the unchanged one, `EnableRanking` off, and no scorer on. These are other evaluations, and their four posts are picked by places that are written down in `Asked.lean`. In each the posts that come out are those that the selector got in the whole run. Who was asked is known from these evaluations only, and with what arguments is not stated.
- A comparison of `execute_stages` as a whole with compiled Rust. There is none, see step 5.
- The interpretation of Rust is written by hand, as in the parts that this uses. Comparisons on samples are not a proof about Rust.

## What the check does

1. It runs the text comparisons of the parts whose texts the run uses. It compares the order of the five scorers with the constructor, and 14 switches with `param.rs`.
2. It reads the requests, the six reports and the statements from the Lean files. No post may have a score, and the theorems may assume nothing else than what is written in the check.
3. A small copy of the pipeline in Python must give the six reports: the calls, the posts with their numbers, the response and the removed posts.
4. 32 altered copies must be refused, each for its own reason. 13 altered pipelines must give other reports, and other ids for exactly the requests that are written down.
5. **Compiled Rust**, in three programs that are built by the checks of [EarlySelection](EarlySelection.md), [FiveScorers](FiveScorers.md) and [LateSelection](LateSelection.md) from upstream's files. The list that one program gives is the input of the next. All six reports must be those of the theorems, and six edits of the Rust must each give another report for a request that is named in the check.

Step 5 has limits. Python joins the three programs, so `execute_stages` does not run in Rust. Four early filters run there, the three above and `AuthorSocialgraphFilter`, which removes nothing. The services, the value model and `EnableViewerColdStart` are as in Lean. The selector runs in two of the programs, and both must agree.

The check reads the Lean files as text. It cannot tell whether a proof is right.

## Files

| File | Content |
| --- | --- |
| `ActivePhoenix.lean` | The statements |
| `ActivePhoenixProof/Cases.lean` | The six requests, their components, and what is shown of a run |
| `ActivePhoenixProof/Run.lean`, `Controls.lean` | The six runs, for the kernel |
| `ActivePhoenixProof/Asked.lean` | Which scorers are on, and which services they ask |
| `ActivePhoenixProof/Met.lean` | That the conditions hold. The steps follow `PhoenixSelectionProof/Met.lean` |

No upstream text is copied here. The texts are in the files of the parts, with their attribution.
