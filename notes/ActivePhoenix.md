# A request that Phoenix and the ranker score, in one run

[PhoenixSelection](PhoenixSelection.md) is about one finished run of the parsed `execute_stages`, from the hydrated posts to the response. In its two made-up requests all five scorers are off, and the posts come with scores. So they leave a question open: can its conditions hold while something is scored? `ActivePhoenix.lean` is to answer it with one small request to [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ActivePhoenix.py --text /path/to/x-algorithm   # needs neither Lean nor Rust
python3 -B checks/ActivePhoenix.py /path/to/x-algorithm          # needs rustc too
```

**Status: draft. No Lean file of this part has been compiled, and the Rust step of the check has not run.** What follows is what the theorems say, and not what the kernel has accepted. The `--text` part of the check passed on the pinned source. The claims are at `model` and close no obligation. No person has reviewed the work.

## The request

Seven posts arrive, and none has a score. `PhoenixScorer` and `VMRanker` are on, because their parsed `enable` says yes to this query (`scorers_are_on`).

| Post | What it is | Phoenix predicts | Row of the ranker | What happens |
| --- | --- | --- | --- | --- |
| 2 | Repost of 900 | 0.125, for 900 | 0.5 | Second in the response |
| 1 | A post | 0.25 | none | Gets its local score, 0.25. The conversation filter removes it, because 3 has a better score |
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

`conditions_hold` and `this_request` say that this is a run that `request_to_response` is about. Its conditions hold, and the posts of its conclusion are those that the run returned.

## One input changed

`one_input_changed` runs the whole pipeline again with one other input. The posts stay the same.

| Change | Response |
| --- | --- |
| None | 3, 2 |
| Phoenix predicts 0.9375 for 1 instead of 0.25 | 1, 2 |
| The ranker gives 3 the score 0.125 instead of 0.875 | 2, 1 |
| The ranker does not answer, and the local scores count | 1, 2 |
| `EnableRanking` is off, and no post has a score | 2, 1 |
| No scorer is on | 2, 1 |

One request does not show every step. With the lowest score first, the response to the unchanged request would be 3, 2 as well, because the conversation filter puts 3 where 1 was. The second and third request show the direction. Likewise the unchanged response has the same ids if Phoenix is left out. The predictions show in the calls, and in the ids of the second and fourth request.

## What is supplied

- **The posts**, with what the hydrators write to them.
- **What Phoenix predicts** and **the rows of the ranker**. The parsed scorers read these answers, match them to posts and write them.
- **The value model.** The stand-in gives a post the `video_open_score` that `PhoenixScorer` wrote. Upstream's is a weighted sum of many predictions.
- **The verdict of the visibility service**, and a model of the hydrator that writes it. The filter is parsed.
- **The answers of 19 of the 22 early filters**, and that all 22 are on. These 19 remove nothing here. `DropDuplicatesFilter`, `OONRetweetReplyFilter` and `RetweetDeduplicationFilter` run their parsed texts.
- One source that returns the seven posts. No early hydrator is on.
- **The switches.** The ones that the check lists have the published values, except `EnableViewerColdStart`: it is published as on, and is off here, because its sort does not run in the kernel. The decider that switches Phoenix off is not set.

No final score, order or decision of a filter is supplied. `conditions_hold` assumes that the run gave a report and that there are fewer than 999 posts, for which the loops of the example have room.

No condition of `request_to_response` turned out to need scorers that are off.

## What is not claimed

- That a request on X looks like this, or what the real services answer.
- Anything about the immersive scorer, page decoding or the exploration. They are off. [FiveScorers](FiveScorers.md) has examples with them.
- **That the history of the whole run has the requests to the services.** The model drops them when it runs a scorer inside `execute_stages`. `services_asked` therefore runs the scorer stage once more, on the four posts that are left. That is another evaluation. It gives the posts that the selector got in the whole run.
- A comparison of `execute_stages` as a whole with compiled Rust.
- The interpretation of Rust is written by hand, as in the parts that this uses. Comparisons on samples are not a proof about Rust.

## What the check does

1. It runs the text comparisons of the parts whose texts the run uses. It compares the order of the five scorers with the constructor, and 14 switches with `param.rs`.
2. It reads the requests, the six reports and the statements from the Lean files. No post may have a score, and the theorems may assume nothing else than what is written in the check.
3. A small copy of the pipeline in Python must give the six reports: the calls, the posts with their numbers, the response and the removed posts.
4. 32 altered copies must be refused, each for its own reason. 13 altered pipelines must give other reports, and other ids for exactly the requests that are written down.
5. **Compiled Rust**, in three programs that are built by the checks of [EarlySelection](EarlySelection.md), [FiveScorers](FiveScorers.md) and [LateSelection](LateSelection.md) from upstream's files. The list that one program gives is the input of the next. All six reports must be those of the theorems, and six edits of the Rust must give others.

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
