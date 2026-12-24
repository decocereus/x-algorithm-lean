# The calls of the stages in compiled Rust

[checks/RankSites.py](../checks/RankSites.py). The theorems are described in [RankSites.md](RankSites.md).

**Status: written, not run.** Neither rustc nor Lean has seen this check. Until it passes in CI, nothing below is a result.

It runs X's `rank` with rustc and writes down which stage is entered, in the order of time. Then it compares this with `runLog` of `RankSitesProof/Log.lean` on the same requests. [RankReplyPath](RankReplyPath.md) compares only what `rank` returns. The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`.

It is a comparison on samples. It proves nothing, supports no claim in the inventory, and discharges no target. `ranker-1` stays open.

## How to run it

```
python3 -B checks/RankSites.py UPSTREAM_ROOT --rust-only     # rustc only
python3 -B checks/RankSites.py UPSTREAM_ROOT --built DIR     # DIR has the compiled modules of this repository
python3 -B checks/RankSites.py UPSTREAM_ROOT                 # compiles everything that RankSites needs
```

With `--built` only `RankSites` and `RankSitesProof` are compiled again. The other modules are used as they are in `DIR`. The check does not test that they belong to the sources in the repository.

`--rust-only` compares the Rust builds with each other and with an order written by hand. It says nothing about Lean, and its last lines say so.

## What is written down

The first statement of each stage writes an entry. It stands in the stage and not in `rank`, so `mod.rs` stays as it is upstream, except for the edits below and the test functions that the harness of RankReplyPath adds at its end.

| Stage | Entry has |
| --- | --- |
| `value_model::compute` | whether the value model is wanted |
| `negativity_demotion::apply`, `content_dedup::apply`, `critic::apply` | the scores of all posts that it gets |
| `dpp_model::rank_with_memo` | the same. The function itself is a stand-in |

Each entry also says whether it was made in the blocking task. Entries are kept only during one call of `rank`. The harness calls the value model outside of it too, and these calls are not kept.

## What is compared

1. **With and without the statements.** Each text is compiled twice, and both builds must give the same rows, errors and panics. Without the statements there must be no entry.
2. **With an order written by hand.** `expected` in the check derives the stages from the inputs of a request. This is for rustc only.
3. **With Lean.** The result and all entries must be equal, in the same order, with the same place and the same bits in the scores.

Lean does not get the result, the entries, or anything from `expected`. It does get two things from rustc, as in RankReplyPath, because the parsed text does not contain them: what the bodies of negativity demotion, content dedup and the critic make of many lists of scores, and what debias prepares. The tables have the stages in every order, for requests with and without the value model. If the evaluator asks for a list that is not in them, the check fails.

## Requests

128 made-up requests, the same for each of the four texts.

| Group | Requests |
| --- | ---: |
| Every combination of: DPP or not, value model on or off by its parameter, each of the three switches on or off, 5 or 14 posts | 64 |
| What decides the path on a server with DPP: `DppEnabled`, a topic request, `TopicDppEnabled` | 12 |
| A server without a config | 8 |
| 0, 1 and 32 posts | 6 |
| DPP panics, the task is dropped, or both. On a server without DPP this must change nothing | 12 |
| The age of the account does not fit into an `i64`, so **the pinned value model panics** | 6 |
| The check makes one of the five stages panic when it is entered | 20 |

The requests of the last group are not in comparison 1, because the build without the statements cannot make them panic. A stage that is switched off must be entered, and the next entry must have the same scores.

## Edits

They are read from the Lean files. The runner stops if the Rust that was compiled is not the text of the theorem, character by character.

| Text | What must hold |
| --- | --- |
| `plainSwapped`, `dppSwapped` | The order changes on that path only. On the other path traces and results stay |
| `again`: a second `value_model::compute`, its value thrown away | **All results stay the same, and the trace has one entry more**, on the path without DPP. At least one such request has rows, and the check prints it |

## Stand-ins

They are those of [`checks/RankReplyPath.py`](../checks/RankReplyPath.py), except for the entries.

- **DPP** is a stand-in. That it is entered after the critic is about the call in `rank`. It says nothing about the DPP model.
- **tokio.** `spawn_blocking` runs the closure at once on the same thread, and turns a panic into an error. A dropped task never starts. What a real runtime does with a task that has started is not covered, and neither is anything that runs at the same time.
- Feature switches, messages, payload bytes, the debias model, semantic IDs, logs, metrics and the random draw.

## Limits

- Only calls of the five stages are compared. `runLog` also has `resolve_params`, `dpp_enabled`, `served_pre_dpp_scores`, `ranked_candidates` and the preparation of DPP. The check leaves these out.
- Of the arguments, only those in the table above are compared. The request, the parameters, the author rules, the debias models and the settings of DPP are not.
- An entry says that a function was entered. It does not say that it finished, or what it calls inside.
- The four copies of `rank` run in one program without optimisation, with overflow checks on. Whether the build of X has them on is not known. Without them the pinned value model would not panic there.
- That `again` changes no result rests on the stand-ins for the metrics and the random draw. A second call takes time, and could write metrics twice.
- A panic that the check makes stands for no known fault in X's code.
- `sites`, the list of calls in the text, is not run here. The theorem `run_order` connects it with `runLog`.
- Agreement here is evidence that `log` follows Rust on these requests. It is not a proof that it does so on others.
