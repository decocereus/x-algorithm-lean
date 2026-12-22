# Verification status

**The whole algorithm is not verified.** The pinned release has 2,457 files. A small number of its functions have some evidence. Most have none. `VerifyAll.py` prints the current counts.

Everything here targets [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122).

## Run it

```sh
python3 -B VerifyAll.py                     # downloads the pinned source
python3 -B VerifyAll.py --source DIR        # offline, with an unpacked copy
python3 -B VerifyAll.py --no-source         # Lean checks only
```

It needs Python 3.12 or later, `rustc` and the Lean version in `lean-toolchain`. `--json FILE` saves the full report. `--require-complete` also fails while any obligation is open, so it fails today. `check.py` still works on its own.

One run does this on a temporary copy of the repository:

1. Computes the Git tree ID of the source and compares it with the pinned commit. This covers every path, byte and file mode. It repeats after the checks.
2. Rebuilds the file list, pipeline wiring and control-flow anchors from source and compares them with `Inventory/`.
3. Finds every `.lean` file, including subfolders, and compiles it with warnings as errors.
4. Replays each compiled module through the kernel with `leanchecker`.
5. Reads axioms from each compiled module. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. `sorry`, `native_decide`, declared axioms, replaced compiled code and theorems that state only `True` fail.
6. Runs `check.py` and every `checks/*.py`, and records which upstream files each one opens.
7. Checks each coverage claim against all of the above, and each closed proof target against [its review](#close-a-target).

New modules and checks are found without registration. A broken module fails the run and its dependents. The others are still checked.

## Kinds of evidence

| Level | What it means | What it does not mean |
| --- | --- | --- |
| none | No claim names this code. A related theorem may exist. | |
| model | A theorem holds for a definition someone wrote by reading the source. | That the definition matches the source. |
| differential | The source routine and the Lean model also agreed on finite inputs in this run. | Agreement on other inputs. |
| source | A theorem's statement depends on a syntax tree that the kernel parsed from the exact source text. | Whether the Lean interpreter correctly implements the source language and libraries. See the [Rust audit](notes/SemanticsAudit.md) and [Python and Scala evidence review](notes/SourceEvidence.md). |

Evidence belongs to a named function, type or constant. No file is ever reported as verified. The report also counts the files with no evidence.

The checker can confirm that a theorem exists, that a check opened a file and that a statement reaches embedded source. It **cannot** judge whether a theorem says something useful or whether `gaps` is complete. That needs a reader.

## What runs, in order

[`Inventory/pipelines.json`](Inventory/pipelines.json) lists each component of all six Home Mixer pipelines with its order, enable condition and state at published defaults. [`Inventory/flow.json`](Inventory/flow.json) covers the steps between services. Both are checked against source. An anchor check confirms that calls appear in that textual order. It is not a proof about control flow.

1. **Request.** Home Mixer rejects viewer 0, fetches viewer data and evaluates feature switches. If the viewer turned recommendations off, the request becomes in-network only.
2. **Feed pipeline.** `ForYouCandidatePipeline` fetches posts, ads, Who to Follow, prompts and other modules. Its post source runs `PhoenixCandidatePipeline`.
3. **Retrieval.** Up to ten sources run at once. Results join in list order. None is always on. Four are off by default and the other six depend on the request, including the choice between cached posts and fresh retrieval.
4. **Filtering.** 22 filters run in sequence. Thirteen are on by default, three depend on the request and six are off. The six are zero-like codivert, both sensitive-content filters, the new-user engagement floor and both holdouts.
5. **Scoring.** Phoenix predicts. Home Mixer computes local value-model scores and sends them to VMRanker with the predictions. VMRanker can recompute the value model, then apply user debias, negativity demotion, content dedup, critic and DPP. Which of these run depends first on how its server was started. See [Ranker startup](#ranker-startup). If the call fails, Home Mixer keeps its local scores.
6. **Selection.** The top 50 by score, plus optional carousel extras.
7. **Visibility.** In-network posts use `TimelineHome` rules. Others use the longer `TimelineHomeRecommendations` list. This runs after selection, so a dropped post is not replaced from below the cut.
8. **Final cut.** Conversation dedup, then 35 posts.
9. **Blending.** Ads, prompts, Who to Follow, carousel, pushed posts, frames and surveys are placed in that order. Later insertions shift earlier ones. Jetfuel frames are off by default.

The published defaults are not necessarily what X runs.

Each component has one of three states in `pipelines.json`:

| State | Meaning | Components |
| --- | --- | --- |
| on | `enable` returns true at the defaults, whatever the request holds. | 62 |
| off | `enable` returns false at the defaults, whatever the request holds. | 41 |
| request | The defaults do not decide it. `when` gives the condition that is left. | 56 |

The counts cover 159 distinct components. `request` is the cautious answer. Besides request fields, `when` can name hydrated data, a decider, the production check or random sampling. The generator does not know which of these can occur together.

[`Activation.lean`](Activation.lean) proves the state of 155 components from the exact upstream text of their `enable` methods. The other four serve Jetfuel frames. They are off if the frame catalog returns nothing, which [`checks/Activation.py`](checks/Activation.py) tests with compiled source. The Lean reading of Rust and the generator's name resolution are not proved.

### Ranker startup

A feature-switch default does not turn a ranker stage on by itself. The server must also start with the flags that load what the stage needs, and [those flags](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/args.rs#L15-L16) are off or empty in the release: `--dpp-enabled` is false, `--config-sync-enabled` is false and `--user-debias-artifact-path` has no value. The launch command X uses is not published, so which stages run in production is unknown.

Ranker parameters exist only with config sync. Without it [`main` makes no ranking config](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/main.rs#L87-L115) and [`resolve_params`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L143-L150) returns nothing.

| Stage | Startup needs | Then the switches decide | With no flags |
| --- | --- | --- | --- |
| Value model in the ranker | `--config-sync-enabled` | Home Mixer [always asks for it](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/vm_ranker_request.rs#L89) | [falls back](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/value_model.rs#L250) to the scores in the request |
| User debias | `--config-sync-enabled` and `--user-debias-artifact-path` | [`UserDebiasEnabled`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L370), default true. The [artifact must load and be fresh](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/debias.rs#L99-L106), and scores must not come from the cache | skipped |
| Content dedup | `--config-sync-enabled` | [`ContentDedupEnabled`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L358), default true | [skipped](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/content_dedup.rs#L15) |
| Negativity demotion | `--config-sync-enabled` | [`NegativityDemotionEnabled`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L418), default false | skipped |
| Critic | `--config-sync-enabled` | [`CriticWeight`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L460), default 0, which skips it | [skipped](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/critic.rs#L11) |
| DPP | [`--dpp-enabled`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/main.rs#L32) and the embedding store | With config: [`DppEnabled`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/params.rs#L314), default true, and for topic requests `TopicDppEnabled`, default false. Without config: [always on](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L127-L129) | not run |

- **No flags.** The ranker [returns the scores it was sent](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L157-L163). The order comes from [Home Mixer's local value model](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/scorers/vm_ranker.rs#L140) and author cold start, not from any ranker stage.
- **DPP without config sync.** DPP reorders those local scores with the startup values, theta 0.5 and rank limit 100, unless the request overrides them. The feature-switch defaults of 0.65 and 150 are not read.
- **Config sync on.** The ranker loads switch files from a repository that is not in the release. The defaults in `params.rs` apply only where those files, their rules and any overrides leave a value alone.

So a theorem about ranker value-model scores, debias, dedup or DPP describes a served feed only if the matching flags were set. The value-model arithmetic itself also runs in Home Mixer, in the shared `xai-value-model` crate.

## What is left

[`Inventory/areas.json`](Inventory/areas.json) lists 35 areas. It assigns every file to one of 34 and reserves the last category for end-to-end guarantees across components. The largest gaps include the following.

- **Composition.** [RequestFlow](notes/RequestFlow.md) models request handling through the response. [FeedComposition](notes/FeedComposition.md) proves the For You blender contract for that model. Equivalence to the complete published implementation remains open.
- **Source meaning.** Rust, Scala and Python need a reviewed or proved semantics. Matching finite tests is not equivalence.
- **Numbers.** Many theorems use exact rationals. The services use `f64` and `f32`.
- **Execution.** Timeouts, partial failures, concurrency and hash-map order.
- **Request path.** Thunder, retrieval, model serving, hydration, visibility rules, DPP and blending need full proofs.
- **Labels and indexes.** SimClusters, Phoenix corpus admission, Grox, Botmaker, account scores and enforcement decide what the request path sees.
- **Training.** Losses, optimisers, data loading and checkpoints.

Some things cannot be proved from this release. It omits model weights, production data, deployed switch values, the Grox prompts, some Botmaker rules and remote service code. Each must be an explicit assumption. Prediction quality and convergence are empirical questions.

## Add evidence

A module gets no coverage until `Inventory/claims/<Module>.json` exists. `Bridge/Filters.lean` uses `Bridge.Filters.json`. Each entry looks like this:

```json
{
 "id": "fair-share",
 "level": "differential",
 "theorems": ["ForYou.allocation_fits"],
 "sources": {"home-mixer/filters/fair_share_ranking_filter.rs": ["fair_share_counts"]},
 "says": "What the theorems establish.",
 "gaps": "What the model leaves out.",
 "check": "check.py"
}
```

Every `differential` claim and every Python or Scala `source` claim must name a `check`. It must pass and read every cited upstream file. See the [source evidence rules and limitations](notes/SourceEvidence.md).

### Close a target

A `source` claim may add `"discharges": ["filters-1"]` once an independent review confirms that the theorem covers the entire obligation. Lower levels cannot close one. That line closes nothing by itself. [`Inventory/reviewed.json`](Inventory/reviewed.json) must hold the review:

| Field | What it fixes |
| --- | --- |
| `target` | The exact text in `Inventory/areas.json`. If either changes, the review no longer applies. |
| `module`, `claim` | The one claim that may close the target. |
| `check` | The comparison that the claim must name. It has to pass. |
| `theorems` | The theorems that the review rests on. The claim may name more. |
| `sources` | The main functions that the target is about. The claim may name more. |
| `note` | Why these theorems cover the target, and what was a judgement. |

If anything is missing or different, the target stays open and the run fails. It also fails if a reviewed target is not closed, so to reopen one, remove the review and the `discharges` line together. Add a review only after someone other than the author of the proof has read the statements and their definitions against the source.

**The run compares names and text, not meaning.** A reader still has to judge:

- Whether the theorems say what the target says. An entry in `reviewed.json` records that judgement and does not prove it. The file cannot show who reviewed, or that they were independent.
- A theorem that keeps its name but gets a weaker statement, or a changed definition below it. No review is reopened by that. Any change to a required theorem or to what it uses needs a new look.
- An edit that changes the claim and `reviewed.json` together. Read every diff of `reviewed.json` as a new review.
- The assumptions in the `gaps` of the claim, such as the Lean meaning of Rust.

To move to another commit, change `COMMIT` and `TREE` in `Inventory/inventory.py`, run `python3 -B VerifyAll.py --write-inventory`, and review the whole diff.
