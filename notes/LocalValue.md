# The home mixer's own scores against the ranker's

Home Mixer scores every post itself before it asks the ranker. If the call fails, or the ranker runs without its parameters, those local scores stay. `LocalValue.lean` compares them with the ranker's value-model stage when both use **one parameter table**. It follows the published text of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/LocalValue.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use only Lean's three standard axioms.

**Status: reviewed once by another agent, and `home-scoring-1` stays open.** The difference is characterised for the published settings, not for all of them. The reasons are under [Why the target is open](#why-the-target-is-open). Two claims are at `source`: the local scorer, and the ranker without parameters. The request, the ranker's stage and the comparison are at `differential`.

**Read this first.** In the release the ranker starts without parameters. It then returns the scores it was sent, and the two sides agree. The differences below appear only if the ranker runs with `--config-sync-enabled`. X's launch command is not published, and neither is the config that the ranker would then load.

## The answer

**The two are not equal.** Both call the same crate, `xai-value-model`, with mostly the same weights. The local scorer leaves out six things that the ranker does.

| Only in the ranker | Release default | What it means for a post |
| --- | --- | --- |
| Network factor | 0.75, or 0.5 on a topic request | A post from an account the viewer does not follow, or a reply or repost, loses a quarter of its score, or half on a topic request |
| Author factor | 0.5, floor 0.25 | The second post of an author counts 0.625, the third 0.4375, never below 0.25 |
| Watch time of a video | 0.005 per second, times P(open) | A predicted minute at P(open) 0.5 adds 0.15 |
| Time on the profile | 0.01 per second, times P(profile click) | A predicted minute at P(click) 0.2 adds 0.12 |
| Session time after the post, and new-to-you posts out of network | 0.000225 per second, and 0.02 | 200 predicted seconds more than another post add 0.045 |
| Marks for heads that do not count | on, if a mark is sent | A marked post loses its reply, share or click predictions |

For scale, a predicted like of 0.50 instead of 0.45 is worth 0.0354. The mean watch time of the viewer (weight 0), author bonuses (0) and user debias are also in the ranker alone.

Two gates are only in the home mixer. For a viewer with 10,000 followers or more it drops the quality-view prediction of videos. It can also check the length of a quoted video. At the published values neither matters: both weights are 0.

So for posts that are scored in this request, a fallback means that **out-of-network posts are not discounted, repeated authors are not pushed down, and predicted watch time is not counted**. That is a statement about these texts, not about how often X falls back.

**Cached posts are different.** In additive mode the local scorer reuses a cached weighted score. That number was stored by an earlier request, and it is the ranker's own if the ranker answered with one. It can then include predicted watch time, even after a fallback. With `MultiplierPreOffset` off, as published, the two factors are not in it. No theorem here says where a cached score comes from.

## Three numbers

| Number | What it is | Equal on both sides? |
| --- | --- | --- |
| Raw sum | Predictions times weights | They differ by `gap`, which is written out (`raw_difference`) |
| Weighted score | The raw sum after `offset_score`, or a cached number | If the gap is 0 (`weighted_order`). In additive mode also if it is cached, bit for bit (`same_weighted`). At the release defaults also for a post without a predicted video time, profile visit or session time, without a new-to-you prediction out of network, and without a mark that clears something (`fresh_same`) |
| Final score | After author cold start, and in the ranker after both factors | If the weighted scores are the same: local final × author factor × network factor (`answer_or_error`) |

- **Multiplicative mode.** The gap is added to the engagement sum. The skip factor and the time factor are equal (`multiplicative_difference`). Cached scores are not used, on either side.
- **When nothing differs.** Equal weighted scores, no repeated author, and only original posts of followed authors (`same_final`). `no_difference` is such a pool on `f64`.
- **How much the two factors can do.** At the release defaults a post with at least 16/3 of the local score of another is not overtaken, and it stays strictly ahead if its score is positive (`published_lead`). This needs exact numbers, cached weighted scores, additive mode and a request that is not about a topic. A lead of 5.3 is not enough: see the ninth row below. For `f64` nothing is claimed, because the author factor can round to its floor.

## Orders that differ

`orders_change` runs the whole scorer stage of the home mixer twice on one request: once with an error of the ranker, once with the answer that the parsed ranker computes. Exact numbers, from `numbers`:

| Pool | Local final | Ranker final |
| --- | --- | --- |
| Like 0.50 out of network, like 0.45 from a followed author | **0.355**, 0.3196 | 0.26625, **0.3196** |
| One author with 0.50 and 0.45, another with 0.40. Second and third post | **0.3196**, 0.2842 | 0.19975, **0.2842** |
| Like 0.50, against like 0.45 with a minute of video at P(open) 0.5 | **0.355**, 0.3196 | 0.355, **0.4696** |
| Like 0.50, against like 0.45 with a minute on the profile at P(click) 0.2 | **0.355**, 0.3196 | 0.355, **0.4396** |
| Like 0.40 and reply 0.05 with a reply mark, against like 0.45 | **0.5342**, 0.3196 | 0.2842, **0.3196** |
| Cached 3.5 out of network, cached 3.3 followed | **3.5**, 3.3 | 2.625, **3.3** |
| Like 0.50 and no session time after it, against like 0.45 and 200 seconds | **0.355**, 0.3196 | 0.3325, **0.3421** |
| On a topic request: like 0.50 out of network, like 0.30 followed | **0.355**, 0.2134 | 0.1775, **0.2134** |
| Cached 5.3 out of network, the eleventh post of its author, against cached 1.0 | **5.3**, 1.0 | 0.9967, **1.0** |
| Like 0.50 twice, by one author | 0.355, 0.355 | **0.355**, 0.221875 |

**What is real here and what is not.** The weights and factors are the defaults in the release. The predictions and the cached scores are made up. Every number is what compiled Rust gives for those inputs with the defaults. The rows show that the order can change, not how often it does.

- In rows 1, 2, 6, 8, 9 and 10 the weighted scores are equal and only the factors differ. In the others the weighted scores already differ.
- Rows 1 and 3 also turn in multiplicative mode.
- Without a topic, row 8 keeps its order.
- Row 10 is a tie. The ranker gives the author factor in order of score, and equal scores keep the order of the request. So the first of two equal posts stays whole. `orders_change` leaves this row out, because the local order of equal scores is decided later.
- The turns also hold in exact arithmetic, so none comes from rounding.

These are the scores of this one stage. Page decode and page exploration can change them later. Both are off by default.

## With and without config sync

The ranker has parameters only with `--config-sync-enabled`, which is off in the release.

- **Off.** The ranker has no value model and serves the scores it was sent (`config_off`). Every post ends with the scores that it has after an error. DPP, if the server was started with it, can still reorder them.
- **On.** The ranker computes its own stage, and the differences above apply with the values of that config. The defaults in `params.rs` only fill what the config leaves out. Equal parameters on both sides are the assumption of the target, not something the release shows.

## How the texts are linked

| Step | Text | Theorem |
| --- | --- | --- |
| Weights from one table | `weights_for`, `weights_from_params` | `weights_source` |
| Local inputs and score | `scoring_inputs`, `weighted_score`, both video gates | `local_source` |
| The same inside `VMRanker::score` | the two functions that `RankerOutcome.lean` leaves open | `weigh_source` |
| One row of the request, and what the ranker reads in it | `RequestShape::candidate`, `from_rank_candidate` | `request_source` |
| The ranker's stage on these rows | `compute`, `compute_value_scores`, both modes | `ranker_source` |
| The stage after an error or an answer | `Scorer::run`, `score`, `update_all` | `answer_or_error` |

It reuses `Scoring`, `ScoreComposition`, `MachineBridge`, `Bridge`, `ScoringInputs`, `ColdStartSelection` and `RankerOutcome` without changing them.

## What is assumed

- **The Rust meaning.** `Bridge.eval` and the evaluators of the reused modules are written by hand. They are compared with rustc on samples and not proved.
- **The request.** This comparison assumes the request rows correspond to the local candidate pool. [RankRequestPath](RankRequestPath.md) separately parses `RequestShape::from_query` and `build` and proves the correspondence on the client for requests that are sent. The message schema is unpublished. The payload bytes and the labels are inputs here.
- **The answer.** `answer_or_error` assumes that the reply contains the value model's scores unchanged. [RankReplyPath](RankReplyPath.md) parses `ranked_candidates` and checks when that assumption holds. In the compiled Rust comparison here, DPP is off and content dedup can still set a repeated post's score to zero.
- **One draw.** The author cold start depends on the time and on random numbers. `answer_or_error` runs the error and the answer from the same moment, so both have the same cold start.
- **Arithmetic.** `raw_difference`, `weighted_order`, `multiplicative_difference`, `same_final` and `published_lead` are about exact numbers. `same_weighted`, `fresh_same`, `answer_or_error`, `orders_change` and `config_off` hold for `f64`. `powf` is a parameter.
- **Conditions of `ranker_source`.** `MultiplierPreOffset` off and author diversity on, as published. No perturbation of the weights, no class factors, no debias, no NaN among the sorted scores, and fewer than 128 posts by one author. The last is a limit of the evaluator, and so is the first: it cannot run the pre-offset branch.
- **Ids.** `answer_or_error` and `config_off` need distinct ids. The pipeline's first filter removes repeats.

## Why the target is open

`home-scoring-1` asks whether the local fallback scores equal the ranker's value-model stage for equal parameters, or for the difference. These parts of the difference are missing:

1. **`MultiplierPreOffset` on, and author diversity off.** `ranker_source` needs the published settings. The evaluator cannot run the pre-offset branch.
2. **Class factors, a weight perturbation above 0, user debias and author bonuses.** They are only in the ranker, and `ranker_source` or the comparison leaves them out.
3. **The size of the difference on `f64`.** `gap` is exact arithmetic. On `f64` there are only conditions for no difference, and pools.
4. **Message encoding and transport.** [RankRoundTrip](RankRoundTrip.md) joins the [client](RankRequestPath.md) and [server](RankReplyPath.md) proofs. The server receives the message built by the client in the same run. The release omits the message schema, so the proof assumes encoding, transport and decoding preserve that message. The configured case also requires later stages, including content deduplication, to leave the scores unchanged.

Not part of the target, and not covered:

- **Content deduplication.** The [separate proof](RankContentDedup.md) covers this step after the value model. Its switch defaults to on when a configuration is loaded. The server starts without one by default. A post loses its score here only if it shares a key with an earlier post that kept its score. The pools above have no repeats.
- Negativity demotion and the critic, which are off by default, and DPP.
- The values that X uses.

## The review

A second agent read the statements and changed these things. The new theorems have had no second reader.

| Found | Changed |
| --- | --- |
| For posts without a cached score, the conditions of `same_weighted` could not hold at the release defaults, because they asked for weights of 0 | The conditions are now about each term of a post. `fresh_same` meets them |
| `answer_or_error` allowed a different cold start in each run | Both runs now start from the same moment (`Draw.lean`, `Rerun.lean`) |
| `published_lead` gave "not behind" where the note said "ahead" | It now also gives strictly ahead for a positive score. A pool with 5.3 shows that the bound is nearly sharp |
| The note called session time small | A pool shows that it can turn an order |
| The note said that a fallback never counts watch time | Not so for cached posts |
| The note did not say near the top that the release starts the ranker without parameters | It does now |
| Topic requests and ties had no example | Rows 8 and 10 |
| The note named content dedup without saying that it is on by default and changes scores | It does now, and the check compares all of `rank` |

## The check

1. Nine texts equal upstream byte for byte. The 37 parameters that both sides declare have equal types, keys and defaults. Config sync is off by default, and without it the ranker starts with no config.
2. The upstream files are compiled with stand-ins around them. 294 random tables and pools and the pools of `LocalValueProof/Witness.lean` give the same bits in Rust and Lean: both weight records, the inputs, the local scores, each row of the request, the ranker's stage in both modes, and what it serves with and without parameters.
3. Compiled `rank` returns the scores that it was sent if it has no config. With one it returns its value-model stage, with repeated posts at 0. With content dedup off it returns exactly the stage.
4. Compiled Rust turns the order of the pools as `orders_change` says, and gives every number in the table of orders above.
5. 17 edits, at least one for each text, change compiled Rust, and Lean follows each.

The stand-ins replace the messages, payload bytes, labels, topics, feature switches and metrics. The check says nothing about those.

## Files

| File | Content |
| --- | --- |
| `LocalValue.lean` | The statements |
| `LocalValueProof/Source.lean` | The nine texts |
| `LocalValueProof/Fuse.lean` | The shared scorer in both modes |
| `LocalValueProof/Local.lean` | Weights, gates, inputs and score of the home mixer |
| `LocalValueProof/Compare.lean`, `Final.lean` | The differences, without Rust |
| `LocalValueProof/Request.lean` | The row that is sent |
| `LocalValueProof/Draw.lean`, `Rerun.lean` | One cold start for the error and the answer |
| `LocalValueProof/Link.lean`, `Stage.lean` | The ranker, the error, the answer and config sync |
| `LocalValueProof/Witness.lean` | The pools |
