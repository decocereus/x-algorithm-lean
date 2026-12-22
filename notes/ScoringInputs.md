# From a ranker request to value-model scores

`MachineBridge.lean` starts where the value model already has its inputs. `ScoringInputs.lean` covers the step before it. It parses X's `vm-ranker/scoring/value_model.rs`, runs that text from the request, and joins the result to the parsed scorer, the rounding bound and `ForYou.value`. The source is xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ScoringInputs.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

For a request without a topic, author bonuses or an active debias, at the published parameters, the parsed Rust gives every post a finite `f64` score within 2⁻³⁶ of `ForYou.value` for that post. If all values are more than 2⁻³⁵ apart, the order is the same (`published_value`). The conditions below apply. `published_demo` is a request that meets all of them.

## The chain

| Step | Upstream code | Theorem | Result |
| --- | --- | --- | --- |
| Network weight | `scoring_context`, `class_factors`, `ClassFactors::new` | `context_run`, `class_factors_run` | `Scoring.scoringContext` |
| Account age | `snowflake_creation_ms` | `snowflake_run` | `Scoring.snowflakeMs` |
| One record for each post | `from_rank_candidate`, `PhoenixScores::from` | `candidate_run` | `Scoring.candInput` |
| Ineligible heads | `exclude_ineligible_heads` | `exclude_run` | `Scoring.excludeHeads` |
| All posts | `candidate_inputs` | `candidates_run` | in order, one for each post |
| Centred session time | `set_future_time_5m_centered_secs` | `centering_run` | `Scoring.setFutureCentered` |
| User video time | `set_user_video_continuation` | `user_video_run` | `Scoring.setUserVideoContinuation` |
| Author bonuses | `set_author_exploration_bonuses` | `bonuses_run` | `Scoring.setBonus` |
| The entry | `compute_or_fallback`, `compute` | `entry_run`, `entry_missing`, `compute_run` | the scorer gets those inputs |
| Same as the hand model | | `entry_model` | `Scoring.vmCompute` |
| Published `f64` | adds the parsed `weights_from_params` and `compute_value_scores` | `published_run` | bit for bit |
| Exact scores | | `published_near` | `ScoreBounds.lean` |
| The formal value | | `published_value` | `ForYou.value`, through `ScoreComposition.lean` |
| Scores served | `served_pre_dpp_scores` | `served_run` | the value-model scores, or those in the request |

The first eight rows and `entry_run` hold for any arithmetic that satisfies `MachineBridge`'s `Reads`, so for exact numbers and for `f64`.

## Two ways to read the text

`Bridge.parseItem` accepts 12 of the 21 embedded items. Its grammar lacks the `>>` in `snowflake_creation_ms`. It parses the other eight and then refuses them, because `Bridge.eval` could misread them: they loop over a `&mut` slice, call a local closure, call a function whose name a local hides, or write through a map entry. Those nine go through `ScoringInputs.readItem`. It has the same lexer, grammar and trees without that filter, because `Bridge.eval` does not run them, and reads `(a >> b)` on two names as `(a.shr(b))`. The kernel runs both readers.

So the claims have two levels. `candidate_run`, `exclude_run`, `compute_run` and `served_run` rest on the first group only and are `source`. The others are `differential`, even though their statements also reach the exact text.

All items here run on a separate evaluator, `ScoringInputProof/Semantics.lean`. It has no references. A `&mut` argument is copied in and copied out. An unknown name, an untyped literal pair, a type annotation on `let`, or a lazy closure with an effect gives no answer. So does an overflow. A theorem that states a result rules all of these out. The scorer and the weights still run on `Bridge.eval`, through `machine`.

## The boundaries

**Cold start and author diversity.** They are part of the scorer. Here they come from the parsed `compute_value_scores` of `MachineBridge.lean`, with its limits: fewer than 128 posts by one author, lift ranks below 2³², and no NaN among the scores it sorts (`Scorable`).

**Author bonuses.** `AuthorRulesEvaluator::get` is any function from author to number. That the hash map only saves lookups is proved. `published_value` needs bonuses of zero, which is the declared default. `published_near` can use `ScoreBounds.bonusCert`, for bonuses up to 1.

**Cached scores.** If every post has one and no top heads are requested, `compute_or_fallback` returns before debias. If top heads are requested, debias runs but the raw scores are still returned. Both follow from the parsed text.

**Debias.** `debias::recenter` is not parsed. `entry_run` and `published_run` allow any list it could return, and say what happens to that list. `entry_model` assumes that it returns `Scoring.recenter`. `published_near` and `published_value` need it to return nothing, or every post to have a cached score. `UserDebiasEnabled` is true by default, so this is a real restriction. Debias also needs a loaded, fresh artifact, and the release starts without one. See [Ranker startup](../VERIFICATION.md#ranker-startup).

**No parameters.** Without config sync there are none. Then `compute` returns nothing (`entry_missing`) and the request's own scores are served.

**Top heads.** `top_heads` is a hypothesis: some function that returns a list for each post. It does not affect scores.

## Other assumptions

- **Rust's meaning.** The evaluators are compared with rustc on samples. They are not proved against it.
- **Generated messages.** `RankRequest`, `RankCandidate`, `ViewerContext` and `CandidatePayload` are not in the release. Their fields here are the ones that the parsed functions read. `CandidatePayload::decode` is any result or an error.
- **Parameters.** `Params::get` reads a table. How feature switches fill it is not covered. The published theorems use the declared defaults.
- **Clock.** Without a viewer in the request, the time is an input. The time used must be from 1970 on and fit in `i64`. A negative one can overflow.
- **Metrics, logs and the random draw** have no effect on the result. The draw is either value.
- **Numbers.** `published_near` and `published_value` take over the conditions of `ScoreBounds.lean`: `powf(0.5, k)` within 2⁻⁵², input limits, at most 4,096 posts, sums away from zero, and gaps between base scores where the order matters. `published_value` also needs distinct post IDs and that mutual follows are in network.
- **Mode.** The published theorems use the additive mode. For the multiplicative mode, `entry_run` applies only if the scorer is given as a hypothesis.

## What the check does

- It compares the 21 texts with the pinned files. Each must be one whole item.
- It compiles the modules and reads their axioms.
- It appends test hooks to otherwise unchanged copies of `value_model.rs` and `scoring/mod.rs`, compiles the crates with rustc, and runs 367 cases through both. All bits agree. The cases take each path through `compute`: no output, raw, cached and debiased, with and without top heads. NaN, infinities, missing viewers, undecodable payloads and an overflow are included.
- 20 of the requests meet the conditions of `published_value`. Their rustc scores are within 2⁻³⁶ of `ForYou.value`. In 19 of them all values are more than 2⁻³⁵ apart, and the order is the proved one.
- Eighteen edits to the Rust go through both sides. Each changes some result, and both sides agree on the new results.

These are samples on one platform. The rustc build turns on overflow checks. A default release build would wrap instead.

## Not covered

- `resolve_params`, the async `rank`, and the stages after the value model: negativity demotion, content dedup, critic, DPP and the final rows.
- `debias.rs`, `top_heads`, `record_score_metrics` and the feature-switch library.
- Home Mixer, which builds the request and has its own local scorer. `ScoreComposition.lean` has hand-written models of both.
- NaN signs and payloads, which Lean merges.
- Whether real requests meet the conditions.
