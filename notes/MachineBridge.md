# The published Rust, run in f64 by the kernel

`SourceBridge.lean` parses X's Rust and proves what it computes on exact numbers. `ScoreBounds.lean` bounds the rounding error of an `f64` model written by hand. `MachineBridge.lean` joins them. It runs the same parsed Rust on Lean's bit-level `Float` and proves the bounds for that run, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/MachineBridge.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

For X's published weights, the `f64` scores of the parsed `compute_value_scores` are the exact scores to within 2⁻³⁶ (1.5 × 10⁻¹¹), and posts whose exact scores differ by more than 2⁻³⁵ are in the exact order. This holds for a pool of any size that meets the conditions below.

| Theorem | Statement |
| --- | --- |
| `defaults_float` | The parsed `weights_from_params` returns the published `f64` weights. |
| `scores_reads` | The parsed `compute_value_scores` is `Scoring.valueScores`, for any arithmetic. |
| `f64_reads_source` | The same for `f64`. The only numeric condition is that no score being ranked is NaN. |
| `source_bound` | The parsed Rust on `f64` against the parsed Rust on exact numbers: weighted scores, final scores and order. |
| `final_scores_f64` | `Bridge.final_scores` with `f64` in place of exact numbers. The right-hand side is the same `ForYou.adjusted`. |
| `lifted_bound` | The bound with cold-start lifts and bonuses, and equality of the whole ranking. |
| `demo_final`, `demo_lifted` | Pools that meet every hypothesis. |

What each allows:

| | Bonus | Lift | Cached scores | Unknown network | Final score within |
| --- | --- | --- | --- | --- | --- |
| `f64_reads_source` | yes | yes | yes | yes | same bits as the model |
| `source_bound` | up to 1 | no | yes | yes | 2⁻³⁶, or 2⁻³⁵ with a bonus |
| `final_scores_f64` | no | no | yes | no | 2⁻³⁶ |
| `lifted_bound` | up to 1 | yes | yes | yes | 2⁻³⁶, or 2⁻³⁵ with a bonus |

## Assumptions

**The mode.** Additive, multipliers after the offset, author diversity on, no class factors. These are the published defaults. The multiplicative branch is a parameter that is never called.

**The meaning of Rust.** `Bridge/Semantics.lean` defines it. That definition is tested against rustc here, not proved.

**`powf`.** Rust does not specify its precision. `HalfPow` assumes that `powf(0.5, k)` is within 2⁻⁵² for each `k` up to the pool size. `half_model` gives one function that satisfies it up to 4,096.

**Inputs** (`InputOk`). Present numbers are finite, probabilities are at most 1, durations at most 3,600 seconds and centred session times at most 7,200 in size. Cached scores lie between −1/128 and 1,900. The network weight is at most 1.

**Distance from zero.** The offset jumps at a sum of zero. A sum that enters it must be farther from zero than its rounding error, 2⁻³⁷ for the published weights. A cached score skips the offset. With a bonus, the sum after the bonus is added needs the same distance.

**Distance between scores.** Two different posts by the same author need base scores more than 2⁻³⁶ apart, because their order decides which one is discounted. Posts by different authors need no gap. With a lift, every two posts need one, because the lift copies a score chosen by rank in the whole pool.

**Posts per author.** Fewer than 128. This is a limit of the evaluator, which does not infer the integer type of one literal. It is not a limit of X's code.

## Two conditions that matter

**NaN.** `Bridge.scores_eq` assumes that all numbers can be sorted, which is false for `f64` because of NaN. So its proof does not apply here, and this file repeats it for the scores in the pool only. If a NaN is ranked beside two different scores, the comparator `partial_cmp(..).unwrap_or(Equal)` is not transitive. Rust then promises no order and may panic. The parsed function has no result (`nan_no_ranks`).

**Zero.** P(block) = 0.004 costs 0.1248 and a bonus of 0.1248 cancels it. The parsed Rust puts that post first on `f64` and second on exact numbers, where it loses by more than 10⁻⁵ (`seam_flip`). `ScoreBounds.lean` found this with the hand-written model. Here both runs are of the published text, and rustc gives the bits of the `f64` run. Bonuses are 0 by default.

## What the check does

- It evaluates the parsed Rust natively in Lean and compares it with the original crate compiled by rustc. The weights and the weighted and final scores have the same bits on 294 of 324 pools, with ties, bonuses, lifts, infinities and NaN. In the other 30 a NaN was ranked and the evaluator gives no result.
- 247 of the pools meet the hypotheses. Their largest error is under 0.1% of the proved bound.
- Lean's kernel, which has no native `f64`, gives the bits rustc gave on nine pools.
- Seven changes to the Rust change the output. Five changes to the embedded text, three to the `f64` model and two to the statements each break a proof.

These are samples on one platform.

## Not covered

- `scoring_context`, which chooses the network weight, and the code that builds inputs and centres session times. `ScoreBounds.lean` covers those for the hand-written model only.
- The multiplicative mode, multipliers before the offset and class factors. `ScoreBounds.lean` has bounds for them, again for the hand-written model.
- NaN signs and payloads, which Lean merges, and the sign of `max(0.0, -0.0)`, which Rust leaves open.
- The `f32` score, the final sort by the selector, and the ranker stages after the value model.
- Whether real requests meet the conditions.
