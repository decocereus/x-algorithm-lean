# From f64 scores to exact scores, in every scoring mode

`Scoring.lean` writes each step of X's value model once and reads it as `Float` and as exact rationals. `ScoreBounds.lean` proves how far those two readings can drift apart, for a pool of any size, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ScoreBounds.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

If a pool meets the conditions below, every f64 score is finite and close to the exact score, and the f64 ranking is the exact ranking (`request_error`, `request_order`). The path runs from the f64 fields of a request through input construction, session centring, scoring, cold start and the final sort.

| Setting | Final score within | Scores that set author order within |
| --- | --- | --- |
| Published weights | 2⁻³⁶ (1.5 × 10⁻¹¹) | 2⁻³⁷ |
| Published, bonus up to 1 | 2⁻³⁵ | 2⁻³⁶ |
| Published, class factors up to 1 | 2⁻³⁴ | 2⁻³⁷ |
| Multipliers before the offset, bonus up to 1 | 2⁻³³ | 2⁻³⁷ |
| Multiplicative, exponent −1, bias 0.5 | 2⁻²¹ | 2⁻²² |
| Multiplicative, multipliers before the offset, bonus up to 1 | 2⁻¹⁹ (1.9 × 10⁻⁶) | 2⁻²² |

The multiplicative bounds are larger because scores can reach about 5 × 10⁶ when every input is at its limit. Cached scores are allowed in the four additive rows. Only the first row uses X's published settings. The exponent and bias are my choice, because both are 0 by default.

The conditions, all about exact arithmetic on the request:

1. At most 4,096 posts. Probabilities at most 1 and durations at most 3,600 seconds in size, all finite. A session time may be missing, NaN or infinite, because Rust drops those.
2. The network factor is at most 1 and `powf` is accurate enough (see below).
3. No sum that enters the offset is within its error bound of zero, where the offset jumps.
4. Compared scores differ by more than twice the bound. This applies to the final scores, and to the scores that set author order when author diversity or a lift reads them.

They are sufficient, not necessary. Exactly tied posts fail condition 4 even though they usually sort the same way. `demo_published` and five similar theorems show that all hypotheses hold together on one pool in each setting.

## Findings

**1. Equal session times can cost a post its place.** Three posts with the same predicted session time have a centred value of exactly zero. In f64, the mean of three copies of 0.1 rounds up, so all three become −1.4 × 10⁻¹⁷. With no other prediction their sum falls just below zero and the score drops from 0.001 to 0.000846. All three then lose to an out-of-network post they should beat by more than 10⁻⁴ (`centering_seam_flip`). This uses published weights. It needs posts whose other terms cancel or are missing.

**2. A bonus is added by undoing the offset, which rounds.** P(block) = 0.004 costs 0.1248. A bonus of 0.1248 cancels it. The exact sum of the f64 inputs is just below zero, the computed one is just above, and two posts swap (`bonus_seam_flip`). Bonuses are 0 by default.

**3. Moving neutral multipliers changes a score.** With all multipliers equal to 1, applying them before the offset changes nothing in exact arithmetic. In f64, a post whose only prediction is P(report) = 10⁻¹⁷ rises from 0.000846 to 0.001 (`pre_offset_jump`). That mode is off by default.

**4. f32 can merge scores but not reverse them.** `as f32` keeps the order of any two finite scores below 2¹²⁷ or makes them equal (`narrow_mono`). `narrow_strict` gives the gap that keeps them distinct. `served_order` states both in terms of exact scores.

These are constructed examples. How often real traffic comes this close to zero is unknown.

## How the proof works

- **Bounds are data.** A `Cert` lists the bound at each step and `Cert.ok` checks them by evaluation. Other weights or input limits need a new certificate, built by `Limits.cert`, and not a new proof.
- **Two bounds around the jump.** Below 0.001 the offset divides by about 456, so errors there are far smaller. A `Band` tracks each side separately. One shared bound would be multiplied back up when the offset is undone.
- **Orders before values.** Author counts and the cold-start target are proved equal, not close, once the scores that a sort compares are separated (`counts_eq`, `cold_select`).

## Theorems

| Area | Result |
| --- | --- |
| Operations | `neg_exact`, `sub_rounds`, `beq_exact`, `ofInt_exact`, `div_fit`, `totalKey_lt` (total_cmp agrees with `<` on finite values that differ) |
| One post | `base_near` (additive, multiplicative or cached), `bonus_near`, `post_near`, `pre_near` |
| Pool | `pool_near`, `pool_ranking`, `multipliers_near`, `cold_near` |
| Request | `mean_near`, `centered_near`, `inputs_near`, `request_error`, `request_order`, `compute_order` |
| f32 | `narrow_rounds`, `narrow_mono`, `narrow_strict`, `served_order` |

`Numerics.lean` has its own transcription of the published additive path. This file does not use it or prove the two equal. It reuses only the arithmetic lemmas. Both transcriptions are compared with the same Rust functions.

## What was compared with Rust

The six files of `xai-value-model` are compiled unmodified, in debug and release builds. `weights_from_params` and the selector sort are cut out of their files unmodified.

| Comparison | Size | Result |
| --- | --- | --- |
| Centred time, weighted score, final score, f32 score and order | 1,615 posts in 360 pools, six settings | Same bits |
| Error against exact arithmetic | The 358 pools that meet the error conditions | At most 3.1% of the proved bound |
| Order against exact arithmetic | The 354 pools that also meet the order condition | Same order |
| Rust results replayed in Lean's kernel | 24 random pools and 4 counterexample pools | Same bits |
| `powf(0.5, k)` and `powf(x, −1)` | 4,096 exponents and 20,000 bases | Within the assumed error |

As a test of the check, I swapped one multiplication and division in the Rust offset. The kernel replay rejected it.

This was run on one arm64 Mac.

## What is still assumed

- **The transcription is by hand.** `Scoring.lean` was written by reading the Rust. Matching bits on samples is evidence, not a proof of equivalence.
- **`powf` is accurate.** Rust does not specify its precision. The theorems assume an error of at most 2⁻⁵² for powers of the decay, and at most 2⁻³⁸ for the skip factor, including the effect of a rounded base. `model_decay` and `model_skip` show that a function meeting this exists.
- **The platform follows IEEE binary64 and binary32**, and sorting is a stable merge sort.
- **The input limits are my choice.** The source does not cap durations or pool size at these values.

## Not covered

- Debiasing, which is on by default and uses `exp` and `ln`. `compute_order` applies only when it returns nothing.
- Demotion, content dedup, the critic and DPP, which run after these scores.
- The user-video average. Its published weight is 0, and the request theorems require that.
- The accuracy of weight perturbation. Perturbed weights are covered only if they come with their own certificate.
- Other exponents, biases and weight sets, until someone checks a certificate for them.
- NaN and infinite inputs other than session time. `Numerics.lean` shows what they do.
- Pools with exact ties or sums that are exactly zero.

None of this discharges an obligation in `Inventory/areas.json`. It narrows value-model-1, 2 and 3, entry-3 and end-to-end-2.
