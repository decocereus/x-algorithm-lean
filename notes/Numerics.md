# Machine arithmetic: what is proved

`Ranking.lean` scores posts with exact rationals. X's Rust uses 64-bit floats. `Numerics.lean` connects the two at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/Numerics.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library. It took 23 to 45 seconds here, and almost four minutes on a heavily loaded machine.

Lean 4.37.1 defines `Float` `+`, `*`, `/`, `<` and `≤` through a bit-level binary64 model that its kernel can evaluate. The proofs are about those operations, not about a rational approximation of them. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

For the published weighted defaults, the f64 ranking is the ideal ranking when scores are far enough apart. `machine_order` proves that the weighted sum, offset, first sort, author index, multipliers and final sort return exactly `Ranking.ordered` for a pool if

1. every probability is in [0, 1] and every seconds input is at most 3,600 in size, all finite,
2. no ideal raw sum is within 2⁻³⁸ (3.6 × 10⁻¹²) of zero,
3. ideal base scores differ pairwise by more than 2⁻³⁶ (1.5 × 10⁻¹¹),
4. ideal final scores differ pairwise by more than 2⁻³⁵ (2.9 × 10⁻¹¹).

`machine_order_demo` shows the conditions can hold. Outside them the order can change, and the examples below show how. The conditions are sufficient, not necessary.

## Findings

**1. A tiny rounding error can flip a comparison with a large margin.** `offset_score` jumps from about 0.000846 to 0.001 at a raw sum of zero. With P(favorite) = 0.03 and P(not interested) = 0.0003436893203883495, the ideal sum is about −1.5 × 10⁻¹⁸ and the f64 sum is 0. The post lands on the wrong side of the jump and beats an out-of-network post that should win by more than 10⁻⁴ (`seam_flip`, reproduced in Rust). It needs positive and negative terms to cancel almost exactly. How often that happens in real traffic is unknown.

**2. Near-ties can reverse.** Two posts with two-decimal predictions swap order in the final score. Their ideal raw gap is about 4 × 10⁻¹⁸ (`inversion`, reproduced in Rust). A raw gap above 2⁻³⁷ is never reversed by the sum and offset, even across the jump (`base_never_inverts`).

**3. A zero weight does not switch off a non-finite prediction.** The published `VideoOpenWeight` is 0.0, but an infinite video-open prediction gives `inf * 0.0 = NaN`, and the whole score becomes NaN (`infinite_open_poisons`, `nan_poisons`, `nan_score`). Of the 31 terms in the weighted sum, only completion and future time check for finite values. Large finite predictions can also overflow to infinity or NaN (`finite_overflow`). Whether an upstream service rules such values out is not visible in this source.

**4. NaN breaks more than its own candidate.** The sort comparators treat NaN as equal to everything, which is not transitive (`comparator_not_transitive`). Rust then promises no particular order and may panic. The original selector sort returned `[NaN, 2, 1]` for one input order and `[1, NaN, 2]` for another. In the conversation filter a NaN that arrives first is never replaced (`nan_incumbent`). In the cold-start step a positive NaN sorts to the top and then cancels the lift (`nan_target_no_lift`).

**5. Some strict rules become ties.** The ideal offset is strictly increasing, but every raw value in [0, 2⁻⁶⁴] gets the same f64 score (`offset_plateau`). The author factor falls strictly up to index 55, then stays at exactly 0.25 (`decay_strict_prefix`, `decay_plateau`), while `Ranking.decay` is strict forever. Scores narrow to f32 when served, so distinct f64 scores can tie in later sorts (`f32_tie`).

**6. The ad floor is almost always exact.** For fewer than 2⁴⁰ planned ads, `floor` in `kept_count` matches integer division unless `planned * pct` is a multiple of 100. Then it is exact or one too low (`floor_characterised`). Below 50 planned ads it is always exact (`floor_exact_small`). At 50 ads and 58% it gives 28, not 29 (`floor_boundary`). The hash step normally restores the missing ad: 100,000 seeds in a row returned 29. A constructed seed returns 28. The published percentages leave this code off.

## Theorems

| Area | Result |
| --- | --- |
| Operations | `add_rounds`, `mul_rounds`, `div_rounds`: below 2¹⁰²³, the result is finite, is a nearest representable value, and has error at most 2⁻⁵³ of the exact result plus 2⁻¹⁰⁷⁵. Subnormals and underflow are included. |
| Comparison | `lt_exact`, `le_exact`, `cmpDesc_exact`: comparing finite floats never rounds. `nan_unordered`: every comparison with NaN is false. |
| Error analysis | `analysis_sound`: a verified bound for any straight-line expression of these operations. Use it for other coefficients or input limits. |
| Scorer | `raw_refines` (error 2⁻³⁸), `offset_refines` (2⁻³⁷), `diversity_refines` (2⁻⁵¹, every index), `score_refines` (2⁻³⁶). |
| Order | `raw_order`, `offset_mono`, `base_never_inverts`, `score_order`, `sortF_agrees`, `earlier_agrees`, `machine_order`. |

`offset_mono` covers all finite inputs up to 2¹⁰⁰⁰ in size, with no margin: the offset can merge two values but cannot reverse them.

## What was compared with Rust

The check compiles X's original functions, cut out of the pinned files, in debug and release builds.

| Comparison | Size | Result |
| --- | --- | --- |
| f64 operations, f32 narrowing and `total_cmp` against Lean's bit-level model | 12,529 pairs | Same bits |
| Weighted sum, base score, author index, final score and order | 3,208 candidates in 700 pools | Same bits and order in the 618 pools without NaN. Sums and base scores agree in the other 82. |
| Rust results replayed in Lean's kernel | 48 candidates | Same bits |
| `powf` and the author factor | k = 0 to 1,100 | Same bits |
| Selector sort, both code paths | 150 lists | Same order |
| Ad floor | 20,050 cases | Same |

The worst raw error seen was 6.7 × 10⁻¹³, against the proved bound of 3.6 × 10⁻¹². In 20 of the 82 NaN pools another candidate's author index depended on the sorting algorithm. Swapping two terms of the sum in the model still passed every proof and was caught here by a last-bit difference.

This was run on one arm64 Mac with rustc 1.97.1.

## What is still assumed

- **The transcription is by hand.** Matching bits on samples is evidence, not a proof that the Rust and Lean programs are equivalent.
- **The platform follows IEEE binary64.** Rust specifies this for `+`, `*`, `/` and comparison. The compiler and hardware are trusted.
- **`powf` is correctly rounded for powers of 0.5.** Rust leaves its precision unspecified. The proofs use `halfPow`. The check tests this platform only.
- **NaN signs are not modelled.** Lean merges all NaNs. `total_cmp` puts negative and positive NaNs at opposite ends, so `totalKey` works on raw bits instead (`total_cmp_boundaries`).
- **Sorting is a stable merge sort.** Rust's stable sort gives the same result for a valid order, which finite scores have.
- **IDs are unique, and a mutual follow is in-network.** Both flags come from the same follow list in X's hydrators.
- **The input limits are my choice.** The source does not cap seconds at 3,600. `analysis_sound` gives a bound for other limits.

## Not covered here

[`ScoreBounds.lean`](ScoreBounds.md) covers these four, for the definitions in `Scoring.lean`:

- Cached scores, exploration bonuses, class factors, the pre-offset path and the multiplicative mode.
- A cold-start lift inside the pool theorem. The lift is a `max`, so it adds no rounding of its own.
- The pool mean that centres future time. The centred value is taken as given.
- A general theorem for f32 narrowing. There is one proved tie and a sampled bit comparison.

These remain open:

- `exp`, `ln` and `sqrt` in the diversity reranker, the critic, debiasing and popular-post scoring. Their precision is also platform-dependent.
- Rounding inside Phoenix and any conversion before the scorer receives its inputs.
