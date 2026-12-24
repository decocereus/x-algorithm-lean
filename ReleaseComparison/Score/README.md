# The six `dormant_in_network` terms, 18 to 23 December 2026

> Draft. The Rust comparison has passed on GitHub Actions. The Lean file did not compile in that run. It has been repaired since, but not compiled again, so the theorems below are not yet checked.

X's release of 23 December 2026 adds six terms to the value model: `favorite`, `dwell`, `large_dwell`, `large_favorite`, `retweet` and `favorite_or_retweet`, each with the prefix `dormant_in_network_`. They change two things:

1. Six products are added to the end of the weighted sum. A product counts only for a post marked in network, and only if it is finite.
2. The six weights are added to the divisor that rescales negative scores. This affects every post, with or without a new prediction.

All six weights are declared as `0.0`. The VM ranker reads them from switches whose fallback is `0.0`. Home Mixer's local fallback has `0.0` written in the code and ignores the switches. X does not publish the values it runs with, so nothing here says that the terms are off in production.

| Release | Commit |
| --- | --- |
| 18 December | [`706805eb`](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) |
| 23 December | [`7e15606a`](https://github.com/xai-org/x-algorithm/tree/7e15606a396122627075f34345461fa9090c8ac2) |

## What [DormantTerms.lean](DormantTerms.lean) states

**With all six weights at `0.0` or `-0.0`**, in binary64 arithmetic, for any prediction including NaN and infinity:

| Theorem | Statement |
| --- | --- |
| `weighted_unchanged` | The weighted sum has the same bits, unless the old sum is `-0.0`. |
| `offset_unchanged`, `unoffset_unchanged` | `offset_score` and `unoffset_score` are the same functions. |
| `fuse_unchanged` | `fuse_heads` has the same bits in the additive and the multiplicative mode, if the old divisor is not zero. |
| `fuse_same` | Without that condition, only the sign of a zero can differ. |
| `pool_unchanged` | Any function of the pool, the fused scores and the two offset functions gives the same result. That includes the order by the value model's scores, if the old divisor is not zero. |
| `vm_defaults_unchanged`, `home_defaults_unchanged` | The declared defaults of both services meet these conditions. |
| `perturbed_zero` | Weight perturbation keeps a zero weight at zero if its factor is finite. |

**Where the agreement ends:**

| Theorem | Statement |
| --- | --- |
| `signed_zero_corner` | The old sum can be `-0.0` where the new one is `0.0`. The fused score in the example is unchanged. |
| `divisor_reorders` | One nonzero weight reorders two posts that have no new prediction. The larger divisor lowers a post with a negative sum below an out-of-network post. |
| `terms_round_one_by_one` | With nonzero weights, the new sum is not the old sum plus the total of the new terms. |
| `perturbed_overflow` | An infinite perturbation factor turns a zero weight into NaN. |

**With nonzero weights**, `weighted23_adds` and `engage23_adds` give the new sums exactly, one rounding per term. `exact_order` is about rational numbers, not floats: for a positive divisor at least as large as the negative sum, the offset keeps the order of two sums. In exact arithmetic, a new divisor alone therefore cannot reorder posts that have unchanged sums and equal positive multipliers. No theorem gives the order under nonzero weights in general.

## Assumptions and limits

- The Lean definitions are written by hand from the Rust. The driver compares them on synthetic samples, which is not a proof that they are equal.
- "The same bits" treats every NaN as one value. Lean's `Float` has a single NaN and check.py prints each one as `nan`, so the sign and payload of a NaN are not compared. The cold-start step sorts with `total_cmp`, which sees that sign. For NaN scores this step is covered by samples, not by `pool_unchanged`.
- Both releases get the same shared weights and predictions. Whether X's models predict the same values is outside this comparison.
- `powf` and the choice between equal arguments of `max` are taken to be the same function in both builds.
- `pool_unchanged` treats the rest of the pipeline as one unknown function. That it is unchanged is a comparison of source text, limited to the value model.
- Diagnostics are not covered. The newer `weighted_terms` returns 37 entries instead of 31, and `applied_weights_map` leaves the six new weights out.

## Run it

From the repository root, with Lean 4.37.1, `leanchecker` and rustc 1.97.1, on a case-sensitive file system. Both folders must be clean copies of the commits above, including their symbolic link.

```
python3 -B ReleaseComparison/Score/check.py OLD_ROOT NEW_ROOT
```

[check.py](check.py) compiles the original value model of each release and compares them with each other and with Lean, bit by bit. It compiles DormantTerms.lean, lists the axioms of each theorem and replays the module in `leanchecker`. Nonzero weights must make the releases differ, and altered copies of the Rust and the Lean must be rejected. The file header lists the stand-ins.

## Source

Names, formulas and the Rust fragments in check.py come from `xai-value-model/`, `vm-ranker/params.rs`, `vm-ranker/scoring/value_model.rs`, `home-mixer/params/param.rs` and `home-mixer/scorers/value_model.rs` of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm), published by X under the Apache License 2.0. This comparison is not affiliated with X.
