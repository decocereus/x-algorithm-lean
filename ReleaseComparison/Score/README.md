# The six `dormant_in_network` terms, 18 to 23 December 2026

Both jobs of [this GitHub Actions run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51510829318) passed on 24 December 2026, for commit `d65254c6` on Ubuntu 24.04, x86-64. The proofs compile and are checked. The comparison with X's Rust is a test on made-up inputs, not a proof. Read the [limits](#assumptions-and-limits) before quoting a result.

X's release of 23 December 2026 adds six terms to the value model: `favorite`, `dwell`, `large_dwell`, `large_favorite`, `retweet` and `favorite_or_retweet`, each with the prefix `dormant_in_network_`. They change two things:

1. Six products are added to the end of the weighted sum. A product counts only for a post marked in network, and only if it is finite.
2. The six weights are added to the divisor that rescales negative scores. So a nonzero weight can change the score of a post with a negative sum, even if that post has no new prediction.

All six weights default to `0.0`. **At those defaults, the model gives the same fused scores in both releases when the shared inputs are unchanged.** The VM ranker reads them from switches whose fallback is `0.0`. Home Mixer's local fallback has `0.0` written in the code and ignores the switches. X does not publish the values it runs with, so nothing here says that the terms are off in production.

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
| `divisor_reorders` | In a made-up example, one nonzero weight reorders two posts that have no new prediction. All shared weights and predictions stay the same. The larger divisor lowers a post with a negative sum below an out-of-network post. The network multipliers 1.0 and 0.75 are written into the statement. |
| `terms_round_one_by_one` | With nonzero weights, the new sum is not the old sum plus the total of the new terms. |
| `perturbed_overflow` | An infinite perturbation factor turns a zero weight into NaN. |

**With nonzero weights**, `weighted23_adds` and `engage23_adds` give the new sums exactly, one rounding per term. `exact_order` is about rational numbers, not floats: for a positive divisor at least as large as the negative sum, the offset keeps the order of two sums. In exact arithmetic, a new divisor alone therefore cannot reorder posts that have unchanged sums and equal positive multipliers. No theorem gives the order under nonzero weights in general.

## What the run found

- **Proofs.** 75 theorems compile without warnings, use only `propext`, `Classical.choice` and `Quot.sound`, and pass `leanchecker`. Most are helper lemmas. The tables above name the results.
- **Zero weights, Rust against Rust.** 540 pools with 1,851 posts agree under the comparison rules below. 241 of the old sums are NaN or infinite. No sum in these pools goes from `-0.0` to `0.0`. A separate pool built for that case does.
- **Mixed weights, Rust against Rust.** The generator chose each of the six new weights independently, allowing zero as well as nonzero values. The two releases differed on 236 of these 240 pools. The reversal in `divisor_reorders` also happens in X's compiled code: 0.000800 against 0.000750 before, 0.000424 against 0.000750 after.
- **Lean against Rust.** 32,996 values agree: the divisor, the two offset functions at six points, the weighted sums and the fused scores of both releases.
- **Defaults.** In each service, the 47 shared weights are the same in both releases and the six new ones are `0.0`. The two services do not have the same shared weights as each other.
- **Altered copies.** Removing the network condition, the finite check or one weight of the divisor from the Rust is noticed in 202, 249 and 130 pools. The Lean file no longer compiles with a nonzero default or without the finite check.

## Assumptions and limits

- The comparison rules allow two differences: a weighted sum may go from `-0.0` to `0.0`, and the sign of a zero may differ if the divisor is zero. Everything else must have the same bits.
- The theorems are about Lean's logical model of binary64. That compiled Lean and compiled Rust follow this model is assumed.
- The Lean definitions are written by hand from the Rust. The driver compares them on synthetic samples, which is not a proof that they are equal. It compares the final scores of a pool, after bonuses, cold-start lifts, author diversity and network factors, only between the two Rust releases. Lean does not model those steps.
- "The same bits" treats every NaN as one value. Lean's `Float` has a single NaN and check.py prints each one as `nan`, so the sign and payload of a NaN are not compared. The cold-start step sorts with `total_cmp`, which sees that sign. For NaN scores this step is covered by samples, not by `pool_unchanged`.
- Both releases get identical shared weights, predictions and other inputs. Whether X's models predict the same values, or X's services pass on the same inputs, is outside this comparison.
- `powf` and the choice between equal arguments of `max` are taken to be the same function in both builds. Rust does not specify the last bits of `powf`. No difference appeared in this run, which says nothing about other platforms or versions.
- `pool_unchanged` treats the rest of the pipeline as one unknown function. That it is unchanged is a comparison of source text, limited to the value model. Debiasing, filters, selection and the rest of both services are not run.
- The weights in the pools are random or the declared defaults. The counts above are not estimates of how often X's feed would change.
- A refused Lean copy shows that the proofs depend on the altered line. It does not by itself prove the altered statement false.
- Diagnostics are not covered. The newer `weighted_terms` returns 37 entries instead of 31, and `applied_weights_map` leaves the six new weights out.

## Run it

From the repository root, with Lean 4.37.1, `leanchecker` and rustc 1.97.1, on a case-sensitive file system. Both folders must be clean copies of the commits above, including their symbolic link.

```
python3 -B ReleaseComparison/Score/check.py OLD_ROOT NEW_ROOT
```

[check.py](check.py) compiles the original value model of each release, without `proto.rs`, and compares them with each other and with Lean under the rules above. It compiles DormantTerms.lean, lists the axioms of each theorem and replays the module in `leanchecker`. The releases must differ on more than half of the mixed-weight pools, and altered copies of the Rust and the Lean must be rejected. The file header lists the stand-ins.

## Source

Names, formulas and the Rust fragments in check.py come from `xai-value-model/`, `vm-ranker/params.rs`, `vm-ranker/scoring/value_model.rs`, `home-mixer/params/param.rs` and `home-mixer/scorers/value_model.rs` of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm), published by X under the Apache License 2.0. This comparison is not affiliated with X.
