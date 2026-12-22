# The order that the selector returns

`Selector::sort` in `candidate-pipeline/selector.rs` puts candidates in order of score. It has two branches:

- Candidates of 256 bytes or more, in lists of 64 or more, with no NaN score. It sorts (score, position) pairs with an unstable sort, then moves the candidates by swapping along cycles.
- Everything else. It calls `sort_by` with `partial_cmp(..).unwrap_or(Equal)`.

`Bridge.select_source` took the sorted order as an assumption, and `MachineBridge.lean` stops before the sort. `SelectorOrder.lean` proves the order from the text of the function, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/SelectorOrder.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, rustc and the Python standard library, and takes about 80 seconds. No `sorry`, no `native_decide`, only Lean's three standard axioms.

## The answer

**With no NaN score, both branches return the same list: the stable descending sort.** This holds for any candidate size and any number of candidates.

**With a NaN score there is no such guarantee.** If two of the other scores differ, the contract of `sort_by` allows any order, or a panic. No candidate is lost or repeated.

| Theorem | Statement |
| --- | --- |
| `sort_small`, `sort_large` | Each branch of the parsed `sort` returns `descending`. |
| `sort_source` | Both together, and that list is a permutation of the input, highest score first, ties in input order. |
| `sort_positions` | The same in input positions: a later candidate has a lower score, or an equal one and a later position. |
| `stable_unique` | No other list has those three properties. |
| `comparator_total_iff` | The comparator is a total order on a list exactly when no score is NaN or all scores that are not NaN are equal. |
| `nan_ties` | With a NaN and all other scores equal, `sort` returns its input. |
| `nan_keeps` | With a NaN, `sort` panics or returns a permutation of the input. |
| `nan_any_order` | With a NaN and two different other scores, each permutation, and a panic, is the result for some `sort_by` that keeps its contract. |
| `select_source` | The parsed `select` calling the parsed `sort`: the first `size` candidates of that order, and the rest. |
| `score_source`, `passthrough_source` | The same with the published `score` method, on `f64`, for `PassthroughSelector`. |
| `demo_selected` | Four posts scored by the parsed value model, then ordered by the parsed selector. |

`sortV_contracts` shows that the contracts can be met, and `f64_laws` that Lean's bit-level `f64` meets the laws on scores, with infinities and both zeros.

## NaN in compiled Rust

The unchanged file, compiled by rustc 1.97.1, was run on 281 lists with NaN beside different scores. 116 panicked. 148 returned with a lower score ahead of a higher one. `[1, NaN, 2]` came back unchanged, so 2 stayed last. Other versions of the standard library may differ. Whether a NaN score reaches the selector in practice is not known.

## Assumptions

**The meaning of Rust.** `Bridge/Semantics.lean` defines it, and `SelectorProof/Context.lean` adds `swap`, `is_nan`, `then_with`, `size_of` and the two sorts. These definitions are compared with rustc on samples, not proved.

**The parser.** `Bridge.parseItem` refuses this function for two reasons. `SelectorProof/Syntax.lean` adds what is missing:

- `while c { b }` becomes a loop over an unknown name that no Rust program can write. That name stands for a number of rounds. If they run out, the result is stuck, never a value.
- `self.score(..)` inside a closure is accepted if the function takes `&self`. `Bridge.accepts` refuses unknown methods there, since one could change `self`. Rust does not allow that through `&self`.

It also refuses what the evaluator would get wrong. A comparator may not call `swap` or `sort_unstable_by`, and the closure of `sort_unstable_by` follows the rules for `sort_by`. The parser drops the type in `size_of::<C>()`, so the context takes `size_of` to be about `C`. That is right for this text.

**The library sorts.** `sort_by` and `sort_unstable_by` are parameters. The theorems assume only the documented contract: a total order gives a sorted result, stable for `sort_by`. Otherwise the call may panic, or leave the same elements in any order.

**The score method.** It returns the same value each time for a candidate and has no side effect.

**Rounds.** More than the number of candidates. This is a limit of the evaluator. The proof shows that Rust's loop ends within it.

## What the check does

- Compares the embedded text with upstream byte for byte. 12 altered copies are rejected.
- Finds every implementor of `Selector` and confirms that none has its own `sort`.
- Compiles the whole of `selector.rs` unchanged, with stand-ins for tracing, stats and the pipeline types, and runs its two tests.
- Compares the order from compiled `sort`, `select` and `run` with the theorems on 68 lists: candidates of 16, 248, 256 and 1,024 bytes, lists on both sides of 64 and up to 3,000 long, with ties, infinities, signed zeros and NaN beside ties. The number of calls to `score` shows that the expected branch ran.
- Runs the parsed `sort` in Lean on 50 of those lists, with the same result.
- Makes 12 edits to the Rust, such as `>= 64` to `>= 65` or a missing swap. Each one changes the compiled result and breaks the proof.

It does not compile `SelectorOrder.lean`, which needs `MachineBridge.lean`. `VerifyAll.py` does.

## Related proofs and remaining limits

- [TopKSelection](TopKSelection.md) proves how `TopKScoreSelector::select` sets carousel-only posts aside, calls this `sort` on the rest, takes up to 50 and appends optional extras.
- The two blenders. They have their own `select` and do not call `sort`.
- [TopKSelection](TopKSelection.md#statistics) also covers `Selector::run` and its statistics calls. The attribute macros remain outside the proof.
- How a post's `score` field gets its value from the value model and VMRanker.
- The real size of `PostCandidate`. The result is the same for any size.
- Memory and capacity.

## Obligation framework-3

Closed after an independent review. The theorems address each part of it: both branches without NaN, and a separate statement with NaN. `Inventory/Audit.lean` accepts `SelectorProof.parseItem`, so `sort` counts as source evidence. It rests on the assumptions above.

The review found that the parser accepted a `sort_unstable_by` comparator with a side effect, which the evaluator then dropped. `sort` has no such comparator, so no theorem was wrong. The parser now refuses it. The review also added `sort_positions`, because `sort_source` compares values and cannot tell two equal candidates apart.
