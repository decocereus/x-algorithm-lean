# Rust source to Lean

This folder runs published Rust inside Lean and proves what it computes. Every claim here is about the exact text of [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122).

**It is a checked reading of Rust, not a verified compiler.** The Lean kernel checks the parsing and every proof. Whether `Semantics.lean` gives Rust its correct meaning is for a reader to judge. Nothing here proves it.

## How it works

1. `checks/SourceBridge.py --write DIR` copies items from upstream into `SourceFilters.lean`, `SourceValue.lean` and `SourceParams.lean`, byte for byte.
2. `rust_item` runs the parser in `Syntax.lean` on that text. The kernel checks that the parser returns the syntax tree the theorems use.
3. `Semantics.lean` evaluates a tree. The result is a value, a panic or stuck. Stuck means the evaluator does not know, and no theorem can treat it as a value.
4. The other modules prove that evaluation equals a separately written definition, often one from `Ranking.lean` or `Pipeline.lean`.

Calls to other upstream functions run their parsed code. Each theorem names what it links, so an assumed function is visible in the statement.

## What is proved

| Code | Result | Module |
| --- | --- | --- |
| `compute_value_scores` and all it calls in the default mode, from the parameter table on | `ForYou.adjusted` of `ForYou.base` for a whole pool | [`SourceBridge.lean`](../SourceBridge.lean) |
| `fuse_heads`, the default weights and all they call, for any float operations with `0 <= 1` and a finite, reflexive `0` | Explicit formula in source order | `Terms`, `Value`, `Default`, `Fusion` |
| `author_pool_counts`, `post_fusion_multipliers` and `compute_value_scores`, for float operations that order **every** value (`Sortable`) | Explicit formula in source order. Holds for exact rationals, **not for `f64`** | `Pool`, `Scores`, `Exact` |
| The same three for `f64`, if no score being ranked is NaN | Explicit formula in `f64`, and how far it is from the exact one | [`MachineBridge.lean`](../MachineBridge.lean) |
| `fair_share_counts` and the fair-share filter | `ForYou.allocate` and `ForYou.quotas` | `FairShare`, `Quota` |
| Both duplicate filters | `ForYou.firstOnly` | `Dedup` |
| Conversation dedup | `ForYou.uniqueConvos` when scores do not rise | `Stateful` |
| Out-of-network reply and repost filter | `ForYou.passesKind` | `Filters2` |
| 17 other filters | A stated rule, order kept | `Filters`, `Filters2`, `Stateful` |
| `Selector::select` | The first n of the sorted list | `Select` |

Exact statements and gaps are in `Inventory/claims/Bridge.*.json` and `Inventory/claims/SourceBridge.json`.

**Parsed but not proved:** `skip_score`, `engage_sum`, `time_factor` and `multiplicative_score`. They run only in multiplicative mode, which is off by default. `class_factor_score` is proved only without class factors, `apply_cold_start_decisions` only without a cold-start post and `perturbed` only with sigma at most 0.

## What you have to trust

- **The Lean kernel** and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **The parser as a Rust grammar.** It skips line comments, lifetimes, visibility, generic parameter lists and `where` clauses. It rejects attributes on struct fields because `#[cfg(...)]` can remove a field. As a statement or as the body of a `match` arm, an `if`, `match`, `for` or block ends at its `}`, and only `.` or `?` continues it. [Refused.lean](Refused.lean) checks both. A path keeps its last two parts. A capital first letter marks a constructor or constant.
- **Names mean what they usually mean.** One item does not show its imports. `Vec`, `HashSet`, `Ordering`, `Some` or `iter::once` could be something else in the file, and a constant with a small first letter would be read as a variable in a pattern.
- **`eval` as the meaning of Rust.** It assumes the code passed `rustc`, a 64-bit target and overflow checks. A theorem that ends in a value also holds without overflow checks.
- **The linking.** The clock, ID decoding, the selector's order and size and the query's network weight are assumptions.
- **Hand-written encodings** of queries, candidates and score records. Field names, order and types of the three value-model records are checked against their declarations.
- **Hash maps and sets as lists.** No proved function returns their iteration order.

`f64` is an abstract type with no laws. A theorem that needs a fact about it takes that fact as a hypothesis, and says nothing about a number type where the fact fails. `pool_eq`, `multipliers_eq`, `adjusted_eq` and `scores_eq` assume `Sortable`, an order on every value of the type. NaN has no place in an order, so these four do not apply to `f64`, **not even to a pool of finite scores**. `MachineBridge.lean` proves separate versions that need an order on the pool's scores only, and applies them to `f64`. The links to `ForYou` scores in this folder use exact rationals, so they do not cover rounding, overflow or NaN.

Not modelled: memory, capacity, tracing, `f32`, `async`, `enable` methods and the order in which the pipeline runs these functions.

## What it refuses

The parser returns nothing for syntax it does not know. `accepts` in `Syntax.lean` also refuses syntax the evaluator would get wrong:

- **A `&mut` that is stored, returned or passed on.** It may be made as a direct argument of a function, or as the right side of a `let`, `if let` or `match`. After that only `*r`, `r.f`, `r[i]` and methods that borrow `r` may use it. No type may hold one, as `Option<&mut T>` does.
- **Iterating over `&mut x`**, unless `x` can only be a `Vec`. It would advance an iterator.
- `collect`, `sum` and `partition` without a known target type, and turbofish. An untyped `collect` may fill only the fields listed in `vecFields`.
- Inside a lazy adaptor: a call to a parameter, or an unknown method of a variable from outside.
- `extract_if` that is not collected at once, or whose closure writes.
- `any`, `all`, `find`, `find_map` and `position` on a stored iterator.
- `Default::default()`, except as a hasher or after `..` in a structure.
- A method, field, call or index after the `}` in `-{ x }.f()`, `return { x }.f()` or `|x| { x }(1)`, and the same with an `if`. With a `match` it is read.
- A negative number or a range as a pattern.
- `f32`, block comments, hex and character literals, unknown suffixes, `move` closures, `&mut x` patterns and `Self::X`.

The evaluator is stuck in these cases:

- A constructor that is not in `variants` in `Semantics.lean`, and a constant that is not linked. It compares constructors by name, so a renamed, imported or unknown one could be judged unequal to itself.
- Arithmetic on two integers of unknown type unless the result is from 0 to 127. That is why the author-rank theorems need fewer than 128 posts per author. Upstream has no such limit.
- Equality or map lookup on values it cannot compare.
- A panic inside a lazy adaptor, because Rust might never reach it.
- `sort_by` with a comparator that is not a total order on the list.
- References and closures passed to closures.

These rules came from two audits, which found 46 accepted programs with a wrong result, and from 17 more found while writing the rules. All 63 now agree with `rustc`, are refused or are stuck. `checks/SemanticsAudit.py` fails if any of them gets a wrong value again. **No proof says that the list of rules is complete.** An accepted program outside the embedded code can still be wrong.

## Check it

```sh
python3 -B checks/SourceBridge.py DIR             # everything, under two minutes
python3 -B checks/SourceBridge.py --compare DIR   # source text only
python3 -B checks/SourceBridge.py --write DIR     # regenerate the three source modules
python3 -B checks/SemanticsAudit.py DIR           # finite comparison with rustc
```

`DIR` is an unpacked copy of the pinned release. The first command:

1. Compares every embedded item with upstream, byte for byte. Any missing, extra or changed item fails.
2. Alters each embedded item in turn and confirms that the comparison rejects it.
3. Compiles all modules with warnings as errors and checks the axioms of every theorem.
4. Alters 34 functions, such as `<` for `>`, and confirms that the proof about each one breaks. The same modules with the real text must compile.

`checks/SemanticsAudit.py` belongs to an independent review. It is a test, not a proof, and covers finitely many inputs.
