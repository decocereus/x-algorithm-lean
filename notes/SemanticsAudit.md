# Audit of the Rust meaning in `Bridge/`

Reviewed: `Bridge/Syntax.lean` (SHA-256 `02aeb70f87a7…`), `Bridge/Semantics.lean` (`1d7549e57acf…`), the 83 embedded upstream items, their encodings, and the theorem statements in every `Bridge` module, against upstream commit `706805eb`.

The audit was made on an earlier version (`72ab8e128eae…` and `ca0cf1812e2a…`). It was then repaired and retested by the same agent. **Nobody else has reviewed the repair.**

## Result

- **All 26 wrong programs are repaired.** 3 now agree with `rustc`, 16 are refused by the parser and 7 are stuck.
- **17 more wrong programs were found during the repair**, and are repaired too.
- **The 20 errors from the first audit stay repaired.** 3 agree, 12 are refused and 5 are stuck.
- **No known program gets a wrong value.** That is a test result. `eval` is not proved to equal Rust, and the list of rules is not proved complete.
- **No bridge theorem was found to be false, and none was changed.** All 748 hand-written theorems in the bridge and its consumers keep their name and statement. 2,163 runs of 38 upstream functions and constants agree with `rustc`, including panics.
- **The author-rank theorems that assume `Sortable` do not apply to `f64`.** The texts now say so. See below.

## What was wrong and what happens now

| Cause | Programs in `REPAIRED` | Now |
| --- | --- | --- |
| A `&mut` stored in a tuple or `Vec` | `ref_in_tuple`, `ref_in_vec` | Refused. A `&mut` may only be a direct argument or bound by `let`, `if let` or `match` |
| A `&mut` inside `Option` or returned by a closure | `ref_in_option_param`, `ref_from_closure`, `ref_option_to_closure` | Refused. No type may hold a `&mut` |
| A `&mut` parameter used as a value | `param_in_tuple`, `param_in_block`, `param_in_if`, `param_in_struct` | Refused. The bare name is only a receiver or a place |
| `r.iter().copied()` on a local `&mut` kept references | `copied_through_ref`, `copied_result_ref` | Agree. `iter` reads the values |
| `for` and `zip` did not advance a `&mut` iterator | `for_mut_iterator`, `zip_mut_iterator` | Refused, unless the variable can only be a `Vec` |
| Effects in a lazy closure ran too often | `bump_in_lazy`, `generic_closure` | Refused. A lazy closure may not call a parameter, or an unknown method of an outside variable |
| A 4-tuple changed through `&mut` wrote the wrong field | `four_tuple` | Agrees. The real index is used |
| Constructors were compared by name | `const_one_letter`, `imported_variant`, `imported_variant_match`, `imported_entry`, `two_constants`, `renamed_type`, `custom_equality` | Stuck, unless the constructor is one of the 16 in `variants` |
| An untyped `collect` into a set field | `field_set` | Refused, unless the field is one of the 4 in `vecFields` |
| `a /* b // */` read as division | `block_comment` | Refused |
| `Default::default()` returned as a value | `default_value` | Refused, except as a hasher or after `..` |

Rules about borrowing, laziness and types are in `accepts` in `Syntax.lean`. Rules about names are in `eval`, because `Activation.lean` parses text with imported names that it never runs.

The 17 further programs are the ones in `VARIANTS` with a wrong old value. Most have the same causes. New ones include `extract_if` with a closure that writes, an `&mut x` pattern and `(x,)` read as `x`.

**The rules also refuse some correct programs**, such as `once_ref` and `get_mut_kept`, which `eval` used to get right. None of the 83 embedded items is among them.

## Retest

All of these ran on the repaired files.

| Check | Outcome |
| --- | --- |
| `checks/SemanticsAudit.py` | Pass. No wrong value in 121 small programs or 78 embedded items |
| `checks/SourceBridge.py` | Pass. 83 items equal upstream, 344 altered copies rejected, each of 34 altered functions breaks its proof |
| `checks/Activation.py` | Pass |
| `checks/MachineBridge.py` | Pass |
| `checks/SelectorOrder.py` | Pass. The selector parser allows the `self.score` exception inside a closure only when the enclosing method takes `&self`. The [sorting proof](SelectorOrder.md) also assumes repeatable scores and no side effects. |
| One rule removed at a time, 19 rules | All 19 caught, 17 of them by a wrong value |
| Random programs that `rustc` accepts | 11,122 programs on 3 inputs each: 18,383 equal values, 957 equal panics, 1,390 stuck, 4,212 programs refused, **none wrong** |

3,713 of the random programs were also run on the old version, which got 331 of them wrong. The generator aims at borrows, closures and iterators, so it says little about other syntax. It was written by the author of the rules.

The last two tests ran once and are not in the repository. The first audit also ran three one-off tests: 409 random programs, seven deliberate faults, and `final_scores` on 150 random pools. **Those three were not repeated on the repaired files.** `VerifyAll.py` was not run.

## Author rank and `f64`

`Sortable fm` asks for a total, transitive order on **all** floats. `f64` has NaN, and `nan_breaks_order` proves that a NaN breaks the order. So `Sortable` is false for `f64`, and `pool_eq`, `multipliers_eq`, `adjusted_eq` and `scores_eq` say nothing about it, **even for a pool of finite scores**. They do hold for exact rationals, so `final_scores` is not affected.

The README, the header of `Semantics.lean`, the comment on `Sortable` and the gap in `Bridge.Pool.json` now say this. `MachineBridge.lean` has separate theorems that need an order only on the pool's own scores.

## What the check does

`python3 -B checks/SemanticsAudit.py DIR` takes about 20 seconds. It:

- compares every embedded item with upstream text, and fails if an item is neither run nor listed as not run;
- runs 78 of the 83 items against `rustc`. Four of the rest are struct declarations. The last is `AgeFilter`, which reads the clock;
- fixes one outcome for each of 121 small programs: 37 that always agreed, 20 from the first audit, 26 from the second, 29 variants and 9 outside the fragment;
- **fails on any value that differs from `rustc`**, whatever the table says. The table can only ask for agreement, refusal or stuck;
- takes each program that used to be wrong and is now refused by `accepts`, runs it without `accepts`, and fails unless the old wrong value returns. So a rule stops it, not something else;
- compares `variants` and `vecFields` with the upstream declarations of `Action`, `FilterResult` and `ValueScores`.

`SemanticsAudit.lean` scans the 83 parsed items for the known causes. It also proves, with standard axioms only, that typed integer arithmetic and casts match `BitVec`, that a defined `sort_by` gives an ordered stable permutation, and that inserting a `u64` key changes the map only at that key.

## What is still trusted

- **The rules are complete.** They come from known faults and random tests. An unknown fault could remain.
- **Names mean what they usually mean.** One item does not show its imports. A file could rename `Vec`, `Ordering` or `iter::once`. Paths keep only their last two parts, and a constant with a small first letter would be read as a variable in a pattern. For the embedded files this was read by hand.
- **`Self { kept, removed }` is a `FilterResult`.** The parser sees the field names, not the type.
- **`ServedType` has derived equality.** Its schema is not published.
- **The code passed `rustc`**, on a 64-bit target. Overflow is a panic, while a release build normally wraps.
- **Links and encodings are chosen in Lean.** Services, parameters and record types are stand-ins. Record field types are compared with upstream.
- **Hash maps and sets are lists.**

## Limits

- `FloatModel` has one float type, so `f32` is not modelled. `rat` theorems are about exact numbers, not `f64`.
- `final_scores` needs fewer than 128 posts per author, no bonus, cold start or class factors, and a known network for each post. The network weight is an input.
- `Selector::select` was run with test versions of `sort` and `size`. The upstream default `sort` is not embedded.
- `partition_state` covers lists of values, not of `&mut` references. `mask_quotas` needs distinct IDs.
- Not run: `enable` methods, a positive weight perturbation, NaN payloads and the sign of zero.
- Tests ran on one machine.

## What can be claimed

> For the embedded functions, the theorems hold under the Rust meaning defined in `Bridge/Semantics.lean`. That meaning agreed with `rustc` on every tested run. No accepted program is known to get a wrong value, but this is tested, not proved.

Do not claim that Rust semantics has been proved, that an accepted program is always right, or that the bridge verifies the whole public algorithm. Do not register `embedded_hazards` as source evidence. It names all 83 items but says nothing about what they compute.
