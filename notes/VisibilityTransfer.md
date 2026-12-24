# From the visibility lookup to the two filters

[VisibilityTransfer.lean](../VisibilityTransfer.lean), [VisibilityTransferProof/](../VisibilityTransferProof), [checks/VisibilityTransfer.py](../checks/VisibilityTransfer.py)

**Status: the proofs and the check pass. This is a result about the model, and no person has reviewed it.** [Run 51512890207](https://github.com/decocereus/x-algorithm-lean/actions/runs/51512890207) on Linux passed on 24 December 2026, on commit `271f8732` with Lean 4.37.1 and Rust 1.97.1. It tested this together with [FilterMissing](FilterMissing.md). An agent read the statements, the check and the logs. After the run only the notes and the limits of the claims changed. Nothing here discharges a target.

- **Kernel job:** 374 modules and 45 claim files, which are `VisibilityTransfer.lean`, `FilterMissing.lean` and what they import. Each module compiled with warnings as errors, was replayed by `leanchecker`, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. `VisibilityTransfer.lean` states 21 theorems.
- **Check job:** see [the check](#the-check).
- **Before it:** [run 51511376657](https://github.com/decocereus/x-algorithm-lean/actions/runs/51511376657) passed on these files and their imports alone. Two documentation comments changed between the two runs, and no statement or proof.
- **Not run:** the whole repository. The Kernel job did not read upstream (`--no-source`), so it gives no coverage result.

## The missing step

[FilterMissing](FilterMissing.md) runs the visibility hydrators in one evaluator (`TimelineProof`) and `VFFilter` and `AncillaryVFFilter` in another (`Bridge`). Its theorems have a premise for each post, `Same`: the post that the filters get has the action and the flag that the hydrator left. [The check with compiled Rust](FilterMissingRust.md) converts posts with a function of its own, `toBridge`, and so tests `Same` on samples.

Here `convert` is a function in Lean, and `Same` is proven for its result.

## What is proven

**The conversion** ([Convert.lean](../VisibilityTransferProof/Convert.lean)):

- `conversion_exact`: `convert` accepts a value if and only if it is a `PostCandidate` that holds one of the seven published actions or none, some reason, and a flag or none. The result has that action and that flag.
- `conversion_refuses`: everything else gives `none`. `refuses_malformed` has nine examples, such as an unknown action or a `Drop` without its data, and one correct post as a control.
- `conversion_preserves`, `conversion_same`: `Same` holds for the result.

**The filters** ([Filters.lean](../VisibilityTransferProof/Filters.lean)):

- `filters_after_conversion`: for every list of posts that hold an action and a flag, which posts the two parsed filters leave and remove, in order.
- `list_refused`: one post that cannot be read stops the list. The filters do not run on the rest.

**The hydrators** ([Hydrators.lean](../VisibilityTransferProof/Hydrators.lean)): `for_you_to_filters` and `following_to_filters` start at the parsed lookup of each feed and end after both filters. They hold for whole lists, any client, any posts and any earlier values.

| The lookup | Action after it | Flag after it | Theorem |
| --- | --- | --- | --- |
| failed | as before | as before | `after_failure` |
| answered, without an entry for this post | none | from the attached posts | `after_no_entry` |
| answered with an action | that action | from the attached posts | `after_answer` |

`for_you_looks` and `following_looks` say this for each place of the list. `for_you_post`, `for_you_failed` and `following_post` are for one post among any others. `earlier_values_possible` and `three_answers` show that the premises can be met: with every earlier pair, and with a client that fails, one that has no entry, and one that says `Drop`.

## What is still assumed

- **The conversion is part of the model.** X's program has no such step: the same Rust value goes from the hydrator to the filter. `convert` joins two evaluators that are written by hand. That each of them means what Rust means is not proven.
- **Two fields only.** `convert` carries the action and the flag. All other fields come from `base`, an arbitrary function. Neither filter reads them.
- **Before the lookup, each post holds an action and a flag**, each of which may be empty. In Rust the types guarantee it. Which earlier values occur in a real request is not known here.
- **Only the visibility hydrator runs in between.** The theorems call its `fetch` and `apply` as the framework sees them, one after the other. They run no stage and do not ask `enable`. Other hydrators, filters and scorers are not covered. In Following, `AuthorSocialgraphFilter` runs before `VFFilter`, and it is left out here.
- **The stage.** `stage_post` runs no stage. It has two premises about the post after it: the two fields are as before the stage, and the post can be converted. `failed_through_stage` of `FilterMissing` gives the first one, but only for a For You post whose lookup failed, and only if the other hydrators leave the two fields alone. Nothing here gives the second. Following is not taken through its stage.
- **The clients** are arbitrary functions. Nothing is said about what X's clients answer.

## The conversion of the check is another function

`toBridge` in `checks/FilterMissingRust.py` prints a value with `reprStr` and looks the text up in a table. Lean generates that printer as a partial function, so a proof cannot unfold it. `convert` takes the value apart instead.

`checker_agrees` says that the two give the same post for every post that holds an action and a flag. It has two premises, that the readers of the check know the eight encoded actions (the seven and none) and the three encoded flags (none, false and true). They are premises and not proven. `checks/VisibilityTransfer.py` evaluates them, all eleven cases, and they held in the run. That trusts Lean's compiler and not only its kernel.

On other values they can differ. `toBridge` accepts a struct with another name and a post without a reason, and `convert` refuses both.

## The check

`checks/VisibilityTransfer.py` uses the posts and programs of `checks/FilterMissingRust.py`, 5,184 single posts and 2,400 pages:

1. Lean checks that `toBridge` is the function in `checker_agrees`, for every value.
2. The eleven premises are evaluated.
3. The parsed hydrators run, both conversions must read each post alike, and what the filters keep and remove after `convert` must be what the compiled Rust does.

In [run 51512890207](https://github.com/decocereus/x-algorithm-lean/actions/runs/51512890207) all of this held, for every single post and every page.

What it does not show:

- The third part is a test on samples. The Rust is X's published text of the two hydrators, `update_all` and the two filters, with [stand-ins](FilterMissingRust.md#stand-ins-and-assumptions) for what X does not publish.
- The check runs the parsed hydrators directly. It does not run `settledAll`, `remaining`, `gone` or the framework around the hydrators, which only the theorems speak about.
- The proof of the first part is in the check's runner. Lean accepts it there, but `leanchecker` and the audit of axioms do not see it.
- No edited Rust is compiled here. Those controls are in `checks/FilterMissingRust.py`, and they use the older conversion.

Upstream is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`, under Apache-2.0. None of its text is copied here.
