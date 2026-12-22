# Source evidence for Python and Scala

A `source` claim says that a theorem is about the exact text X published. `VerifyAll.py` used to accept that for Rust only. It now also accepts Python and Scala, under stricter rules. Strato stays at `model`.

**`source` does not mean that the code is verified.** The theorem still depends on a meaning of Python or Scala that was written by hand in Lean and is trusted. No obligation is closed by this change.

## What a claim must show

All of this is checked on every run. If any step fails, the claim is a problem and the run fails.

| Step | Checked by | Rule |
| --- | --- | --- |
| The text was parsed by the kernel | `Audit.lean` | `X.src` is a string literal and `X.parses` states `parser X.src = some X`. The parser must be the one defined in the expected module. `leanchecker` replays the proof. |
| The theorem runs it | `Audit.lean` | The conclusion contains `PythonBridge.Calls [X.src, …] L f args post` or `ScalaSource.run context … X …`. |
| The text is upstream's | `inventory.py` | The text stands in the claimed file exactly once, as whole lines and complete statements or one complete member. |
| The item is the one that runs | `inventory.py` | See below. |
| The comparison passed | `VerifyAll.py` | The claim names a check, which must pass and open every claimed file. If it fails, the claim counts as `model` and closes nothing. |

Reaching a text is not enough. All theorems about `page_rl.py` load the same seven excerpts, so by that rule a theorem about `_row_or_default` would count for `page_serve_weighted_score`.

- **Python.** An item counts if a theorem calls it by name. A class counts only if theorems call all of its methods. All texts of one call must come from the claimed file, in file order.
- **Scala.** The member that `run` is applied to counts. A linked member counts only if the code that runs mentions its name. If the file defines a mentioned name differently, or a linked text is nowhere upstream, the whole run counts for nothing.
- **Every theorem in the claim must run a claimed item.** For Rust, one is enough.

`Audit.lean` ignores hypotheses, conclusions that mention a `stuck` or `fuel` result, and conclusions that hold for any program by their form: `a = a`, `∃ r, run … = r` and a postcondition that does not use the result. It also asks the kernel whether `Calls` and `load` still have their expected definitions. If someone weakens them, the Python evidence disappears.

For Rust, a `source` claim must name at least one item in each claimed file. [The parser registry](../Inventory/Audit.lean) lists each accepted parser and the module that must define it. For example, `Bridge.parseItem` must come from `Bridge.Syntax` and `ScoringInputs.readItem` from `ScoringInputProof.Reader`. The [registry tests](../Inventory/test_source_evidence.py) reject a parser with the right name in the wrong module. They do not establish that the parser implements Rust's grammar correctly.

## What is registered

| Claims | Level | Why |
| --- | --- | --- |
| Page score, calibration, GeLU, `create_logits`, `get_avg`, NSFW features | source | Each function is called by name from its exact text. |
| `PageServeScoreConfig` | differential | The theorem reads the class body with a hand-written walk. It does not run the class, and `configclass` has no meaning in Lean. |
| `LayerNorm` | differential | Only `forward` runs. The constructor does not, and its fields are given by hand. |
| The three SimClusters scoring methods, `cosineSimilarity`, building and cutting an embedding, one index merge | source | Each member is run from its exact text. |
| `CompareByScore` | model | An anonymous class, which the parser refuses. Its meaning is written by hand. |
| `l2norm`, `normalizedSortedScores`, `normArray`, `applyNormArray`, `sumOfSquaresArray` | model | `published_cosine` is given these values and does not run the members. `ScalaSource.lazy_run` links them, but a claim can only name theorems of its own module. |
| Error bounds, stored norm, decay, formulas about merging and ranking | model | They are about formulas, not parsed code. |
| Account rules and account events | model | See the next section. |

Claims that mixed both kinds of theorem were split. No theorem was dropped.

## Why Strato stays at `model`

The text side is strong. All three Strato files are embedded whole and parsed by the kernel. The gap is the meaning:

- **Nothing public defines Strato.** There is no language specification, compiler or runtime to compare with. A reader can check the Python and Scala meanings against public documents. Here the meaning in `AccountRules.lean` and `AccountEvents.lean` was inferred from the released Strato files.
- **The second interpreter in `checks/AccountEvents.py` is not independent evidence.** It was written for this repository from the same files, so both can share a mistake.
- **Some theorems are about hand-written definitions.** `AccountEvents.handle` and `AccountRules.fires` are linked to the source by other theorems, not in their own statements.

`Audit.lean` therefore does not list the Strato parsers, and `VerifyAll.py` rejects a Strato claim at `source`. To change this, X would have to publish Strato or a definition of it.

## Limits

- **The meaning of the languages is trusted.** For Python, the check compares it with CPython on finite inputs, using small stand-ins for NumPy, JAX, PyTorch and the others. The TensorFlow stand-in was never compared with TensorFlow.
- **For Scala, the repository has no repeatable comparison with a compiler.** `checks/SimClusters.py` compares text only. A comparison with Scala 2.12.18 was run once and is described in [SimClusters.md](SimClusters.md). This is weaker than for Rust, where `checks/SemanticsAudit.py` runs `rustc`.
- **The parsers are not proved to follow the real grammars.** The Python check compares the trees with CPython's. Nothing does that for Scala.
- **Links between Scala members are written by hand** in `ScalaSource/Link.lean`. The rule about mentioned names is a necessary condition. It cannot tell whose `getOrElse` is meant.
- **The audit cannot judge whether a theorem is useful.** It rejects the empty forms listed above, not every empty statement. A theorem with contradictory hypotheses, or one that ends in `… ∨ True`, would pass. A reader has to look.
- **`Calls` is a statement form.** A theorem that runs Python in another way, or hides `Calls` or `run` behind a new definition, gives no source evidence.

## Run the tests

```sh
python3 -B Inventory/test_source_evidence.py                        # rules, under a second
python3 -B Inventory/test_source_evidence.py --lean                 # also Lean fixtures, about 7 minutes
python3 -B Inventory/test_source_evidence.py --lean --source DIR    # also the registered claims
```

`DIR` is an unpacked copy of the pinned release. The tests write only to a temporary directory. They cover changed, truncated, repeated, reordered and missing text, stand-ins, fake parsers, a weakened `Calls` and `load`, empty statements, and failed or missing checks. With `--source` they also confirm that each registered `source` claim fails when a claimed item in any file it names changes by one space, and that no other claim in these four modules could be registered as `source`.

`VerifyAll.py` does not run them.
