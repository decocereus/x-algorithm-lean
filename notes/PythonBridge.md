# Python source bridge

`PythonBridge.lean` proves what some published Python functions return, starting from their source text. Lean's kernel parses the exact upstream text, an evaluator written in Lean runs the resulting tree, and each theorem says that this run gives a stated result for **all** inputs of the stated form. The source is [xai-org/x-algorithm at 706805e](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122).

**This does not verify the Python as it runs in production.** The theorems depend on a hand-written account of what Python and its libraries mean, and on exact numbers instead of floats. Both are described below.

## What is proved

| Function | File | Result |
| --- | --- | --- |
| `page_serve_weighted_score`, `_row_or_default` | `phoenix/xrex/models/page_rl.py` | The returned matrix is `Page.score` in every cell, for all weights, options, NaN entries and array sizes. |
| `PageServeScoreConfig` | same | The 17 fields and their default values. |
| `get_interval`, `pos_ratio_at_threshold`, `pos_ratio_for_score` | `adult-content/calibration.py` | Equal to `MediaModels.getInterval`, `posRatio` and `target`, including when they raise `ValueError`. |
| `Metrics.__init__`, `at_threshold`, `at_all_thresholds` | same | Equal to `MediaModels.atThreshold`, and `IndexError` when only one class occurs. The last two need a table with at least one row. |
| `fit_isotonic_regression`, `calibrate_scores` | same | Equal to `MediaModels.calibrate`, given a model of scikit-learn's isotonic regression. |
| `GeLU.forward`, `LayerNorm.forward` | `clip/modules.py` | Equal to `MediaModels.gelu` for any shape and `layerNorm` for matrices. |
| `create_logits` | `clip/utils/model_utils.py` | Scaled cosines and their transpose, for rows whose norm is not zero. |
| `get_avg` | `clip/utils/train_utils.py` | Equal to `MediaModels.getAvg`. |
| `Model._get_final_feature_tensor` | `pnsfwmedia/model_experimental.py` | Each row is `MediaModels.finalFeatures`, for any CLIP network. |

Two theorems follow about how the page score orders the posts of one request:

- `score_order`: a higher raw score gives a higher final score if the offset and the total weight are positive and the positive sum is not negative.
- `default_order`: with the published weights, and no weights or multiplicative option in the request, those conditions hold.

`calibrate_and_write_scores` is not covered. It only reads a CSV file, calls `calibrate_scores` and writes the result.

## How a theorem reaches the source

1. `PythonSource/Text.lean` holds the text of 13 excerpts from six files. Two files are embedded whole. For the others, whole top-level items or methods are copied. The check regenerates this file from upstream and compares every byte.
2. `python_source` stores each text with its syntax tree and a proof by kernel computation that the parser maps one to the other.
3. A headline theorem has the form `Calls texts L f args post`. It says that these texts parse, and that with any evaluation budget from 200 up, calling `f` satisfies `post`. No budget appears in the result.

## What you have to trust

- **Lean's kernel**, and the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **The parser**, `PythonSource/Syntax.lean`. Nothing proves that it reads Python as CPython does. The check compares its trees with CPython's for all 13 excerpts.
- **The evaluator**, `PythonSource/Semantics.lean`. It defines name lookup, calls, closures, exceptions, broadcasting, indexing, and about 30 library functions. This is the largest assumption.
- **The surroundings of an excerpt.** The check confirms that each name an excerpt reads is bound once in its module, by a statement that is also embedded. Changes made from other modules at run time are not considered.

The evaluator ends in a value, a Python exception or `stuck`. `stuck` means that the program left the modelled part, and no theorem here claims anything about such a run. Restrictions that keep the reading sound:

- The parser refuses `while`, `try`, `with`, `global`, `del`, `yield`, `async`, set displays, f-strings, `*args`, `**kwargs`, chained comparisons, chained assignment and filtered comprehensions. It also refuses a module that binds a name twice.
- Values are copied, so an attribute can be added to an object but not changed. A `filter` result can be consumed once and not stored.
- Reading a local name before it is assigned is `stuck`.

## Limits

- **Numbers are exact rationals.** The services use `float32` and `float64`. Rounding, overflow, infinities and float division by zero are outside the theorems. NaN is modelled where the code tests for it.
- **`sigmoid`, `tanh`, `log`, `sqrt`, `pi`, `norm`, `std` and non-integer powers** are arbitrary functions. The theorems hold for every choice, so they say nothing about the values of these functions. PyTorch's `std` of a single number is NaN, so the LayerNorm theorem says nothing useful for width 1.
- **Protobuf enum numbers** are arbitrary. The page theorem needs each one to be inside the logits array, because reading outside it is not modelled.
- **Isotonic regression** is `Calibration.isotonicModel`, a model of scikit-learn. `calibrate_scores` is proved for a library that behaves like it.
- **Calls are positional**, as in the theorem statements. The real caller passes the page options by name.
- **`forward` is called directly**, not through `torch.nn.Module.__call__`, and constructors of the PyTorch classes are not covered.
- Dtypes, sharding, `jit`, gradients, device placement and performance are not modelled.
- The page score is one step of page decoding. How `run_page_decode` uses it, and which production paths call it, is not covered here.

## Run the check

```sh
python3 -B checks/PythonBridge.py UPSTREAM_ROOT
```

It needs `lean` and Python 3, writes only to a temporary directory and takes about 30 seconds. It fails if:

- `Text.lean` differs from upstream in any byte, or an upstream file is missing
- an excerpt reads a name that is rebound or not embedded
- a syntax tree differs from CPython's
- any Lean module fails to compile
- CPython, the evaluator and the Lean model disagree on any of 630 generated cases, compared exactly
- one of its own negative controls is not noticed: 13 edits to source, 13 to the embedded text, six missing files, three rebindings and 17 programs the parser must refuse

Each source edit must also change the answers, in CPython and in the evaluator alike.

In that comparison CPython runs the upstream functions with exact fractions, and the libraries are small stand-ins written for the check. **It does not test NumPy, pandas, scikit-learn, JAX, PyTorch or TensorFlow.** To check the stand-ins, they were run once against NumPy 2.4.3, pandas 3.0.1, scikit-learn 1.8.0, JAX 0.9.2 and PyTorch 2.11.0. All 586 cases agreed to 2e-5. That run is not in the script. It left out TensorFlow and LayerNorm of width 1. An earlier run of the same comparison showed that scikit-learn 1.8.0 raises `ValueError`, not `IndexError`, for an empty table, so that case was removed from the model.

To regenerate the embedded text, add `--write`.

## Which claims reach the parsed source

The [evidence review](SourceEvidence.md) separates calls to named functions in the parsed text from two narrower comparisons. The page configuration uses a hand-written walk of the class body. The LayerNorm proof runs the forward method with supplied fields and skips the constructor. These two claims remain at the differential level.
