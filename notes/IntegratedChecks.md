# Integrated checks

`VerifyAll.py` runs every Lean module, every source comparison and the coverage audit together. [VERIFICATION.md](../VERIFICATION.md) explains what the evidence levels mean. This note covers running it and reading the result.

## Run it without overloading the machine

```sh
LEAN_NUM_THREADS=2 PYTHON_CPU_COUNT=2 \
python3 -B VerifyAll.py --source DIR --jobs 2 --check-jobs 1 --json report.json
```

These are also the defaults. Run one full check at a time. For reference, the [499-module snapshot](https://github.com/decocereus/x-algorithm-lean/commit/475d9ddac770e7bd0056acd1537d9d1f5be0574d) took about 89 minutes with `--jobs 1 --check-jobs 1` and both environment variables set to 2.

| Setting | Limits | Does not limit |
| --- | --- | --- |
| `--jobs` | Lean compiles, audits and kernel replays at once | Lean started by a comparison |
| `--check-jobs` | comparisons at once | processes inside one comparison |
| `LEAN_NUM_THREADS` | threads in every Lean process | |
| `PYTHON_CPU_COUNT` | workers a comparison derives from the CPU count (Python 3.13 or later) | fixed pools, up to 6 workers in `Filters`, `Serving` and others |

`--jobs` and `--check-jobs` run side by side, so 2 and 1 means two Lean commands plus one comparison. Both must be positive. A timeout, Ctrl-C or `kill` ends every process the run started and removes its builds.

To check one folder, copy it with its imports, `VerifyAll.py`, `lean-toolchain` and `Inventory/{Audit.lean,inventory.py,areas.json}` to an empty folder and run `VerifyAll.py --no-source` there.

## Test the worker limit

With Python 3.13 or later, run the [scheduling test](../Inventory/test_worker_count.py) against a local copy of the pinned source.

```sh
python3 -B Inventory/test_worker_count.py DIR
```

The test runs `HandlerQueries` and `ServerPath` with one worker and then two. It replaces compilation with short waits and checks that each module is scheduled once and the number of concurrent jobs stays within the limit. Previously, the only worker could wait forever for a build it had queued for itself. A separate thread now coordinates the build. Run the full check above to compare actual Rust and Lean results.

## Default and `--require-complete`

Both run the same checks. They differ in one rule.

- **Default** fails when something stated is wrong: a module, comparison, claim or manifest entry. Open work is allowed. Passing means the listed evidence holds.
- **`--require-complete`** also fails while any obligation in `Inventory/areas.json` is open. Only a checked `source` claim that names the obligation in `discharges` can close it. See the [independent review of selector sorting](SelectorOrder.md#obligation-framework-3) for an example. Use `open_obligations` in a fresh report for the current list.

`--require-complete` is not a proof of completeness either. People wrote the obligation list. The flag does not look at files with no evidence, at `gaps`, or at the outside inputs under `needs`.

## Reading the counts

| Column | Counts |
| --- | --- |
| written | public theorems that follow the word `theorem` or `lemma` in the file |
| closed | written theorems with no variable or hypothesis. Mostly examples and facts about constants |
| private | private lemmas. A claim cannot name them |
| generated | names from other commands: fields of a `Prop` structure, instances and macros that state one lemma per case |

Only `written` is a theorem count. The report used to add `generated` to it. Random test cases are never counted as theorems. All four kinds get the same axiom check and kernel replay.

A comparison that exits 0 without opening an upstream file now fails, because it compared nothing.

If files change while it runs, the report lists them under `changed_during_run` and the results they affect under `stale_modules`. Those need another run.
