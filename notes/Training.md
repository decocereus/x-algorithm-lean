# Phoenix training: what is proved

`Training.lean` models checkpoint save and restore, optimizer steps, value losses and label preparation in the Phoenix trainer at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`. State trees, meshes, shapes, chunk sizes and values are arbitrary unless a row says otherwise.

```sh
python3 -B checks/Training.py /path/to/x-algorithm
```

The check needs Lean 4.37.1 and the Python standard library. It takes about 20 seconds.

This is a proof about a Lean model, translated by hand. Parts of the model are compared with X's source by running that source on finite inputs. That is not a proof that the two are equal, or that a deployed trainer behaves this way.

## Findings

**1. A checkpoint restores exactly, with two exceptions that need more than one replica.** `checkpoint_roundtrip` covers any state tree, including optimizer state, saved on one mesh and restored on another, with reads finishing in any order. Every element on every device comes back as the saved bits. With one replica, or `replication_mode="none"`, that has no exception. The default, `dp_only`, reads each leaf on one replica and adds it to zeros from the others. That causes both exceptions.

- **−0.0 becomes +0.0** (`canon_fixed_iff`, `neg_zero_lost`). The numeric value is equal, but the bits are not. The saved checksum then cannot match unless the number of −0.0 entries is a multiple of 65,521 (`neg_zero_breaks_checksum`, for float32). In a one-off run of X's own save and load code, the checksum comparison raised `RuntimeError`. `verify_checksums` is on by default. Signalling NaNs change too.
- **A leaf split across replicas is overwritten** (`split_leaf_copies_source`). Every replica ends with the source replica's rows. The two-tower post table, `post_embeddings.embeddings`, is split this way and is part of the training state. In the same kind of run with 2 replicas, rows 1 to 8 came back as 3, 4, 3, 4, 7, 8, 7, 8, and the checksum comparison raised. `replication_mode="full"` restored them correctly.

How far this reaches: of the published configs, only `xrecsys_search` sets `dp=2`, and it is not a two-tower model. So the first exception can occur there, and the second cannot occur at published settings. Whether real weights or optimizer state hold −0.0 was not checked. The trainer rebuilds the post table before each save.

**2. Three restore cases do not raise where a reader might expect it.**

- A leaf missing from the file keeps its fresh initial value. Verification only returns false (`missing_leaf_keeps_init`, `verify_passes_iff`).
- A second save to an existing path is skipped, and its completion callback still runs (`first_save_wins`). The file keeps the first state.
- A constant optimizer learning rate comes from the checkpoint, not from the config. Weight decay, b1 and b2 come from the config (`resumed_step_uses_old_lr`). In a one-off run, resuming with 0.001 from a checkpoint made at 0.1 still took steps of size 0.1.

**3. Lazy weight decay on embedding rows can be lost.** The Adagrad accumulator decays correctly however rarely a row is seen (`lazy_accumulator_exact`). Weight decay does not. A lookup with zero gradient resets the row's clock without applying the decay it owed (`zero_gradient_forgets_decay`). With an exempt window, a row seen at least once per window never decays (`exempt_window_skips_decay`). The second may be intended. Published ranking and two-tower configs use lazy decay, some with a window of 37. Some also set `use_async_emb`, which runs a CUDA kernel instead of the function compared here. That kernel was not checked.

**4. Muon-H keeps each block's norm fixed for the whole run** (`muonH_norm_constant`), whatever Newton-Schulz returns. A block that starts at zero never moves (`zero_block_frozen`). No published block was found to start at zero, but not all were checked.

**5. The embedding gradient sum depends on the replica count.** Each replica's sum is rounded to bfloat16 before they are added. Gradients 256, 1, 1, 0 give 258 on one replica and 256 on two (`rounded_sum_depends_on_sharding`). Exact sums would not depend on it (`exact_sum_sharding_free`). So training-2's "deterministic under the stated sharding" can hold only for a fixed replica count.

## Theorems

| Area | Result |
|---|---|
| Leaf names | Distinct paths get distinct names if no key contains a dot (`keystr_injective`). A dot breaks it (`keystr_collision`). |
| Sharded save and read | Shards written by any devices, in any order, rebuild the leaf if they cover it (`store_exact`). |
| Broadcast | For any reduction tree, the result is the source value up to the changes above (`eval_present`, `read_broadcast`). |
| Read and write batches | No tensor is dropped, repeated or reordered. Only a lone oversized tensor exceeds the cap (`batches_exact`). |
| Checksums | Partial Adler-32 shares give the whole table's checksum in any order (`contributions_exact`). Combining and resizing are exact (`combine_exact`, `resize_exact`) and fit in uint32. Equal checksums do not prove equal data (`adler_collision`). |
| Row tables | Any window of any chunking returns the stored rows and zero padding, whatever the shard count (`window_exact`, `convert_exact`). |
| Muon-H | Update is tangent to the weight, and the result lies on the sphere (`tangent_orthogonal`, `next_on_sphere`). Momentum closed form and bias correction. |
| Clipping | Each parameter group ends within its limit (`groups_within_cap`). The RMS cap holds (`capScale_bound`). |
| Step gate | If the dense, embedding or update check fails, parameters and both optimizer states stay the same. The step counter, RNG key and metric averages still advance (`rejected_full_step`). |
| Value losses | A masked row's prediction has no effect on the loss, so its gradient is zero (`excluded_prediction_ignored`). MSE and Huber gradients, with the exact or bounded remainder. |
| Tweedie | Loss is minimised exactly when the prediction equals the label (`tweedie_minimum`). |
| Weighted cross-entropy | The slope is zero exactly when the odds equal the weighted mean label (`wce_optimum`). |
| Distillation | Missing teacher values, padded rows and unused heads give zero (`missing_teacher_is_zero`). |
| Conversion labels | A label is 1 exactly when 0 ≤ delay ≤ window. Folding changes only candidate positions and the listed actions (`history_bits_unchanged`, `other_actions_unchanged`, `candidate_bit_exact`). |
| Post filters | Exact age and popularity conditions (`fresh_iff`, `cold_drop_iff`). |
| Length budget | Growing or shrinking lengths hits the target sum and stays within bounds, if the target is reachable (`grow_exact`, `shrink_exact`). |

## Assumptions

- **Round trip.** Source and target leaves have the same shape and dtype. All copies of an element agree when saved. The writers cover every element. No dictionary key contains a dot. Under `dp_only`, no leaf is split across replicas, which fails for the post table when `dp > 1`. The theorem uses one index type and one value type for the whole state.
- **Float addition.** Adding +0 changes only −0 and signalling NaNs. The IEEE rule is written into the model. The check compares it with Python floats and skips NaNs.
- **Storage.** Orbax and TensorStore return the bytes they were given. Compression, encryption, object-store upload and commit markers are not modelled.
- **Exact numbers.** Optimizer and loss theorems use rationals. Square roots are inputs with r ≥ 0 and r² = x. Exponential decay is a power of a one-step factor. There are no rounding bounds, except in the bfloat16 example.
- **Gradients.** Loss gradients are proved as finite-difference identities. JAX's automatic differentiation is not modelled.

## How it is tied to the source

The check runs X's functions on a small Python array class. Imports are replaced by stand-ins, and float literals are read as exact fractions. Lean prints its own values and the two must match: 1,370 comparisons in this version. Hashes of all 18 source files it opens are pinned.

| Part | Evidence |
|---|---|
| Names, broadcast, sources, read plan, batching, shard copy | Run on random trees, meshes and reduction orders. TensorStore is a stand-in. |
| Checksum comparison, repeated save, hyperparameter state | Run. A syntax check confirms which hyperparameters `create_state` rewrites. |
| Split post table | Its sharding, the state field and the default mode are read from source. X's axis choice and broadcast are run. |
| Partial checksums and row windows | Run, and compared with zlib. |
| Row-wise Adagrad, Muon-H, clipping, RMS cap | Run with rational arithmetic. Newton-Schulz output is replaced by arbitrary matrices. Stochastic rounding is off. |
| MSE, Huber, Tweedie, weighted cross-entropy, distillation | Run. The last three are compared within a floating-point tolerance, and distillation uses a simple stand-in for cross-entropy. |
| Delay labels, folding, both post filters, length budget | Run. Arrow and Parquet are stand-ins. |
| Step gate, momentum and bias correction, embedding gradient sums | Read and transcribed by hand only. |

The script also makes 8 deliberate changes to the source or its results and requires each to be caught.

Separately, X's own code was run once under JAX 0.8.1 and Orbax 0.9.1 on 8 simulated CPU devices. The script does not repeat these runs.

| State | Result |
|---|---|
| Parameters, Adam state, RNG key and step, 4×2 mesh | All 14 leaves bit-exact. Checksums match. Same with the streamed loader. |
| Restored onto a 2×4 mesh | Bit-exact. Verification returns false because the shards differ, and does not raise. |
| One −0.0 weight | Default mode returns +0.0 and verification raises. Without replication, exact. |
| Post table, 1, 2 and 4 replicas | Exact with 1. Overwritten with 2 and 4, and verification raises. |

The two-tower model file could not be imported because the release omits a generated protobuf module, so the post table's sharding was read from its text.

## Not covered

- **Checkpoints.** Orbax's writer, TensorStore, file-system failures, partial writes, encryption, upload, retention, renamed tensors, Kafka offsets, and tables that change size.
- **Optimizers.** Plain Muon, Adam and AdamW from optax, Newton-Schulz convergence, learning-rate schedules, stochastic rounding, and the CUDA embedding kernels.
- **Losses.** EGMN, binary-threshold and request-relative losses, contrastive and critic losses. `Phoenix.lean` covers multi-action, CREAD and relative labels.
- **Gradients.** Automatic differentiation and the custom backward kernels.
- **Data.** Kafka and Parquet readers, most of sequence packing, negative sampling, and feature hashing.
- **Rounding, XLA and multi-host execution.**
- **Convergence and prediction quality.** Those are empirical.

None of training-1, training-2 or training-3 is closed.
