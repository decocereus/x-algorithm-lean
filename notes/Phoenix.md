# Phoenix ranking: what is proved

`Phoenix.lean` models the Phoenix ranking transformer at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`: token layout, attention kernels, forward pass, losses and the sparse embedding step. Weights, widths, depth and block size are arbitrary.

```sh
python3 -B checks/Phoenix.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 15 seconds.

A second, optional mode runs X's kernels and nano ranking model under JAX on CPU. It takes about 12 seconds once the packages are installed.

```sh
uv run --isolated --no-project --python 3.12 --with jax==0.8.1,dm-haiku==0.0.16,orbax-checkpoint==0.9.1,optax,chex,numba,flatbuffers,grpcio-tools,pyarrow,aiokafka,pandas,pyserde,cloudpickle,zstandard,filelock,opentelemetry-sdk,opentelemetry-exporter-otlp-proto-grpc,prometheus-client,psutil \
  python -B checks/Phoenix.py /path/to/x-algorithm --model
```

This is a proof about a Lean model. The model was translated by hand, and parts of it are compared with X's source by running that source. It is not a proof that the deployed system behaves this way.

## Findings

**1. In the documented ranking setup, candidates can see each other once a user has 127 valid recent events.** The README says a candidate's score depends only on the user and that candidate. The inference kernel guarantees this only when the history region ends on a 128-token block boundary. The ranking command in `phoenix/QUICKSTART.md:139-151` has 2 prefix tokens, 128 history slots and 16 candidates, so candidates start at token 130.

- **Exact boundary.** The engine takes the last 128 submitted events, skips those with a zero post or author ID, and packs the rest from slot 0 (`crates/common/xai-recsys/src/util.rs:2421-2428`). With 126 left, history ends at token 127 and candidates are isolated. With 127, it reaches token 128, which shares a block with every candidate, and each candidate reads all 16. `quickstart_boundary` proves both directions, whatever the prefix tokens hold.
- **It counts the window, not the total.** A user with 1,000 valid events followed by 2 invalid ones has 126 (`window_counts_recent`).
- **Below the boundary,** the full model output does not depend on the other candidates, under the assumptions listed below (`quickstart_isolated_below`).
- **Training isolates at any history length** (`quickstart_train_isolated`).
- **X's kernel source at that shape, equal logits.** From 127 events, a candidate gives 15/256 of its attention to the other 15 in serving and 0 in training. At 126 both are 0.
- **X's nano ranking model, X's config code with the QUICKSTART overrides, random weights.** Changing only the other 15 candidates' embeddings changes 0 of candidate 0's 72 outputs at 126 events and 40 at 127. With the unpacked training kernel it changes none at either.

Limits of this finding:

- **The published release cannot serve this as is.** See finding 3. The result needs those defects repaired.
- **No server, GPU or trained checkpoint was run.** The size of any score change with real weights is unknown. That some output changes is shown for examples, not proved for all weights. Nothing here says how X runs production.
- **It depends on the GPU.** `recsys_attention.py:88-150` uses this kernel on every supported GPU except the H100. The H100 kernel reads all 256 slots whatever the history length (`fa3_quickstart`). That comes from its source text, not from running it.
- **It depends on the layout.** The 1,022 + 2 token flagship layout is aligned, and isolation holds for it. `configs/xrecsys.py:59-71` requires prefix plus history to be a power of two, but the command's overrides are applied after that check.
- **The demo can reach it.** X's session generator gives the first three users of `reference/retrieve_then_rank.py` 469, 500 and 47 events, so two of them fill the window. This was a one-off run. `bench.py` sends 3 events and does not reach it.

**2. Training and serving treat padded history differently.** The training kernel masks empty history slots. The inference kernel reads every slot up to the end of the last block that holds history (`infer_reads_padding`). Zero embeddings still take softmax weight, so the outputs differ (`padded_history_changes_output`). The kernels agree when those blocks have no empty slot (`train_eq_infer`). On H100 both paths read padded history whatever `attend_padded_history` says (`fa3_mask_attends_padding`).

**3. The documented ranking command cannot start from the published release.** There are two causes.

- `phoenix/xrex/models/recsys_model.py:4497` has a `pass` inside a parameter list, so the file does not parse. The other 258 Python files under `phoenix/` do.
- Three modules are imported at the top of files the server loads, but are not in the release: `xrex.data.user_debias_feed` (`recsys_batch.py:94`), `xrex.inference.worker_shm` (`h2d.py:19`) and `xai_logging_utils` (`log_util.py:13`). `pyproject.toml` does not declare the last one either.

The check confirms both. It repairs the first in memory, or in a private copy for `--model`.

## Theorems

| Area | Result |
|---|---|
| Layout | Segment IDs, padding to 128, right-anchored positions. The t-th most recent event always gets the same position, and all candidates share one (`recency_position`, `candidate_position`). |
| Read sets | Exact keys each query uses, for any length and block size: `train_reads_iff`, `infer_reads_iff`, `fa3_reads_iff`. Block skipping loses no history (`history_below_hub`). |
| QUICKSTART layout | Candidates see each other exactly when the window holds 127 or more valid events: `quickstart_boundary`. General form for any boundary and block size: `infer_reads_candidate_iff`. |
| Isolation | `request_isolation_train`: any boundary, any padding content. `request_isolation_infer`: aligned boundary, same content in padded slots. Other candidates may change in number, content or validity. Holds through every layer, including the candidate-only tail. |
| Slots | `slot_invariance`: moving a candidate to another slot past the history leaves its output unchanged. |
| Packing | `packed_eq_standalone`: a packed user gets the same output as alone. |
| Softmax | `online_softmax`: the running-max block loop equals Σ E(x)v / Σ E(x), for any block split. |
| Shapes | Tensors are indexed by `Fin`, so shapes are checked by type. `col_injective`: no two heads share a projection column. |
| Losses | Padded rows and masked heads contribute nothing. Losses are nonnegative and bounded. A shared normalizer makes microbatch losses add up, and separate ones do not (`microbatch_sum`, `microbatch_mean_differs`). Huber, relative labels, CREAD decode range. |
| Training step | Rejected steps keep state. The dense and embedding gates are separate. Untouched embedding rows stay fixed. An Adagrad step is at most lr·√width. Clipping respects its limit. The soft-sign cap keeps logit order. |

Two smaller facts from the losses. The multi-action loss divides by the number of candidates, not by actions, so it is a sum over actions (`multihot_sums_heads`). The continuous losses mask by multiplying with zero, so a NaN label on a masked row still gives a NaN loss (`nan_label_escapes_mask`).

## Assumptions

- **Arithmetic.** The forward pass uses abstract operations. Nothing assumes they are exact or associative.
  - Isolation and packing need one law, `MaskAbsorbs`: a masked weight times a finite value does not depend on that value. In float32 this holds up to the sign of zero, because exp(-0.7 · max) is 0.
  - They also need every value vector to be finite (`Tame`). `tame_is_needed` shows a NaN in a masked token reaching the output.
  - `slot_invariance` and `train_eq_infer` need more (`Drops`): no NaN or infinity anywhere, and left-to-right sums.
  - `toy_drops` and `nanToy_absorbs` show these laws can be met. That float32 meets them is argued, not proved.
- **One number type.** Mixed bf16 and float32 casts are not separate operations in the model.
- **Softmax.** `online_softmax` is exact algebra over a field with E(a+b) = E(a)E(b). The real exponential fits. There is no rounding bound.
- **Embeddings are inputs.** The isolation theorems assume a candidate's input embedding does not depend on other candidates. That code was not modelled.
- **Loss primitives.** Log-sigmoid and square root are inputs, constrained by sign and by s² = x.
- **H100.** `fa3_isolation` pairs the H100 key schedule with the v2 recurrence. The real kernel uses base-2 exponentials, a -inf mask and no floor of 1 on the maximum.

## How it is tied to the source

| Part | Evidence |
|---|---|
| v2 training and inference kernels | X's functions run in Python on small blocks. 5,028 query rows match the Lean read sets and a direct softmax. |
| Packed training kernel, v1 | 1,701 query rows match, with equal query and key blocks as on the A100. |
| Other packed training kernels | The nano config trains on packed rows. GB200 and GB300 use v1 with 64-token key blocks. H100 and H200 use a separate v2 kernel with 32-token key blocks. `--model` runs all three at the QUICKSTART shape, and none lets the other candidates change candidate 130. Not modelled in Lean. |
| History packing | X's Rust loop, compiled with stub types and cut after the line that stores the post ID. 207 event lists match in order, position and count. The columnar path (`util.rs:2975-2985`) was read only. |
| QUICKSTART boundary | Attention weights from X's kernels at 0, 126, 127 and 128 events. `--model` repeats 126 and 127 in JAX. |
| Segment IDs, positions, padding, H100 training mask | 6,402 cases match. |
| Multi-action, Huber, relative-label and CREAD formulas | 160 exact rational matches. BCE values are inputs. |
| Layer order, projections, RoPE, norms, feed-forward, tail, cap, Adagrad, clipping, step gates | Read and transcribed by hand. File hashes are pinned. |
| H100 inference kernel | Read only. |

The script also breaks the kernel source in two ways and requires both to be caught.

What `--model` replaces: the syntax error is repaired, protobuf code is generated, and the three absent modules and the Rust engine are stubs. Kernels run in JAX's Pallas interpreter. The packed v2 kernel's two GPU instructions become `exp2` and `1/x`. Five arrays that start at zero get small random values, because a zero output layer would hide any difference. Token embeddings are random inputs, so no embedding table or feature hashing is involved.

## Not covered

- Gradients and the custom backward kernels.
- CuTeDSL kernels, including the candidate-only kernel, FP8 and sharding. Packed kernels with 64- or 32-token key blocks.
- Feature preparation beyond which history slots are filled, user and post embedding reduction, and per-token value scaling in packed batches.
- Gated feed-forward, attention output gate, separate q/k/v projections, post-norm-only layers and biases.
- Muon, AdamW, learning-rate schedules, weight decay, accumulator decay and stochastic rounding.
- EGMN, Tweedie, weighted cross-entropy and binary-threshold losses, the page model and the critic.
- The candidate-set block beyond its mask and zero-initialized scale. It lets candidates interact when enabled, and is off by default.
- Prediction quality, trained weights and production settings.
