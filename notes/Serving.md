# Phoenix ranking server: what is proved

`Serving.lean` follows a ranking request through the Phoenix server at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`: IDs to embedding rows, history and candidates to batch rows, and outputs back to candidates. The network itself is a parameter. `Phoenix.lean` covers attention.

```sh
python3 -B checks/Serving.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 20 seconds.

A second, optional mode builds X's real `xai-recsys` crate with real Arrow and protobuf, and runs the Python parts under real numpy and numba. It needs `cargo` and `uv`, and downloads packages. The first build takes several minutes. Set `SERVING_WORKSPACE` to an empty folder to keep the build between runs.

```sh
python3 -B checks/Serving.py /path/to/x-algorithm --engine
```

This is a proof about a Lean model. The model was written by hand and compared with X's source on finite cases. No server, GPU or trained checkpoint was run.

## Findings

**1. Each candidate gets its own output back.** Reply i names request i's user, and its entry j is candidate j with output slot j (`candidate_keeps_its_output`). Batch size, other requests and leftover data do not change a reply (`batch_eq_alone`). This assumes the network treats each batch row separately.

**2. The 127-event boundary can be reached from request data in either format.** With 128 history slots and up to 16 candidates with nonzero IDs, one candidate reads another exactly when at least 127 of the last 128 events have both a post and an author ID (`quickstart_request_boundary`). `boundary_reached` gives requests on both sides, as protobuf and as Arrow. `notes/Phoenix.md` explains the attention part and why the published release cannot serve this layout without repairs. Nothing here says how X runs production.

**3. Protobuf and Arrow histories agree on IDs, but not on everything.** Rows with the same IDs fill the same slots with the same hashes (`columnar_eq_proto`). The differences:

- **Only the first Arrow batch is read** (`util.rs`, `reader.next()`). If a stream splits a history that fits, the newer part is lost (`later_batches_lost`). Home Mixer's own reader, `util/viewer_history.rs`, loops over all batches. Whether any sender splits a stream is unknown.
- **A readable stream with no rows wins** over a protobuf history in the same request, so the history is empty (`empty_stream_hides_sequence`). Only a stream that fails to parse falls back.
- **A missing or mistyped post or author column gives an empty history**, with no error to the caller (`missing_column_empties`).
- **The user ID can differ.** If the candidate set has user 0, the protobuf path uses the sequence's user and the Arrow path stays at 0 (`viewer_agrees`).
- **The Arrow path never fills the history's "author is NSFW" feature.** The protobuf path does (`util.rs:2524`), and so does the trainer (`recsys_batch.py:1799-1801`). A model trained with `enable_author_nsfw=True` would see a constant 0 here when served from Arrow. The setting is off by default, and a comment says the search run turns it on. Not modelled in Lean. The `--engine` mode shows it on one event.

**4. The demo prints the wrong probability.** The ranker returns log-probabilities (`model_runner.py:4528`). `reference/retrieve_then_rank.py:157` treats them as logits and applies the sigmoid again, so `P(fav)` shows p/(1+p). A true 0.30 prints as 0.23, and nothing prints above 0.50. The order is still right (`demo_understates`). Dropping the sigmoid and using `exp` would fix it.

**5. Some failures are silent.**

- Candidates past `candidate_seq_len` are missing from the reply, with no error (`reply_entry`). Home Mixer may send 2,800 and the launcher's default is 1,400. The deployed value is unknown.
- Outputs with NaN are logged and still sent as a success.
- An embedding index past the end of the table reads row 0, which means "no ID".
- A candidate with ID 0 removes the search query from every later candidate (`query_reaches`). This matters only when the query embedding is on. It is off by default.

**6. Rows without a request keep an earlier request's data.** The batch buffers are reused and not cleared. Split media arrays are cleared only on devices that have a request in this batch (`empty_shard_keeps_old`). Nothing from these rows reaches a reply.

**7. ID hashing needs wrapping arithmetic.** Post IDs of today's size overflow 64 bits when multiplied by the published key (`published_hash_overflows`). The engine is built in release mode, which wraps like the trainer. A build with overflow checks would panic.

## Theorems

| Area | Result |
|---|---|
| Hashing | Server and trainer pick the same row: `hash_matches_training`. Row 0 means no ID: `hash_zero_iff`. User, post and author rows never overlap: `tables_disjoint`. |
| History | Usable events among the last H, oldest first, from slot 0, then zeros: `protoHistory_eq`, `history_eq`. |
| Candidates | Candidate j is in slot j, extras are cut, the rest is zero: `candidateRow_slot`, `unused_slot_is_zero`. |
| Batches | Smallest bucket that fits: `selectBucket_fits`. Request i fills row i: `copyRows_eq`, `shard_request_row`. |
| Replies | A request past the last row gets an error, never another request's scores: `serve_eq`. Requested actions keep their order: `requested_actions`. An empty candidate list gets an empty reply. |
| Expired requests | They get an error and do not shift anyone's result: `drain_answers_each`. |
| Embeddings | The parallel lookup equals a plain lookup: `gather_eq`. Candidate j's embedding comes from its own hash: `candidate_embedding`. |
| Several users in one row | Padding adds less than a block and fills whole blocks: `histLen_spec`. The row fits: `cu_spec`. Candidates never share a token or land on history: `packed_slots_distinct`. |

## Assumptions

- Row i of the network's output depends only on row i of its input. `Phoenix.lean` proves this for the attention model, not for the compiled GPU program.
- Hash tables have at least 2 rows, offsets stay below 2^31, and posts use no more rows than the post table has. The retrieval configs without post embeddings break the last one.
- Arrow reading is modelled as an error before the first batch, or a list of batches.

## How it is tied to the source

| Part | Evidence |
|---|---|
| ID hashes | X's Rust functions and X's Python `_hash_ids_batch`, both compared with Lean, including IDs that overflow. |
| History, candidates and the choice of format | X's loops and the selection block from `handle_request`, on 528 requests. They cover absent, empty, broken, split and mistyped Arrow data, and 126 to 500 events. |
| Batch copies | X's whole copy block. All 42 plain request fields reach the array of the same name. |
| Replies, expired requests, bucket choice | X's reply loop, `is_expired` with the last filter of `dequeue`, and `select_bucket`. |
| Embedding lookup | X's `embedding_gather_into` with the copy routine for this processor. X's slice bounds are evaluated against X's join order. |
| Several users in one row | X's `pack_batch`, on a small stand-in for numpy. |
| Demo formula | X's expression, evaluated on log-probabilities. |
| NaN handling | Read from the syntax tree. |

The Rust text runs with stand-in types for Arrow, protobuf and rayon. The branch for an Arrow stream with no rows is shortened to the fields compared. The check plants 16 faults in X's text and fails if any goes unnoticed. The comparison also caught a mistake in an earlier version of this model, which said split media arrays are always cleared.

## Not covered

- Tonic, tokio, channels, locks, admission limits, cancellation, pyo3 and device transfer.
- That the loaded embedding table and weights equal the checkpoint.
- Output heads, calibration, float conversion and rounding.
- Actions, dwell time, timestamps, counts and other history features, null Arrow values, reply features and compact packed layouts.
- Retrieval replies. A user who does not fit gets an empty reply there, not an error.
- How Home Mixer matches replies to posts. That client is not in the release.
- The token order in `quickstart_request_boundary` was read from `recsys_model.py`. This check does not compare it.
