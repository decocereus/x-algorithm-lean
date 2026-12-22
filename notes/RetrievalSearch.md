# Two-tower search, from scores to reply

`RetrievalSearch.lean` follows one Phoenix retrieval request at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`: masking, top-k, joining the datasets, the cut at `top_k`, and home-mixer's first filter. It builds on `Retrieval.lean` and has 58 theorems.

```sh
python3 -B checks/RetrievalSearch.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 20 seconds.

Everything here is about which posts one search returns. It says nothing about what a user sees. Ranking, 21 more filters, visibility rules and blending come later.

## Which path a published request takes

| Setting | Published value | Effect |
|---|---|---|
| `--large_k` | 10,000 | Rows kept by each dataset search |
| `PhoenixMaxResults` | 1,000 | Results home-mixer asks for |
| `PhoenixColdStartMaxResults` | 200 | Passed to the retrieval client. No published engine code reads it. |
| `PhoenixRetrievalDatasetTopK` | empty | No per-dataset sizes. No published engine code reads them either. |
| `--retrieval_dataset_types` | HOME | A cold list is added when the table has cold rows and the topic filter is off |
| `--enable_bloom_filter`, `--enable_topic_filter` | off | |
| Fast path, int8 table, unordered kernel, cold age limit | off | Nothing published turns them on |

So the published Python launcher searches the whole table with a mask. X also exports the model for a native host. For a split home table, that export insists on fixed-size windows instead of the mask. The window search is covered below, but the host that builds the reply is not published.

## Findings

**The cold list changes no candidate.** HOME already includes the cold rows.

- With 1,000 or more home posts, HOME fills the reply and the cold list is cut off entirely (`default_home_reply`).
- With fewer, the cold list only repeats posts HOME has returned (`cold_entry_is_repeat`). It can even list a hot post as cold, because the cold search also runs out of rows (`cold_repeat_example`).
- `DropDuplicatesFilter` runs first in home-mixer and keeps the first copy, which is labelled HOME. The candidates are the same as if the cold list had never been searched, whatever other sources return (`home_table_cold_is_noop`). Only the `retrieval_sources` record differs.

A cold post therefore has to win a place in HOME's top 1,000. Asking for 200 cold results does not reserve any, unless unpublished code does so.

This does not decide whether a post later gets a cold-start boost. `author_cold_start.rs` uses age, views, followers, language and position. It does not read the retrieval label.

**Excluded posts are returned only when the search runs short.** The condition is fewer allowed posts than `min(top_k, rows)` (`excluded_returned_iff`). It is `top_k` that counts, about 1,000, and not the 10,000 used inside the search.

- The published home table holds only cold, hot and padding rows. The reply drops padding, so a HOME request cannot return an excluded row (`padding_never_returned`).
- A topic with fewer than `top_k` matching posts returns off-topic posts at the lowest score (`topic_shortage_example`). For narrow topic requests, home-mixer's `TopicIdsFilter` removes posts without a matching topic later.
- The Bloom filter applies to ads rows and behaves the same way.

Corpus sizes are not published, so how often this happens is unknown.

**The fast path can differ from the mask.** If a table stores unsplit HOME rows next to only cold rows, the fast path skips the cold ones (`fast_home_can_differ`). The published home table is not like that.

**The unordered GPU kernel would break the published reply.** Its documentation says the output is unordered, and `reply` cuts without sorting (`unordered_cut_loses_best`). It is off by default. The export tells the native host about it.

## Theorems

| Area | Result |
|---|---|
| Whole request | `home_request_contract`: on the mask path, for any table where HOME rows have a post ID and a score above the mask value, the reply has at most `top_k` entries. With enough allowed rows it is exactly the best `top_k`, best first. |
| Masks | Dataset, Bloom and topic masks act as one (`mask_twice`). Allowed rows come first and are the best ones (`mask_filter`). If any is missing, k was reached (`mask_exhausts`). |
| Fast path | Returns the allowed rows of the mask search and nothing else (`fast_path_agrees`). HOME's range is exact for split tables (`homeUnion_exact`). |
| Shards and windows | Each window covers its dataset's rows (`window_covers`), and the merged result is the best of the whole table (`strided_search`). The window must be at least as large as the dataset. The export does not check that. |
| Int8 | Scores are within `n * max\|u\| * max\|p\| / 127` of the exact dot product (`int8_error`), and int32 cannot overflow up to width 133,000. If every score is within `e`, no missed post beats a returned one by more than `2e` (`approximate_topK`). |
| Mixture scoring | Moving the adapter from the post to the user gives the same dot product (`kernel_dot`), and the stored tables give the right norm (`kernel_norm`). A mixture score lies between its smallest and largest component (`mixture_between`). |

## What was run

The check pins 18 source files and runs X's own code on small random tables: the dataset ranges and targets, the whole `forward` method, `reply`, the response conversion and `deduplicate`. Lean must give the same rows, scores, reply and candidates.

| Part | Cases |
|---|---|
| Mask path, one user each | 3,490 |
| Fast path (474 with cold rows trimmed) | 1,719 |
| Windows over the whole table | 1,192 |
| Windows per shard | 1,134 |
| Mixture scoring | 300 |

The first two rows include Bloom and topic masks, int8 tables, several table slots and 1, 2 or 4 shards. In X's code, excluded posts reached the reply, posts repeated, the cold list was cut off, and hot posts were listed as cold. Tables had at most 20 rows, so those counts say nothing about production.

As a one-off test, 26 single changes were made to copies of the source. 24 were caught, two of them because the changed code crashed. One of the others has no effect, because `forward` checks the same condition again. The last changed the mixture gate, which is an input here. An earlier version also missed a change to the age limit, so the random cases were adjusted.

## Assumptions and gaps

- **JAX was replaced.** The Python code ran on exact fractions, with threads as devices. XLA, GPU kernels and float rounding were not tested. The bounds do not include bfloat16 rounding.
- **The published home config scores with a mixture kernel that runs only on a GPU.** It was not run. Its algebra was compared before the square root, with powers of two in place of `exp`.
- **Inputs.** User and post vectors, the gate network and corpus contents are arbitrary. No theorem says a returned post is relevant.
- **Scores are finite.** NaN is not covered.
- **Unpublished code.** The retrieval client between home-mixer and the engine, the native host, `quality_factor` and deployed settings. That 1,000 arrives as `top_k` is an assumption.
