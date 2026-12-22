# Candidate retrieval: what is proved

`Retrieval.lean` models how the published X code finds candidate posts, at xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`: the Thunder in-network store, SimClusters, Phoenix two-tower search, the semantic-ID index, phoenix-rankall, and the home-mixer sources and hydrators around them.

```sh
python3 -B checks/Retrieval.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It takes about 10 seconds.

The proofs are about a Lean model written by hand from the source. Some functions are also run from X's source and compared with the model on random small inputs. That is testing, not proof, and nothing here says how the deployed system behaves.

## Findings

Each was found by reading the source and then proved in the model. The last column says whether X's own code was also run on the case.

| Behaviour | Lean | Source run |
|---|---|---|
| **Phoenix search can return posts it meant to exclude.** Excluded rows get the lowest possible score but stay in the search result. One reaches the reply only when fewer allowed posts exist than the request's `top_k`. For the published home table, the only such rows are padding, which the reply drops. A narrow topic or Bloom filter can still run short. | `masked_leak_iff`, `masked_row_served`, and `excluded_returned_iff` in [RetrievalSearch](RetrievalSearch.md) | Yes, in RetrievalSearch |
| **The separate cold-start list adds nothing.** The home dataset already includes cold rows, and the reply is cut after joining the datasets. A full home list removes the cold list. A short one repeats posts already returned, and home-mixer's first filter drops the repeats. | `reply_starves`, `reply_repeats_cold`, and `home_table_cold_is_noop` in [RetrievalSearch](RetrievalSearch.md) | Yes |
| **A full video timeline hides a post elsewhere.** Dropping a post from the video timeline deletes its stored payload, so it disappears from the author's ordinary posts too. | `video_overflow_hides_original` | Yes |
| **A redelivered repost can be returned twice** by Thunder, after a video overflow and the deletion of its source. | `redelivery_can_duplicate` | Yes |
| **Rejected replies use up the scan budget.** Thunder looks at 500 recent posts per author and applies the reply rule afterwards. If all of them fail, the author contributes nothing. | `scan_budget_starves` | Yes, with a budget of 3 |
| **An acknowledgement can move ahead of a saved snapshot.** The model commits a batch that arrived during the save. Committing only the snapshot's position prevents that gap. [Whether a restart would skip those events](Counterexamples.md#retrieval-index-2) depends on how the unpublished client handles the 12-hour replay setting. | `commit_can_outrun_dump`, `safe_commit` | No |
| **The in-network flag uses the author known before hydration.** If a source leaves the author unset, a followed author's post is marked out of network. Whether a deployed source does this was not established. | `in_network_uses_snapshot`, `unset_author_marked_out_of_network` | No |
| **Some failures look like empty results.** A failed core-data call makes the SimClusters source succeed with no posts. A shared-cache error silently drops a seed. | `hydration_failure_empties`, `shared_error_is_silent` | No |
| **The cold-start age limit is soft.** If too few posts are young enough, older ones stay. The limit is off by default, and when on it changes only the cold list of the fast path. | `trimStart_spec` | Yes |

The published engine and `model_runner.py` contain no reader for the request fields `excluded_post_ids`, `excluded_posts_bloom_filters`, `num_cold_start_to_retrieve` or `dataset_top_k`. They appear in the proto files, and home-mixer passes matching values to its retrieval client. Production may handle them in code that was not published, such as the native host that X exports models for.

## Theorems

| Area | Result |
|---|---|
| Selection | Any descending sort then take k: size, order, membership, and nothing left out scores higher. Tie order is left open. Top-k over shards, then over the merged lists, is a global top-k (`topK_of_shards`). |
| Merging | The SimClusters rotating queue and the semantic-ID round-robin are the same algorithm, up to the cut-off (`roundMerge_eq_queueMerge`). Output has no repeated ID and loses none before the cut-off. |
| Thunder | `thunder_contract`: after any sequence of inserts and deletes, for any timeout and tie order, a non-video reply is newest first, within its limits, and holds only followed, unblocked, recent, undeleted, non-excluded posts that pass the reply rule and are not reposts of the viewer. A deleted post never returns while its tombstone is kept (`deleted_never_returns`). |
| Semantic-ID index | Keys are injective, and the binary-search range is exactly the posts sharing the prefix. For one seed, results go from the longest shared prefix to the shortest, newest first within a level (`retrieveForSeed_spec`). A whole reply has no repeats and no seeds (`retrieve_spec`). If the reply is not full, nothing found was lost (`retrieve_complete`). |
| SimClusters | Scores do not depend on the order of clusters. Squared cosine is at most 1 (`cosine_le_one`). Age window, exclusions, score threshold, per-seed quota and total limit hold (`annReply_spec`, `assemble_spec`). |
| Two-tower | Dataset ranges hold exactly their own rows (`datasetRanges_exact`). When the fast path searches the same rows as the mask is in [RetrievalSearch](RetrievalSearch.md). Sharded rows cover the table. If the reply is not full, every nonzero row that was selected is in it (`reply_complete`). |
| Sources | Which sources run for each request type. An in-network request reads only Thunder, and a cached request only the cache. A failed source adds nothing and does not affect the others (`failed_source_is_absent`). |
| Hydrators | They never add, drop or reorder candidates. A failed or wrong-length result changes nothing (`hydrate_preserves`, `failed_hydrator_is_identity`). Cached fetches equal direct ones if the cache is correct (`fetchCached_transparent`). |
| phoenix-rankall | Engagement counts merge the same way in any order, with repeats. A restart keeps every post in its window (`restart_lossless`). The favourite trigger fires at most 30 times for a post below 2^30 favourites, while the cache keeps its last count (`trigger_count_bound`). `home_index_iff` gives the exact rule for the home index. |

## How it is tied to the source

The check requires 34 source files to match their SHA-256 hashes and finds 62 constants and expressions in them. It rejects compiler warnings, `sorry`, `native_decide` and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Then it compares:

| Part | Evidence |
|---|---|
| Thunder insert, delete, scan and read ([post_store.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/posts/post_store.rs#L97)) | X's Rust, 1,503 cases. Limits lowered to 4 posts per timeline and 3 scanned, and a fixed clock. |
| Semantic-ID index, whole file ([index.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/crates/serving/xai-recsys-sid-retrieval/src/index.rs)) | X's Rust, 1,500 cases |
| SimClusters merge ([simclusters_source.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/sources/simclusters_source.rs#L338)) and signal selection ([engagement_signals.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/models/engagement_signals.rs#L42)) | X's Rust, 1,500 cases each |
| Two-tower reply for one user ([python.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/crates/serving/xai-recsys-engine/src/python.rs#L783)) and rank labels ([phoenix_request.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/home-mixer/util/phoenix_request.rs#L93)) | X's Rust, 1,502 and 1,500 cases |
| Engagement count merge ([record.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/processor/record.rs#L66)) | X's Rust, 1,500 cases |
| Dataset ranges and cold-start trim ([model_runner.py](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/inference/model_runner.py#L4664)) | X's Python, 808 and 1,498 cases, with a small stand-in for numpy |
| `nextPowerOfTwo` ([favoriteEventProcessor.strato](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/columns/favoriteEventProcessor.strato)) | Formula rewritten in Python doubles, 88 cases. The Strato code was not run. |
| SimClusters scoring ([Scala](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/simclusters/simclustersann/candidate_source/ApproximateCosineSimilarity.scala)) | Read only |
| Two-tower masking and top-k ([JAX](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix/xrex/models/recsys_two_tower_model.py#L193)) | Read only here. Run by `checks/RetrievalSearch.py`. |
| Source gates, [hydrators](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/candidate-pipeline/hydrator.rs#L267), request limits and final sort in [thunder_service.rs](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/thunder/thunder_service.rs#L152) | Read only |
| [Kafka commits](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall/src/pipeline/mod.rs#L98), snapshot windows, [Strato index rules](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/phoenix-rankall-strato/columns/phoenix_rank_all/phoenixRankAllCandidateProcessor.strato) | Read only |

The Rust runs use stand-ins for `DashMap`, metrics, protobuf types and array views. Request timeouts are proved over but not run.

As a one-off test of the check, 13 single changes were made to copies of X's Rust excerpts. The random cases caught all 13. An earlier version missed a changed scan budget because its test limits never reached the budget. The limits were corrected.

## Assumptions

- **Numbers.** Times and IDs are unbounded. Scores that are only compared stand for finite floats without NaN. SimClusters arithmetic is exact, so `cosine_le_one` says nothing about rounding. Int8 search error is bounded in RetrievalSearch. Bfloat16 rounding is not modelled.
- **Library sorts.** `lax.top_k`, the GPU `top_k_by_key` and Rust's unstable sorts are trusted to return a correct top-k.
- **Concurrency.** Each Thunder insert, delete and read is one atomic step. Interleaved access to its maps is not modelled.
- **Data.**
  - A post ID always has the same author, time and kind.
  - A post is deleted no earlier than it was created.
  - A cluster lists a post once, and the semantic-ID index has unique post IDs.
  - User 0 is not followed.
- **Services.** The post store, semantic-ID service, nearest-neighbour service, caches, Kafka and Strato are inputs. Their replies are assumed to line up with the request where the code relies on that.
- **Learned parts.** Embeddings and scores are arbitrary inputs. No theorem says a retrieved post is relevant.

`allPosts_nodup` needs timelines without repeats. That is not an invariant of the store, as `redelivery_can_duplicate` shows.

## Not covered

- Thunder: the trimming loop, startup (`finalize_init`) and Kafka intake as code. Trimming one timeline is modelled. The video request path has no counterpart of `thunder_contract`.
- Sources: Jetfuel, following-night-owl, reverse-chronological, push-to-home, who-to-follow, ads, prompts and surveys. The tweet-mixer age rule and the cached-posts threshold are also missing.
- Hydrators: core data, in-network and the shared framework are modelled. The other candidate hydrators and the query hydrators are not.
- Two-tower: the model itself, training losses, table loading (`RetrievalDataset.load_rows`) and `cold_pool_filter`. [RetrievalSearch](RetrievalSearch.md) covers masked, sharded, int8 and mixture search.
- SimClusters: the jobs that build embeddings and cluster indexes.
- phoenix-rankall: record metadata other than counts, the configured window lists, and the topic and AI-video indexes.
- Any end-to-end run, trained model, GPU or production setting.
