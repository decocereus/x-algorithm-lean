# SimClusters index and serving

`SimClusters.lean` and `ScalaSource/` cover the code that builds SimClusters embeddings, merges the streaming index and scores posts against a source post. The obligations `simclusters-build-1` and `simclusters-serving-1` stay open.

The Scala is not retyped. `ScalaSource/Source.lean` holds 30 members copied verbatim from the pinned release. The Lean kernel parses each text into a syntax tree, and the theorems whose names end in `_run` are about running that tree. The parser and the evaluator reject syntax and calls that they do not know.

## Run the check

```sh
python3 -B checks/SimClusters.py UPSTREAM_ROOT
```

It needs only Python 3 and takes under a second. It compares all 30 members with the files under `UPSTREAM_ROOT`, checks that the three scoring methods declare the same constants and `parseTweetId`, and checks six other passages that the proofs rely on but do not parse. It does not compile Lean. `VerifyAll.py` does that.

## What is proved

`_run` theorems hold for any meaning of the floating-point operations. The results in `SimClusters.lean` use exact arithmetic in an ordered field, such as the real numbers.

| Area | Result | Theorems |
| --- | --- | --- |
| Default scoring method | Returns, best first, the top `min(maxNumResults, 1000)` posts that it read and that reach `minScore`. Holds for all six scoring rules and every hash order. | `original_run`, `original_best` |
| Optimized method | The same for four rules. It throws for the two rules that use the stored norm. | `optimized_run`, `optimized_best` |
| Experimental method | The same if `maxNumResults` is not negative. Otherwise it throws. | `experimental_run`, `experimental_best` |
| Exact cosine | `cosineSimilarity` is the dot product divided by both norms. | `cosine_run`, `published_cosine` |
| Error of the approximation | See below. | `published_error`, `approx_error` |
| Embedding | Keeps the best clusters with a positive score, ties by lower id. Cutting it later equals building a shorter one. | `embedding_built`, `truncate_built` |
| Decay | Adding positive events in any order is worth the sum of their decayed values. A value halves in one half-life. | `stream_eq_batch`, `half_life` |
| Index merge | One merge step keeps the best posts, although earlier steps threw posts away. | `merge_step`, `tracks_best` |

## How far the score is from cosine similarity

The scan reads some clusters of a post. It divides by the full source norm and by the norm `M` of the part of the post that it read. Let `T` be the post's full norm. With scores of at least zero:

- The score is too high by at most `1 - M / T`.
- It is too low by at most the part of the exact value that comes from clusters in which the post was not read.

So the result is neither a lower nor an upper bound for cosine similarity. Both bounds depend on the data, and the release has none, so nothing here says how large the error is at X.

- **A post read in one cluster gets the source's share of that cluster**, whatever its own score is (`one_cluster`). Home Mixer keeps posts above 0.5, so one shared cluster is enough if it holds more than half of the source norm.
- **The error can be as close to 1 as you like** (`error_near_one`). A score of 1 can belong to a post with almost no similarity.
- **A post equal to the source can be dropped while a worse one is returned** (`identical_post_dropped`). This is a theorem about the published method on a small index with complete lists. The scan reads two posts per list, the minimum score is 0.9, and only the post with similarity 24/25 comes back.

The two rules with a stored norm use the larger of `M` and the stored norm. If the stored norm is complete and fresh, the score is never above exact cosine (`stored_norm`).

## Findings in the published code

These come from reading the callers, except where a theorem is named.

1. **The stored norm is not decayed.** [`TweetJob`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/simclusters/simclusters_v2/summingbird/storm/TweetJob.scala#L168-L181) writes it when a post gets an event, and the index provider returns it unchanged. If the index scores are decayed when they are read, the score shrinks by the same factor as the scores (`stale_norm`). With the 8-hour half-life it halves in 8 hours without events. Plain cosine is not affected (`common_factor`).
2. **The optimized method has no case for the stored-norm rules.** It throws, and the controller turns any error into an empty reply. The default flag selects the original method.
3. **The merge keeps between `topK` and `1.2 * topK` posts.** The best `topK` are right. Entries after that can be worse than posts that were thrown away earlier, so a reader should not use them as a ranking.
4. **An empty side skips everything.** If one map is empty, the other comes back without decay, threshold or cut (`mergeTop_empty`).
5. **Cached lists can have different ages.** If that makes scores too large by factors between 1 and `c`, plain cosine changes by at most a factor `c` (`uneven_factors`). With the 15-minute and 10-minute cache lifetimes and an 8-hour half-life, `c` is about 1.04.

## What you have to accept

- `ScalaSource/Semantics.lean` gives the Scala fragment its meaning. It was written by hand. It covers wrapping integers, mutable maps with unknown iteration order, `return`, exceptions and stable sorting by `Double.compare`.
- `ScalaSource/Link.lean` states what library calls mean: Algebird 0.13 decayed values, Guava `Comparators.greatest`, Snowflake ids, the clock and Thrift records. None of these are in the release.
- Loops run under a bound that the theorems require to be large enough. Nothing is claimed for smaller bounds.

As a test of that meaning, I ran the embedded members in Lean and the published Scala, compiled with Scala 2.12.18, Algebird 0.13.10 and Guava, on 22,000 random inputs. They agreed, except for the order of entries with equal scores and 11 last-digit differences, all in the logarithm rule. Three deliberate changes to the Scala were each detected. This needs a JDK and is not part of `checks/`, so it is not registered as evidence.

## Which claims reach the parsed source

The [evidence review](SourceEvidence.md) identifies the Scala members that run from the exact upstream text. Formulas for error bounds, decay and ranking remain model claims. Neither kind of claim proves that the Lean interpreter implements all of Scala.

## What is not covered

- Rounding. No error bound for doubles is proved.
- How users and posts get clusters, the Scalding jobs, Storm batching, stores and caches. The batch side of the decay result is a plain sum, not `SimClustersOfflineJob`.
- The merge step when a side is empty, when `TweetJob` clears an update that is below the threshold, and the variant that filters by post age. That variant can remove posts without replacing them.
- `mergeClusterScoresWithUpdateTimes`, `buildClusterWithScores` and `updateScoreWithLatestTimestamp` have `_run` theorems in `ScalaSource/Decay.lean` but no further result.
- The Thrift service, request limits, timeouts and the configuration X uses.

[`Labels.lean`](../Labels.lean) and [`Retrieval.lean`](../Retrieval.lean) have earlier results on the same area for hand-written definitions.
