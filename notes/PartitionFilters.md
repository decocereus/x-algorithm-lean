# The other 19 filters only leave posts out

[EarlySelection](EarlySelection.md) follows a request from the hydrated posts to the scorers. It runs three of the 22 filters from their texts. Of the other 19 it assumed that what one keeps is a sublist of what it got (`Thins`). `PartitionFilters.lean` is to prove that from the 19 texts of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`, and to state the request again without the assumption.

```sh
python3 -B checks/PartitionFilters.py /path/to/x-algorithm          # needs lean 4.37.1 and rustc
python3 -B checks/PartitionFilters.py /path/to/x-algorithm --text   # needs neither
```

**Status: draft. The core is checked, the statements are not.** Lean has checked that the analysis accepts the 19 texts and that it is right for every text it accepts. The step from there to the runner has not compiled, and so neither has `PartitionFilters.lean`, which states the results below under their public names. The claims are at `differential` and `model`. None closes an obligation. No person has reviewed the work.

Run [51461664603](https://github.com/decocereus/x-algorithm-lean/actions/runs/51461664603) on Linux checked commit `7728cbc6` with Lean 4.37.1 and Rust 1.97.1. It was the first with all ten modules. The comparison passed. The proof job did not.

| Part | Result |
| --- | --- |
| `Reader`, `Meaning`, `Source`, `Thin`, `Partition`, `Examples`, `Published` | Compiled, audited and replayed. No axioms besides `propext`, `Classical.choice` and `Quot.sound` |
| `Wired` | Failed on one line of `outcome_ok`. Lean gave a `match` in it another type than the one it had. The line was not needed and is gone. Not compiled since |
| `Met`, `PartitionFilters` | Not tried, since they import `Wired`. Never compiled |
| Texts | The 19 match upstream, and 84 altered copies do not. Of 321 edited texts 302 are refused, and 19 are read and not accepted |
| Reader | Lean and the copy in Python read 344 texts alike, and give the same lists in 12 worlds each |
| Compiled Rust | The kept posts were in order in 2,400 requests. The filter was on in 1,985 of them and off in 415. For each of the 1,985, some answers give both lists |
| Removed posts | In one more request `TopicIdsFilter` kept 3 and removed 2, then 1 |
| Edited filters | The four broke the order in 109, 118, 45 and 52 requests |

So these are checked: `read_count`, `read_names`, `all_thin` and `listed_thin` for the 19 texts, `thin_result` and `keeps_sublist` for any text, and `partition_text`. `kept_is_a_sublist` puts `listed_thin` and `thin_result` together in two lines. That step is not checked yet, and neither is `Thins`.

## The result

`kept_is_a_sublist`: take a filter that the parsed constructor lists, other than the three. If a call of its `filter` comes back, **the kept posts are some of those it got, in the same order and unchanged**. This holds for any posts and any answers of the world, also for answers that no request can give. It is about the texts as `Meaning.lean` reads them, and not about compiled Rust. A call that does not come back panics or runs forever.

`request_to_scorers`, not compiled yet, has the conclusion of the theorem of that name in `EarlySelection`: the scorers get some of the hydrated posts, with no id and no original twice. It does not assume that the 19 filters keep a sublist. They are answered by their texts (`partitionLeaves`), in the meaning of `Meaning.lean`.

No counterexample turned up. All 19 keep a sublist. **Only the order of the kept posts is claimed.** `TopicIdsFilter` splits twice and puts the second removed posts behind the first. `removed_can_be_out_of_order` shows this for the reading, in an abstract world with made-up answers. It is not a request. Step 4 of the check gives compiled Rust a request with three posts, and it removes 2 and then 1.

| How the text ends | Filters |
| --- | --- |
| One partition | `CoreDataHydration`, `NewUserSoftNsfw`, `NonNsfwConsumerSoftNsfw`, `Age`, `SelfTweet`, `OONNsfwSimclusters`, `IneligibleSubscription`, `PreviouslySeenPosts`, `PreviouslyServedPosts`, `AuthorSocialgraph`, `Video`, `InventoryHoldout`, `FavHoldout`, `FairShareRanking` |
| One partition, into two variables | `ZeroFavCodivert` |
| All posts back at once, or one partition | `PreviouslySeenPostsBackup`, `ViewerMutedKeyword` (in `block_in_place`), `NewUserMinEngagement` |
| Up to two partitions, or all posts back | `TopicIds` |

## How it works

1. **Read** (`Reader.lean`). `readImpl` takes the whole `impl Filter` block. It gives the type name, the parameter with the posts, and a `Code`: the statements that touch posts and the branches between them. Anything it does not know gives `none`. Other statements stay as tokens. These may not name a variable that holds posts, except as a whole argument `&x`. They may not return, use `?`, `unsafe` or a macro other than `vec!`, `format!` and `matches!`. An `impl` with any function besides `enable` and `filter` is refused, so none of the 19 replaces `Filter::run`.
2. **Run** (`Meaning.lean`). `Code.exec` runs a `Code` for any type of posts. A `World` answers each condition, each question of a partition, and whether a statement panics or never comes back.
3. **Analyse** (`Thin.lean`). `Code.check` notes which lists are known to be sublists. `sound` proves it right for every `Code` and every world. It is not about the 19 texts.
4. **Apply** (`Published.lean`). The kernel reads the 19 texts and runs the analysis on them. It compares the names from the `impl` lines with those of the parsed constructor. A list of names alone proves nothing here: a name without a text that passes makes `listed_thin` fail.

The reader has no rule that a filter keeps a sublist. `partitions_can_reorder` has a text that puts removed posts back behind the kept ones. It is read, it turns 1, 2 into 2, 1, and the analysis does not accept it.

## What is trusted

- **The meaning of the statements is written by hand.** `Meaning.lean` says what `let`, `return`, `if`, `extend`, an assignment and a partition do to a list. The 19 texts are not run by the interpreter of `Bridge`.
- **That a kept post is unchanged** is part of this meaning. A `World` says yes or no about a post and has no way to change one, so no theorem looks at the fields. The reason is the reader, which refuses writes, and Rust's rules below.
- **`Iterator::partition`** asks once for each post, in order, and keeps the order. For `FilterResult::partition` this follows from its own text (`partition_is_a_cut`), read by `Bridge`. That theorem is about finished runs of that interpreter on lists of values. It says that some answers give the two lists, not that they are those of the filter's own question. And `exec` is not proved to be an instance of it.
- **Rust's rules for safe code.** A statement that does not name an owned vector cannot change it. `&x` gives no write access. The question of a partition gets `&PostCandidate`. The check finds no cell, lock, atomic or `unsafe` in `candidate.rs` and the 19 files. At this commit, no Rust file in `home-mixer` or `candidate-pipeline` has `unsafe`. Some fields have types from crates that are not published, and some of the called functions are in such crates. Nothing here looks into them.
- **Names.** `Vec`, `FilterResult`, `tokio` and the macros mean what they usually do. The check looks at the imports and for other definitions of these names in the same file.
- **`Filter::run`** passes the result of `filter` on, panics or never returns (`Wrap`), as in `EarlySelection`. Its text is not run here. The check looks for its call of `filter`.
- Lean's kernel, and that the texts passed `rustc`.

## Not covered

- **Which posts a filter keeps**, and whether it does what its name says. The theorems hold for any answers to its questions, right or wrong. In `whole_pipeline`, not compiled yet, the world that rejects muted authors is a definition in Lean, and 18 of the 22 filters are off. `EarlySelection.muted_repost` computes the mute from the text. The analysis also accepts a text that swaps the two lists (`Examples.swapped`).
- Conditions, clocks, features, Bloom filters and remote calls. Their answers are arbitrary.
- When a filter is on. `enable` is read past. `WiringProof` has its texts.
- The calls that a filter makes are not in the history of the request. `thins_if_followed` covers components that record them.
- All other assumptions of [EarlySelection](EarlySelection.md#what-is-assumed) and [FiveScorers](FiveScorers.md#limits).
- Other filters. The late ones and those of other pipelines are not claimed here.

## What the check does

1. It compares the 19 texts, their names, their order and their imports with upstream. 84 altered copies must fail.
2. A copy of the reader in Python reads 321 edited texts, 16 or 17 for each filter. 302 must be refused: posts in another order or twice, a write to a post, an unknown function, branch or macro, an own `run`. The other 19 put removed posts back. They must be read and not accepted. Four of upstream's own filters that merge copies or move posts must be refused as well, `DropDuplicatesFilter` among them.
3. Lean must read all these texts as the copy does, token by token, and give the same lists in 12 worlds each.
4. Upstream's filters are compiled unmodified, with the stand-ins of [Filters](../checks/Filters.py). In 2,400 made-up requests what comes back must be a sublist. If the filter is on, some answers must also make its `Code` give the same two lists. Four edited filters are compiled too: posts reversed, written to, repeated, or put back. Each must break this. One more request must make `TopicIdsFilter` remove posts out of order.

What step 4 cannot see:

- The program prints each post's place and its `retrieval_sources`. A write to another field would not show. That there is none rests on the reading and on Rust's rules.
- The posts have 49 of the 99 fields of `PostCandidate`, those that some filter or its helpers use.
- The stand-in for statistics gives no receiver, so the counting branches of `ZeroFavCodivert`, `TopicIds` and `NewUserMinEngagement` do not run.
- `Filter::run` is a stand-in that only calls `filter`. `block_in_place` is one that calls its closure.
- The 2,400 requests include some in which the filter is off. In those cases all posts come back and the comparison skips the predicate decisions. Each filter ran in at least 10 requests and removed a post in at least 10. The filter was on in 1,985 of them and off in 415.
- The readings are asked whether some answers give the result. The conditions and the questions about posts are not computed. For a filter with one partition, such answers exist whenever both lists are in order, so this says nothing about which posts it should keep.

## Files

| File | Content |
| --- | --- |
| `PartitionFilters.lean` | The statements |
| `PartitionFilterProof/Source.lean` | The 19 `impl` blocks, copied without changes. Upstream's text, under Apache-2.0 |
| `PartitionFilterProof/Reader.lean`, `Meaning.lean`, `Thin.lean` | The reader, the meaning, and the analysis with its proof |
| `PartitionFilterProof/Partition.lean` | `FilterResult::partition` from its text in `Bridge/SourceFilters.lean` |
| `PartitionFilterProof/Published.lean`, `Examples.lean` | The 19 texts, and made-up ones that are refused or not accepted |
| `PartitionFilterProof/Wired.lean`, `Met.lean` | The filters in the runner, and that the assumptions can be met |
