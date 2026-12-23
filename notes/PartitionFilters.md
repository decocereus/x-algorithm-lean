# The other 19 filters only leave posts out

[EarlySelection](EarlySelection.md) follows a request from the hydrated posts to the scorers. It runs three of the 22 filters from their texts. Of the other 19 it assumed that what one keeps is a sublist of what it got (`Thins`). `PartitionFilters.lean` proves that from the 19 texts of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`, and states the request again without the assumption.

```sh
python3 -B checks/PartitionFilters.py /path/to/x-algorithm          # needs lean 4.37.1 and rustc
python3 -B checks/PartitionFilters.py /path/to/x-algorithm --text   # needs neither
```

**Status: draft.** The main theorem is not checked yet: `Published`, which applies the analysis to the 19 texts, has not compiled. The claims are at `differential` and `model`. None closes an obligation. No person has reviewed the work.

The second run on Linux ([51457116656](https://github.com/decocereus/x-algorithm-lean/actions/runs/51457116656), commit `f2042ce`) took seven of the ten modules and what they import, 51 in all. `Wired`, `Met` and `PartitionFilters` need `EarlySelection` and were left out, and so were the claims. The check passed. The Lean job failed at one line.

| Part | Result |
| --- | --- |
| `Reader`, `Meaning`, `Source`, `Thin`, `Partition`, `Examples` | Compiled, audited and replayed. Only `propext`, `Classical.choice` and `Quot.sound` are used |
| `Published` | One error, in the proof of `listed_thin`: Lean chose the wrong predicate for `List.find?_some`. The predicate is written out now, and that has not been compiled. Lean reported no error for the other theorems of the file, but it was not audited or replayed |
| `Wired`, `Met`, `PartitionFilters` | Never compiled |
| Check, all four steps | Passed. Compiled Rust gave the request with three posts kept 3 and removed 2, then 1 |

The first run ([51455055549](https://github.com/decocereus/x-algorithm-lean/actions/runs/51455055549), commit `b71aecd`) failed because `Thin` and `Partition` used two deprecated names.

## The result

`kept_is_a_sublist`: take a filter that the parsed constructor lists, other than the three. If a call of its `filter` comes back, **the kept posts are some of those it got, in the same order and unchanged**. This holds for any posts and any answers of the world. A call that does not come back panics or runs forever.

`request_to_scorers` has the conclusion of the theorem of that name in `EarlySelection`: the scorers get some of the hydrated posts, with no id and no original twice. Nothing is assumed about how the 19 filters treat their posts. They are answered by their texts (`partitionLeaves`).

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
- **`Iterator::partition`** asks once for each post, in order, and keeps the order. For `FilterResult::partition` this follows from its own text (`partition_is_a_cut`), read by `Bridge`. That theorem is about finished runs of that interpreter, and `exec` is not proved to be an instance of it.
- **Rust's rules for safe code.** A statement that does not name an owned vector cannot change it. `&x` gives no write access. The question of a partition gets `&PostCandidate`. The check finds no cell, lock, atomic or `unsafe` in `candidate.rs` and the 19 files. At this commit, no Rust file in `home-mixer` or `candidate-pipeline` has `unsafe`. Some fields have types from crates that are not published, and some of the called functions are in such crates. Nothing here looks into them.
- **Names.** `Vec`, `FilterResult`, `tokio` and the macros mean what they usually do. The check looks at the imports and for other definitions of these names in the same file.
- **`Filter::run`** passes the result of `filter` on, panics or never returns (`Wrap`), as in `EarlySelection`. Its text is not run here. The check looks for its call of `filter`.
- Lean's kernel, and that the texts passed `rustc`.

## Not covered

- **Which posts a filter keeps**, and whether it does what its name says. The analysis also accepts a text that swaps the two lists (`Examples.swapped`).
- Conditions, clocks, features, Bloom filters and remote calls. Their answers are arbitrary.
- When a filter is on. `enable` is read past. `WiringProof` has its texts.
- The calls that a filter makes are not in the history of the request. `thins_if_followed` covers components that record them.
- All other assumptions of [EarlySelection](EarlySelection.md#what-is-assumed) and [FiveScorers](FiveScorers.md#limits).
- Other filters. The late ones and those of other pipelines are not claimed here.

## What the check does

1. It compares the 19 texts, their names, their order and their imports with upstream. 84 altered copies must fail.
2. A copy of the reader in Python reads 321 edited texts, 16 or 17 for each filter. 302 must be refused: posts in another order or twice, a write to a post, an unknown function, branch or macro, an own `run`. The other 19 put removed posts back. They must be read and not accepted. Four of upstream's own filters that merge copies or move posts must be refused as well, `DropDuplicatesFilter` among them.
3. Lean must read all these texts as the copy does, token by token, and give the same lists in 12 worlds each.
4. Upstream's filters are compiled unmodified, with the stand-ins of [Filters](../checks/Filters.py). In 2,400 made-up requests each must keep a sublist, and some answers must make its `Code` give the same two lists. Four edited filters are compiled too: posts reversed, written to, repeated, or put back. Each must break this. One more request must make `TopicIdsFilter` remove posts out of order.

What step 4 cannot see:

- The program prints each post's place and its `retrieval_sources`. A write to another field would not show. That there is none rests on the reading and on Rust's rules.
- The posts have only the fields that some filter or its helpers use.
- The stand-in for statistics gives no receiver, so the counting branches of `ZeroFavCodivert`, `TopicIds` and `NewUserMinEngagement` do not run.
- `Filter::run` is a stand-in that only calls `filter`. `block_in_place` is one that calls its closure.
- The 2,400 requests include some in which the filter is off and nothing runs. Each filter ran in at least 10 and removed a post in at least 10.
- The readings are asked whether some answers give the result. The conditions are not computed.

## Files

| File | Content |
| --- | --- |
| `PartitionFilters.lean` | The statements |
| `PartitionFilterProof/Source.lean` | The 19 `impl` blocks, copied without changes. Upstream's text, under Apache-2.0 |
| `PartitionFilterProof/Reader.lean`, `Meaning.lean`, `Thin.lean` | The reader, the meaning, and the analysis with its proof |
| `PartitionFilterProof/Partition.lean` | `FilterResult::partition` from its text in `Bridge/SourceFilters.lean` |
| `PartitionFilterProof/Published.lean`, `Examples.lean` | The 19 texts, and made-up ones that are refused or not accepted |
| `PartitionFilterProof/Wired.lean`, `Met.lean` | The filters in the runner, and that the assumptions can be met |
