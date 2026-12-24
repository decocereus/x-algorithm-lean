# No post twice at the scorers

[FiveScorers](FiveScorers.md) follows a request from the filters to the selection. It takes the list that the filters left as given. `EarlySelection.lean` starts one stage earlier, at the posts that the hydrators left. It runs the published filters in the text of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/EarlySelection.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library.

**Status: the proofs and the comparison pass. No person has reviewed the work.** Run [51467132739](https://github.com/decocereus/x-algorithm-lean/actions/runs/51467132739) on Linux checked commit `ab88ed85` with Lean 4.37.1 and Rust 1.97.1. The claims are at `differential` and `model`. None closes an obligation.

| Part | Result |
| --- | --- |
| `EarlySelection.lean` and the seven files of `EarlySelectionProof` | Compiled, audited for axioms and replayed by the kernel, with everything they import. No axioms besides `propext`, `Classical.choice` and `Quot.sound` |
| Texts | They match upstream. 36 altered copies are refused, and so are 38 altered texts of the other 19 filters |
| Compiled Rust alone | Each of the 19 only left posts out, on 2,400 requests. All 22 together left no id or original twice, on 160 requests, of which 120 had both kinds of copies |
| Rust and Lean | The 16 named requests and 400 random ones agree: the kept posts, the removed posts and the served types of their retrieval sources |
| Edits | 11 edits of the texts and 2 of the constructor change what Rust does. Each breaks its proof, and Lean gives what Rust gives |

The proof job covered 202 modules and 33 claim files: this file, [PartitionFilters](PartitionFilters.md) and their imports. It is not a run of the whole repository. It did not read upstream (`--no-source`), so it gives no coverage result.

## The result

`request_to_scorers` is about every finished run of the parsed `execute_stages` with the 22 filters that the parsed constructor lists. If the hydrators left well-formed posts, then:

- The scorers get some of these posts, in the same order. Only `retrieval_sources` can differ.
- **No id and no original is there twice.** The original is the reposted post, or the post itself.
- The conclusions of `FiveScorers.in_request` hold for these posts, and the rivals for the 50 places are different in both ways too.

Copies among the hydrated posts are allowed. That the output has none is a conclusion and not an assumption.

| Filter | Place | Keeps |
| --- | --- | --- |
| `DropDuplicatesFilter` | 1 | The first post of each id |
| `OONRetweetReplyFilter` | 8 | See below |
| `RetweetDeduplicationFilter` | 10 | The first post of each original |

None of the three has a switch of its own. The post that stays gets the retrieval sources of the copies that go.

`OONRetweetReplyFilter` removes a repost if `in_network` is `Some(false)`. It removes such a reply too, unless `EnablePhoenixOonReplies` is on and the post came from Phoenix retrieval for Home. With `PhoenixOonRepliesRootOnly` on, it must also reply to the root of its conversation. A reply without ancestors goes in any case. **A post whose network is unknown counts as followed.** Both switches are `false` by the published defaults.

## 51 posts

| Posts before the filters | After the three |
| --- | --- |
| 51 with different originals | 51 |
| 51 with different ids, of which 2 and 30 repost one post | 50, without 30 |
| A repost by a muted author, then 51 different posts | 52, and 51 after the mute |

So the second list cannot be what the scorers get (`not_a_scoring_input`). It can only be put there by hand.

## A muted repost can take another one with it

`muted_repost`: a muted author reposts a post, and then another author reposts it too. `RetweetDeduplicationFilter` keeps the first. `AuthorSocialgraphFilter` comes later and removes it for the mute. **Neither repost is left.** If the other author's repost came first, or if the mute were looked at first, that repost would stay.

The place of `OONRetweetReplyFilter` matters in the same way (`order_matters`). It runs before the originals are compared, so a repost from outside the network cannot win and then be removed.

## What is assumed

- **The other 19 filters only leave posts out** (`Thins`). What one keeps is a sublist of what it got. No theorem of these files is about their texts. [PartitionFilters](PartitionFilters.md) derives it from the 19 texts, and its `request_to_scorers` does not assume it. The meaning of those texts is written by hand there. Neither says which posts the 19 keep.
- **The hydrated posts are well-formed** (`Typed`, `FiveProof.Whole`). They have the fields that the texts read, with their types. No theorem says that the published sources and hydrators leave such posts.
- **`Filter::run` passes the result of `filter` on**, panics or never returns (`Wrap`). Its text is not run here.
- **The switches are in the feature table**, with their types.
- **All assumptions of [FiveScorers](FiveScorers.md#limits)**, stated about the posts before the filters. One is that no post comes with an attached ranking.

`assumptions_hold` says that made-up requests meet all of these. `applied` is about one finished run and the posts that its filters left. It does not tie the later lists to the run. `request_to_scorers` does. `whole_pipeline` has four that the kernel runs through the whole parsed pipeline. Four of the 22 filters are on there: the three and `AuthorSocialgraphFilter`. The other 18 are off, and so are the five scorers. The mute is a definition in Lean there. In `muted_repost` it is the parsed text, but only the four filters run and not the pipeline.

## What the check does

1. It compares 8 embedded texts, the runner and the constructor with upstream.
2. It compiles upstream's 36 filter files and `run_filters` unmodified, with the stand-ins of [Filters](../checks/Filters.py). Each of the 19 filters must only leave posts out. After all 22, no id and no original may be there twice.
3. 16 named requests must give in Rust what the theorems say. These and 400 random ones must give the same in Lean: the kept posts, the removed posts and the served types of their retrieval sources.
4. 11 edits of the texts and 2 of the constructor must change what Rust does and break a proof. Lean must follow them. After three of the edits, and without `RetweetDeduplicationFilter`, copies must get through.

A retrieval source has four fields upstream. The stand-in has only `served_type`, so the comparison says nothing about `cluster`, `score` and `position`. In Lean the theorems cover any other fields of a source, and `deduplicate` moves whole sources.

The tests in upstream's filter files are not run. The Lean side of the comparison has its own loop over the filters. The parsed `execute_stages` runs only in the kernel, on the four requests. This is why the claim about whole requests is at `model`.

## Not covered

- **An original can be the id of another post that stays** (`repost_of_a_repost`). 9 reposts 1 and 5 reposts 9, and both stay.
- Two posts with the same text or media are different posts here.
- Whether the first copy is the better one. The order comes from the sources.
- A run that panics or never ends.
- How often any of this happens. All posts here are made up.

## Files

| File | Content |
| --- | --- |
| `EarlySelection.lean` | The statements |
| `EarlySelectionProof/Posts.lean` | A post after the hydrators |
| `EarlySelectionProof/Dedup.lean`, `Filters.lean` | `deduplicate` and the three filters |
| `EarlySelectionProof/Wired.lean`, `Request.lean` | The filters in the runner, and one request to its selection |
| `EarlySelectionProof/Examples.lean`, `Met.lean` | Made-up requests, and that they meet the assumptions |

These files have no upstream text of their own. They run the texts in `Bridge/SourceFilters.lean`, `Activation.lean` and `WiringProof/Source.lean`, under Apache-2.0.
