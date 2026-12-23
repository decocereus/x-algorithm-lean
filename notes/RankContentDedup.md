# Content dedup in the ranker

One step of the ranker can take away the score of a post that shares a key with a post that comes before it in the order of scores and kept its own: a repost of the same original, a quote of it, or a post with a media id in common. That is `content_dedup::apply` in [`vm-ranker/scoring/content_dedup.rs`](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/content_dedup.rs) (Apache-2.0). [RankReplyPath](RankReplyPath.md) runs the switches of this function and leaves its body open. Here the whole text runs, and what it does to the scores is a short rule.

The theorems are about the scores right after this one step. They say nothing about the reply of the ranker, the final feed, the reach of a post, or how often a post loses its score here. The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/RankContentDedup.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library.

**Status: passed.** Both jobs of [run 51442870817](https://github.com/decocereus/x-algorithm-lean/actions/runs/51442870817) passed on 23 December 2026, on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1. They tested commit `9ca2a484d9d775b4b0f48a16f694d5a125362e98`. After that only this note and the text of the claims changed.

| Job | Step, UTC | What passed |
| --- | --- | --- |
| Kernel | 21:32:13 to 21:40:30 | `VerifyAll.py --no-source` on the 79 modules that `RankContentDedup.lean` needs, itself included: compilation, the audit of axioms and the kernel replay. The file has 18 public theorems in 4 claims |
| RankContentDedup | 21:32:03 to 21:50:39 | The whole check below, with the comparison with rustc |

The claims are at `differential` and `model`. None is at `source`, and none discharges an assumption.

## The rule

1. Without a config, or with `ContentDedupEnabled` off, no score changes (`no_config`, `switched_off`).
2. Otherwise the posts with a finite score are visited from the highest score down. The order is that of `f64::total_cmp`. On a tie the smaller index comes first.
3. Each post has keys of up to three kinds:

| Kind | Keys |
| --- | --- |
| Posts | The post itself, or the original if it is a repost. The quoted post. The posts that its media are from |
| Media | The media ids |
| Digests | The strings in `content_media_md5s`, only with `ContentDedupUseMd5` |

4. If a key of the same kind was seen, the score becomes `None`. **Then the post adds no key.** Otherwise its score stays and all its keys count as seen.

Zero and the empty string are no keys. A media id is never compared with a post id.

**`text_is_rule`** says that the parsed text, from its first line to its last, gives the scores of this rule. It needs a post for each finite score. Without one the index is out of range, and the function panics (`no_post`). `rank` makes one score for each post, so this is about other callers.

## What it means for one post

**`one_row`**: a post with a finite score loses it if and only if a post above it keeps its own score and shares a key with it. If it does not lose it, the score is the same as before. From this follow:

- `no_repeat_left`: two posts that keep a finite score share no key.
- `best_stays`: the first post in the order keeps its score.
- `not_ranked`: a missing, NaN or infinite score stays as it is, and such a post blocks no other.

`same_as_scoring` says that the rule is `Scoring.dedup`, which sorts by the score alone with a stable sort. `entry` says that the open part of `RankReplyPath.lean` can be this rule. That is a link for one function. The theorems about whole requests in `RankReplyPath.lean` and `RankRoundTrip.lean` are not restated with it.

## Small requests

The kernel computes these. All posts of a request have different ids. The scores are made up.

| Request | Scores | After |
| --- | --- | --- |
| Post 11 and its repost 12 | 5, 3 | 5, none |
| The same | 3, 5 | none, 5 |
| Post 11 and post 21, which quotes it | 5, 3 | 5, none |
| The same | 3, 5 | none, 5 |
| Two quotes of a post that is not there | 5, 3 | 5, none |
| Two posts with one media id in common | 5, 3 | 5, none |
| Post 11, and a post with media from it | 5, 3 | 5, none |
| Two posts with one digest in common, and other media ids | 5, 3 | 5, none |
| The same, without `ContentDedupUseMd5` | 5, 3 | 5, 3 |
| Four posts with nothing in common | 5, 3, 4, 2 | 5, 3, 4, 2 |
| Post 701, and a post with media 701 | 5, 3 | 5, 3 |
| Two posts with only zeros and empty strings | 5, 3 | 5, 3 |
| 31 with media 701, 32 with 701 and 702, 33 with 702 | 9, 5, 3 | 9, none, 3 |
| The same | 5, 9, 3 | none, 9, none |
| Two posts with the same media id | 5, 5 | 5, none |
| The same | -2, -1 | none, -1 |
| The same | -0.0, 0.0 | none, 0.0 |
| Five posts with the same media id | NaN, infinity, none, 1, 2 | NaN, infinity, none, none, 2 |

So a post can lose its score to its own quote. And a repeat can make room: post 33 stays in the first run with three posts, because post 32 lost its score and its keys do not count.

## When this happens

This part is read from the source and not proved here.

- **Only with a config.** The server has parameters only with `--config-sync-enabled`, which is off in `args.rs`. Then dedup does nothing. With a config both switches are on unless it says something else (`declared_switches` is about the values in `params.rs`). The config that X deploys is not in the release.
- **What the home mixer sends.** The ids of the post and of its original are always sent. The quoted post, the media ids, the digests and the source posts are sent if `VMRankerSendContentDedupInputs` is on, which is the default. The id of the quoted post is also sent with the inputs for debias. The media of a quoted post are sent too, among those of the post that quotes it. For dedup alone a payload is made only for a post that has a quoted post or media of its own.
- **Two copies of one original are filtered earlier. A lone repost is not.** The candidate pipeline that calls the ranker runs `DropDuplicatesFilter` and `RetweetDeduplicationFilter` before its scorers. The first compares post ids. The second compares the id of the original, or the post's own id if it is no repost. If candidates have the same id there, only the first in the list stays, whatever the scores are. So a post together with its repost, as in the first two rows of the table, does not come from this pipeline, and neither do two reposts of one original. A repost whose original is not among the candidates passes both filters. Here its key is the id of the original, so it can still share a key with a quote of that original or with a post that has media from it. The two filters do not look at quotes or media. The source does not say how often any of this happens.
- **`None` is not a removal.** Without DPP, `rank` sends 0.0 for a missing score, and the post stays in the reply. 0.0 is higher than every score below zero. DPP and the critic, which can run after dedup, are not part of this.

## What is assumed

- **The meaning of Rust is written by hand.** `Bridge.eval` and the functions in `ContentProof/Semantics.lean` say what the text means: the sort, the sets, `then_with`, `is_empty`, `ok`. `x[..]` is read as `x`. The check compares this with rustc on samples. That is no proof about compiled Rust.
- **`sort_unstable_by` sorts.** The comparison is a total order, and no two elements are equal because their indices differ. So the result is the only one there is.
- **The bytes.** `decode` returns the four fields that were encoded, or an error. The schema is not in the release. No bytes, and bytes that cannot be decoded, are no payload.
- **Digests and media ids are only compared.** A digest is a string, and two are the same key iff they are equal, letter for letter. Nothing is said about how a digest is made, whether it is an MD5 of anything, or whether two files with one digest look the same.
- **The metrics count and do nothing else.** No theorem is about their values.
- There are fewer than 2^64 scores.

## The check

1. The upstream files are the pinned ones. The parsed text is all of `content_dedup.rs` but its imports.
2. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
3. rustc compiles the file as it is and runs `apply` on 362 requests. Lean gets the same input and no result of rustc. The parsed text, the rule, and the rule of `Scoring.lean` with its merge sort must each give the scores of rustc, bit for bit, and the same panics. The counters must be those of the loop. 15 of the requests end in a panic, and in 71 the function does nothing, because there is no config or the switch is off. In 120 a post loses its score to a post id, in 61 to a media id and in 37 to a digest. One request can count in more than one of these. Most requests are small: 360 have at most 27 scores, and the other two have 70 and 190.
4. For 40 of these requests the result is written by hand in the check. They include all runs of the table.
5. Eleven edits of the text go through rustc and Lean. Ten must change some result: the direction of the sort, the tie, the finite scores, the original of a repost, the set for the quoted post, the set for media, both switches, the keys of a repeat, and the index that is cleared. The last one looks up zero, which is never in the set, and must change nothing. rustc runs each edit on all requests, and its changes are counted on the 360 small ones. Lean runs each edit on some of these, 752 runs for all edits together. Here only the scores and the panics are compared, not the counters.

**Not compared:** the real messages, `decode`, the feature switches and the metrics are stand-ins. Lean has only one NaN, so NaN is compared as NaN. The Rust driver checks that a score that stays keeps its bits.

`--built DIR` takes compiled proofs from `DIR` if their sources are the same. The Rust stand-ins come from `checks/RankReplyPath.py`.

## Files

| File | Content |
| --- | --- |
| `RankContentDedup.lean` | The statements |
| `ContentProof/Semantics.lean` | The text and the functions that it calls |
| `ContentProof/Model.lean` | The rule, and what a message holds |
| `ContentProof/Parts.lean`, `First.lean`, `Tests.lean`, `Repeat.lean`, `Adds.lean` | The parts of one pass |
| `ContentProof/Order.lean`, `Loop.lean`, `Whole.lean` | The sort, the loop and the function |
| `ContentProof/Rule.lean` | The loop gives the rule, and what the rule does to one row |
| `ContentProof/Runs.lean`, `Examples.lean` | The calls, and small requests |

The parsed text is in `ReplyPathProof/Source.lean`, a copy of upstream text under Apache-2.0. The edits in the check are changes of the same text.
