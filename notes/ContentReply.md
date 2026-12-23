# The reply of the ranker after content dedup

The ranker takes the score of a post that shares a key with a better one, for example two quotes of the same post. [RankContentDedup](RankContentDedup.md) shows what that step does to the scores. [RankReplyPath](RankReplyPath.md) shows what the ranker returns, but takes the body of that step as a parameter. Here the parameter is gone: the parsed `rank` calls the parsed `content_dedup::apply` on the same message, and the theorems say what comes back.

The source is [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) at `706805eb64838b32149655d53aad106794f71122`: `rank` and `ranked_candidates` in `vm-ranker/scoring/mod.rs`, `apply` in `vm-ranker/scoring/content_dedup.rs`, and `compute` in `vm-ranker/scoring/value_model.rs`.

```sh
python3 -B checks/ContentReply.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library.

**Status: draft. The proofs pass. Lean has not been compared with rustc yet.** [Run 51451975479](https://github.com/decocereus/x-algorithm-lean/actions/runs/51451975479) tested commit `e588898a92a2481d77ba41cd3a142f95fca0f60e` on 23 December 2026, on x86-64 Linux with Lean 4.37.1 and rustc 1.97.1.

| Job | Step, UTC | Result |
| --- | --- | --- |
| Kernel | 22:21:10 to 22:45:21 | Passed. `VerifyAll.py --no-source` on the 170 modules that `ContentReply.lean` needs, itself included, with 31 claim files: compilation, the audit of axioms and the kernel replay |
| ContentReply | 22:21:17 to 22:42:21 | **Failed.** The texts, the claims, the modules and the replay passed. rustc compiled the ranker and 12 edited copies, and gave the results that are written by hand for all 19 and 5 small messages. Then the Lean program of the check did not compile, because it used the name of a mutable variable twice |

So the check has run none of the 196 messages and none of the edits in Lean. After that run one variable in the Lean program of the check got another name, and the wording of one count, this note and the claims changed. No Lean module did. The check has to run again.

The claims are at `differential` and `model`. None is at `source`, and none discharges an assumption. Until the check passes, `VerifyAll.py` counts the two at `differential` as `model`.

## The case

A server with a config, without DPP. Negativity demotion is off, the critic does nothing, and content dedup is on. The critic does nothing if its weight is zero or not finite, or if its pool is empty.

How this compares with the published defaults, read from the source and not proved here:

| Condition | Default |
| --- | --- |
| There is a config | No. It needs `--config-sync-enabled`, which is off in `args.rs`. Without it content dedup does nothing |
| DPP does not run | Yes, because `--dpp-enabled` is off in `args.rs`. The parameter `DppEnabled` is declared as true, so with that flag DPP runs unless the config turns it off. For a topic request `TopicDppEnabled` must be on too, and it is declared as false |
| Demotion is off, the critic has weight 0, content dedup is on | Yes, as declared in `params.rs`. A config can change each |
| The message holds the quoted post, the media and the digests | Yes, `VMRankerSendContentDedupInputs` is on in the home mixer. `reply` does not need it: without these keys fewer posts repeat |

So this is not what a server does with all defaults. What X deploys is not in the release.

## What comes back

**`reply`**: `rank` returns one row for each post, in the order of the message. Content dedup moves no row. Where this note says that a post is ahead of another, it means the higher score.

| In the row | Value |
| --- | --- |
| Score, for a post that repeats a better one | 0 |
| Score, for every other post | The score from before content dedup, or 0 if there was none |
| Weighted score | That of the value model, also for a post that lost its score |
| Id and heads | The same as without content dedup |

A post repeats a better one if its score is finite, and a row above it keeps its own score and shares a key with it (`one_row`, `repeats_is`). Above means a higher score, or the same score and an earlier place. The keys are those of [RankContentDedup](RankContentDedup.md#the-rule).

- **No post is lost** (`one_each`). A repeat comes back with the score 0.
- **The order by score can change** (`order_changes`). With final scores 5, 3 and 1, the repeat with 3 falls behind the post with 1. The rows stay where they are.
- **Below zero a repeat gets the higher score** (`below_zero`). With -1 and -2 the repeat gets 0, which is more than -1.
- **The weighted score does not show it** (`weighted_stays`). A post can have the highest weighted score of the reply and the score 0.
- **The reply does not say why a score is 0.** It can be a real 0 or a score that was taken. In the theorem it can also be a score that was missing.

## Zero and missing

After content dedup both are sent as 0. Before it they differ: a post with the score 0 is above one with -1 and can take its score. A post with a missing score takes nothing (`missing_is_zero`, `zero_and_missing`).

**In the pinned service a missing score does not get that far.** If the value model answers, it has a score for each post (`none_missing_before`). By the source it always answers when there are parameters, because the message asks for it. Without parameters it does not answer, but then content dedup does nothing either. And the home mixer sends a score of its own for each post (`score: Some(..)` in `home-mixer/scorers/vm_ranker.rs`). So the theorem covers a missing score, but to show one the example and the check take the value model away and leave out a score that the home mixer would send.

## Small messages

**These messages are written by hand.** They show what `rank` returns if it gets them. No theorem says that the home mixer builds one of them, that such posts reach the ranker together, or how often that happens. The kernel computes the rows. The posts of a message have different ids and authors, and none is a repost (`ordinary`), so none is a repeat by its id or its original. Post 99 is in none of them.

| Message | Final scores before | Scores in the reply |
| --- | --- | --- |
| 21 and 22 quote 99 | 5, 3 | 5, 0 |
| The same | 3, 5 | 0, 5 |
| The same | 5, 5 | 5, 0 |
| The same | -1, -2 | -1, 0 |
| The same, and post 11 | 5, 3, 1 | 5, 0, 1 |
| 31 and 32 have media 701 | 5, 3 | 5, 0 |
| 31 and 32 have digest `d1` | 5, 3 | 5, 0 |
| 21 quotes 99, 22 quotes 98, 31 has media 701, 32 has media 99 | 5, 3, 4, 2 | 5, 3, 4, 2 |
| 31 has media 701, 32 has 701 and 702, 33 has 702 | 9, 5, 3 | 9, 0, 3 |

In these the answer of the value model is made up. **`quotes_on_f64`** runs the parsed value model too, on `f64` at the published parameters. The posts, the cached scores and the config are still made up, and the message has no viewer. Posts 21 and 22 quote 99 and have the cached weighted scores 3.5 and 3.3. Post 21 is from out of network, so its final score is 2.625. The reply has the scores 0 and 3.3, and the weighted scores 3.5 and 3.3.

## How the two proofs meet

- **One message.** The request in `RankReplyPath.lean` has no field for the original, the quoted post or the media, so content dedup could read nothing in it. A theorem that joined the two there would have held for no message with a post. Here the message has every field that `RequestShape::build` sets in [RankRequestPath](RankRequestPath.md), and `holds_posts` shows for each such message that it holds its posts. The theorems are about all of them, also about those that `build` never makes.
- **One function is exchanged.** `runs_the_text` says that with the function of `RankReplyPath.lean` in its place the `rank` here is the `rank` there. `replaces_parameter` says that both return the same if the parameter there is the rule for this message.
- **The value model** can be an assumption (`Setting`) or the parsed text (`Values`, `parsed_value_model`).

`RankRoundTrip.lean` is not used. Some proof steps are written again here because the originals name another context or are in files that were still changing: from `ReplyPathProof/Rank.lean`, `RoundTripProof/Message.lean` and `RoundTripProof/Configured.lean`.

## What is assumed

- **The meaning of Rust is written by hand**, in two evaluators: one for `rank` and the value model, one for content dedup. The check compares them with rustc on samples. That is no proof about compiled Rust.
- **The bytes.** `decode` returns what `encode_to_vec` wrote. The schema is not in the release.
- **The numbers.** `reply` needs one final and one weighted score for each post, and as many lists of heads if there are any. The scores can be any numbers. A score that is not finite stays as it is. With the parsed value model the conditions are those of [LocalValue](LocalValue.md): among others no debias, fewer than 128 posts of one author, and no NaN in its sorts.
- **Digests and media ids are only compared.** Nothing is said about how they are made.
- `top_heads` is not parsed here. The theorems take its answer as given.

**Not covered:** DPP, demotion and a critic that acts. The merge of the reply at home, the scorers after it, the filters before the ranker, the final feed and the reach of a post. How often a post repeats another. A score of 0 here says nothing about whether a post is shown.

## The check

1. The upstream files are the pinned ones, the parsed texts are in them, and `rank` has these steps in this order without DPP. The value model has no other way to give nothing.
2. The modules compile without warnings, use only Lean's three standard axioms, and pass the kernel again in `leanchecker`.
3. rustc compiles the upstream `rank` with the upstream value model and content dedup, and runs 196 messages. Lean gets the same input and nothing that rustc computed. Its rows must be those of rustc: ids, both scores bit for bit, and heads.
4. Lean also computes the formula of the theorems and the `rank` with the parameter. Each must give the same rows. For messages without a config, or with content dedup off, the formula is the one without content dedup.
5. For 19 messages the result is written by hand, and for 5 more without the value model.
6. Twelve edits go through both sides. Nine must change a result: no content dedup, no value model, 1 for a missing score, the final score as the weighted one, the order, the tie, the keys of a repeat, the set for the quoted post, and the second switch. Three must change nothing: no critic, no demotion, and a lookup of zero.

All predictions, scores and bonuses are finite, and so is every score in a reply. The only number that is not finite is the critic's own weight in some messages, which is one way to turn it off.

**Not compared:** the real messages, `decode`, the feature switches and the metrics are stand-ins. `top_heads` runs in Rust, and in Lean its hand-written version from `Scoring.lean` stands for it.

`--built DIR` takes compiled proofs from `DIR` if their sources are the same.

## Files

| File | Content |
| --- | --- |
| `ContentReply.lean` | The statements |
| `ContentReplyProof/Link.lean` | `rank` with any function for content dedup, and its steps |
| `ContentReplyProof/Message.lean` | What the texts read of the message |
| `ContentReplyProof/Rank.lean` | The conditions, the formula and the run |
| `ContentReplyProof/Rows.lean` | Single rows and columns |
| `ContentReplyProof/Value.lean` | The conditions with the parsed value model |
| `ContentReplyProof/Examples.lean` | Small messages, and the one on `f64` |

The parsed texts are in `ReplyPathProof/Source.lean`, `ScoringInputProof/Source.lean` and `Bridge/`, copies of upstream text under Apache-2.0. No text is copied anew, except for short fragments in the edits of the check.
