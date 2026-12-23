# From Phoenix's answer to the posts

The first two scorers of the Phoenix candidate pipeline ask Phoenix for predictions and write them into the posts. `PhoenixScorer` does it for every post, `ImmersiveVideoScorer` for videos that may go into the video carousel. `PredictionAttach.lean` runs the published text of both, of the runner around them, and of `VMRanker` after them. The source is xai-org/x-algorithm `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/PredictionAttach.py /path/to/x-algorithm
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. It took 76 seconds with `ATTACH_WORKERS=3` on a busy 12-core machine. The default is 4 workers. The proofs use no `sorry` and no `native_decide`, only Lean's three standard axioms.

**Status.** The two claims about what Phoenix's answer does are `source`. The claims about the ranking, about a repost alone, about the IDs and about an empty history are `differential`. A second agent has reviewed the statements, corrected some of them and written sections "A repost alone" and "Which IDs can come back". Nobody but that agent has read its additions, and no person has reviewed any of it. The claims discharge no target.

## What it means for a post

- **No post is lost, added or moved here.** If the stage comes back, the list has the same posts in the same order. Only nine Phoenix fields and `immersive_scores` can differ.
- **A missing sequence and a failed call are treated in opposite ways.** If the request has no `scoring_sequence`, all nine fields are reset to defaults. If the call to Phoenix fails, they stay as they were.
- **A repost gets the predictions of the original.** Everything in the answer is looked up under the original ID. What the answer says about the ID of the repost is not used.
- **A ranking that Phoenix sends along is looked up differently.** `VMRanker` uses the post's own ID there. So a repost can have the original's predictions and does not get the original's row. It then has its own local score, which can be higher or lower.
- **`prediction_request_id` does not show that a post was predicted.** Every post gets the new one after an answer, even if the answer does not have the post.
- **If Phoenix never answers, there is no list at all.** That is also so for the second call, after the first one has answered.

None of this says how often a case occurs, what Phoenix predicts, or how far a post travels.

**Four kinds of statement are kept apart here.** *Proved* means a Lean theorem about running the parsed text, for all inputs that meet its hypotheses. *Run* means one request, in the kernel and in compiled Rust, with made-up answers. *Read* means that a person or an agent read it in the source, and that at most the check pins the line. *Not published* means that this repository cannot know it. Nothing here is a measurement of production.

## The nine fields

| What happens | The nine fields | Theorem |
| --- | --- | --- |
| Phoenix answers | what the answer has under the original ID | `possible_results` |
| The request has no `scoring_sequence` | reset to defaults, for all posts | `no_sequence_erases` |
| The call fails | unchanged | `failure_keeps` |
| The request reuses cached scores | unchanged. Nobody is asked | `off_keeps`, `phoenix_is_off` |
| The decider switch `disable_home_mixer_phoenix_ranker` is on | unchanged. Nobody is asked | `off_keeps`, `phoenix_is_off` |

They are `phoenix_scores`, `backbone_scores`, `served_slate_context`, `prediction_request_id`, `last_scored_at_ms`, `reranker_head_tag`, `page_decode_slot`, `page_decode_prob` and `ranker_vm_rank`.

**A missing sequence is not an empty history.** `scoring_sequence` is an `Option`. With `Some` of any sequence, also one without actions, nothing is reset (`sequence_never_erases`), and Phoenix is asked (run: `empty_run`). The scorer looks only at whether there is a sequence. Read: a successful lookup always gives `Some`, and the client turns an empty reply into an empty sequence. So `None` means that the lookup failed or that `EnableScoringSequenceHydration` is off. A new viewer without history does not cause the reset by that alone. What Phoenix predicts for an empty history is not published.

**When the reset matters.** A fresh post has nothing to lose. Posts from the cache have old values, and they reach this scorer only if they are scored again. That needs `RescoreCachedPostsAlways`, whose declared default is `false` (read). `rescored_run` runs both cases on such posts: without a sequence they lose their scores, and after a failed call they keep them.

## The picks

Phoenix may send a list of picks for the page decoder. A post gets the place and the probability of its pick.

| Picks for the original ID | Result | Theorem |
| --- | --- | --- |
| one | its place and probability | `last_pick`, `slot_of_pick` |
| several | those of the last one | `last_pick` |
| none | no slot and no probability | `no_pick` |

The code collects the picks into a `HashMap`. The proof uses one fact about it, which Rust documents: inserting a key again replaces its value. The order of the map is never used. The place is cut to 32 bits, so `slot_of_pick` needs a list of at most 2^32 picks. Picks are read even if `EnablePageDecodeRerank` is off. The scorer that uses them has its own switch.

## The immersive scores

| Post | `immersive_scores` | Theorem |
| --- | --- | --- |
| It has some already | unchanged, whatever the answer says | `existing_kept` |
| It is asked about and Phoenix answers | the scores of its original ID | `asked_gets` |
| It is asked about and the call fails | none. What the first scorer wrote stays | `possible_results`, `immersive_keeps_marks` |
| It is not asked about | unchanged | `possible_results` |

A post is asked about if it has a video, at most one medium, is no reply, has no immersive scores, and has a `video_open_score`. **That score is the one the first scorer has just written** (`asked_after_phoenix`). After a request without a sequence it is gone, so no video is asked about, even if the cached post had one. This scorer is off at the declared defaults, because `EnableVideoCarousel` is `false`.

## The ranking that Phoenix attaches

With `EnableRankerVmRank`, Phoenix may send a finished ranking. It is attached to all posts if it has no error, has bytes, and they decode (`attached_when`). `VMRanker` then merges it and asks nobody (`attached_ranking`). Otherwise `VMRanker` asks its own service. The declared default is `false`.

`first_three` runs the three scorers in a row and says for each post where its scores come from. It uses the theorems of [RankerOutcome](RankerOutcome.md) and their assumptions. That file has no `critic_cache_blob`, so `AttachProof/Handoff.lean` runs `VMRanker::score` again on full posts.

**The local score** is what a post without a row keeps. `LocalScores` ties it to the parsed cold start on these very posts. Without the cold start, or for a post that it does not lift, it is the post's own `weigh`: the cached weighted score, or what the value model makes of the post (`fallback_value`). For a repost the value model sees the predictions of the original.

## A repost alone

A post and a repost of it do not both get to `VMRanker`. `RetweetDeduplicationFilter` runs before the scorers and keeps the first post of each original. `one_of_each` proves that for the parsed filter on any list. That the pipeline runs it there, and that no later step before the scorers adds a post, was read. So the case that matters is one repost without its original.

`lone_repost` is about that case, through all three scorers. If Phoenix attached a ranking, the score of the post is the row with **its own** ID, or its local score if there is none. A row for the original changes nothing. `own_row_or_local` says the same for every post of a longer list whose ID does not occur before it.

Repost 9 of post 1 is the only post. The local score is 7. All of this runs in the kernel and in compiled Rust.

| Rows of the ranking | Attached by Phoenix | From the ranker itself |
| --- | --- | --- |
| only 1, the original | **7**, the local score | **7** |
| only 9, the repost | **6**, the row | **6** |
| both, in either order | 6 | 6 |
| none | 7 | not run |

Predictions are the other way round. With an entry for 9 only, the repost has no prediction (`lone_predicted_run`).

Falling back is not a penalty and not a bonus. A post that is no repost falls back too if its row is missing, and a row can be lower or higher than the local score (`lone_plain_run`).

## Which IDs can come back

| Step | `tweet_id` for a repost | Status |
| --- | --- | --- |
| Home Mixer to Phoenix, `as_tweet_info` | the original. The repost is in `retweeting_tweet_id` | proved for these two fields, `ids_sent` |
| Phoenix's published server, in a prediction | the `tweet_id` it was sent, so the original | read, and pinned by the check |
| Home Mixer to the ranker, `RequestShape::candidate` | the repost. The original is in `retweeted_tweet_id` | proved for these two fields, `ids_sent` |
| The published ranker, `ranked_candidates` | the `tweet_id` it was sent, one row for each candidate | proved for the whole function, `ranker_answers` |
| Phoenix to the ranker, for an attached ranking | unknown | **not published** |

So the published code fits together where all of it is published. If Home Mixer asks the ranker itself and that is the published one, the rows have own IDs. The same IDs go out and come back.

**The attached ranking is the open case.** Home Mixer does not send Phoenix a request for the ranker (`cached_rank_request` stays empty in this path, read). So code inside Phoenix has to make one, and no published file has it. Phoenix knows both IDs of a repost. There are two conditional results:

- If every row has an original ID, a repost keeps its local score, unless its own ID is the original of another post (`original_rows_miss`).
- If there is a row for each own ID, every post has a row (`own_rows_hit`).

Which of the two holds in production cannot be told from this source. `EnableRankerVmRank` is `false` by default, and then nothing is attached.

`PhoenixScoresPipeline` also runs `PhoenixScorer`. It has neither filter of repeated posts and no `VMRanker` (read, pinned). A post and its repost can be there together, and both get the predictions of the original.

## What the kernel runs

The answers are made up. `AttachProof/Examples.lean` has more.

| Request | Result |
| --- | --- |
| Post 1 with old scores, no `scoring_sequence` | the old scores are gone, and Phoenix is not asked |
| The same with an empty sequence | Phoenix is asked, and its answer counts |
| The same with a failed call | the old scores are there |
| Post 1 and a repost of it, picks 1, 2, 1, 9 | both have slot 2. The pick for 9, the ID of the repost, is not used |
| A video whose new prediction has no `video_open_score` | not asked about, although its old one had it |
| Repost 9 of post 1 alone, a ranking with a row for 1 | its local 7 |
| The same with a row for 9 | the 6 of that row |
| Post 1 and a repost of it, a ranking with a row for 1 | post 1 has the 3 of the row, the repost has its local 7. The filters before the scorers do not leave this pair |
| The second call never answers | no list |

With one change in the text, a failure erases old scores, a repost gets the slot of its own ID, an immersive score is lost, or a repost alone gets the row of its original. `AttachProof/Changed.lean` has eight such texts.

## What is assumed

- **The Rust meaning.** `AttachProof/Eval.lean` is written by hand. It is stuck on what it does not know, and the theorems exclude `stuck`. It is compared with rustc and not proved.
- **These may answer anything, panic or stay silent:** the clock, `author_counts_for`, `build_prediction_request`, `record_sent_post_engagers`, `build_immersive_prediction_request` and `PredictionDispatch::predict`. The answer may depend on all earlier calls.
- **These may answer anything, but always return:** `Decider::enabled`, `resolve_cluster`, `page_decode_params`, `ranker_vm_rank_spec`, `RankResponse::decode`, `SlateContext::from` and the methods of `PredictNextActions`. The type of the answer is not published. So what `candidate_scores` gives for an unknown ID is left open.
- **Links.** Which function a name calls is written by hand in `AttachProof/Model.lean`. `CarouselScoring::from_query` is written by hand from two of its lines. The check pins them.
- **Types.** Each switch is in the table with its declared type. For `first_three` also the assumptions of `RankerOutcome`, and that no post arrives with an attached ranking. Upstream marks that field `#[serde(skip)]`, so the cache does not have it.
- **Maps.** A later pair with the same key replaces the earlier one, in `collect` as in `insert`. `remove` takes the entry out, so a second post with the same ID gets no row. No theorem depends on the order of a map.
- **Random values.** The cold start draws a place and samples. A theorem about a score holds for every draw in range, and says nothing about how likely one is.
- **`no_sequence_erases` needs** that a default `PhoenixScores` has no `video_open_score`. That type is not published.

## What is not covered

- The request builders and everything inside Phoenix. The arguments they get are in the model, but what they send is not.
- `f64 as f32` in `continuous_values` keeps its argument in Lean, so no theorem speaks of the rounded value. The check compares it. Scores, pick probabilities and rows are copied without a cast.
- Which posts Phoenix is sent. `build_tweet_infos` stops after a maximum number of posts (read). A post after that gets defaults, like any ID that the answer does not have.
- What the last two scorers do. `pipeline_source` says that they run on what these leave. [PageRerank](PageRerank.md) is about them.
- Waiting. No time limit is in these texts, and the client is not published.

## The check

1. 28 texts equal upstream byte for byte, and the lines around them are pinned. 137 altered copies are noticed. It also looks through the published files of Phoenix for code about the attached ranking, and finds none.
2. Upstream's `phoenix_scorer.rs`, `immersive_video_scorer.rs`, `vm_ranker.rs`, `author_cold_start.rs`, `param.rs` and `scorer.rs` are compiled without edits. The pipeline's `score` and the helpers in other files are cut out of them, and an enum replaces `dyn Scorer`. 1200 random requests end the same way in Rust and Lean, with the same fields, outside calls, arguments and order.
3. 300 lists of posts and reposts go through both compiled filters. In 29 of them one repost is all that is left. The posts then go through `as_tweet_info`, `RequestShape::candidate` and `ranked_candidates`. The IDs are those that Lean gives. The posts that are left then make 900 more requests: with the rows of the published ranker, attached or not, every post has its row. With a row for each `tweet_id` that Phoenix got, a repost has its local score, as `original_rows_miss` says. That last kind of ranking is a guess.
4. 34 requests of `AttachProof/Examples.lean` give the posts of the theorems in compiled Rust.
5. Sixteen edits of the scorers and three of the ID texts change compiled Rust, and Lean follows each. One of them makes `VMRanker` look up the original ID. The repost alone then has the row of its original.
6. 34 calls of small functions test what `Eval.lean` adds, for example a closure that captures a name that is bound again. Lean is stuck on five forms outside the fragment.
7. The kernel rejects a forged parse.

The stand-ins replace Phoenix, the ranker, the clock, the request builders and the unpublished types. So the check says nothing about those.

## Files

| File | Content |
| --- | --- |
| `AttachProof/Source.lean`, `Edited.lean` | the texts, and texts with one edit |
| `AttachProof/Eval.lean`, `Model.lean`, `Texts.lean` | the Rust meaning, the outside, `phoenixM`, `immersiveM` and `pairM`, and running other texts |
| `AttachProof/Attr.lean`, `Laws.lean`, `Parts.lean`, `PhoenixPost.lean`, `PhoenixAnswer.lean`, `Phoenix.lean`, `Immersive.lean` | the parsed `score` texts compute the model |
| `AttachProof/Pipeline.lean`, `Loop.lean` | `run`, `update_all` and the scorer stage of the pipeline |
| `AttachProof/Facts.lean`, `Results.lean` | what the two can leave |
| `AttachProof/Handoff.lean`, `Ranked.lean` | `VMRanker` on these posts |
| `AttachProof/Ids.lean`, `Sent.lean` | the texts that put IDs into requests and answers, and their theorems |
| `AttachProof/Lone.lean` | own row or local score, a list of one post, and what the repost filter leaves |
| `AttachProof/Examples.lean`, `Changed.lean` | kernel runs |

The parser is the one of `OutcomeProof`. The Rust texts are from [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122).
