# From the 50 places to the 35 posts of the Phoenix result

[FiveScorers](FiveScorers.md) ends with the posts that `TopKScoreSelector::select` returns: the first 50 places, and perhaps some copies for the video carousel. The Phoenix pipeline then runs twelve hydrators and five filters on them, and cuts to 35. `LateSelection.lean` follows the same request through that part, in the published text of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/LateSelection.py UPSTREAM_ROOT
```

The check needs Lean 4.37.1, `rustc` and the Python standard library. The proofs use no `sorry` and no `native_decide`.

**Status.** The claims are at `differential` and `model`. None closes an obligation. A second agent reviewed the original statements and added `carousel_only_stays_out`. A later agent review read that theorem and the check, and replaced the request of `feed_gets_shorter`. No person has reviewed the work. The parser is registered in `Inventory/Audit.lean`. Its interpretation of Rust is written by hand.

**The check has passed**, in [this run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51458009505) on commit `4b12a27`, with Lean 4.37.1 and Rust 1.97.1 on Linux:

- The texts match upstream, and all 70 altered copies are refused. Upstream's 22 tests of these files pass.
- The twelve named requests give in compiled Rust the lists that the check wants. The two filters that remove copies keep all 51 different posts.
- **The 131 requests give the same in compiled Rust and in Lean.**
- **Lean gives what Rust gives for each of the 25 edits**, on 71 of these requests. Each edit changes what Rust does, in 2 to 71 of the 71, and breaks its proof.
- The 12 copies of the unedited texts compile, and give what published Rust gives on the same 71.
- With 51 places, post 51 is in the result in both.

That run did not replay the proofs. [An earlier run](https://github.com/decocereus/x-algorithm-lean/actions/runs/51450333632), on commit `1800c07`, did: all 204 Lean modules, those of the late filters and their imports, passed compilation, the axiom audit and kernel replay. The Lean files and what each claim says are the same in both commits. In the earlier run the check itself had stopped, because it told Lean to cut the copy of the unedited `RESULT_SIZE` at 36. It takes the cut from the text of each copy now.

## The five filters

The kernel reads the order and the 35 from the text of the constructor (`late_order`).

| Filter | Runs | Removes |
| --- | --- | --- |
| `VFFilter` | always | A post whose action is `Drop`, `Tombstone` or `NotEvaluated`. **A post without an action stays.** |
| `AncillaryVFFilter` | always | A post with `drop_ancillary_posts == Some(true)` |
| `AncestorVideoFilter` | if the request has `exclude_videos` | A post with `ancestor_has_video == Some(true)` |
| `DedupConversationFilter` | always | All but one post of each conversation |
| `VideoCarouselFilter` | if the carousel is on | Every post with `video_carousel_extra`. If it takes from the feed, also the posts that show a video of the carousel. |

The conversation is the smallest known ancestor id, else the reposted post, else the post itself. The filter leaves one post, at the place of the first. A later one wins only with a strictly higher score. **A missing score is 0 here, and minus infinity in `select`.**

`VFCandidateHydrator` writes no action if the service has no result for a post, and nothing at all on an error. That was read and is not proved here.

`who_is_kept` has the exact condition for a post to be kept, for any scores, NaN included. `nothing_lost` says that every selected post is kept once or removed once.

## Nothing fills an empty place

`no_refill`: the result has the first 35 of the kept posts. If fewer are kept, it has fewer.

`never_comes_back`: a post after the 50th place is not in the result, however many posts the filters remove. The 15 places between 35 and 50 are the only reserve.

**51 different posts** (`no_refill_distinct`). All ids, originals and scores are different, none is a repost or a reply, and the switches have their published values. Three filters run. The visibility filter removes 19 of the 50 selected posts.

| Places in `select` | Selected | Removed | In the result | Post 51 |
| --- | --- | --- | --- | --- |
| 50, as published | 50 | 19 | 31 | out, with four places empty |
| 51, altered | 51 | 19 | 32 | in |

The posts, the filters and the request are the same in both rows. The kernel runs both. Compiled Rust gives both rows, and so do the parsed texts in the check. Upstream has no setting for the number of places. `fifty_places_published` says that the altered function with 50 is the published run, for every made-up request here.

`distinct_posts_pass_dedup`: the published `DropDuplicatesFilter` and `RetweetDeduplicationFilter`, which run before the scorers, keep all 51. Compiled Rust gives the same lists, for both numbers of places and for these two filters. The Lean program of the check does not run the two filters. The kernel does. In Lean the 51 posts have one author, and in Rust each has its own. None of the filters that run on them reads the author.

**This does not show that a request can bring these 51 posts to the selection.** The sources, the hydrators and the 20 other filters before the scorers do not run on them. What the visibility service found is made up, and no service is asked.

### Two tests of the late stage only

These start at the selection with 51 other posts. Two of them, 2 and 30, repost one post. In the pipeline `RetweetDeduplicationFilter` would remove 30 before the scorers. They are kept because they remove posts for four reasons and have ties.

| | `fifty_one_posts` | `fifty_one_through_the_pipeline` |
| --- | --- | --- |
| Scores | 50 and 51 are equal, and 50 is earlier in memory | 49, 50 and 51 have none |
| What the hydrators found | all of it | only what the visibility hydrator writes, so nothing about a video above |
| What the kernel runs | the selection and the late filters | the parsed `execute_stages` |
| Removed | 19 | 16 |
| In the result | **31** | **34** |

Post 51 is in neither. The three posts of difference are 15, 25 and 35, which have a video above them.

`never_comes_back` and `carousel_only_stays_out` need different ids in the list. No theorem here shows that the earlier stages give them.

## Posts for the carousel only

`carousel_only_stays_out`: such a post is never in the result, whether by its flag or because all its sources are for the carousel, and also with the carousel off. It gets none of the 50 places. If the carousel is on, `select` may append a copy with `video_carousel_extra`, and the last filter removes every copy.

It can still change the result. `copy_removes_conversation`: post 1 has the score -1, and 2 is a video for the carousel only in the same conversation. The copy of 2 has no score, which counts as 0, so the conversation filter drops 1. Then the last filter drops the copy. **The conversation is gone.** With the carousel off, 1 is in the result.

`carousel_changes_nothing` has the condition under which this does not happen: no copy has a score that counts as higher than one of a selected post.

**The last filter goes by the flag alone** (`flag_from_before`). A post that comes to the selection with `video_carousel_extra` set is removed too, although it is selected first.

## The order

`order_kept`: the kept posts are in the order of the selection, and each conversation keeps its first post that the first three filters let through, if one of these holds:

- No selected score is negative. A missing one is allowed.
- The carousel is off, and every selected post has a score.

It also needs that `order` is sorted (`Ranked`). `LateSelectionProof.ranked` gives that if no competing score is a NaN.

Without the condition it can be otherwise. `missing_score_wins`: 1 and 2 are one conversation, with the scores -1 and none. `select` puts 2 last. The conversation filter keeps 2, at the place of 1.

The order of the filters matters as well. `order_of_filters`: 1 is dropped for its visibility, and 2 is in its conversation. 2 stays. With the conversation filter first, none would.

## The switches

| Parameter | Published value |
| --- | --- |
| `EnableVideoCarousel` | `false` |
| `EnableVideoCarouselTakeFromFeed` | `false` |
| `VideoCarouselPosition` | 6 |
| `VideoCarouselExtraCandidates` | 30 |
| `EnableVideoCarouselHighRiskFilter`, `EnableVideoCarouselMediumRiskFilter` | `true` |
| `EnableVideoCarouselAuthorDedupe` | `true` |
| `VideoCarouselSemanticIdDedupeLevels` | 3 |
| `EnableVideoCarouselEmbeddingDedupe`, `VideoCarouselEmbeddingDedupeThreshold` | `true`, 0.75 |
| `VideoCarouselExcludedSafetyLabels` | empty |

**So by the published defaults the fifth filter does not run**, and there are no copies (`carousel_off`). For it to run, the request must also be for For You, be eligible for the carousel, not hide it, and not be a bottom request. What X has switched on is not in the source. `exclude_videos` comes with the request and is no switch.

With `EnableVideoCarouselTakeFromFeed`, the pool for the carousel starts at its position and not after the 35th post, and the videos leave the feed. `feed_gets_shorter`: seven videos are selected and four leave the feed. The carousel shows three of them. The fourth was not picked, but has the same media as one that was.

## Inside a request

`in_request` is about every finished run of the parsed `execute_stages` with the components that the parsed constructor lists. The five scorers, the selector and the five late filters are their parsed texts. One query reaches all of them. That matters: `two_requests_differ` has a copy in the result, because the filters see another query than `select`.

The twelve hydrators in between are arbitrary, but may write only the fields that their texts write (`Published`). None of these is an id, the score, the ancestors, a carousel flag or a source (`hydrators_spare_the_selection`).

`conditions_hold` shows that the conditions can be met. Four small requests finish.

## What is assumed

- **The list after the first filters** is in the encoding of `FiveProof.Whole`, and the query has the switches. No theorem says that the published stages leave such a list. All other assumptions of [FiveScorers](FiveScorers.md#limits) hold here too.
- **The late posts have the declared fields** (`Late`), and an action is one of upstream's enum.
- **`excluded_safety_labels`, `CarouselScoring::from_query` and `select_videos`** are parameters. `select_videos` returns posts and has no side effect (`Picks`). This proof leaves the choice open. [CarouselSelection](CarouselSelection.md#how-it-joins-the-late-stage) separately proves which videos the picker returns given their scores and the required fields.
- **Every other component is arbitrary.** What the visibility service answers is not part of this.
- **`Filter::run`** may panic in its statistics. Its two macros are not modelled.

## The check

1. The 15 embedded texts of the late filters are the pinned ones, and so are the 3 of the filters that remove copies. So are 13 other pieces of text, the order of the filters and the list of hydrators. 70 altered copies are refused.
2. The five filter files, the selector, `video_carousel.rs` and `filter.rs` are compiled unchanged. `drop_duplicates_filter.rs` and `retweet_deduplication_filter.rs` are compiled unchanged as well. The tests of the others run too, except those of `video_carousel.rs`. The `tokio` tests of the conversation filter await nothing and run as plain tests. The methods of the runner and the lines of `execute_stages` from the selection to the cut are cut out of their files.
3. 131 requests go through that program and through the parsed texts in Lean, on binary64. They must agree on both lists of the selection, the counts of each filter, the kept, removed and left-over posts, the result, and the videos in the query. 11 of them start after the selection and have a NaN.
4. Twelve named requests must give in Rust the lists that are written down in the check. For `feed_gets_shorter`, `select_videos` must also pick the three videos that the example in Lean picks. For `no_refill_distinct`, the three filters that need no switch must be the ones that ran, and the two filters that remove copies must keep all 51 posts. They must remove 30 from `fifty_one_posts`. The posts of `fifty_one_through_the_pipeline` are there twice: with what the visibility hydrator writes alone, which leaves 34, and with all of it, which leaves 31.
5. 23 edits of the texts and 2 of the order must change what Rust does and break a proof. Lean must follow all of them, on 71 of the 131 requests, and must give the published answers for the 12 copies of the unedited texts. One edit is the one from 50 places to 51. Two more edits, of the runner, are tried in Rust alone.

**What Lean gets from Rust:** the posts that `select_videos` picked, and their order, as noted when it is called. It also gets the arguments of that call. It works out its own, and stops if they are not the same. **Everything else it computes from the request.**

Lean only copies the picks and the arguments into its answer, so that these two agree says nothing. The arguments are compared when Lean calls `select_videos`. A call that Rust makes and Lean does not would show in the videos of the query, but not for the one edit that never writes them. The requests with 51 posts have the carousel off, so nothing is picked for them.

**What a broken proof shows.** The proof of the published text does not compile for the edited one. It does not show that the theorem is false there. That the behaviour is another one is what compiled Rust shows.

**What is the same hand on both sides**, so that a mistake there would not show:

- The hydrators. Both sides write what the request says.
- The excluded labels. Rust runs `excluded_safety_labels` over a made-up table of five labels, and Lean gets the numbers.
- The carousel score that orders the copies. Rust runs upstream's formula, with only the weights for opening a video and for the weighted score ever set. Lean has the same formula in the check, and not from a parsed text.

**The runner in Lean.** The Lean side of the comparison has its own loop over the filters. It is not the parsed `execute_stages`, which only the kernel runs, on five requests. [StageRunner](StageRunner.md) compares the runner. This is why the claim about whole requests is at `model`.

**NaN.** No request has a NaN before the selection, because `select` may then panic or give any order. No carousel score is a NaN either: every number that goes into it is finite. So the sign of a NaN, which [differs between machines](TopKSelection.md), does not matter here.

## Not covered

- The result is that of the Phoenix pipeline. The server and the For You mixer come after it, and may drop or add items. **In the result does not mean shown.**
- A run that panics or never ends.
- How often a result is shorter than 35, or a conversation is lost. All posts here are made up.
- How the client displays the selected videos.

## Files

| File | Content |
| --- | --- |
| `LateSelection.lean` | The statements |
| `LateSelectionProof/Syntax.lean`, `Source.lean` | The parser, with one more form of `format!`, and the texts |
| `LateSelectionProof/Posts.lean`, `Context.lean` | A post after the hydrators, the request, and what the texts run against |
| `LateSelectionProof/Filters.lean`, `Dedup.lean`, `Carousel.lean`, `Run.lean` | Each filter, the conversations, the carousel, and `Filter::run` |
| `LateSelectionProof/Stage.lean` | The five in a row and the cut, on lists |
| `LateSelectionProof/Wired.lean`, `Response.lean` | The five in the runner, and one request to its response |
| `LateSelectionProof/Examples.lean`, `Distinct.lean`, `Witness.lean`, `Unscored.lean` | Made-up requests |
| `LateSelectionProof/Met.lean`, `Holds.lean` | They meet the conditions |

`Source.lean` has upstream text, under Apache-2.0.
