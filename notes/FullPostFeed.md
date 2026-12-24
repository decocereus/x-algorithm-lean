# From full posts to one For You feed, in one run

[PhoenixSelection](PhoenixSelection.md) follows full posts through one run of Phoenix, with X's texts for the 27 filters, five scorers and the selector. [OuterComposition](OuterComposition.md) follows one For You request, but its Phoenix runs on candidates that have only the fields of the response. One could compare two runs instead, under the condition that each component does the same in both. That is not known to hold for X's texts. `FullPostFeed.lean` needs no such condition, because there is one run. It is for [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/FullPostFeed.py /path/to/x-algorithm   # needs neither Lean nor Rust
```

**Status: the proofs and the check pass. No person has reviewed the work.** All three jobs of run [51509122135](https://github.com/decocereus/x-algorithm-lean/actions/runs/51509122135) on Linux passed on 24 December 2026, on snapshot `ea89b9c1` with Lean 4.37.1. The kernel job compiled, audited and replayed this part and [ViewerToFeed](ViewerToFeed.md) with all that they import, 425 modules. It was not a run of the whole repository, and it did not read upstream. The Python check, in its own job, did. After the run only the two notes and the `gaps` of the claims changed. The claims are at `model` and close no obligation. Agents have read the statements.

In three runs before it, on the same day, the kernel job failed:

- [51491582904](https://github.com/decocereus/x-algorithm-lean/actions/runs/51491582904) (commit `09e936bc`) and [51494545253](https://github.com/decocereus/x-algorithm-lean/actions/runs/51494545253) stopped at `FullPostFeedProof/Server.lean`, because one step used `if_pos`, a deprecated name of `ite_eq_left`.
- [51501036716](https://github.com/decocereus/x-algorithm-lean/actions/runs/51501036716) (snapshot `ceabca6b`) compiled `Server.lean`. It stopped at `FullPostFeedProof/Feed.lean`, in the proof of `joined_posts`, where Lean could not infer the type of a list. The other seven files import that one and were not compiled.

The repairs changed these two steps and no statement.

## How the two fit together

`ScoredPostsServer::run_pipeline` calls Phoenix and reads its response. In the model this call is a function from the query of the server to a response, and the server does not see more of it. So the run behind it may have another type of posts.

`Full.stages` is such a call. It runs the parsed `execute_stages` on the wiring of the parsed constructor, on full posts. When the run has finished, and not before, each post of the response becomes a candidate of the server (`Full.read`). If the run panics or never ends, so does the call. Nothing in the files of the two parts had to change.

**This step is not a text of X.** There both have the type `PostCandidate`, and nothing is converted. `Full.read` says which fields of a post the server sees, and `Full.enter` which query the run gets. Both are parameters, and the theorem holds for any choice. So it does not say that they are the right ones.

## The result

**`request_to_run`.** One of the four For You methods came back. It refused the request, or it got a feed `f` and shows it. Then `f` has no ordinary post, or there are in this same request:

1. a finished run of Phoenix on full posts, with a response `r₀`;
2. the join of For You, whose first answer has the posts of `r₀.selected`, all of them and in this order;
3. the feed, which has no post and no id more often than `r₀.selected`.

It holds for any components on full posts.

**`request_to_case`.** With a case of `PhoenixSelection` in that place, the run is the one that `PhoenixSelection` is about. So its theorem applies: the 22 early filters, the 50 places and the five late filters. No id is an ordinary post of `f` twice, and each was selected.

**`conditions_hold`.** A made-up server meets `Links`, `Sound` and `FromTexts`, with any Phoenix in that place. That a request comes back with posts is shown only by the two examples.

**`two_posts_shown`.** `get_for_you_feed` comes back with the ordinary posts 1 and 2. Seven full posts go in. The run that this request waited for selected 1 and 2, and removed 1, 5, 30, 6 and 4.

**`scored_posts_shown`.** The same server with the request of [ActivePhoenix](ActivePhoenix.md). Seven posts arrive without a score. The run behind the feed called `PhoenixScorer` and `VMRanker`, and its response has 3 and then 2 with the scores that `VMRanker` wrote. The feed has 3 and then 2. **It does not have the scores**, because `seen` leaves them out.

The kernel computes each of these requests from the handler to the response, and Phoenix runs inside. The ids are not a premise.

## Negative controls

The rows about a pushed post change the id in the request. All others change the case behind the server, its answers, or the list that the server reads. None changes the viewer.

| Change | Feed | Theorem |
| --- | --- | --- |
| None | 1, 2 | `two_posts_shown` |
| Post 1 is the pushed post | 2 | `pushed_away` |
| 900 is the pushed post, and 2 reposts it | 1 | `pushed_away` |
| The case has no muted author | 6, 1, 2 | `follows_full_posts` |
| The visibility service drops nothing | 1, 2, 4 | `follows_full_posts` |
| The server reads the removed posts of the same run | 1, 5, 30, 6, 4 | `other_list` |
| With scorers | 3, 2 | `follows_scores` |
| With scorers, and Phoenix predicts more for 1 | 1, 2 | `follows_scores` |
| With scorers, and the ranker gives 3 less | 2, 1 | `follows_scores` |

That 6 is removed is a supplied answer for `AuthorSocialgraphFilter`, and that 4 is removed follows from a supplied verdict. The visibility answers and the predictions are not among the fields that the server reads here, and still they decide what the feed has. `other_list` shows that the texts of For You do not check which list they get. That it is the selected one rests on the text of `run_pipeline`.

## What is assumed

| Premise | Content |
| --- | --- |
| `Links` | The two conversions of a post on the way to the feed are X's texts, as in `SharedTimeline` |
| `Sound` | For You only: when its components are on, that its sort sorts, that `join_all` keeps the order, and that the first source runs its text in front of this Phoenix, at some moment after the request reached For You |
| `FromTexts` | The seven other sources, the three filters and the selector of For You are X's texts, as in `OuterComposition` |
| `Full.sorts` | The sort in Phoenix sorts |
| `small`, in `request_to_case` | The case has fewer than 999 posts, because its loops have room for so many |

No premise says that a run finished, that two runs or two lists agree, that ids are different, or which posts are in the feed. `checks/FullPostFeed.py` keeps this list. For the made-up server all premises are proved.

## What is not claimed

- **That the run depends on the request.** In both cases the query of Phoenix and the posts are those of the case. The viewer and the message of the For You request do not reach them. The query of a case names no viewer, and the muted authors are a list in the case. `Full.enter` has a place for the request, and the cases ignore it. In the cases `Full.back` gives the server its own query again, where X's server goes on with the query of the response. So the example joins the outputs of Phoenix to For You. It does not join the inputs.
- **That real services answer so.** The posts, the predictions, the rows of the ranker, the visibility answers and all clients are written down. So are the answers of the 19 early filters that `PartitionFilterProof` reads. The other filters run their parsed texts.
- **Video filters in the scored example.** This example inherits [two incompatible switch settings](ActivePhoenix.md#the-request). In the public code, a single query controls both video filters with the same field. The example demonstrates behavior under supplied conditions.
- **That real switches are like this.** That all 22 early filters are on is written down. So are the one source and the one late hydrator. In `two_posts_shown` the switches turn all five scorers off. In `scored_posts_shown` `EnableViewerColdStart` is off, and its published value is on.
- **That a real ranker leaves a post out.** In the scored case its reply has no row for 1, so 1 keeps the prediction as its score. The [published row builder](https://github.com/xai-org/x-algorithm/blob/706805eb64838b32149655d53aad106794f71122/vm-ranker/scoring/mod.rs#L167-L185) pairs posts and scores in order. [`one_row_each`](../RankReplyPath.lean) gives a row per post when there are enough final scores. This example supplies a reply directly. The two changed feeds of `follows_scores` need the score that 1 gets this way: 1 and 3 are in one conversation, and only the better one stays.
- **That all filters matter in the example.** Only five of the 27 remove a post in each of the two. In the first, the second copy of 1 would also go without the first filter, because the third one takes its place.
- **The other fields of a post.** `seen` reads the id, the author and the reposted id. The verdict on brand safety is a fixed number, because no hydrator writes one in these runs. The other fields of the candidate keep their defaults.
- **Anything about other items with a post id.** A pushed post, a carousel, an ad, a quote or an ancestor can carry the id of an ordinary post. `Full.stages` always hands on an empty carousel, so `request_to_run` is not about a Phoenix that fills it. The examples have no ads.
- **When the run was.** `FromRun` says that it started after some calls that follow those before For You. It does not say that these are the calls in the history of the request, and the calls inside Phoenix are not in that history. In the examples the components are the same at each moment, so this makes no difference there.
- **The order of the feed in general, and which posts For You drops.** The examples have an order, and the theorem does not speak of it.
- A request that panics or never ends.
- The layout of a timeline. `request_to_run` covers the two methods that return one, up to the feed that they show. The casts of ids to `i64` are not part of this.
- That such a request happens on X, or how often.
- A comparison with compiled Rust. There is none here, neither of a whole request nor of a part.

## What would come next

1. **A query that comes from the request.** `Full.enter` would build the query of Phoenix from that of the server, and the user's muted authors would come from it. The conditions of `PhoenixSelection` would then have to hold for that query and not only for the one of the case.
2. **The other fields.** A `read` for all fields that `candidates_to_scored_posts` reads, checked against its text.
3. **Conditions for any posts.** `request_to_case` is for the made-up services of a case. `request_to_run` with `PhoenixSelection.request_to_response` would give the same for others, if its premises are asked at each moment.

## What the check does

1. It runs the text comparisons of `PhoenixSelection` and `OuterComposition`. It looks for the seven places in upstream that carry a post: the one run of Phoenix, its selected candidates, two ids of `ScoredPost`, the call and the items of `ScoredPostsSource`, and the filter for a pushed post.
2. It reads the statement, the structures and the adapter as text. They must be those written in the check.
3. A small copy in Python gives nine feeds from the posts, answers and scores in the Lean files of the cases. They must be those of the theorems.
4. 29 altered copies must be refused, each for its reason. Among them are a premise that the run finished, an adapter that hands on another list or makes up a response when the run panics, and a conclusion about another feed. 9 altered pipelines must change exactly the feeds that are named.

It cannot tell whether a proof is right, and it does not see an assumption that is hidden in a definition of another file.

## Files

| File | Content |
| --- | --- |
| `FullPostFeed.lean` | The statements |
| `FullPostFeedProof/Server.lean` | A server with any Phoenix, `Sound`, and the Phoenix on full posts |
| `FullPostFeedProof/Feed.lean` | `FromRun`, and the way from the run to the feed |
| `FullPostFeedProof/Example.lean` | The cases of `PhoenixSelection` behind the server of `OuterComposition`, and that all premises hold |
| `FullPostFeedProof/Copies.lean`, `Pushed.lean`, `Changed.lean` | The requests that the kernel computes |
| `FullPostFeedProof/Scored.lean`, `Answers.lean` | The same with the request of `ActivePhoenix` |

No upstream text is copied here. The texts are in the files of the parts, with their attribution.
