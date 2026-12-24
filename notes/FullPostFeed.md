# From full posts to one For You feed, in one run

[PhoenixSelection](PhoenixSelection.md) follows full posts through one run of Phoenix, with X's texts for the 27 filters, five scorers and the selector. [OuterComposition](OuterComposition.md) follows one For You request, but its Phoenix runs on candidates that have only the fields of the response. [PhoenixToFeed](PhoenixToFeed.md) compares two runs, under a condition (`Behind`) that is not known to hold for X's texts. `FullPostFeed.lean` needs no such condition, because there is one run. It is for [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/FullPostFeed.py /path/to/x-algorithm   # needs neither Lean nor Rust
```

**Status: draft. No Lean file of this part has been compiled.** All that is said about theorems below is what the files are meant to prove. The claims are at `model` and close no obligation. Only the author, an agent, has read the statements.

## How the two fit together

`ScoredPostsServer::run_pipeline` calls Phoenix and reads its response. In the model this call is a function from the query of the server to a response, and the server does not see more of it. So the run behind it may have another type of posts.

`Full.stages` is such a call. It runs the parsed `execute_stages` on the wiring of the parsed constructor, on full posts. When the run has finished, and not before, each post of the response becomes a candidate of the server (`Full.read`). If the run panics or never ends, so does the call. Nothing in the files of the two parts had to change.

**This step is not a text of X.** There both have the type `PostCandidate`, and nothing is converted.

## The result

**`request_to_run`.** One of the four For You methods came back. It refused the request, or it got a feed `f` and shows it. Then `f` has no ordinary post, or there are in this same request:

1. a finished run of Phoenix on full posts, with a response `r₀`;
2. the join of For You, whose first answer has the posts of `r₀.selected`, all of them and in this order;
3. the feed, which has no post and no id more often than `r₀.selected`.

It holds for any components on full posts.

**`request_to_case`.** With a case of `PhoenixSelection` in that place, the run is the one that `PhoenixSelection` is about. So its theorem applies: the 22 early filters, the 50 places and the five late filters. No id is an ordinary post of `f` twice, and each was selected.

**`conditions_hold`.** A made-up server meets every premise, for any Phoenix.

**`two_posts_shown`.** `get_for_you_feed` comes back with the ordinary posts 1 and 2. Seven full posts go in. The run that this request waited for selected 1 and 2, and removed 1, 5, 30, 6 and 4.

**`scored_posts_shown`.** The same server with the request of [ActivePhoenix](ActivePhoenix.md). Seven posts arrive without a score. The run behind the feed called `PhoenixScorer` and `VMRanker`, and the feed has 3 and then 2, with the scores that `VMRanker` wrote in that run.

The kernel computes each of these requests from the handler to the response, and Phoenix runs inside. The ids are not a premise.

## Negative controls

| Change | Feed | Theorem |
| --- | --- | --- |
| None | 1, 2 | `two_posts_shown` |
| Post 1 is the pushed post | 2 | `pushed_away` |
| 900 is the pushed post, and 2 reposts it | 1 | `pushed_away` |
| Nobody is muted | 6, 1, 2 | `follows_full_posts` |
| The visibility service drops nothing | 1, 2, 4 | `follows_full_posts` |
| The server reads the removed posts of the same run | 1, 5, 30, 6, 4 | `other_list` |
| With scorers | 3, 2 | `follows_scores` |
| With scorers, and Phoenix predicts more for 1 | 1, 2 | `follows_scores` |
| With scorers, and the ranker gives 3 less | 2, 1 | `follows_scores` |

The visibility answers and the predictions are not among the fields that the server reads here, and still they decide what the feed has. `other_list` shows that the texts of For You do not check which list they get. That it is the selected one rests on the text of `run_pipeline`.

## What is assumed

| Premise | Content |
| --- | --- |
| `Links` | The two conversions of a post on the way to the feed are X's texts, as in `SharedTimeline` |
| `Sound` | For You only: when its components are on, that its sort sorts, that `join_all` keeps the order, and that the first source runs its text in front of this Phoenix |
| `FromTexts` | The seven other sources, the three filters and the selector of For You are X's texts, as in `OuterComposition` |
| `Full.sorts` | The sort in Phoenix sorts |
| `small`, in `request_to_case` | The case has fewer than 999 posts, because its loops have room for so many |

No premise says that a run finished, that two runs or two lists agree, that ids are different, or which posts are in the feed. `checks/FullPostFeed.py` keeps this list. For the made-up server all premises are proved.

## What is not claimed

- **That the run depends on the request.** In both cases the query of Phoenix and the posts are those of the case. The viewer and the message of the For You request do not reach them. `Full.enter` has a place for that, and the cases do not use it. So the example joins the outputs of Phoenix to For You. It does not join the inputs.
- **That real services answer so.** The posts, the predictions, the rows of the ranker, the visibility answers and all clients are written down. So are the answers of the 19 early filters that `PartitionFilterProof` reads. The other filters run their parsed texts.
- **That all filters matter in the example.** Only five of the 27 remove a post there. The second copy of 1 would also go without the first filter, because the third one takes its place.
- **The other fields of a post.** `seen` reads the id, the author and the reposted id. The verdict on brand safety is a fixed number, because no hydrator writes one in these runs. The other fields of the candidate keep their defaults.
- **Anything about other items with a post id.** A pushed post, a carousel, an ad, a quote or an ancestor can carry the id of an ordinary post. The carousel is empty here, and there are no ads.
- **The order of the feed in general, and which posts For You drops.** The examples have an order, and the theorem does not speak of it.
- A request that panics or never ends.
- The layout of a timeline. `request_to_run` covers the two methods that return one, up to the feed that they show. The casts to `i64` are in `PhoenixToFeed`.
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
