# From the viewer of a request to the posts of the feed

[FullPostFeed](FullPostFeed.md) runs Phoenix on full posts behind one For You request. Its first open point is that the query of that run is a constant, so every viewer gets the same run. `ViewerToFeed.lean` makes the query from the one that the server has. It is for [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/ViewerToFeed.py /path/to/x-algorithm   # needs neither Lean nor Rust
```

**Status: the proofs and the check pass. No person has reviewed the work.** All three jobs of run [51509122135](https://github.com/decocereus/x-algorithm-lean/actions/runs/51509122135) on Linux passed on 24 December 2026, on snapshot `ea89b9c1` with Lean 4.37.1. The kernel job compiled, audited and replayed this part and [FullPostFeed](FullPostFeed.md) with all that they import, 425 modules. It was not a run of the whole repository, and it did not read upstream. The Python check, in its own job, did. After the run only the two notes and the `gaps` of the claims changed. The claims are at `model` and close no obligation. Agents have read the statements.

In the run before, [51501036716](https://github.com/decocereus/x-algorithm-lean/actions/runs/51501036716), only `ViewerToFeedProof/Lookup.lean` of this part was compiled. The others are built on `FullPostFeedProof/Feed.lean`, which failed there. One step of that file was repaired. In the Lean files of this part only comments in `ViewerToFeed.lean` changed, and no statement did.

## Muted accounts are not in the request

The obvious plan is to carry `user_features.muted_user_ids` from the server's query into Phoenix. In X's code that would carry nothing:

- The request message has no muted accounts, and `ScoredPostsQuery::new` leaves `muted_user_ids` at its default, an empty list.
- No query hydrator of For You writes the field. The constructor of For You has no `MutedUserIdsQueryHydrator`.
- Phoenix has one. It asks the social graph for `query.user_id`, and its `update` writes the answer to the field.

So when `run_pipeline` calls Phoenix, the list is empty for everyone. **What carries the difference between two viewers is `viewer_id`**, and the mutes come from a lookup inside Phoenix. The proof follows that way. `enter` carries both fields, and `Fresh` says that the second one is empty.

## The way

| Step | From X's text? |
| --- | --- |
| The handler and `QueryBuilder::build` put `viewer_id` into `query.user_id` | Yes |
| The query hydrators of For You leave `user_id` and `muted_user_ids` alone | Premise `Keeps`. X's `update` texts meet it (`published_updates_keep`) |
| `ScoredPostsSource` and `run_pipeline` hand the query to Phoenix | Yes, as in `FullPostFeed` |
| `Full.enter` puts the two fields into the query of the run on full posts | **No.** In X there is one type and no such step |
| `MutedUserIdsQueryHydrator` asks for `query.user_id` and writes the answer | Yes, both methods. The service is a table |
| `AuthorSocialgraphFilter` removes the posts of muted authors | Yes, the whole `filter`, on the query and the posts of the run |
| The other filters, the selector and the response | As in `PhoenixSelection` |
| A full post becomes a candidate of the server | **No**, as in `FullPostFeed` |
| The rest of For You, to the response | As in `FullPostFeed` |

## The result

**`viewer_reaches_phoenix`.** One of the four For You methods came back. It refused the request, or it shows a feed `f`. Then `f` has no ordinary post, or its ordinary posts are from one finished run (`FromRun` of `FullPostFeed`). The query that For You handed to Phoenix for it has `user_id` equal to the `viewer_id` of the message, and no muted accounts yet. It holds for any Phoenix on full posts.

The run itself gets what `enter` makes of that query, and for any Phoenix the theorem says nothing about `enter`. The Phoenix of the control `fixed_query` meets every premise, and its run is for viewer 5 whoever asks. That the two fields reach the run is shown only for the Phoenix of the example.

**`lookup_text`, `lookup_in_run`.** For any viewer and any answers, the two texts of the hydrator put what the service says about that viewer into the query. If the service fails, `hydrate` is an `Err`.

**`viewers_differ`.** Four messages to one server. They differ in `viewer_id` only. The posts, the table, the other services and every component are the same.

| Viewer | The table says | Feed | Removed in the run |
| --- | --- | --- | --- |
| 5 | muted 7, the author of post 6 | 1, 2 | 1, 5, 30, **6**, 4 |
| 9 | muted 1, the author of all other posts | 6 | 1, 5, 30, **2, 1, 4** |
| 8 | muted nobody | 6, 1, 2 | 1, 5, 30, 4 |
| 10 | the lookup fails | 6, 1, 2 | 1, 5, 30, 4 |

**`mutes_behind_feeds`** joins each feed to its run: the request came back with these posts, they are from one finished run on a query for this viewer, that run removed these posts, and the query of its response has these mutes.

Two computations are used for each viewer: the whole request, and the run alone on the query that `enter` makes. That the second is the run behind the feed is proved from `viewer_reaches_phoenix`, and it is not a premise.

**`conditions_hold`.** The made-up server meets every premise, for any Phoenix.

The lookup for viewer 10 fails. The runner continues with an empty list and returns the same posts as for viewer 8. The example gives no information about whom viewer 10 actually muted or how often a lookup fails on X.

## Negative controls

| Change | Viewer | Feed | Theorem |
| --- | --- | --- | --- |
| None | 5 | 1, 2 | `viewers_differ` |
| None | 9 | 6 | `viewers_differ` |
| `enter` ignores the request, as in `FullPostFeed` | 9 | 1, 2 | `fixed_query` |
| Nobody asks the table | 5 | 6, 1, 2 | `nobody_asks` |
| The table says that 5 muted 1 and not 7 | 5 | 6 | `other_answer` |

The posts of the case have no mutes of their own (`silent`). So a mute can only come from the table.

## What is assumed

`Links`, `Sound` and `FromTexts` are those of [FullPostFeed](FullPostFeed.md#what-is-assumed). `Keeps` is new. No premise says that a run finished, that anyone is muted, or which posts are in the feed. `checks/ViewerToFeed.py` keeps this list.

## What is not claimed

- **That the whole query is carried.** Only `user_id` and `muted_user_ids` are. The other fields of the query of Phoenix are those of the case: switches, seen and served posts, topics, country, history. So a difference between two viewers in one of those is not followed.
- **That any score is carried.** All scorers are off, the posts come with their scores, and the server's candidate has no score. It has the id, the author, the reposted id and a fixed verdict on brand safety.
- **That the case theorems of `PhoenixSelection` hold for this run.** `request_to_case` of `FullPostFeed` is about the components of a case. Here one filter and one hydrator are others, and its conditions were not proved again. So nothing general is said here about the filters of the run.
- **All effects of a mute.** `FollowingRepliedUsersHydrator` of Phoenix reads `muted_user_ids` too. It is off here, so only the effect through `AuthorSocialgraphFilter` is followed.
- **That the response tells why its list of mutes is empty.** It is empty for 8, who muted nobody, and for 10, whose lookup failed. It would also be empty with the hydrator off. Only the table and the switch tell these apart.
- **Blocks.** Nobody is blocked, and nobody blocks the viewer. The author of a reposted post is not known to the filter here, although X's hydrators may fill it in. With nobody blocked that changes nothing.
- **That the other filters read the viewer.** `SelfTweetFilter` and others do in X. As in `PhoenixSelection`, 18 of the early filters are read as partitions with answers that are written down. That `AuthorSocialgraphFilter` is on is written down too. In X it has the default `enable`, which is `true`.
- `Filter::run` and `QueryHydrator::run` around the two texts, with their statistics and tracing.
- A lookup that panics or never comes back. The table always answers.
- Real mutes, posts or services, and how often a request is like this.
- Other items with a post id, the order of the feed in general, and requests that panic or never end, as in `FullPostFeed`.
- A comparison with compiled Rust. There is none here, neither of a whole request nor of a part.

## What would come next

1. **All fields that Phoenix reads.** `enter` would write the whole `ScoredPostsQuery`, checked against the fields that the texts name.
2. **`blocked_user_ids`.** `BlockedUserIdsQueryHydrator` has the same form and feeds the same filter. It would need the author of the reposted post.
3. **The conditions of `PhoenixSelection` for these components**, so that its theorem about the filters and the 50 places applies to each viewer.

## What the check does

1. It compares the three parsed texts with upstream, byte for byte, and looks for six places on the way of the viewer. It looks for the hydrator in Phoenix and its absence in For You, and for any other assignment to `muted_user_ids` in `home-mixer`.
2. It reads the statement, the two new structures and the definitions of `enter`, the lookup and the filter as text. They must be those written in the check.
3. A small copy in Python gives the feeds, removed posts and mutes of the four viewers and the three controls. They must be those of the theorems.
4. 32 altered copies must be refused, each for its reason. 7 altered pipelines must change the answers of exactly the viewers that are named.

It cannot tell whether a proof is right, and it does not see an assumption that is hidden in a definition of another file. The other texts behind a feed are compared by `checks/FullPostFeed.py`.

## Files

| File | Content |
| --- | --- |
| `ViewerToFeed.lean` | The statements |
| `ViewerToFeedProof/Carried.lean` | `viewer_id` from the message to the query that Phoenix gets, for any server. `feed_carried` repeats the proof of `FullPostFeed.feed_from_run`, which does not say which query it is about |
| `ViewerToFeedProof/Lookup.lean` | The two texts of `MutedUserIdsQueryHydrator` |
| `ViewerToFeedProof/Phoenix.lean` | `enter`, and the Phoenix with the lookup and the text of the filter |
| `ViewerToFeedProof/Example.lean` | The table, the messages, and a request joined to its run |
| `ViewerToFeedProof/Runs.lean`, `Viewers.lean`, `Others.lean`, `Changed.lean` | What the kernel computes |

No upstream text is copied here. The texts are in the files of the parts, with their attribution.
