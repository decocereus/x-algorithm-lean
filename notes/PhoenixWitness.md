# A For You request with X's Phoenix texts behind it

[PhoenixToFeed](PhoenixToFeed.md) follows the posts of Phoenix to the ordinary posts of one For You response. It has one premise about Phoenix, `Behind`: each component of the live Phoenix does on `Entry.Candidate` what X's text does on the full post. It shows no request with posts that meets this premise. `PhoenixWitness.lean` has one. The texts are those of [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

**Status: two runs failed, and the last repair has not been compiled.** Count no theorem of `PhoenixWitness.lean` yet. The lists of ids below are what the kernel is asked to confirm. They were predicted by hand from [ActivePhoenix](ActivePhoenix.md). The claims are at `model` and close no obligation. Agents have read the statements. No person has reviewed the work.

Run [51524514584](https://github.com/decocereus/x-algorithm-lean/actions/runs/51524514584) on Linux checked commit `44be20b1` with Lean 4.37.1 on 24 December 2026.

| Part | Result |
| --- | --- |
| `Behind.lean` | Did not compile. In three steps, for a filter, the selector and a late filter, an older fact took the name of the one that was meant |
| `Request.lean`, `Lists.lean`, `Finished.lean`, `PhoenixWitness.lean` | Skipped, as they import it. No run has compiled them. So no kernel has made the computations on the seven posts or on the feed |
| `Notes.lean`, `Player.lean`, `Script.lean`, `Clash.lean` | Compiled, audited for axioms and replayed by the kernel. `Clash.lean` has the proof behind `active_has_no_match`, but the public theorem is in a skipped file |
| The other 405 modules, which this file imports | Passed. The kernel job had 414 modules and 40 claim files. It is not a run of the whole repository |
| `checks/PhoenixToFeed.py` | Passed in the other job. It is about [PhoenixToFeed](PhoenixToFeed.md), and tests nothing here |

After the run the three steps got a name of their own. No statement changed. The run before, [51516407879](https://github.com/decocereus/x-algorithm-lean/actions/runs/51516407879) on commit `59fad102`, stopped in `Player.lean`, which now passes.

| Theorem | What it says |
| --- | --- |
| `replayed` | If the calls of X's texts on one request do not look at earlier calls, and all come back, then a server whose Phoenix leaves the reduced posts that they left satisfies `Behind`, at every moment and for every query |
| `active_replays` | X's texts for the 27 filters, five scorers and the selector meet these conditions on the seven posts of `ActivePhoenix` |
| `what_it_does` | What the texts make of the seven posts |
| `finished` | A For You request on that server comes back with the ordinary posts 3 and 2. `request_to_feed` applies, and no condition of `PhoenixSelection` is left open |
| `active_has_no_match` | The components of `ActivePhoenix` as they are cannot stand behind a live Phoenix |

## The Phoenix of this server is made up

It follows a script. For each component the script has the reduced posts that X's text left when it was called on the full posts. The script is computed, and no id, score or order in it is written down. But **the live Phoenix does not run X's filters, scorers or selector on `Entry.Candidate`**. It cannot in general, because the filters read fields that `Entry.Candidate` does not have.

So the result is that `Behind` can be met with X's texts and with posts, and that `request_to_feed` then says something about a real response of the model. **It does not say that X's server meets `Behind`.** `replayed` also shows how weak `Behind` is on its own. Whatever the texts do on one request, some Phoenix has it behind it. To use `request_to_feed` for the release, `Behind` has to be proved for the release's Phoenix.

## The request

| Step | Ids |
| --- | --- |
| Arrive, without scores | 2, 1, 30, 1, 5, 3, 4 |
| After the filters before the scorers | 2, 1, 3, 4 |
| After the selector | 3, 4, 2, 1 |
| After the visibility filter | 3, 2, 1 |
| After the conversation filter | 3, 2 |
| Ordinary posts of the feed | 3, 2 |

All rows but the second are statements in `what_it_does` and `finished`. The second is not stated. The posts, predictions and rows of the ranker are those of `ActivePhoenix`, and so are its limits: the ranker has no row for post 1, which is artificial, and with the lowest score first the response would have the same ids.

At each stage the live posts are the reductions of the full ones, one by one: id, author, repost, reply, score, network and ancestors. That is more than `Behind` asks, which is the ids at the end. It holds between the two runs of Phoenix. `finished` states only ids of the feed.

## An interface that cannot be met

`enable` of `VideoFilter` (`home-mixer/filters/video_filter.rs`, line 9) and of `AncestorVideoFilter` (`home-mixer/filters/ancestor_video_filter.rs`, line 9) is the same text, `query.exclude_videos`. On a live query both are on or both are off. In `ActivePhoenix` a written list has all 22 early filters on, and the parsed text has `AncestorVideoFilter` off. `Matches` asks each component of the full side to agree with the live one about `enable`. So no relation fits that relates the query of `ActivePhoenix` to a live query whose store has a Boolean `exclude_videos`. A relation that relates it to no query is not excluded, but `Behind` asks for one that relates the queries at the start.

This is no mistake in `ActivePhoenix`, which is about one run on full posts. For a server the conditions have to change. Here the early filters are on when their parsed `enable` says so for a request without cached posts, on both sides. On the full side the scorers and late filters still ask their parsed `enable` on the full query, and the kernel compares the answers.

## Which filters are on

"X's texts for the 27 filters" does not mean that 27 filters run. One that is off is skipped, as upstream does.

- **Late filters:** three of five are on, and `what_it_does` lists them. `AncestorVideoFilter` and `VideoCarouselFilter` are off.
- **Early filters:** 15 of 22 should be on. This is read off the texts and `Activation.phoenix_filters`, and no theorem here states it. `VideoFilter` is off, and so are the six that the published switches turn off: `ZeroFavCodivertFilter`, `NewUserSoftNsfwFilter`, `NonNsfwConsumerSoftNsfwFilter`, `NewUserMinEngagementFilter`, `InventoryHoldoutFilter` and `FavHoldoutFilter`. In `ActivePhoenix` all 22 are on.
- **`TopicIdsFilter` and `FairShareRankingFilter` are among the 15 for an artificial reason.** Every question of `enable` that is no field or switch gets the answer `false`, also "is the list of topics empty?" and "is there no scoring sequence?". Both filters are among the 19 with supplied answers, and remove nothing.

## What is supplied

- The seven posts, what Phoenix predicts, the rows of the ranker, the value model, and the verdict of the visibility service, with a model of its hydrator.
- The answers of the 19 filters that `PartitionFilterProof` reads as partitions. They remove nothing. The other three early filters run their texts, and so do the late ones.
- What `enable` reads besides the fields and switches of the query: `false` at each place. The switches have the published defaults, or `false` where none is known.
- On both sides `PopularPostsSource` has all the posts. Thunder answers with no posts. The other sources give nothing.
- `brandSafetyVerdict` of each live post, which the ads blender reads.
- All clients of For You, one prompt and no ads. The core data service does not know the pushed post, and there is none.

## What is not run

- **X's filters, scorers and selector on live posts.** See above.
- **Nearly all hydrators.** On the full side only the one for visibility is on, and it is a model. The others are off, because `PhoenixSelection` asks each one that is on for the exact writes of its text. On the live side they are on if their text says so, and they pass the posts on. `FollowingRepliedUsersHydrator` is the exception and runs its text.
- The bodies of the sources of Phoenix, except `ThunderSource` on the live side.
- The cold start of authors. It is off, and upstream's published value is on.

The texts of For You, of both runners and of the four methods, and the lists of components, are those of `OuterComposition`.

## What is not claimed

- **Anything about a cut.** Four posts reach the selector and two reach the feed. So the limits of 50 places and 35 posts take nothing out, and what `Explained` says about later places is about no post.
- **That the order shows the sort.** The order 3, 4, 2, 1 after the selector does. The ids of the feed do not: with the lowest score first they would be 3, 2 as well.
- That a request on X looks like this, or how often `Behind` holds there.
- That the script contains the removed posts. If two posts have the same note, the live Phoenix removes the copy without listing it. Statistics are not compared.
- Anything about texts that read the calls made before them, such as a shared cell. `Replays` excludes them.
- Anything about other requests on this server. The script is for one list of posts, whatever the viewer asks.
- A comparison with compiled Rust. There is none, and there is no check script for this file.

## Files

| File | Content |
| --- | --- |
| `PhoenixWitness.lean` | The statements |
| `PhoenixWitnessProof/Notes.lean` | The fields that a full and a live post share, and how the live side picks posts by them |
| `PhoenixWitnessProof/Player.lean` | The server whose Phoenix plays a script, and that it meets the assumptions of `request_to_feed` |
| `PhoenixWitnessProof/Script.lean` | The script of a run on full posts, and the check of it |
| `PhoenixWitnessProof/Behind.lean` | `Replays`, and from it to `Matches` and `Behind` |
| `PhoenixWitnessProof/Request.lean` | The full side for the posts of `ActivePhoenix`, with conditions that a server can have |
| `PhoenixWitnessProof/Lists.lean` | What `PhoenixSelection` says of its finished run |
| `PhoenixWitnessProof/Finished.lean` | The computations and the finished request |
| `PhoenixWitnessProof/Clash.lean` | The two filters that ask for `exclude_videos` |

No upstream text is copied here. The texts are in the files that these import, with their attribution.
