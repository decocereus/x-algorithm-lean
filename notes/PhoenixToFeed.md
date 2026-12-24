# From the posts that Phoenix hydrated to one For You feed

[PhoenixSelection](PhoenixSelection.md) follows one run of Phoenix from the hydrated posts to its response, with X's texts for the 27 filters, five scorers and the selector. [OuterComposition](OuterComposition.md) follows one For You request from the call to the response. It says that the ordinary posts are from the run of Phoenix that this request waited for, and leaves nearly all components of that Phoenix open. `PhoenixToFeed.lean` is to join the two, for [xai-org/x-algorithm](https://github.com/xai-org/x-algorithm/tree/706805eb64838b32149655d53aad106794f71122) (Apache-2.0) at `706805eb64838b32149655d53aad106794f71122`.

```sh
python3 -B checks/PhoenixToFeed.py /path/to/x-algorithm   # needs neither Lean nor Rust
```

**Status: draft. No Lean file of this part has been compiled.** All that is said about theorems below is what the files are meant to prove. The claims are at `model` and close no obligation. Only the author, an agent, has read the statements.

**The result has a condition that is not known to hold.** It is called `Behind`, and says that each component of the live Phoenix does what X's text does on the full post. It is not proved for the release. It is also not shown that a request with posts can meet it with X's texts.

## Why the two do not fit together

`PhoenixSelection` runs `execute_stages` on `Bridge.Val`, a post with all its fields. The server of `OuterComposition` runs the same text on `Entry.Candidate`, which has only the fields that reach the response. A filter can read a field that `Entry.Candidate` does not have, and a hydrator can write one. So no function makes the full posts from the live ones, and the two runs cannot be one run.

To assume that both runs give the same list would be to assume the join. It is derived instead, from single calls.

## The result

**`two_runs`.** Two sets of components run in the same parsed text of `execute_stages` and its stages. `Matches` asks, for each component and each of its calls: if the live call comes back, so does the one on full posts, and what stood for each other before stands for each other after. Then, if the live run finished, so did the other one, and the selected posts are the first 35 of two lists that stand for each other.

What stands for what may differ from stage to stage. In the loops it may also depend on the components that are still to run. This is needed: a scorer can write a field that the live posts lack, and then the full list changes and the live one does not.

**`request_to_feed`.** One of the four For You methods came back. It refused the request, or the response shows a feed `f`. Then `f` has no ordinary post, or there are in this same request:

1. the run of For You that gave `f`, and the join of its sources;
2. the run of Phoenix whose whole response that join got from `ScoredPostsSource`;
3. behind it, one finished run of X's texts, which selected the same ids in the same order.

`PhoenixSelection.in_request` is applied to the third. If its posts have the encodings that it asks for, then for the ordinary posts of `f`:

- **No id is there twice.**
- **Each is a post of that response of Phoenix.** It passed the late filters, had one of the first 50 places, and is one that the hydrators left.
- **There is no refill.** `f` has no more ordinary posts than that response. A post with a later place is not in `f`, and neither is an id of which the 22 filters kept no post.

**`shown_once`.** The timeline casts an id to `i64`. Ids below 2^64 stay different. The bound is a premise because an id is a `Nat` in `Entry`. `bound_needed` has two larger numbers that become one.

## The example

`finished_behind` takes the finished request of `OuterComposition.finished`, whose feed has the ordinary posts 1, 2, 3, 4, 5 and 7. It puts a pipeline on other posts behind the Phoenix of that server. These have a field `scored` that the live posts lack. Each scorer raises it and each filter reads it. `two_runs` gives the finished run on these posts, and no id is in the feed more often than there.

**This second pipeline is made up. It does not have X's texts for the filters, the scorers and the selector.** So the example shows that `Matches` can hold for the server of a request with posts, while hidden fields change. It says nothing about `Behind` with X's texts, and it does not use `request_to_feed`.

`not_for_free` shows that the premises about components are needed. It changes only the filters of the made-up pipeline, so that they drop a post that a scorer wrote to. Then that pipeline selects nothing, and the live one still selects seven posts.

## What is assumed

| Premise | Content |
| --- | --- |
| `Live.Sound`, `FromTexts`, `InPhoenix`, `Quiet` | Those of `OuterComposition.request_to_response`, unchanged |
| `Behind.sound` | Those of `PhoenixSelection` about components: when they are on, that the selector is on, that sorts sort, and what the late hydrators may write |
| `Behind.parts` | `Matches`: 16 statements about single calls. One is for each kind of component, and one says that the lists before the scorers can be the lists after the filters |
| `Behind.start`, `Behind.moment` | The query and the calls before the request stand for each other |
| `Behind.ids` | Posts that stand for each other after the late filters have the same `tweet_id`, a `u64` on one side and the `Nat` of `Entry.Candidate` on the other |
| `Arrived`, `After` | Those of `PhoenixSelection` about the encodings of the hydrated posts and of the posts after the late hydrators |

`Behind` is asked for each moment at which the Phoenix of the server came back, and it may use other components for each. No premise says that ids are different, that two runs or two lists agree as a whole, that the run on full posts finished, or which posts are in the feed. `checks/PhoenixToFeed.py` keeps this list.

## What would close the gap

- **A Phoenix of the server that has X's texts.** `Behind` would follow if the live posts had all fields, with `Entry.Candidate` read from them at the end. The server of `ForYouPath` is general in its type of items, but `OuterComposition` and `SharedTimeline` fix it to `Held`. That change is in their files.
- **A request with posts that meets `Behind` with X's texts.** It needs such a server, and that the conditions of `PhoenixSelection` hold for a request (`PhoenixSelectionProof.Met`). That file is under test elsewhere, and nothing here uses it.

## What is not claimed

- **Anything about other items with a post id.** A pushed post, a carousel, an ad, a quote or an ancestor in a conversation can carry the id of an ordinary post. `other_items` is a feed with post 1 and a carousel that starts with post 1. In a timeline a post can so be seen twice.
- Two posts with the same original, such as a post and its repost. `Answered` says that Phoenix does not answer with both, but only ids are carried to the feed here.
- Which ordinary posts For You drops, and their order.
- Anything about a request that panics or never ends. The run on full posts may finish where the live one does not.
- The state that components share, beyond the traces and the relation `moments` that `Behind` picks. The network posts and the cell of `ThunderSource` are as in `SharedTimeline`.
- That such a request happens on X, or how often.
- A comparison with compiled Rust. There is none here, neither of a whole request nor of a part. `checks/OuterComposition.py` runs the texts of For You in Rust, with a made-up Phoenix.

## What the check does

1. It runs the text comparisons of `PhoenixSelection` and `OuterComposition`, and looks for the eight places in upstream that carry an id: `tweet_id: u64`, the one run of Phoenix, its selected candidates, the new `ScoredPost`, the items of `ScoredPostsSource`, and the cast to `i64`.
2. It reads the statement of `request_to_feed` and the structures of its premises. They must be those written in the check. Those taken from `PhoenixSelection` must be the assumptions that its own check lists.
3. A small copy in Python runs both sides on two requests. The live side sees ids only.
4. 29 altered copies must be refused, each for its reason. Among them are a premise that ids are different, a premise that the second run finished, another candidate id in Rust, and a dropped conclusion. 11 altered parts must break exactly the named parts of the result, such as a live filter that keeps what the full one drops, or a For You that copies posts.

It reads statements as text. It cannot tell whether a proof is right, and it does not see an assumption that is hidden in a definition of another file.

## Files

| File | Content |
| --- | --- |
| `PhoenixToFeed.lean` | The statements |
| `PhoenixToFeedProof/Sim.lean` | What it means that one call follows another, and the rules for it |
| `PhoenixToFeedProof/Runs.lean` | `Matches`, and from the components to the whole run |
| `PhoenixToFeedProof/Feed.lean` | `Behind`, `Ordinary`, `Origin`, the ids, and the way to the feed |
| `PhoenixToFeedProof/Example.lean` | The finished request with the made-up pipeline behind it |

No upstream text is copied here. The texts are in the files of the two parts, with their attribution.
