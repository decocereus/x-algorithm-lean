import FreshQuotesProof.Route
import FreshQuotesProof.Filters

/-!
# Two quotes of one post in a fresh request

`ContentRoundTrip.two_quotes` shows what content dedup does to two posts that quote a third one, in a request that reuses cached scores. Such a request needs a cache with at least 500 usable posts, and the example
has two. Here two such posts go through one **fresh** request. No score is given: the home mixer computes it from one predicted like for each post, sends both posts to the ranker, and merges what comes back.

* `three_settings`: **the primary theorem.** The parsed `VMRanker::score`, the parsed request, the parsed ranker service with its content dedup and the parsed merge, in one run, for each value of the two switches.
* `plain_posts`, `what_is_sent`, `server_switch`: the two posts, the shape of the request, and the switch of the server.
* `exact_numbers`, `sizes`: the numbers, exactly and on 64-bit floats.
* `retrieved`, `opens_fresh`: the two posts can come from two sources of one request, which does not use the cache.
* `pass_duplicates`, `two_pass`, `same_posts`: both posts pass the filters that remove copies, and still have the quoted id. `different_posts_pass` says it for any posts with different ids and originals.

**Content dedup is on at the server in every setting.** The three settings differ only in what the home mixer sends. A server has a config only with `--config-sync-enabled`, which is off by default, and without
one content dedup does nothing. So this is not a request with all defaults of the release.

**What is made up:** the posts, their predictions, what the sources return, and the answers of all other services. Nothing here is about a live feed. The route, the filters and the scorer are three separate results
about the same ids, quoted id and network marks, and no theorem joins them in one run. The limits are in `notes/FreshQuotes.md`.

The texts are those of xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122 (Apache-2.0), as other files of this repository have them. `checks/FreshQuotes.py` runs these posts through the compiled
programs. That is evidence and no proof about Rust.
-/
namespace FreshQuotes
open FreshQuotesProof
open Bridge (Val FloatModel rat fieldV)
open Bridge.Machine (f64 floatLibm ratLibm)
open RoundTripProof (configured plainMarks)
open RequestPathProof (shapeOf asking named)
open ContentRoundTripProof (Trip)
open ContentReplyProof (keys)
open ContentProof (quotedOf)
open LocalValueProof.Witness (pow)
open EarlySelectionProof (Early filterV dropFn retweetFn dropName retweetName)
open OutcomeProof (Cand Built Past)
set_option autoImplicit false

/-! ## 1. The posts, the request and the server -/

/-- **Two ordinary posts, and no score yet.** They have different ids and authors, and neither is a repost or a reply. Both quote post 99, which is not in the list. No post has a cached weighted score, a score or
an attached reply of the ranker. All there is are the predicted likes, 0.45 and 0.5. -/
theorem plain_posts : cands.map Cand.id = [1, 2] ∧ (quotes.map (·.1.author_id)) = [11, 12] ∧ (quotes.map (·.1.retweeted)) = [none, none] ∧ (quotes.map (·.1.in_reply_to)) = [none, none] ∧
    (quotes.map (·.2.1.quoted)) = [some 99, some 99] ∧ cands.map (·.weighted) = [none, none] ∧ cands.map (·.score) = [none, none] ∧ cands.map (·.attached.isSome) = [false, false] ∧
    (quotes.map (·.1.phoenix_scores)) = ([{ favorite_score := some ((f64 pow).lit 45 2) }, { favorite_score := some ((f64 pow).lit 50 2) }] : List (ForYou.Scoring.Scores Float)) := quotes_plain

/-- **What the home mixer sends**, for `VMRankerSendContentDedupInputs` and `VMRankerSendDebiasInputs`. The request has no cached scores, so the second switch counts as well. -/
theorem what_is_sent (dedup debias : Bool) :
    (shapeOf (sending dedup debias) freshRequest).debias = debias ∧ (shapeOf (sending dedup debias) freshRequest).dedup = dedup := shape_is dedup debias

/-- **The switch of the server.** `ContentDedupEnabled` and `ContentDedupUseMd5` are on in the published table, which the server of `three_settings` has. It does not depend on the switches of the home mixer. -/
theorem server_switch : ReplyPathProof.Has (LocalValueProof.Witness.table (f64 pow) "weighted") (ReplyPathProof.Witness.switches (f64 pow)) ∧
    (ReplyPathProof.Witness.switches (f64 pow)).dedup = true ∧ (ReplyPathProof.Witness.switches (f64 pow)).md5 = true := ⟨ReplyPathProof.Witness.published _ _, rfl, rfl⟩

/-! ## 2. The numbers -/

/-- **The numbers in exact arithmetic**, for post 1 and post 2: the local weighted and final scores, and the weighted and final scores of the ranker's value model. The factor 0.75 for posts from out of network puts
post 2 behind post 1. Whether the quoted id is sent makes no difference. -/
theorem exact_numbers (sent : Bool) :
    LocalValueProof.Witness.four ratLibm rat "weighted" (exactItems sent) = ([0.3196, 0.355], [0.3196, 0.355], [0.3196, 0.355], [0.3196, 0.26625]) := FreshQuotesProof.exact_numbers sent

/-- **The numbers of `three_settings` on 64-bit floats.** `final` are the final scores of the value model and `weight` the weighted ones, at the places 0 and 1. -/
theorem sizes : ((0.3195 : Float) < final 0 ∧ final 0 < 0.3197) ∧ ((0.2662 : Float) < final 1 ∧ final 1 < 0.2663) ∧
    ((0.3195 : Float) < weight 0 ∧ weight 0 < 0.3197) ∧ ((0.3549 : Float) < weight 1 ∧ weight 1 < 0.3551) := FreshQuotesProof.sizes

/-! ## 3. The run -/

/-- **Two fresh quotes of one post, from the home mixer to the ranker and back.**

| `VMRankerSendContentDedupInputs` | `VMRankerSendDebiasInputs` | Quoted id at the ranker | Final score of post 1 | Final score of post 2 |
| --- | --- | --- | --- | --- |
| on | on or off | 99 | 0.3196 | 0 |
| off | on | 99 | 0.3196 | 0 |
| off | off | none | 0.3196 | 0.26625 |

The numbers in the table are the exact ones. `o` are the scores that the home mixer computed, `R` is the message to the ranker, `rows` its answer, and `cs'` are the posts after the stage. `Trip` says that these belong to
one run: `R` is about these two posts, every call to the ranker carried `R`, the parsed service answered `R` with `rows`, no fallback was recorded, and `cs'` are the posts with `rows` merged.

Post 2 has the higher score in the home mixer, and the higher weighted score at the end. It is last in every setting. The switches decide whether it has a score or 0. -/
theorem three_settings (dedup debias : Bool) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' t', Trip (f64 pow) configured LocalValueProof.Witness.outside named plainMarks (asking (sending dedup debias) freshRequest) (sending dedup debias) freshRequest cands posts
        (RankerOutcome.defaults LocalValueProof.Witness.outside) b st t o R rows cs' t' ∧ o.scores = [weight 0, weight 1] ∧
      (keys R).map quotedOf = (if dedup || debias then [99, 99] else [0, 0]) ∧ (modelOut o R).scores = [final 0, final 1] ∧
      rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [final 0, if dedup || debias then (f64 pow).lit 0 1 else final 1] ∧
      cs'.map Cand.id = [1, 2] ∧ cs'.map Cand.score = [some (final 0), some (if dedup || debias then (f64 pow).lit 0 1 else final 1)] ∧
      cs'.map Cand.weighted = [some (weight 0), some (weight 1)] := fresh_trip dedup debias b st t

/-! ## 4. The way to the scorer -/

/-- **The request does not use the cache.** On any query whose field for cached posts is that of this request, `CachedPostsSource` is off and `ThunderSource` is on. -/
theorem opens_fresh {s : RouteProof.Store} (h : s.field RetrievalRoutes.flag = .ofBool freshRequest.cached) (other : List Nat → Activation.V) :
    s.enabled other .CachedPostsSource = some false ∧ s.enabled other .ThunderSource = some true := fresh_opens h other

/-- **Two sources of one request can return the two posts**, in the order of the run. `fetched` says what each source returns, and that is made up. With an empty cache, and with one that holds only these two posts,
the parsed runner starts the fresh sources. The 500-post example uses only the cache, which contains other IDs and therefore returns neither post. -/
theorem retrieved :
    RetrievalRoutes.seen {} (answers := fetched) = some ⟨false, 0, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [1, 2]⟩ ∧
    RetrievalRoutes.seen { read := .posts [1, 2] } (answers := fetched) = some ⟨false, 2, ["ThunderSource", "PopularPostsSource", "PhoenixSource"], [1, 2]⟩ ∧
    RetrievalRoutes.seen { read := .posts (RetrievalRoutes.usable.map (· + 10)) } (answers := fetched) = some ⟨true, 500, ["CachedPostsSource"], RetrievalRoutes.usable.map (· + 10)⟩ := fresh_route

/-- **Posts with different ids and different originals pass both filters that remove copies**, whatever they quote. `RetweetDeduplicationFilter` gets what `DropDuplicatesFilter` kept. The posts come out in their
order and equal in every field except `retrieval_sources`. -/
theorem different_posts_pass {F : Type} (fm : FloatModel F) (fs : List (String × Val F)) (s : Bridge.Env F) (cs : List (Early F)) (ids : (cs.map Early.id).Nodup) (originals : (cs.map Early.original).Nodup) :
    ∃ a b : List (Early F), dropFn fm [.val SelectorProof.me, .val (PageProof.queryV fs), .val (.list (cs.map Early.enc))] s = .ok (filterV (a, [])) s ∧
      retweetFn fm [.val SelectorProof.me, .val (PageProof.queryV fs), .val (.list (a.map Early.enc))] s = .ok (filterV (b, [])) s ∧ b.map Early.bare = cs.map Early.bare :=
  all_pass fm fs s cs ids originals

/-- **So the two quotes pass both filters**, for any query. -/
theorem two_pass (fm : FloatModel Float) (fs : List (String × Val Float)) (s : Bridge.Env Float) :
    ∃ a b : List (Early Float), dropFn fm [.val SelectorProof.me, .val (PageProof.queryV fs), .val (.list (arrivals.map Early.enc))] s = .ok (filterV (a, [])) s ∧
      retweetFn fm [.val SelectorProof.me, .val (PageProof.queryV fs), .val (.list (a.map Early.enc))] s = .ok (filterV (b, [])) s ∧ b.map Early.bare = arrivals.map Early.bare :=
  all_pass fm fs s arrivals arrivals_differ.1 arrivals_differ.2

/-- **A run of the filters by the kernel**, with the id and the quoted id of each post that is kept, and of each that is removed. `three` are `DropDuplicatesFilter`, `OONRetweetReplyFilter` and
`RetweetDeduplicationFilter`. Both quotes pass. Of two **reposts** of post 99 the second is removed, and so is a second copy of post 1. -/
theorem pass_duplicates : through EarlySelectionProof.Examples.three arrivals = some ([(1, 99), (2, 99)], []) ∧ through [dropName, retweetName] reposts = some ([(1, 0)], [(2, 0)]) ∧
    through [dropName] twice = some ([(1, 99)], [(1, 99)]) := three_pass

/-- **The posts at the filters and those at the scorer agree in these fields.** The predictions are left out: at the filters there are none yet. The two models list the fields in another order, so this is said field
by field. -/
theorem same_posts : ∀ name ∈ ["tweet_id", "author_id", "in_reply_to_tweet_id", "retweeted_tweet_id", "in_network", "quoted_tweet_id", "weighted_score", "score"],
    arrivals.map (fun e => fieldV name e.enc) = cands.map (fun c => fieldV name c.enc) := same_fields

end FreshQuotes
