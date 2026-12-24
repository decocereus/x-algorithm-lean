import QuotePipelineProof.Chain

/-!
# Two quotes of one post, from the retrieved ids to the selected list

`FreshQuotes.lean` has three separate results about two posts that quote the same third post: how their ids are retrieved, that three filters keep them, and what the ranker does to their scores. Here one definition,
`journey`, gives each step the value that the step before it returned. No theorem assumes that the outputs of two steps are equal.

* `two_quotes`: **the primary theorem.** Both posts are retrieved, pass twelve parsed filters, are scored by the parsed `VMRanker` with the parsed ranker service, and are selected by the parsed selector. Post 2 is
  selected with the score 0.
* `without_config`: the same at a server that was started without a config, **which is the default of the release**. No post loses its score, and post 2 is first.
* `one_too_many`: with 49 other posts for 50 places, the score 0 decides that post 2 is the one left out.
* `quotes_or_reposts`: two quotes of one post both pass the filters, and of two reposts of it one is removed.
* `handed_over`, `filters_kept`, `ranker_input`: what goes from each step to the next. `one_encoding`: why the value need not be translated.
* `already_served`, `blocked_author`, `other_removals`: inputs for which the same filters do remove a post.

**What is written here and not parsed:** `journey` itself. It is a chain of runs of parsed texts and no run of the parsed `execute_stages`. It leaves out two filters that are always on,
`PreviouslySeenPostsFilter` and `ViewerMutedKeywordFilter`. It also leaves out `VideoFilter`, `TopicIdsFilter`, the functions `enable`, `PhoenixScorer` and all that comes after the selector. In place of the hydrators
and of `PhoenixScorer` there are made-up fields.

**What is made up:** the posts, their ages, the predictions, what the sources return, what the viewer did before, the answers of all other services, and the 49 other posts. `found` says whether the lookup of the quoted
post succeeded. The ranker has no DPP. **Nothing here is about reach, a live feed or what X deploys.** The limits are in `notes/QuotePipeline.md`.

The texts are those of xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122 (Apache-2.0), as other files of this repository have them.
-/
namespace QuotePipeline
open QuotePipelineProof
open Bridge (Val ctorV fieldV)
open Bridge.Machine (f64)
open SelectorProof (me)
open RoundTripProof (configured plainMarks Round World)
open RequestPathProof (named)
open ContentRoundTripProof (Live Trip)
open ContentReplyProof (keys)
open ContentProof (quotedOf)
open LocalValueProof.Witness (pow outside)
open OutcomeProof (Cand Built Past)
open FreshQuotesProof (near far quoting freshRequest sending final weight)
set_option autoImplicit false

/-! ## 1. The posts -/

/-- **The two posts.** Post 1 is from a followed author and post 2 from out of network. They have different ids and authors, and neither is a repost or a reply. If the lookup succeeded, both have the quoted id 99 and
the quoted author 13, and otherwise neither has a quote. They have no score of any kind. All there is are the predicted likes, 0.45 and 0.5. -/
theorem the_posts (found : Bool) : (given found).map (·.1.tweet_id) = [1, 2] ∧ (given found).map (·.1.author_id) = [11, 12] ∧ (given found).map (·.1.in_network) = [some true, some false] ∧
    (given found).map (·.1.retweeted) = [none, none] ∧ (given found).map (·.1.in_reply_to) = [none, none] ∧ (given found).map (·.2.1.quoted) = (if found then [some 99, some 99] else [none, none]) ∧
    (given found).map (·.2.2.quotedAuthor) = (if found then [some 13, some 13] else [none, none]) ∧ (cands found).map (·.score) = [none, none] ∧ (cands found).map (·.weighted) = [none, none] ∧
    (given found).map (·.1.phoenix_scores) = ([{ favorite_score := some ((f64 pow).lit 45 2) }, { favorite_score := some ((f64 pow).lit 50 2) }] : List (ForYou.Scoring.Scores Float)) := by
  cases found <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **One value for all steps.** The filters, the scorer and the selector read fields of the same list, and each name is in it once. So a field that one of them reads cannot hide another value of the same name.
Whatever the scorer writes into a post, the selector's view of it has the same value. -/
theorem one_encoding : (∀ p x d, (fieldsOf (seated p x d).enc).map (·.1) = layout) ∧ layout.Nodup ∧ ∀ s : Seat, seat.enc s = s.cand.enc :=
  ⟨fun p x d => (fields_once p x d).1, (fields_once (near (f64 pow)) quoting (from_ inside true)).2, seat_enc⟩

/-! ## 2. From step to step -/

/-- **What goes to the filters**: the ids that the parsed `execute_stages` retrieves with an empty cache, in its order, each with the fields of its post. That model has ids only, so the fields are attached by id. -/
theorem handed_over (found : Bool) : (RetrievalRoutes.seen {} (answers := FreshQuotesProof.fetched)).map (·.retrieved) = some [1, 2] ∧ handoff found = some ((given found).map arrived) :=
  ⟨by rw [FreshQuotesProof.fresh_route.1] <;> rfl, handoff_is found⟩

/-- **The filters that run here**, in the order of the constructor. At the published defaults thirteen are always on, and eleven of them run. The other two, `PreviouslySeenPostsFilter` and `ViewerMutedKeywordFilter`, call
a Bloom filter and a tokenizer that are not modeled. Three depend on the request. `FairShareRankingFilter`, which a fresh request with an action sequence has on, runs. The other two are for requests that exclude videos
or name topics. -/
theorem the_filters : gates.map (·.name) = ((Activation.phoenix "filters").map (·.name)).filter (fun n => (Activation.named .on (Activation.phoenix "filters") ++ ["FairShareRankingFilter"]).contains n && !notRun.contains n) ∧
    (Activation.named .on (Activation.phoenix "filters")).length = 13 ∧ notRun.all (Activation.named .on (Activation.phoenix "filters")).contains = true ∧
    Activation.named .request (Activation.phoenix "filters") = ["VideoFilter", "TopicIdsFilter", "FairShareRankingFilter"] ∧ gates.length = 12 := gates_listed

/-- **Both quotes pass all twelve and no field changes**, whether or not the quoted post was found, for each value of the two switches. -/
theorem filters_kept (found dedup debias : Bool) : sieve gates (query dedup debias).enc ((given found).map arrived) = some ((given found).map arrived, []) := quotes_pass found dedup debias

/-- **What goes to the ranker** is what came out of the filters, with the made-up predictions written into it. These values are the candidates that `two_quotes` runs on. This is a result of the run and no condition. -/
theorem ranker_input (found dedup debias : Bool) : before found (query dedup debias).enc = some ((cands found).map Cand.enc) := before_is found dedup debias

/-! ## 3. Quotes and reposts -/

/-- **Two quotes of post 99 both stay. Of two reposts of it one is removed.** The two pairs are alike in all else, and all four posts are from followed authors. `RetweetDeduplicationFilter` makes the difference: without
it both reposts stay. The pairs are the ids that are kept and removed by all twelve filters. -/
theorem quotes_or_reposts : ends twoQuotes = some ([1, 2], []) ∧ ends twoReposts = some ([1], [2]) ∧ ends twoReposts {} withoutRetweet = some ([1, 2], []) := QuotePipelineProof.quotes_or_reposts

/-- **To have been served the quoted post does not remove a quote of it.** It removes both reposts. The same holds for a post that the viewer saw. A quote that was served itself is removed. -/
theorem already_served : ends twoQuotes { served := [99] } = some ([1, 2], []) ∧ ends twoReposts { served := [99] } = some ([], [2, 1]) ∧
    ends twoQuotes { impressed := [99] } = some ([1, 2], []) ∧ ends twoReposts { impressed := [99] } = some ([], [2, 1]) ∧ ends twoQuotes { served := [1] } = some ([2], [1]) := served_before

/-- **A blocked quoted author removes both quotes, and a muted one removes none.** Blocking or muting the author of post 1 removes post 1. -/
theorem blocked_author : ends twoQuotes { blocked := [13] } = some ([], [1, 2]) ∧ ends twoQuotes { muted := [13] } = some ([1, 2], []) ∧
    ends twoQuotes { blocked := [11] } = some ([2], [1]) ∧ ends twoQuotes { muted := [11] } = some ([2], [1]) := blocked_or_muted

/-- **The filters are not idle.** Beside post 2, these are removed: a second copy of it, a post of 49 hours, a post of the viewer, and a post without an author. A post of 48 hours stays. -/
theorem other_removals : ends (beside (far (f64 pow))) = some ([2], [2]) ∧ ends (beside { near (f64 pow) with tweet_id := 49 }) = some ([2], [49]) ∧
    ends (beside { near (f64 pow) with tweet_id := 48 }) = some ([48, 2], []) ∧ ends (beside { near (f64 pow) with author_id := 9 }) = some ([2], [1]) ∧
    ends (beside { near (f64 pow) with author_id := 0 }) = some ([2], [1]) := others_removed

/-! ## 4. The whole chain -/

/-- **Two fresh quotes of one post, from the retrieved ids to the selected list**, with a config at the server.

| Lookup of the quote | Switches of the home mixer | Quoted id at the ranker | Score of post 1 | Score of post 2 | Selected |
| --- | --- | --- | --- | --- | --- |
| succeeded | one or both on | 99 | 0.3196 | **0** | 1, 2 |
| succeeded | both off | none | 0.3196 | 0.26625 | 1, 2 |
| failed | any | none | 0.3196 | 0.26625 | 1, 2 |

`v` is what `journey` returns, and `picked`, `scores` and `left` read it. `Trip` says that the scorer's part is one run: `R` is the message about these candidates, `rows` is what the parsed service answered to `R`, and
`cs'` are the candidates with `rows` merged. The selected values are those of `cs'`, field by field.

**So a score of 0 does not by itself keep a post out of the selected list.** The selector takes the first 50 and has no lower limit. `size` is the size of a `PostCandidate`, which decides between the two kinds of sort.
-/
theorem two_quotes (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Trip (f64 pow) configured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      journey (Live (f64 pow) configured outside named plainMarks) size found (query dedup debias) b st t = .ok v t' ∧
      (keys R).map quotedOf = (if found && (dedup || debias) then [99, 99] else [0, 0]) ∧ (valued found o R).scores = [final 0, final 1] ∧
      rows.map (·.id) = [1, 2] ∧ rows.map (·.score) = [final 0, if found && (dedup || debias) then (f64 pow).lit 0 1 else final 1] ∧
      listIn "selected" v = cs'.map Cand.enc ∧ picked v = [(1, if found then 99 else 0), (2, if found then 99 else 0)] ∧
      scores v = [some (final 0), some (if found && (dedup || debias) then (f64 pow).lit 0 1 else final 1)] ∧ left v = [] := pair_journey found dedup debias size b st t

/-- **The same two posts at the default of the release**: the server has no config. Content dedup does nothing there, whatever the switches of the home mixer say. The scores are the local weighted ones, 0.3196 and 0.355,
and **post 2 is first**. The factor for posts from out of network is applied by the value model of the ranker, which does not run either. -/
theorem without_config (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Round (f64 pow) unconfigured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      journey (World (f64 pow) unconfigured outside named plainMarks) size found (query dedup debias) b st t = .ok v t' ∧
      picked v = [(2, if found then 99 else 0), (1, if found then 99 else 0)] ∧ scores v = [some (weight 1), some (weight 0)] ∧ left v = [] := plain_journey found dedup debias size b st t

/-- **When the score 0 matters.** The selector gets the two posts as a run of the scorer left them, and 49 others with the score 0.1. That is one post more than there are places. With the score 0 post 2 is left out. If it
kept its score, it is selected, and the last of the others is left out.

The 49 posts and their scores are given. They did not go through the filters or the scorer, so this is about the selector and is no run of a request with 51 posts. -/
theorem one_too_many (found dedup debias : Bool) (size : Nat) (b : Built) (st : Val Float) (t : Past Float) :
    ∃ o R rows cs' v t', Trip (f64 pow) configured outside named plainMarks (query dedup debias) (sending dedup debias) freshRequest (cands found) (asks found) (RankerOutcome.defaults outside)
        b st t o R rows cs' t' ∧
      cs'.map Cand.score = [some (final 0), some (if found && (dedup || debias) then (f64 pow).lit 0 1 else final 1)] ∧
      selector size [me, (query dedup debias).enc, .list (cs'.map Cand.enc ++ ((List.range 49).map filler).map seat.enc), ctorV selectorStage] t' = .ok v t' ∧
      left v = (if found && (dedup || debias) then [2] else [51]) ∧ (2 ∈ (picked v).map (·.1) ↔ (found && (dedup || debias)) = false) := crowded found dedup debias size b st t

/-! ## 5. The numbers -/

/-- **The size of the numbers on 64-bit floats.** The exact ones are 0.3196 and 0.26625 for `final`, the scores of the value model, and 0.3196 and 0.355 for `weight`, the local weighted ones. `FreshQuotes.exact_numbers`
has them. -/
theorem sizes : ((0.3195 : Float) < final 0 ∧ final 0 < 0.3197) ∧ ((0.2662 : Float) < final 1 ∧ final 1 < 0.2663) ∧
    ((0.3195 : Float) < weight 0 ∧ weight 0 < 0.3197) ∧ ((0.3549 : Float) < weight 1 ∧ weight 1 < 0.3551) := FreshQuotesProof.sizes

end QuotePipeline
