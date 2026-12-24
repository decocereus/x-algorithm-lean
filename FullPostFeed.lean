import FullPostFeedProof.Answers
import FullPostFeedProof.Changed
import FullPostFeedProof.Copies
import FullPostFeedProof.Pushed

/-!
# From full posts to a For You feed, in one run

`PhoenixSelection` follows full posts through X's 27 filters and the selector of Phoenix, up to its response. `OuterComposition` follows one For You request, whose Phoenix runs on candidates that have only
the fields of the response. A full post does not fit into such a candidate, so the two could only be compared as two runs.

Here the server's Phoenix **is** the run on full posts. `ScoredPostsServer::run_pipeline` gets its response, and at that place each full post becomes a candidate of the server. There is one run, and no
premise says that two runs or two lists agree.

* `request_to_run`: if a For You method comes back with ordinary posts, they are from one finished run on full posts, whose posts the join of that very request got.
* `request_to_case`: if that run is one of the made-up cases of `PhoenixSelection`, all that is proved there holds for it, and no ordinary post is in the feed twice.
* `conditions_hold`: a server meets every premise, for any such Phoenix.
* `two_posts_shown`: **a request that comes back with the posts 1 and 2**, from seven full posts with copies, through all 27 filters.
* `scored_posts_shown`: **one that comes back with 3 and then 2**, from seven full posts without a score. `PhoenixScorer` and `VMRanker` score them in that run.
* `pushed_away`, `follows_full_posts`, `follows_scores`, `other_list`: the feed changes when a pushed post, an answer about full posts, an answer of a scoring service, or the list that the server reads
  changes.

What is made up. The posts, the clients and the answers of the services are written down. In `two_posts_shown` all five scorers are off, and the posts come with their scores. **The run on full posts does
not depend on the request**: its query is that of the case, and it is not made from the query of For You. The step from a full post to a candidate is not a text of X, because in X both have one type.
`notes/FullPostFeed.md` has the limits. Nothing here says that such a request happens on X, or how often.

The texts are those of xai-org/x-algorithm (Apache-2.0) at 706805eb64838b32149655d53aad106794f71122. This file and its folder add none.
-/
namespace FullPostFeed
open ServerProof (tweets)
open WiringProof (Built)
open PathProof (Live Method Got)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Links)
open PhoenixSelectionProof.Examples (Case copies)
open ActivePhoenixProof.Examples (active predictedMore rankedLess ran_ see scores predictions turns turn choice)
open LateSelectionProof.Examples (idOf)
open FullPostFeed.Example
variable {Q C A : Type}

/-! ## 1. Any run on full posts -/

/-- **From the call of a For You method to one run on full posts.** `done` is a call of one of the four methods that came back.

The server `s`. Its Phoenix is `c.stages`: the parsed `execute_stages` on the wiring of the parsed constructor, with any components on candidates `C`. `Sound` is about For You: when its components are on,
that sorting sorts, that its join keeps the order, and that the first source runs its text in front of this Phoenix. `FromTexts` says that the seven other sources, the three filters and the selector are
X's texts. `Links` says that the two conversions are.

The conclusion. The request was refused, or it got a feed `f` and shows it (`Got`). Then `f` has no ordinary post, or `FromRun` holds: there is a finished run on full posts with the response `r₀`, the
join of this request got the posts of `r₀.selected`, and `f` has no post more often than `r₀.selected`. Nothing is said about the order in the feed, about other items, or about a request that panics or
never ends. -/
theorem request_to_run {D : OuterSource.Reads (Held A)} {W : ServerProof.History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)} (link : Links U s)
    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (e : Method) (n : Nat) (meta_ : Held A) (p : Option ForYou.Entry.ProtoQuery) (os : List (String × String))
    {h t : ServerProof.History (Held A) Built} {v : ServerProof.V (Held A)} {outs : List (ServerProof.V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂, Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ (tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀) :=
  request_from_run U c link d T e n meta_ p os done

/-! ## 2. A run with X's filters and selector -/

/-- **The same, with X's 27 filters and its selector in the run.** `c` is any case of `PhoenixSelection` with fewer than 999 posts. The run behind the feed is that of the case, and `Traced` is what is
proved of it: the early filters, the 50 places and the late filters. So no id is an ordinary post of the feed twice, and each is one that the run selected. -/
theorem request_to_case (c : Case) (small : c.rows.length < 999) {D : OuterSource.Reads (Held A)} {W : ServerProof.History (Held A) Built → OuterComposition.World D} (U : Rest A) {s : Live (Held A)}
    (link : Links U s) (d : Sound (full c).stages s) (T : OuterComposition.FromTexts D W s) (e : Method) (n : Nat) (meta_ : Held A) (p : Option ForYou.Entry.ProtoQuery) (os : List (String × String))
    {h t : ServerProof.History (Held A) Built} {v : ServerProof.V (Held A)} {outs : List (ServerProof.V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂, Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ (tweets f.items = [] ∨ ∃ q r₀, FromRun U (full c) s (h ++ t₀) t₁ f q r₀ ∧ Traced c r₀ ∧
      (tweets f.items).Nodup ∧ (∀ i ∈ tweets f.items, i ∈ r₀.selected.map idOf) ∧ (tweets f.items).length ≤ r₀.selected.length) := by
  rcases request_from_run U (full c) link d T e n meta_ p os done with a | ⟨p', q₀, f, t₀, t₁, t₂, got, none_ | ⟨q, r₀, R⟩⟩
  · exact .inl a
  · exact .inr ⟨p', q₀, f, t₀, t₁, t₂, got, .inl none_⟩
  · exact .inr ⟨p', q₀, f, t₀, t₁, t₂, got, .inr ⟨q, r₀, R, feed_traced c small R⟩⟩

/-- **A server meets all premises**, whatever `P` stands in the place of Phoenix. Its clients and the other components are made up. -/
theorem conditions_hold (P : Stage OuterComposition.Example.Z) :
    Links OuterComposition.Example.U (server P) ∧ Sound P (server P) ∧ OuterComposition.FromTexts OuterComposition.Example.forms (fun _ => OuterComposition.Example.world around) (server P) := met P

/-! ## 3. A request with posts -/

/-- **`get_for_you_feed` comes back with the ordinary posts 1 and 2.** Seven full posts go in: 1 twice, 2 and 30 as reposts of one post, 5 as a repost from outside the network, 6 by a muted author, and 4,
which the visibility service drops. The run that the request waited for selected 1 and 2 and removed 1, 5, 30, 6 and 4. Its premises are those of `request_to_case`, and all hold. -/
theorem two_posts_shown : ∃ v outs t f, answer (full copies).stages 0 = .ok (v, outs) t ∧
    v = .ok (ServerProof.respondV (Method.plain.header (server (full copies).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
    tweets f.items = [1, 2] ∧ ∃ h t₁ q r₀, FromRun OuterComposition.Example.U (full copies) (server (full copies).stages) h t₁ f q r₀ ∧ Traced copies r₀ ∧
      r₀.selected.map idOf = [1, 2] ∧ r₀.filtered.map idOf = [1, 5, 30, 6, 4] := copies_shown

/-- **The same with scorers on.** Seven other posts arrive without a score. The run behind the feed called `PhoenixScorer` and then `VMRanker`, each on the posts 2, 1, 3 and 4. Its response is 3 and 2 with
the scores that `VMRanker` wrote, and the feed has them in this order. What Phoenix predicts and the rows of the ranker are made up. -/
theorem scored_posts_shown : ∃ v outs t f, answer (Scored.full active).stages 0 = .ok (v, outs) t ∧
    v = .ok (ServerProof.respondV (Method.plain.header (server (Scored.full active).stages).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
    tweets f.items = [3, 2] ∧ ∃ h t₁ q r₀ t₀, FromRun OuterComposition.Example.U (Scored.full active) (server (Scored.full active).stages) h t₁ f q r₀ ∧
      ran_ active = .ok (StageProof.ResponseV r₀, []) t₀ ∧
      turns t₀ = turn "PhoenixScorer" (ActivePhoenixProof.Examples.bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
        choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)]) ∧
      r₀.selected.map see = scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)] ∧ r₀.filtered.map idOf = [1, 5, 30, 4, 1] := Scored.scored_shown

/-! ## 4. Negative controls -/

/-- **The bound can be strict.** The run selects 1 and 2. With 1 as the pushed post the feed has only 2, and with 900, which 2 reposts, only 1. -/
theorem pushed_away : posts (full copies).stages 1 = some [2] ∧ posts (full copies).stages 900 = some [1] := pushed_feed

/-- **The feed follows filters that read full posts.** If nobody is muted, 6 is there. If the visibility service drops nothing, 4 is. For You is the same in all three requests. -/
theorem follows_full_posts : posts (full copies).stages 0 = some [1, 2] ∧ posts (full heard).stages 0 = some [6, 1, 2] ∧ posts (full visible).stages 0 = some [1, 2, 4] :=
  ⟨copies_feed, follows_full⟩

/-- **The feed follows the scores.** If Phoenix predicts more for 1, the feed has 1 and 2. If the ranker gives 3 less, it has 2 and then 1. Nothing else changes. -/
theorem follows_scores : posts (Scored.full active).stages 0 = some [3, 2] ∧ posts (Scored.full predictedMore).stages 0 = some [1, 2] ∧ posts (Scored.full rankedLess).stages 0 = some [2, 1] :=
  ⟨Scored.scored_feed, Scored.answers_matter⟩

/-- **The texts of For You do not check which list they get.** A server that hands on the removed posts of the same run shows those. So 5 is in that feed, and the run did not select it. That server is not
X's. -/
theorem other_list : posts (removed (full copies).stages) 0 = some [1, 5, 30, 6, 4] ∧ PhoenixSelectionProof.Examples.through copies = some ([1, 2], [1, 5, 30, 6, 4]) :=
  ⟨wrong_list, PhoenixSelectionProof.Examples.copies_through⟩

end FullPostFeed
