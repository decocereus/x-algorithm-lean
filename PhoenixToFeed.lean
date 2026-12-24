import PhoenixToFeedProof.Example

/-!
# From the posts that Phoenix hydrated to the ordinary posts of one For You feed

`PhoenixSelection` follows one run of Phoenix from the hydrated posts to its response, with X's texts for the 27 filters, five scorers and the selector. `OuterComposition` follows one For You request from
the call to the response, and says that its ordinary posts are from the run of Phoenix that it waited for. The bodies of nearly all components of that Phoenix are left open there. This file joins the two.

**They cannot be joined by putting one into the other.** The first is about posts with all their fields (`Bridge.Val`), and the second about `Entry.Candidate`, which has only what reaches the response. A
filter reads fields that `Entry.Candidate` does not have, so no function makes the full posts from the live ones. That the two runs agree is not assumed here either. It is derived from the components:

1. `two_runs`: if each component of the live side, call by call, is matched by one on full posts, and the live `execute_stages` comes back, then so does the other one, and what they selected is related;
2. `request_to_feed`: so behind the Phoenix that a For You request waited for there is a run of X's texts, and `PhoenixSelection` speaks of that run. It says where each ordinary post of this response is
   from, and that no id is there twice;
3. `shown_once`: the ids stay different when the timeline casts them to `i64`;
4. `finished_behind`, `not_for_free`: a finished request with six posts whose Phoenix has a second run behind it, and what goes wrong without the premises. The second pipeline is made up. It does not have
   X's texts;
5. `other_items`: what is not covered. A carousel can have the id of an ordinary post.

**The premise that is left is `Behind`**: each component of the live Phoenix does on `Entry.Candidate` what X's text does on the full post. Nothing here proves it for the release, and nothing here shows that
it can be met with X's texts by a request that has posts. `notes/PhoenixToFeed.md` lists everything that is assumed.

The texts are from xai-org/x-algorithm at 706805eb64838b32149655d53aad106794f71122, under Apache-2.0. No text is new here: they come with the files that this one imports.
-/
namespace PhoenixToFeed
open PhoenixToFeedProof
open ServerProof (V Query Feed History statusV requestV tweets)
open WiringProof (Built Wiring)
open PathProof (Live Method)
open StageProof (Leaves Fetches Trace Val)
open OutputProof.Linked (Held Rest)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked)
open OuterComposition (World FromTexts Served Response)
open ForYou

variable {A F : Type}

/-- **Two runs of one runner.** `w` lists the components, and both sides have the parsed text of `execute_stages` and of every stage. `m` is about single calls: when a component of the live side comes back, so
does the one on the other side, and what stood for each other before the call does so after it. Then a finished live run has a finished run on the other side, and the selected posts are the first
`w.size` of two lists that stand for each other.

It says nothing about a live run that panics or never ends. The other direction does not follow: the second pipeline may come back when the live one does not. -/
theorem two_runs {Q' C' Q C : Type} {S : Stands Q' C' Q C} {w : Wiring} {on : Built → Q → Bool} {L' : Leaves Q' C' Built} {L : Leaves Q C Built} {F' : Fetches Q' C' Built} {F : Fetches Q C Built}
    {H' : RunnerProof.Crew Q' C' Built} {H : RunnerProof.Crew Q C Built} {flag' : String → Q' → Bool} {flag : String → Q → Bool} (m : Matches S w on L' L F' F H' H)
    (filterOn : ∀ k q, RunnerProof.Gives (L.filterOn k q) (on k q)) (scorerOn : ∀ k q, RunnerProof.Gives (L.scorerOn k q) (on k q)) (sourceOn : ∀ k q, RunnerProof.Gives (F.sourceOn k q) (on k q))
    (sorts' : H'.Sorts) (sorts : H.Sorts) {q' : Q'} {q : Q} (start : S.start q' q) {h' : Trace Q' C' Built} {h t : Trace Q C Built} (now : S.moments.same h' h) {v : Val Q C Built}
    {outs : List (Val Q C Built)}
    (done : StageProof.run (RunnerProof.composed (w.leaves flag L) (w.fetches F) H) StageProof.Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r' r t', StageProof.run (RunnerProof.composed (w.leaves flag' L') (w.fetches F') H') StageProof.Src.executeStages [.self, .query q'] h' = .ok (StageProof.ResponseV r', []) t' ∧
      v = StageProof.ResponseV r ∧ Final S w r' r := runs m filterOn scorerOn sourceOn sorts' sorts start now done

/-- **One For You request, from the posts that Phoenix hydrated to the ordinary posts of the response.**

The method `e` is one of the four For You methods, and it came back (`done`). It refused the request, or there are a query `q`, a feed `f` and the calls of three phases as in
`OuterComposition.request_to_response`. The response `v` shows `f`. And `f` has no ordinary post, or it has an `Origin`: one run of For You, the run of Phoenix whose response the join of that run got, and
behind it one finished run of X's texts for the filters, scorers and the selector of Phoenix. `Traced` names the lists of this last run, `ws₀` that the hydrators left, `ws` after 22 filters, `order` of the
selection, `hs` after the late hydrators. If these are posts as `in_request` asks (`Arrived`, `After`), then for the ids of the ordinary posts of `f` (`Ordinary`):

* no id is there twice;
* each is the id of a post in the response of that run, which passed the late filters, had one of the first 50 places and is one that the hydrators left;
* there is no refill. The feed has no more ordinary posts than that response, and no post that had a later place or that the 22 filters took out with all its copies.

Assumed are the four premises of `OuterComposition.request_to_response`, and `B`: where the Phoenix of the server came back, the components of `c` stand behind its components (`Behind`). `B` speaks of single
calls. No premise says that the two runs agree as a whole, that a run on full posts comes back, or that ids are different. But `R` is free: whoever proves `B` picks what stands for what, and that may say that two
lists have the same ids. Only ids are carried over. Nothing says that the author, the text or the visibility of a live post is that of the full post with its id. -/
theorem request_to_feed {D : OuterSource.Reads (Held A)} (U : Rest A) (K : History (Held A) Built → Knobs A) {W : History (Held A) Built → World D} (s : Live (Held A)) (d : (liveLinked U s).Sound)
    (T : FromTexts D W s) (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) {c : History (Held A) Built → Query (Held A) → Full F}
    {R : History (Held A) Built → Query (Held A) → FullToLive F A} (B : ∀ h q t r, (liveLinked U s).PhoenixDid h q t r → Behind U s h q (c h q) (R h q)) (e : Method)
    (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String)) {h t : History (Held A) Built} {v : V (Held A)} {outs : List (V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run ((liveLinked U s).server.world (n + 6)) e.text [(liveLinked U s).server.server, requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂,
      let S := (liveLinked U s).server
      let q := e.adapt S meta_ p' q₀
      p = some p' ∧ t = t₀ ++ t₁ ++ t₂ ∧ S.Admitted p' ((e.given os).getD []) .forYou h q₀ t₀ ∧ S.feed q (h ++ t₀) = .ok f t₁ ∧ Response U s e meta_ q f (h ++ t) v ∧
      (tweets f.items = [] ∨ Origin U s c (h ++ t₀) q f) := by
  rcases OuterComposition.request_to_response U K s d T J z e n meta_ p os done with refused | ⟨p', q₀, f, t₀, t₁, t₂, message, calls, admitted, fed, who, shows_⟩
  · exact .inl refused
  refine .inr ⟨p', q₀, f, t₀, t₁, t₂, message, calls, admitted, fed, shows_, ?_⟩
  rcases who with ⟨-, empty⟩ | ⟨-, S⟩
  · exact .inl (by subst empty; rfl)
  · exact feed_traced d B S

/-- **The ids as the timeline has them.** It casts each to `i64`. Two ids below 2^64 stay two. The bound is a premise, because an id is a `Nat` in `Entry` and not a `u64`. -/
theorem shown_once {fm : Bridge.FloatModel F} {R : LateSelectionProof.Rules F} {ws₀ ws order : List (FiveProof.Whole F)} {hs : List (LateSelectionProof.Late F)} {ids : List Nat}
    (o : Ordinary fm R ws₀ ws order hs ids) (small : ∀ i ∈ ids, i < 2 ^ 64) : (ids.map ServerProof.wrap64).Nodup := wrapped o.distinct small

/-- **The bound is needed.** -/
theorem bound_needed : ServerProof.wrap64 1 = ServerProof.wrap64 (2 ^ 64 + 1) := wrap_joins

section
open PhoenixToFeedProof.Example
open OuterComposition.Example (Z)

/-- **A finished For You request with the ordinary posts 1, 2, 3, 4, 5 and 7, and a run on other posts behind its Phoenix.** The server is the one of `OuterComposition.finished`. The posts of the run behind it
have a field that the live ones do not have. Each scorer writes to it and each filter reads it. `two_runs` gives that run and its ids. **Its components are made up**, and no filter of either
pipeline removes a post here, no selector changes the order and nothing is cut. So this is about `two_runs` and the way of the
ids to the feed, and not about X's texts in `request_to_feed`. -/
theorem finished_behind : ∃ v outs t, OuterComposition.Example.answer { look := .missing } .plain 6 = .ok (v, outs) t ∧
    ∃ (f : Feed Z) (h : History Z Built) (q : Query Z) (t' : Trace (Query Z) Z Built) (r' : Delivery.Result (Query Z) Z) (r₀ : Delivery.Result (Query Z) Card) (t₀ : Trace (Query Z) Card Built),
      v = .ok (ServerProof.respondV (Method.plain.header (OuterComposition.Example.linked_ { look := .missing }).server OuterComposition.Example.caller) (ServerProof.feedMessage f)) ∧
      tweets f.items = [1, 2, 3, 4, 5, 7] ∧ (live { look := .missing }).PhoenixDid h q t' r' ∧ onCards { look := .missing } q = .ok (StageProof.ResponseV r₀, []) t₀ ∧
      r₀.selected.map Card.id = r'.selected.map tid ∧ (∀ i, (tweets f.items).count i ≤ (r₀.selected.map Card.id).count i) ∧ r₀.selected ≠ [] := Example.finished_behind

/-- **The premises about the components are needed.** The live pipeline and the one on cards select the same ids. The third differs from the second only in its filters, which read the field that the live posts
do not have, and it selects nothing. The live lists do not show the difference. -/
theorem not_for_free : (((OuterComposition.Example.inner {}).pipeline WiringProof.phoenix).execute (OuterComposition.Example.asked none)).selected.map tid = [1, 2, 3, 4, 5, 6, 7] ∧
    (((full {}).pipeline WiringProof.phoenix).execute (OuterComposition.Example.asked none)).selected.map Card.id = [1, 2, 3, 4, 5, 6, 7] ∧
    (((strict {}).pipeline WiringProof.phoenix).execute (OuterComposition.Example.asked none)).selected.map Card.id = [] := Example.not_for_free

/-- **Only ordinary posts are covered.** Here the feed has post 1, and a carousel that starts with post 1. Pushed posts, ads and ancestors are not covered either. -/
theorem other_items : (OuterComposition.Example.response { look := .missing, ads := [], video := [1, 8, 9] } 6).map (fun is => (is.count ("Item::Post", 1), is.count ("Item::VideoCarousel", 1))) =
    some (1, 1) := by decide +kernel
end
end PhoenixToFeed
