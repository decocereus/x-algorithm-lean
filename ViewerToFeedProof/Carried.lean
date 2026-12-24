import FullPostFeedProof.Feed
import NetworkProof.Shared

/-!
The viewer of a request, up to the query that Phoenix gets.

`FullPostFeed.request_from_run` gives a query `q` of the server and a run of Phoenix on it, and says nothing about where `q` is from. Here `q` is followed from the message: `QueryBuilder::build` sets
`user_id` and leaves `muted_user_ids` empty, the method changes neither, and the query hydrators of For You change neither. `Keeps` is that last condition. X's published `update` texts meet it.

`feed_carried` is the proof of `FullPostFeed.feed_from_run` with one more conclusion, because that theorem hides which query it gives.
-/
namespace ViewerToFeed
open ServerProof (Query Services FeedItem Feed History tweets answerOf)
open WiringProof PathProof
open StageProof (Trace)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Links)
open BlenderProof (postsOf)
open FullPostFeed
open ForYou

variable {X : Type}

/-! ## Two fields of the query -/

/-- **The query is for the viewer `n`, and nobody has looked up the muted accounts yet.** -/
structure Fresh (n : Nat) (q : Query X) : Prop where
  user : q.userId = n
  muted : q.userFeatures.mutedUserIds = .list []

/-- `QueryBuilder::build` makes such a query. The message has no field for muted accounts. -/
theorem admitted_fresh {S : Services X Built} {p : Entry.ProtoQuery} {os : List (String × String)} {rt : Entry.RequestType} {h t : History X Built} {q : Query X}
    (a : S.Admitted p os rt h q t) : Fresh p.viewerId q := by
  obtain ⟨-, v, r, -, -, rfl, -⟩ := a
  exact ⟨rfl, rfl⟩

/-- No method changes it. -/
theorem adapt_fresh (m : Method) (S : Services X Built) (meta_ : X) (p : Entry.ProtoQuery) {n : Nat} {q : Query X} (f : Fresh n q) : Fresh n (m.adapt S meta_ p q) := by
  have cursor : ∀ q : Query X, Fresh n q → Fresh n (S.withCursor p.cursor q) := fun q f => by
    unfold Services.withCursor
    split
    · exact f
    · split <;> exact ⟨f.user, f.muted⟩
  have urt : ∀ s (q : Query X), Fresh n q → Fresh n (S.adjustUrt s p q) := fun s q f => by
    unfold Services.adjustUrt
    exact cursor _ ⟨f.user, f.muted⟩
  cases m
  · exact f
  · exact ⟨f.user, f.muted⟩
  · exact urt _ _ f
  · exact urt _ _ ⟨f.user, f.muted⟩

/-! ## Through For You -/

/-- **What is assumed of the query hydrators of For You**: `update` leaves the two fields alone. Nothing is said about what they fetch, or whether they fail. -/
structure Keeps (s : Live X) : Prop where
  user : ∀ h u, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ a r, ((s.outerQuery h u k).update a r).userId = a.userId
  muted : ∀ h u, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ a r, ((s.outerQuery h u k).update a r).userFeatures.mutedUserIds = a.userFeatures.mutedUserIds

/-- **For You has no `MutedUserIdsQueryHydrator`, and Phoenix has one.** The kernel reads both from the parsed constructors. -/
theorem who_looks_up : (∀ k ∈ forYou.query ++ forYou.dependent, k.type ≠ "MutedUserIdsQueryHydrator") ∧ ∃ k ∈ phoenix.query, k.type = "MutedUserIdsQueryHydrator" := by decide +kernel

theorem effect_keeps {type : String} (other : type ≠ "MutedUserIdsQueryHydrator") (a r : Query X) :
    (NetworkProof.effect type a r).userId = a.userId ∧ (NetworkProof.effect type a r).userFeatures.mutedUserIds = a.userFeatures.mutedUserIds := by
  refine ⟨congrArg (·.userId) (NetworkProof.effect_same type a r), ?_⟩
  unfold NetworkProof.effect
  split <;> first | rfl | exact absurd rfl other

/-- **X's `update` texts meet `Keeps`.** -/
theorem texts_keep {s : Live X} (texts : ∀ h, NetworkProof.AlwaysFollows (s.outerQuery h) forYou) : Keeps s := by
  have one : ∀ h u, ∀ k ∈ forYou.query ++ forYou.dependent, ∀ a r, (s.outerQuery h u k).update a r = NetworkProof.effect k.type a r := by
    intro h u k m a r
    have e := texts h u k m a r
    rw [NetworkProof.update_text k.type (NetworkProof.wired_have_text.1 forYou (by decide +kernel) k m)] at e
    exact (NetworkProof.queryV_inj (Option.some.inj e)).symm
  constructor
  · intro h u k m a r
    rw [one h u k m a r]
    exact (effect_keeps (who_looks_up.1 k m) a r).1
  · intro h u k m a r
    rw [one h u k m a r]
    exact (effect_keeps (who_looks_up.1 k m) a r).2

/-- The query of the response of For You, which is the one that its sources read. Compare `NetworkProof.did_same`. -/
theorem did_fresh {s : Live X} (keep : Keeps s) {n : Nat} {h : History X Built} {q : Query X} {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)}
    (did : ForYouDid s h q t r) (f : Fresh n q) : Fresh n r.query := by
  obtain ⟨q₁, q₂, rs, _, _, _, _, _, _, ⟨a, -, rfl⟩, ⟨b, -, late⟩, -, -, -, -, -, -, -, e, -⟩ := did
  have one : ∀ (u : Trace (Query X) (FeedItem X) Built) (p : Built → Bool) (ks : List Built), (∀ k ∈ ks, k ∈ forYou.query ++ forYou.dependent) → ∀ q, Fresh n q →
      Fresh n (Delivery.hydrateQuery ((ks.filter p).map fun k => (s.outerQuery h u k).toDelivery) q) := by
    intro u p ks sub q f
    refine NetworkProof.hydrate_keeps (P := Fresh n) (fun x hx r _ acc g => ?_) f
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have k_in := sub k (List.mem_filter.mp hk).1
    exact ⟨(keep.user h u k k_in acc r).trans g.user, (keep.muted h u k k_in acc r).trans g.muted⟩
  have query_ : r.query = q₂ := by
    injection e with _ e
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at e
    exact e.2.2.2.2
  rw [query_, late]
  exact one _ _ forYou.dependent (fun k hk => List.mem_append_right _ hk) _ (one _ _ forYou.query (fun k hk => List.mem_append_left _ hk) q f)

/-! ## To the run on full posts -/

variable {Q C A : Type}

/-- **`FullPostFeed.feed_from_run`, with the query known.** The run behind the feed is on a query for the same viewer, and its muted accounts are still not looked up. -/
theorem feed_carried {D : OuterSource.Reads (Held A)} {W : History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)} (link : Links U s)
    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (keep : Keeps s) {n : Nat} {q : Query (Held A)} {h t : History (Held A) Built} {f : Feed (Held A)} (fresh : Fresh n q)
    (done : s.server.feed q h = .ok f t) : tweets f.items = [] ∨ ∃ q' r₀, FromRun U c s h t f q' r₀ ∧ Fresh n q' := by
  rcases s.server.feed_blended q done with ⟨-, rfl, -⟩ | ⟨-, a, t1, t2, ran, calls, b⟩
  · exact .inl rfl
  obtain ⟨u, r, rfl, rfl, from_⟩ := from_source d T ran
  have new : Fresh n r.query := by
    obtain ⟨_, r', did, e, -⟩ := for_you_did d ran
    have e : r.query = r'.query := congrArg ServerProof.Answer.query e
    rw [e]
    exact did_fresh keep did fresh
  have same : tweets f.items = tweets r.selected := ServerProof.blended_tweets b
  have down : tweets f.items = (postsOf r.selected).map (·.tweetId) := same.trans (OuterComposition.tweets_are _)
  have bares : (postsOf f.items).map OuterComposition.bare = (postsOf r.selected).map OuterComposition.bare := OuterComposition.blended_bare b
  have none_ : postsOf r.selected = [] → tweets f.items = [] := fun e => by rw [down, e]; rfl
  rcases from_ with e | ⟨v, items, rs, g, join, first, w⟩
  · exact .inl (none_ e)
  rcases Full.handed_on link g with ⟨-, rfl⟩ | ⟨viewer, r₀, t₀, ran₀, made⟩
  · have z : (postsOf r.selected).length ≤ 0 := length_of w
    exact .inl (none_ (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 z)))
  · have ids : (postsOf items).map (·.tweetId) = r₀.selected.map fun v => (c.read v).tweetId := by rw [made]; exact List.map_map.trans rfl
    have whole : (postsOf items).map OuterComposition.bare = r₀.selected.map (c.post U s r.query r₀.query) := by rw [made]; exact List.map_map.trans rfl
    refine .inr ⟨r.query, r₀, { viewer, ran := ⟨v, t₀, ran₀⟩, joined := ⟨u, _, rs, items, calls, join, first, made⟩, fewer := ?_, count := fun i => ?_, posts := fun p => ?_ }, new⟩
    · have x := length_of w
      rw [made, List.length_map] at x
      rw [down, List.length_map]
      exact x
    · have x := count_of w (·.tweetId) i
      rw [ids, ← down] at x
      exact x
    · have x := count_of w OuterComposition.bare p
      rw [whole, ← bares] at x
      exact x

/-- **From the `viewer_id` of a message to the query of the run on full posts.** It is `FullPostFeed.request_from_run` with `Keeps`, and with `Fresh p'.viewerId q` in the conclusion. -/
theorem request_carried {D : OuterSource.Reads (Held A)} {W : History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)} (link : Links U s)
    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (keep : Keeps s) (e : Method) (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History (Held A) Built} {v : ServerProof.V (Held A)} {outs : List (ServerProof.V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂, PathProof.Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ (tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀ ∧ Fresh p'.viewerId q) := by
  rcases method_answers s.server e n meta_ p os (OuterComposition.ends_ok done) with a | ⟨p', q₀, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · exact .inr ⟨p', q₀, f, t₀, t₁, t₂, g, feed_carried U c link d T keep (adapt_fresh e s.server meta_ p' (admitted_fresh g.admitted)) g.feed⟩

end ViewerToFeed
