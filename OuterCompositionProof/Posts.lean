import OuterCompositionProof.Served

/-!
What `Served` says about the posts of a response, and what the earlier form of it did not say.
-/
namespace OuterComposition
open ServerProof (Query FeedItem Feed History tweets)
open WiringProof PathProof
open StageProof (Trace sourceCall)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Knobs liveLinked madeOf)
open BlenderProof (postsOf)
open ForYou

variable {A : Type} {D : OuterSource.Reads (Held A)}

/-- **The posts of the response, and the call of Phoenix that they are from.** Either there are none, or one run of Phoenix answered this request. The join of the sources got its response from
`ScoredPostsSource`, and each post is in the response no more often than the run selected candidates that it is made of. The same holds for each ID, and there are at most 35.

`f` may hold more items than 48, as the heads card and the trace frame come after the cut. -/
theorem Served.posts {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (S : Served U K W s h q f) :
    (tweets f.items).length ≤ 35 ∧ (tweets f.items = [] ∨ ∃ u r rs v t r', let h' := Site.asked (h ++ v) r.query
      (liveLinked U s).ForYouDid h q u r ∧ Within [] u (((liveLinked U s).outerRun h).fetches.join ((asked (liveLinked U s) h r.query).map (sourceCall r.query))) rs ∧
      (liveLinked U s).PhoenixDid h' r.query t r' ∧
      (asked (liveLinked U s) h r.query)[0]? = some scoredPosts ∧ rs[0]? = some (some ((liveLinked U s).items ((liveLinked U s).cells h' r.query t) (returned r'))) ∧
      (tweets f.items).length ≤ r'.selected.length ∧ r'.selected.length ≤ 35 ∧
      (∀ p, ((postsOf f.items).map bare).count p ≤ (r'.selected.map (madeOf U s r'.query)).count p) ∧
      ∀ id, (tweets f.items).count id ≤ (r'.selected.map fun c => (U.reads.candidate c).tweetId).count id) := by
  obtain ⟨u, r, rs, out, did, F, -, same, none_ | ⟨v, t, r', _, _, _, _, _, _, -, did', first, gave, few, count, -⟩⟩ := S
  · have e : tweets f.items = [] := by rw [tweets_are, none_]; rfl
    exact ⟨by rw [e]; exact Nat.zero_le _, .inl e⟩
  · have on : ((liveLinked U s).outer h).on scoredPosts r.query = true := (List.mem_filter.1 (List.mem_of_getElem? first : scoredPosts ∈ asked (liveLinked U s) h r.query)).2
    have here : phoenixItems (liveLinked U s) h r.query rs = (liveLinked U s).items ((liveLinked U s).cells (Site.asked (h ++ v) r.query) r.query t) (returned r') := by
      unfold phoenixItems
      rw [ite_eq_left on, List.head?_eq_getElem?, gave]
      rfl
    have short : (tweets f.items).length ≤ r'.selected.length := by
      have w := F.fewer
      rw [here, items_posts, List.length_map] at w
      rw [tweets_bare, same, List.length_map, List.length_map]
      exact w
    refine ⟨Nat.le_trans short few, .inr ⟨u, r, rs, v, t, r', did, F.joined, did', first, gave, short, few, count, fun id => ?_⟩⟩
    have w := F.weighs fun p => if p.tweetId = id then 1 else 0
    have c : ∀ l : List Entry.Post, (l.map fun p => if p.tweetId = id then 1 else 0).sum = (l.map (·.tweetId)).count id := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]; omega
    rw [c, c, here, items_posts, List.map_map] at w
    rw [tweets_bare, same, List.map_map]
    exact w

/-- **A post that Phoenix selected in no run is in no feed.** -/
theorem Served.never {U : Rest A} {K : History (Held A) Built → Knobs A} {W : World D} {s : Live (Held A)} {h : History (Held A) Built} {q : Query (Held A)} {f : Feed (Held A)} (S : Served U K W s h q f)
    {id : Nat} (no : ∀ h' q' t r', (liveLinked U s).PhoenixDid h' q' t r' → ∀ c ∈ r'.selected, (U.reads.candidate c).tweetId ≠ id) : id ∉ tweets f.items := by
  intro m
  rcases S.posts.2 with none_ | ⟨_, r, _, v, t, r', -, -, did, -, -, -, -, -, count⟩
  · rw [none_] at m; cases m
  · obtain ⟨c, mc, e⟩ := List.mem_map.1 (List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 m) (count id)))
    exact no _ _ _ _ did c mc e

/-- **What the earlier form said is true of every short list**, whoever made it: take the list itself. So it bounded the number of posts and said nothing about where they are from. It named no call and
no candidate. -/
theorem bound_alone {X : Type} (is : List (FeedItem X)) (few : (tweets is).length ≤ 35) :
    ∃ items : List (FeedItem X), (postsOf items).length ≤ 35 ∧ ∀ id, (tweets is).count id ≤ ((postsOf items).map (·.tweetId)).count id :=
  ⟨is, by rw [tweets_are, List.length_map] at few; exact few, fun id => by rw [tweets_are]; exact Nat.le_refl _⟩

/-- **The entry of an answer shows what it answers.** `Entered` is what `request_to_response` says of each post of a timeline. If the post has one ancestor, and that is not marked as deleted, its entry is a
conversation of the two. -/
theorem entered_answer {S : ServerProof.Services (Held A) Built} {q : Query (Held A)} {T : ServerProof.V (Held A)} {p : Entry.Post} {a : Nat} (e : SharedTimeline.Entered S q T p) (one : p.ancestors = [a])
    (kept : a ∉ p.tombstoneAncestorIds) : ∃ orders entries acts id sort content,
      T = OutputProof.Outside.responseV (OutputProof.pageOf q.requestType) orders entries acts ∧ OutputProof.entryV id sort content ∈ entries ∧
      id = Entry.withNonce (OutputProof.askedOf S q).nonce s!"home-conversation-{p.tweetId}" ∧
      (OutputProof.facesIn content).map (·.tweet) = [ServerProof.wrap64 a, ServerProof.wrap64 p.tweetId] := by
  obtain ⟨orders, entries, acts, id, sort, content, hT, m, hid, faces⟩ := e
  refine ⟨orders, entries, acts, id, sort, content, hT, m, ?_, ?_⟩
  · rw [hid]; simp [Entry.renderPost, Entry.isModule, one]
  · rw [faces]; simp [OutputProof.facesOf, Entry.moduleIds, one, kept]

end OuterComposition
