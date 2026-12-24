import FullPostFeedProof.Server

/-!
From the run on full posts to the posts of the feed.

The first half is about any Phoenix `P`. It follows one finished run of For You: the join of its sources, two filters, the selector, the third filter and the cut to 48. The proofs are those of
`OuterFilter.for_you_filters` and `OuterComposition.Flow`, which are stated for the Phoenix of `Live`. The second half puts the run on full posts there.
-/
namespace FullPostFeed
open ServerProof (Query FeedItem Feed History answerOf tweets)
open WiringProof PathProof
open StageProof (sourceCall Trace)
open OutputProof.Linked (Held Rest)
open SharedTimeline (Links)
open BlenderProof (postsOf)
open OuterComposition (merged)
open ForYou

/-! ## Lists that lose posts -/

theorem sum_count {α β : Type} [DecidableEq β] (g : α → β) (b : β) (l : List α) : (l.map fun a => if g a = b then (1 : Nat) else 0).sum = (l.map g).count b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]; first | omega | exact Nat.add_comm _ _

section
variable {α : Type} {as bs : List α} (w : ∀ f : α → Nat, (as.map f).sum ≤ (bs.map f).sum)
include w

/-- If `as` weighs no more than `bs` for any weights, it has nothing more often. -/
theorem count_of {β : Type} [DecidableEq β] (g : α → β) (b : β) : (as.map g).count b ≤ (bs.map g).count b := by
  rw [← sum_count g b as, ← sum_count g b bs]
  exact w _

theorem length_of : as.length ≤ bs.length := by
  have one : ∀ l : List α, (l.map fun _ => (1 : Nat)).sum = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [← one as, ← one bs]
  exact w _
end

/-! ## One run of For You, in front of any Phoenix -/

variable {X : Type} {P : Stage X} {s : Live X} {D : OuterSource.Reads X} {W : History X Built → OuterComposition.World D}

/-- What a finished run of For You did (`WiringProof.Did`). -/
abbrev ForYouDid (s : Live X) (h : History X Built) (q : Query X) (t : Trace (Query X) (FeedItem X) Built) (r : Delivery.Result (Query X) (FeedItem X)) : Prop :=
  Did (s.outer h).on forYou (s.outer h).flag (s.outerRun h).leaves (s.outerRun h).fetches (s.outerQuery h) (s.outerPart h) (s.outerRun h).sched (s.outerRun h).dropped q [] t
    (StageProof.ResponseV r)

/-- Compare `Live.for_you_did`. -/
theorem for_you_did (d : Sound P s) {q : Query X} {h t : History X Built} {a : ServerProof.Answer X} (done : s.server.stages q h = .ok a t) :
    ∃ u r, ForYouDid s h q u r ∧ a = answerOf r ∧ t = u.map ServerProof.Event.stage := by
  replace done : s.forYouStages q h = .ok a t := done
  rw [Live.forYouStages, ServerProof.onRunner] at done
  split at done
  · next e =>
    have did := wired_stages (d.outer h) forYou _ (d.outerSorts h) e
    have hv := did
    obtain ⟨q₁, q₂, rs, hydrated, g₁, scored, s₁, post, g₂, -, -, -, -, -, -, -, -, -, hv, -⟩ := hv
    rw [hv] at did
    injection done with a b
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, ⟨-, rfl⟩, -, rfl⟩ := x
    exact ⟨_, _, did, a.symm, b.symm⟩
  all_goals cases done

/-- Compare `OuterFilter.for_you_filters`. -/
theorem for_you_filters {h : History X Built} {R : OuterFilter.Reads X} (T : OuterFilter.FromText R (s.outer h).on (s.outerRun h).leaves) {q : Query X}
    {t : Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : ForYouDid s h q t r) :
    ∃ rs c, WiringProof.Within [] t ((s.outerRun h).fetches.join ((OuterComposition.asked s h r.query).map (sourceCall r.query))) rs ∧
      let e := OuterFilter.early R r.query (merged rs)
      (if (s.outer h).on forYou.selector r.query then WiringProof.Within [] t ((s.outerRun h).leaves.selectorRun forYou.selector r.query e.1) c else c = (e.1, [])) ∧
      r.selected = (OuterFilter.late R r.query c.1).1.take 48 := by
  obtain ⟨q₁, q₂, rs, hydrated, f, scored, c, post, g, -, -, join, ⟨m, lost, -, -, hyd⟩, fil, sco, sel, ⟨m', -, after⟩, fil', hv, -⟩ := did
  have bare : forYou.hydrators = [] ∧ forYou.scorers = [] ∧ forYou.post = [] := by decide +kernel
  rw [bare.1] at hyd
  rw [bare.2.1] at sco
  rw [bare.2.2] at after
  obtain rfl : hydrated = rs.flatMap (·.getD []) := hyd
  obtain rfl : post = c.1 := after
  obtain rfl := OuterFilter.early_within T fil
  obtain rfl := OuterFilter.late_within T fil'
  obtain rfl := sco.pure
  injection hv with _ x
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
  obtain ⟨-, -, ⟨-, se⟩, -, rfl⟩ := x
  rw [OuterFilter.outer_filters.2.2] at se
  exact ⟨rs, c, join, sel, se⟩

/-- An answer of the first source is never an `Err`. -/
theorem source_some {h : History X Built} {q : Query X} {r : Option (List (FeedItem X))} (g : SourceGives P s h q r) : ∃ items, r = some items := by
  obtain ⟨r', t, done, rfl⟩ := g
  rcases Site.source_found done with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ <;> exact ⟨_, rfl⟩

/-- **All posts of one join are from its first answer**, that of `ScoredPostsSource`. The other seven sources give none. Compare `OuterComposition.Flow.all_phoenix`. -/
theorem joined_posts (d : Sound P s) (T : OuterSource.FromText OuterSource.Kind.text D s) {h : History X Built} {q : Query X} {h' t : Trace (Query X) (FeedItem X) Built}
    {rs : List (Option (List (FeedItem X)))} (ran : (s.outerRun h).fetches.join ((OuterComposition.asked s h q).map (sourceCall q)) h' = .ok rs t) :
    postsOf (merged rs) = [] ∨ ∃ u items, SourceGives P s (h ++ u) q (some items) ∧ rs[0]? = some (some items) ∧ postsOf (merged rs) = postsOf items := by
  have len : rs.length = (OuterComposition.asked s h q).length := OuterSource.answers_of T h _ _ _ _ _ ran
  have src := SharedTimeline.for_you_bare.2.2.2.2
  have bare : ∀ (i : Nat) k o, (OuterComposition.asked s h q)[i]? = some k → rs[i]? = some o → k ≠ scoredPosts → postsOf (o.getD []) = [] := by
    intro i k o hk ho ne
    obtain ⟨kd, hd⟩ := OuterSource.known (List.mem_filter.1 (List.mem_of_getElem? hk)).1 ne
    obtain ⟨C, ⟨l, e, rfl⟩ | ⟨v, e, rfl⟩⟩ := T.got ran hk ho hd (List.mem_filter.1 (List.mem_of_getElem? hk)).1
    · exact OuterComposition.no_posts fun x m p => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact OuterSource.feed_no_post D y p
    · rfl
  have flat : ∀ (l : List (Option (List (FeedItem X)))), (∀ o ∈ l, postsOf (o.getD []) = []) → postsOf (merged l) = [] := by
    intro l none_
    rw [OuterComposition.posts_are, merged, List.filterMap_flatMap]
    exact List.flatMap_eq_nil_iff.2 none_
  by_cases on : (s.outer h).on scoredPosts q = true
  · have ks : OuterComposition.asked s h q = scoredPosts :: forYou.sources.tail.filter ((s.outer h).on · q) := by
      unfold OuterComposition.asked; rw [src, List.filter_cons, on]; rfl
    cases rs with
    | nil => rw [ks] at len; cases len
    | cons o rest =>
      have none_ : postsOf (merged rest) = [] := flat rest fun o' m => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
        have li : i + 1 < (OuterComposition.asked s h q).length := by rw [← len]; have := (List.getElem?_eq_some_iff.1 hi).1; simpa using this
        refine bare (i+1) _ o' (List.getElem?_eq_getElem li) hi fun e => ?_
        have a := List.getElem?_eq_getElem li
        rw [e, ks, List.getElem?_cons_succ] at a
        exact SharedTimeline.for_you_bare.2.2.2.1 (List.mem_filter.1 (List.mem_of_getElem? a)).1
      obtain ⟨u, g⟩ := (d.join h _ _ _ _ ran).2 0 (sourceCall q scoredPosts) o ((congrArg (fun l => (l.map (sourceCall q))[0]?) ks).trans rfl) rfl q rfl
      obtain ⟨items, rfl⟩ := source_some g
      refine .inr ⟨u, items, g, rfl, ?_⟩
      show postsOf (items ++ merged rest) = postsOf items
      rw [OuterComposition.posts_are, List.filterMap_append, ← OuterComposition.posts_are, none_, List.append_nil]
  · refine .inl (flat rs fun o m => ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have li : i < (OuterComposition.asked s h q).length := len ▸ (List.getElem?_eq_some_iff.1 hi).1
    refine bare i _ o (List.getElem?_eq_getElem li) hi fun e => on ?_
    exact (List.mem_filter.1 (e ▸ List.getElem_mem li : scoredPosts ∈ OuterComposition.asked s h q)).2

/-- **For You only loses posts on the way.** Its run came back with `r`. Then it has no post, or the join of this run got `items` from the first source, and for any weights the posts of `r` weigh no more
than those of `items`. -/
theorem from_source (d : Sound P s) (T : OuterComposition.FromTexts D W s) {q : Query X} {h t : History X Built} {a : ServerProof.Answer X} (done : s.server.stages q h = .ok a t) :
    ∃ u r, a = answerOf r ∧ t = u.map ServerProof.Event.stage ∧ (postsOf r.selected = [] ∨ ∃ v items rs, SourceGives P s (h ++ v) r.query (some items) ∧
      WiringProof.Within [] u ((s.outerRun h).fetches.join ((OuterComposition.asked s h r.query).map (sourceCall r.query))) rs ∧ rs[0]? = some (some items) ∧
      ∀ w : Entry.Post → Nat, ((postsOf r.selected).map w).sum ≤ ((postsOf items).map w).sum) := by
  obtain ⟨u, r, did, rfl, rfl⟩ := for_you_did d done
  refine ⟨u, r, rfl, rfl, ?_⟩
  obtain ⟨rs, c, join, sel, chosen⟩ := for_you_filters (T.filters h) did
  rw [ite_eq_left (OuterComposition.selector_on (s.outer h) r.query)] at sel
  obtain ⟨_, _, _, _, ran⟩ := sel
  obtain ⟨n, out, e, rfl⟩ := T.selector h _ _ _ _ _ ran
  have chosen : r.selected = (OuterFilter.late (W h).filters r.query out.items).1.take 48 := chosen
  have weighs : ∀ w : Entry.Post → Nat, ((postsOf r.selected).map w).sum ≤ ((postsOf (merged rs)).map w).sum := by
    intro w
    rw [chosen]
    refine Nat.le_trans (OuterComposition.sum_sublist w ((List.take_sublist 48 _).filterMap _)) ?_
    have third : ((postsOf (OuterFilter.late (W h).filters r.query out.items).1).map w).sum = ((postsOf out.items).map w).sum := by
      unfold OuterFilter.late OuterFilter.when
      split
      · exact OuterComposition.sum_perm w (OuterFilter.adjacent_posts _ _ _)
      · rfl
    refine Nat.le_trans (Nat.le_of_eq third) (Nat.le_trans (BlenderProof.runSelector_weighs e) (OuterComposition.sum_sublist w ((OuterFilter.early_sublist _ _ _).filterMap _)))
  obtain ⟨_, _, _, _, ran'⟩ := id join
  rcases joined_posts d T.sources ran' with none_ | ⟨v, items, g, first, same⟩
  · have z : (postsOf r.selected).length ≤ 0 := by have z := length_of weighs; rw [none_] at z; exact z
    exact .inl (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 z))
  · exact .inr ⟨v, items, rs, g, join, first, fun w => by have := weighs w; rw [same] at this; exact this⟩

/-! ## With the run on full posts -/

variable {Q C A : Type}

/-- **The posts of the feed `f` are from one run on full posts.** `h` is all that happened before the request reached For You, and `t` are its calls since then. -/
structure FromRun (U : Rest A) (c : Full Q C A) (s : Live (Held A)) (h t : History (Held A) Built) (f : Feed (Held A)) (q : Query (Held A)) (r₀ : Delivery.Result Q C) : Prop where
  viewer : q.userId ∉ Entry.testUsers
  /-- The parsed `execute_stages` of Phoenix finished with `r₀`, on the query `q` of For You. -/
  ran : ∃ v t₀, c.run (Site.asked (h ++ v) q) q = .ok (StageProof.ResponseV r₀, []) t₀
  /-- The join of this very run of For You got the posts of `r₀` as its first answer, all of them and in this order. -/
  joined : ∃ u after rs items, t = u.map ServerProof.Event.stage ++ after ∧
    WiringProof.Within [] u ((s.outerRun h).fetches.join ((OuterComposition.asked s h q).map (sourceCall q))) rs ∧ rs[0]? = some (some items) ∧
    postsOf items = r₀.selected.map (c.post U s q r₀.query)
  fewer : (tweets f.items).length ≤ r₀.selected.length
  /-- No id is in the feed as an ordinary post more often than `r₀` selected it. -/
  count : ∀ i, (tweets f.items).count i ≤ (r₀.selected.map fun v => (c.read v).tweetId).count i
  /-- The same for whole posts. Only the frame may have changed. -/
  posts : ∀ p, ((postsOf f.items).map OuterComposition.bare).count p ≤ (r₀.selected.map (c.post U s q r₀.query)).count p

/-- **Every feed that came back has no ordinary post, or its posts are from one run on full posts.** -/
theorem feed_from_run {D : OuterSource.Reads (Held A)} {W : History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)} (link : Links U s)
    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) {q : Query (Held A)} {h t : History (Held A) Built} {f : Feed (Held A)} (done : s.server.feed q h = .ok f t) :
    tweets f.items = [] ∨ ∃ q' r₀, FromRun U c s h t f q' r₀ := by
  rcases s.server.feed_blended q done with ⟨-, rfl, -⟩ | ⟨-, a, t1, t2, ran, calls, b⟩
  · exact .inl rfl
  obtain ⟨u, r, rfl, rfl, from_⟩ := from_source d T ran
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
    refine .inr ⟨r.query, r₀, { viewer, ran := ⟨v, t₀, ran₀⟩, joined := ⟨u, _, rs, items, calls, join, first, made⟩, fewer := ?_, count := fun i => ?_, posts := fun p => ?_ }⟩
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

/-- **From the call of one of the four For You methods to the run on full posts.** If the method came back, it refused the request, or it got a feed `f` and shows it (`Got`), and `f` is as in
`feed_from_run`. -/
theorem request_from_run {D : OuterSource.Reads (Held A)} {W : History (Held A) Built → OuterComposition.World D} (U : Rest A) (c : Full Q C A) {s : Live (Held A)} (link : Links U s)
    (d : Sound c.stages s) (T : OuterComposition.FromTexts D W s) (e : Method) (n : Nat) (meta_ : Held A) (p : Option Entry.ProtoQuery) (os : List (String × String))
    {h t : History (Held A) Built} {v : ServerProof.V (Held A)} {outs : List (ServerProof.V (Held A))}
    (done : OuterComposition.ends U e h (ServerProof.run (s.server.world (n + 6)) e.text [s.server.server, ServerProof.requestV meta_ p (e.given os)] h) = .ok (v, outs) t) :
    (∃ err, v = .err (ServerProof.statusV err) ∧ ServerProof.Refused p err t) ∨
    ∃ p' q₀ f t₀ t₁ t₂, PathProof.Got s.server e meta_ p os h t v p' q₀ f t₀ t₁ t₂ ∧ (tweets f.items = [] ∨ ∃ q r₀, FromRun U c s (h ++ t₀) t₁ f q r₀) := by
  rcases method_answers s.server e n meta_ p os (OuterComposition.ends_ok done) with a | ⟨p', q₀, f, t₀, t₁, t₂, g⟩
  · exact .inl a
  · exact .inr ⟨p', q₀, f, t₀, t₁, t₂, g, feed_from_run U c link d T g.feed⟩

end FullPostFeed
