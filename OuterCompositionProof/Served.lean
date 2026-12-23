import OuterCompositionProof.Flow
import SharedTimelineProof.Users

/-!
How a feed of For You came about: one flow of its own pipeline, and one run of Phoenix behind it.
-/
namespace OuterComposition
open ServerProof (V Query FeedItem Feed History statusV requestV respondV feedMessage tweets)
open HandlerProof WiringProof PathProof
open StageProof (Trace)
open OutputProof (askedOf)
open OutputProof.Linked (Held Rest settled)
open ReplyProof (Pair)
open SharedTimeline (Knobs Quiet pairOf liveLinked madeOf Accounts)
open BlenderProof (postsOf Selected)
open ForYou

variable {A : Type} {D : OuterSource.Reads (Held A)}

/-! ## The posts of the last step -/

/-- **A post without its frame.** `add_cards` may put a frame on a post, or below it. It touches no other field. -/
def bare (p : Entry.Post) : Entry.Post := { p with supplementaryFrame := none }

theorem framed (p : Entry.Post) : p = { bare p with supplementaryFrame := p.supplementaryFrame } := rfl

theorem tweets_are {X : Type} (is : List (FeedItem X)) : tweets is = (postsOf is).map (·.tweetId) := by
  rw [posts_are, List.map_filterMap]
  refine congrArg (List.filterMap · is) (funext fun i => ?_)
  unfold OuterFilter.postOf
  cases i.item <;> rfl

/-- The IDs do not depend on the frames. -/
theorem tweets_bare {X : Type} (is : List (FeedItem X)) : tweets is = ((postsOf is).map bare).map (·.tweetId) := by
  rw [tweets_are, List.map_map]; rfl

/-- **Cards keep every post, in its place and in every field but the frame.** -/
theorem carded_bare {X : Type} {xs ys : List (FeedItem X)} (c : ServerProof.Carded xs ys) : (postsOf ys).map bare = (postsOf xs).map bare := by
  simp only [posts_are]
  induction c with
  | nil => rfl
  | same x _ ih =>
    simp only [List.filterMap_cons]
    cases OuterFilter.postOf x <;> simp only [List.map_cons, ih]
  | on n p s _ ih => simp only [List.filterMap_cons, OuterFilter.postOf, List.map_cons, ih]; rfl
  | under n p s o _ ih => simp only [List.filterMap_cons, OuterFilter.postOf, List.map_cons, ih]

theorem blended_bare {X K : Type} {S : ServerProof.Services X K} {a : ServerProof.Answer X} {trace : Option X} {f : Feed X} (b : S.Blended a trace f) :
    (postsOf f.items).map bare = (postsOf a.selected).map bare := by
  obtain ⟨frame, rest, e, carded, -⟩ := b.items
  rw [e, ← carded_bare carded]
  cases frame <;> rfl

/-- What the first source hands on: one post for each candidate that Phoenix selected, in its order, and no post in the carousel. -/
theorem items_posts (U : Rest A) (s : Live (Held A)) (c : Cells (Held A)) (r : Delivery.Result (Query (Held A)) (Held A)) :
    postsOf ((liveLinked U s).items c (returned r)) = r.selected.map (madeOf U s r.query) := by
  unfold Site.items
  rw [posts_are, List.filterMap_append]
  have none_ : ∀ o : Option (Held A), (o.toList.map fun x => (⟨0, .other x⟩ : FeedItem (Held A))).filterMap OuterFilter.postOf = [] := fun o => by cases o <;> rfl
  have zero : (((c.carousel.filter (!·.isEmpty)).map fun vs => (⟨0, .other ((liveLinked U s).carousel ((liveLinked U s).servers.posts (Site.found c (returned r)).whole vs))⟩ : FeedItem (Held A))).toList.filterMap
      OuterFilter.postOf) = [] := by cases c.carousel.filter (!·.isEmpty) <;> rfl
  rw [zero, List.append_nil]
  show List.filterMap OuterFilter.postOf (List.map _ (List.map Held.post (List.map _ r.selected))) = _
  rw [List.map_map, List.map_map, List.filterMap_map]
  exact congrFun (List.filterMap_eq_map (f := madeOf U s r.query)) _

/-! ## The run of Phoenix behind them -/

/-- Phoenix selects at most 35 candidates. -/
theorem phoenix_size {X : Type} {s : Live X} {h : History X Built} {q : Query X} {t : Trace (Query X) X Built} {r : Delivery.Result (Query X) X} (did : s.PhoenixDid h q t r) : r.selected.length ≤ 35 := by
  obtain ⟨-, _, _, _, _, _, _, _, _, g, -, -, -, -, -, -, -, -, -, hv, -⟩ := did
  injection hv with _ x
  simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
  rw [x.2.2.1.2, List.length_take]
  exact Nat.le_trans (Nat.min_le_left ..) (by decide +kernel)

/-- **The posts of `f` are from the call of Phoenix that this request made.** `r` is the answer of For You, and `rs` are the answers that its join of sources got.

1. The run `r'` of Phoenix got the query of For You, and its whole response is the first answer in `rs`, that of `ScoredPostsSource`. So it is no other run than the one that this join waited for.
2. It selected at most 35 candidates.
3. **A post is in `f` no more often than there are selected candidates of `r'` that it is made of.** Posts are compared in every field but the frame.
4. The accounts under a post are those of `ruled`, for what Thunder gave in the same run.

`v` is what the request had done when Phoenix started. `Live.Sound` leaves it open which part of the join that was. -/
def FromRun (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (h : History (Held A) Built) (r : Delivery.Result (Query (Held A)) (FeedItem (Held A)))
    (rs : List (Option (List (FeedItem (Held A))))) (f : Feed (Held A)) : Prop :=
  ∃ v t r' before ran mid ps picked got, let h' := Site.asked (h ++ v) r.query; let P := pairOf U (K h')
    r.query.userId ∉ Entry.testUsers ∧ (liveLinked U s).PhoenixDid h' r.query t r' ∧
    (asked (liveLinked U s) h r.query)[0]? = some scoredPosts ∧ rs[0]? = some (some ((liveLinked U s).items ((liveLinked U s).cells h' r.query t) (returned r'))) ∧
    r'.selected.length ≤ 35 ∧
    (∀ p, ((postsOf f.items).map bare).count p ≤ (r'.selected.map (madeOf U s r'.query)).count p) ∧
    SharedTimeline.Ordered (liveLinked U s) h' r.query t before ran mid ps picked r' ∧ SharedTimeline.Got P r'.query before ran got ∧
    ∀ x ∈ f.items, ∀ p, x.item = .post p → ∃ c ∈ r'.selected, ∃ frame i c₀,
      p = { madeOf U s r'.query c with supplementaryFrame := frame } ∧ picked[i]? = some c₀ ∧ P.seen c = P.seen c₀ ∧
      OutputProof.usersOf p = SharedTimeline.named (SharedTimeline.ruled P r'.query got picked i c₀)

/-- `SharedTimeline.Accounts` follows, which does not say that the run is the one of this join, or how often a post is there. -/
theorem FromRun.accounts {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Live (Held A)} {h : History (Held A) Built} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))}
    {rs : List (Option (List (FeedItem (Held A))))} {f : Feed (Held A)} (R : FromRun U K s h r rs f) : Accounts U K s h r.query f :=
  let ⟨v, t, r', before, ran, mid, ps, picked, got, _, did, _, _, _, _, order, g, posts⟩ := R
  .inr ⟨v, t, r', before, ran, mid, ps, picked, got, did, order, g, posts⟩

/-- **Every finished flow has it.** Either no post came back, or the posts are from the run that the join waited for. -/
theorem from_run (U : Rest A) (K : History (Held A) Built → Knobs A) {W : World D} {s : Live (Held A)} (d : (liveLinked U s).Sound) (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s))
    (z : Quiet s) {h : History (Held A) Built} {q : Query (Held A)} (b : ReplyProof.Blank q) {u : Trace (Query (Held A)) (FeedItem (Held A)) Built} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))}
    (did : (liveLinked U s).ForYouDid h q u r) {rs : List (Option (List (FeedItem (Held A))))} {out : Selected (Held A)} (F : Flow W (liveLinked U s) h u r rs out)
    {S : ServerProof.Services (Held A) Built} {trace : Option (Held A)} {f : Feed (Held A)} (blended : S.Blended (ServerProof.answerOf r) trace f) :
    postsOf f.items = [] ∨ FromRun U K s h r rs f := by
  have same : (postsOf f.items).map bare = (postsOf r.selected).map bare := blended_bare blended
  have none_ : postsOf (phoenixItems (liveLinked U s) h r.query rs) = [] → postsOf f.items = [] := fun e => by
    have few := F.fewer
    rw [e] at few
    have zero : (postsOf r.selected) = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 few)
    rw [zero] at same
    exact List.map_eq_nil_iff.1 same
  by_cases off : ¬ ((liveLinked U s).outer h).on scoredPosts r.query = true
  · exact .inl (none_ (by unfold phoenixItems; rw [ite_eq_right off]; rfl))
  have on := Decidable.not_not.1 off
  have first : (asked (liveLinked U s) h r.query)[0]? = some scoredPosts := by
    unfold asked; rw [SharedTimeline.for_you_bare.2.2.2.2, List.filter_cons, on]; rfl
  obtain ⟨len, each⟩ := F.each
  cases rs with
  | nil => rw [← List.length_eq_zero_iff.1 len.symm |>.symm] at first; cases first
  | cons o rest =>
    have a := each 0 _ o first rfl
    obtain ⟨items, rfl, got⟩ : ∃ items, o = some items ∧ (liveLinked U s).Fetched h r.query items := by
      generalize k : scoredPosts = k' at a
      cases a with
      | phoenix g => exact ⟨_, rfl, g⟩
      | gave known => rw [← k, OuterSource.not_first] at known; cases known
      | failed known => rw [← k, OuterSource.not_first] at known; cases known
    have z' : Quiet (liveLinked U s) := ⟨z.outer, z.inner⟩
    have here : phoenixItems (liveLinked U s) h r.query (some items :: rest) = items := by unfold phoenixItems; rw [ite_eq_left on]; rfl
    rcases Pair.fetched d J z'.fresh (SharedTimeline.kept_blank z' b did) got with ⟨-, rfl⟩ | ⟨user, v, t, r', did', start, ⟨before, ran, mid, ps, picked, gave, order, T⟩, rfl⟩
    · exact .inl (none_ (by rw [here]; rfl))
    · refine .inr ⟨v, t, r', before, ran, mid, ps, picked, gave, user, did', first, rfl, phoenix_size did', ?_, order, ?_⟩
      · intro p
        have w := F.weighs fun p' => if bare p' = p then 1 else 0
        have c : ∀ l : List Entry.Post, (l.map fun p' => if bare p' = p then 1 else 0).sum = (l.map bare).count p := by
          intro l
          induction l with
          | nil => rfl
          | cons p' l ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]; omega
        rw [c, c, here, items_posts, List.map_map] at w
        rw [same]
        exact w
      · obtain ⟨g, all⟩ := SharedTimeline.told_ruled T start
        refine ⟨g, fun x mx p hx => ?_⟩
        have mp : bare p ∈ (postsOf f.items).map bare := List.mem_map_of_mem (List.mem_filterMap.2 ⟨x, mx, by rw [hx]⟩)
        rw [same] at mp
        obtain ⟨p', mp', e⟩ := List.mem_map.1 mp
        have mem : p' ∈ postsOf (phoenixItems (liveLinked U s) h r.query (some ((liveLinked U s).items ((liveLinked U s).cells (Site.asked (h ++ v) r.query) r.query t) (returned r')) :: rest)) :=
          List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 mp') (F.count p'))
        rw [here, items_posts] at mem
        obtain ⟨c, mc, made⟩ := List.mem_map.1 mem
        obtain ⟨i, c₀, hi, seen, sh⟩ := all c mc
        have e' : p = { madeOf U s r'.query c with supplementaryFrame := p.supplementaryFrame } := by rw [made]; exact (framed p).trans (by rw [← e]; rfl)
        refine ⟨c, mc, p.supplementaryFrame, i, c₀, e', hi, seen, ?_⟩
        rw [e', SharedTimeline.users_of_made U (K (Site.asked (h ++ v) r.query)), sh]
        rfl

/-- **How the feed `f` for the query `q` came about.** `h` is all that happened before.

For You did `Flow`: its sources answered, two filters, the selector and the third filter took what the step before them gave, and at most 48 items are left. The server then put its cards on these items
and a trace frame before them (`Blended`). That keeps each post, in the same order and in every field but its frame. Its posts are from the run of Phoenix that this very join waited for (`FromRun`). -/
def Served (U : Rest A) (K : History (Held A) Built → Knobs A) (W : World D) (s : Live (Held A)) (h : History (Held A) Built) (q : Query (Held A)) (f : Feed (Held A)) : Prop :=
  ∃ u r rs out, (liveLinked U s).ForYouDid h q u r ∧ Flow W (liveLinked U s) h u r rs out ∧
    (∃ trace, (liveLinked U s).server.Blended (ServerProof.answerOf r) trace f) ∧ (postsOf f.items).map bare = (postsOf r.selected).map bare ∧ (postsOf f.items = [] ∨ FromRun U K s h r rs f)

end OuterComposition
