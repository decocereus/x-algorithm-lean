import SharedTimelineProof.Cell

/-!
From Phoenix's selected candidates to the posts of the feed, for components that share state.

`liveLinked` is `OutputProof.Linked.linked` for a `Live` server. `Passes` says what this release's For You components do with
posts, which their constructor alone does not say. `from_phoenix` then follows each post of the feed back to the candidate that
it was made of.
-/
namespace SharedTimeline
open ServerProof (V Query FeedItem Feed Carded History)
open PathProof WiringProof
open ReplyProof (Pair)
open OutputProof.Linked (Held Rest linked)
open StageProof (sourceCall)
open ForYou

variable {A : Type}

/-- **Any `Live` server, with the two published conversions in it.** -/
def liveLinked (U : Rest A) (s : Live (Held A)) : Live (Held A) := { s with toSite := linked U s.toSite }

/-- `s` has them already. -/
def Links (U : Rest A) (s : Live (Held A)) : Prop := liveLinked U s = s

theorem links (U : Rest A) (s : Live (Held A)) : Links U (liveLinked U s) := rfl

variable {X : Type}

/-- **What is assumed of the For You components**, all of it about posts:
* only `ScoredPostsSource` gives posts;
* a filter gives no post that it did not get. It may drop, move and number items, as `AdAdjacentServedFilter` does, which writes a new
  `position` into each item. So an item that it keeps need not be one that it got, but the post in it is;
* the selector may do the same.

For You has no hydrators and no scorers of candidates, which is proved from its constructor. -/
structure Passes (s : Live X) : Prop where
  others : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran →
    ∀ (i : Nat) k items, ks[i]? = some k → k ≠ scoredPosts → rs[i]? = some (some items) → ∀ x ∈ items, ∀ p, x.item ≠ .post p
  answers : ∀ h (ks : List Built) q h' rs ran, (s.outerRun h).fetches.join (ks.map (sourceCall q)) h' = .ok rs ran → rs.length = ks.length
  filters : ∀ h, ∀ k ∈ forYou.filters ++ forYou.postFilters, ∀ q cs st h' r t, (s.outerRun h).leaves.filterRun k q cs st h' = .ok r t →
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p
  selector : ∀ h q cs h' r t, (s.outerRun h).leaves.selectorRun forYou.selector q cs h' = .ok r t →
    ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p

/-- Then a row of filters gives no new post either. Compare `Pair.kept_from`, which is about whole items. -/
theorem posts_from {t : StageProof.Trace (Query X) (FeedItem X) Built} {L : StageProof.Leaves (Query X) (FeedItem X) Built} {q : Query X} {st : String} {ks : List Built}
    {acc g : List (FeedItem X) × List (FeedItem X)}
    (sub : ∀ k ∈ ks, ∀ q cs st h r t, L.filterRun k q cs st h = .ok r t → ∀ x ∈ r.1, ∀ p, x.item = .post p → ∃ y ∈ cs, y.item = .post p)
    (w : Within [] t (ks.foldlM (L.filterStep q st) acc) g) : ∀ x ∈ g.1, ∀ p, x.item = .post p → ∃ y ∈ acc.1, y.item = .post p := by
  induction ks generalizing acc with
  | nil => rw [List.foldlM_nil] at w; rw [w.pure]; exact fun x m _ hx => ⟨x, m, hx⟩
  | cons k ks ih =>
    rw [List.foldlM_cons] at w
    obtain ⟨b, a, w⟩ := w.bind
    obtain ⟨r, m, y⟩ := a.bind
    obtain ⟨_, _, _, _, m⟩ := m.call.2
    rw [y.pure] at w
    intro x mx p hx
    obtain ⟨z, mz, hz⟩ := ih (fun k h => sub k (by simp [h])) w x mx p hx
    exact sub k (by simp) _ _ _ _ _ _ m z mz p hz

/-- For You has no components of these kinds. -/
theorem for_you_bare : forYou.hydrators = [] ∧ forYou.scorers = [] ∧ forYou.post = [] ∧ scoredPosts ∉ forYou.sources.tail ∧
    forYou.sources = scoredPosts :: forYou.sources.tail := by decide +kernel

/-- **Posts of For You's answer come from its first source.** Either there are none, or the feed is not for ads only and the join of
the sources gave `items` for `ScoredPostsSource`, and each post is one of them, unchanged. -/
theorem selected_from {s : Live X} (d : s.Sound) (P : Passes s) {h : History X Built} {q : Query X}
    {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) :
    (∀ x ∈ r.selected, ∀ p, x.item ≠ .post p) ∨
    ∃ items, s.ads.only r.query = false ∧ s.Fetched h r.query items ∧ ∀ x ∈ r.selected, ∀ p, x.item = .post p → ∃ y ∈ items, y.item = .post p := by
  obtain ⟨⟨q₁, q₂, rs, hydrated, f, scored, s₁, post, g, -, -, join, ⟨m, lost, -, -, hyd⟩, fil, sco, sel, ⟨m', -, late⟩, fil', hv, -⟩, first⟩ := did
  have parts : r.query = q₂ ∧ r.selected = g.1.take forYou.size := by
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
    exact ⟨x.2.2.2.2, x.2.2.1.2⟩
  obtain ⟨rfl, chosen⟩ := parts
  have back : ∀ x ∈ r.selected, ∀ p, x.item = .post p → ∃ y ∈ rs.flatMap (·.getD []), y.item = .post p := by
    intro x mx p hx
    rw [chosen] at mx
    obtain ⟨x', a, hx⟩ : ∃ y ∈ post, y.item = .post p := posts_from (fun k h' => P.filters h k (List.mem_append_right _ (List.mem_filter.mp h').1)) fil' x (List.mem_of_mem_take mx) p hx
    rw [late, for_you_bare.2.2.1] at a
    change x' ∈ s₁.1 at a
    obtain ⟨y, my, hy⟩ : ∃ y ∈ scored, y.item = .post p := by
      split at sel
      · obtain ⟨_, _, _, _, ran⟩ := sel
        exact P.selector h _ _ _ _ _ ran x' a p hx
      · rw [sel] at a; exact ⟨x', a, hx⟩
    rw [for_you_bare.2.1] at sco
    have e : scored = f.1 := sco.pure
    rw [e] at my
    obtain ⟨z, b, hz⟩ : ∃ z ∈ hydrated, z.item = .post p := posts_from (fun k h' => P.filters h k (List.mem_append_left _ (List.mem_filter.mp h').1)) fil y my p hy
    rw [hyd, for_you_bare.1] at b
    exact ⟨z, b, hz⟩
  by_cases any : ∃ x ∈ r.selected, ∃ p, x.item = .post p
  · right
    have src := for_you_bare.2.2.2.2
    have only : ∀ y ∈ rs.flatMap (·.getD []), ∀ p, y.item = .post p → s.ads.only r.query = false ∧ ∃ items rest, rs = some items :: rest ∧ y ∈ items := by
      intro y my p hy
      obtain ⟨o, mo, yo⟩ := List.mem_flatMap.1 my
      cases o with
      | none => cases yo
      | some items =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mo
      obtain ⟨_, _, _, _, ran⟩ := join
      have len := P.answers h _ _ _ _ _ ran
      have li : i < (forYou.sources.filter ((s.outer h).on · r.query)).length := len ▸ (List.getElem?_eq_some_iff.1 hi).1
      have at_ := P.others h _ _ _ _ _ ran i _ items (List.getElem?_eq_getElem li)
      have is : (forYou.sources.filter ((s.outer h).on · r.query))[i] = scoredPosts := Classical.byContradiction fun ne => at_ ne hi y yo p hy
      have on := (List.mem_filter.1 (is ▸ List.getElem_mem li : scoredPosts ∈ forYou.sources.filter ((s.outer h).on · r.query))).2
      have ads : s.ads.only r.query = false := by rw [Live.switched d] at on; simpa using on
      have zero : i = 0 := by
        cases i with
        | zero => rfl
        | succ i =>
          have e := List.getElem?_eq_getElem li
          rw [is, src, List.filter_cons, on] at e
          simp only [ite_true, List.getElem?_cons_succ] at e
          exact absurd (List.mem_filter.1 (List.mem_of_getElem? e)).1 for_you_bare.2.2.2.1
      subst zero
      cases rs with
      | nil => cases hi
      | cons o rest => exact ⟨ads, items, rest, by simpa using hi, yo⟩
    obtain ⟨x, mx, p, hx⟩ := any
    obtain ⟨y, my, hy⟩ := back x mx p hx
    obtain ⟨ads, items, rest, e, -⟩ := only y my p hy
    obtain ⟨items', rest', e', fetched⟩ := first _ _ join ads
    have same : items' = items := by rw [e] at e'; injection e' with a; injection a with a; exact a.symm
    refine ⟨items, ads, same ▸ fetched, fun x mx p hx => ?_⟩
    obtain ⟨y, my, hy⟩ := back x mx p hx
    obtain ⟨-, items'', rest'', e'', m⟩ := only y my p hy
    have : items'' = items := by rw [e] at e''; injection e'' with a; injection a with a; exact a.symm
    exact ⟨y, this ▸ m, hy⟩
  · exact .inl fun x m p e => any ⟨x, m, p, e⟩

/-- `add_cards` changes at most the frame of a post. -/
theorem carded_post {xs ys : List (FeedItem X)} (c : Carded xs ys) {y : FeedItem X} (m : y ∈ ys) {p : Entry.Post} (hy : y.item = .post p) :
    ∃ x ∈ xs, ∃ p₀ frame, x.item = .post p₀ ∧ p = { p₀ with supplementaryFrame := frame } := by
  induction c with
  | nil => cases m
  | same x _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨y, by simp, p, p.supplementaryFrame, hy, rfl⟩
    · obtain ⟨x', m', r⟩ := ih m
      exact ⟨x', List.mem_cons_of_mem _ m', r⟩
  | on n p₀ payload _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · injection hy with hy
      exact ⟨_, List.mem_cons_self .., p₀, _, rfl, hy.symm⟩
    · obtain ⟨x', m', r⟩ := ih m
      exact ⟨x', List.mem_cons_of_mem _ m', r⟩
  | under n p₀ payload occurrence _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · injection hy with hy
      exact ⟨_, List.mem_cons_self .., p₀, p₀.supplementaryFrame, rfl, hy.symm⟩
    · rcases List.mem_cons.1 m with rfl | m
      · cases hy
      · obtain ⟨x', m', r⟩ := ih m
        exact ⟨x', List.mem_cons_of_mem _ m', r⟩

theorem traced_post {frame : Option Entry.Frame} {ys : List (FeedItem X)} {y : FeedItem X} (m : y ∈ ServerProof.Services.withTrace frame ys) {p : Entry.Post} (hy : y.item = .post p) : y ∈ ys := by
  cases frame with
  | none => exact m
  | some f => rcases List.mem_cons.1 m with rfl | m
              · cases hy
              · exact m

/-- The post that `candidates_to_scored_posts` makes of a candidate, for the query with which Phoenix answered. -/
def madeOf (U : Rest A) (s : Live (Held A)) (w : Query (Held A)) (x : Held A) : Entry.Post :=
  Entry.toPost (OutputProof.entryQuery s.servers.base w) U.label (U.reads.candidate x)

theorem phoenix_post (U : Rest A) (s : Live (Held A)) (c : Cells (Held A)) (r : Delivery.Result (Query (Held A)) (Held A)) {y : FeedItem (Held A)}
    (m : y ∈ (liveLinked U s).items c r) {p : Entry.Post} (hy : y.item = .post p) : ∃ x ∈ r.selected, p = madeOf U s r.query x := by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
    obtain ⟨p', mp, rfl⟩ := List.mem_map.1 (show z ∈ (U.posts s.servers.base (Site.found c r).whole r.selected).map .post from mz)
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 mp
    injection hy with hy
    exact ⟨x, mx, hy.symm⟩
  · rw [Option.mem_toList, Option.map_eq_some_iff] at m
    obtain ⟨_, -, rfl⟩ := m
    cases hy

/-- **The posts of the feed `f` are posts of one run of Phoenix**, or there are none. That run got the query `q`, with an empty
cell, and `Pair.Followed` says what happened to the cell and which user ids its candidates have. Each post is made of a selected
candidate by `candidates_to_scored_posts`. After that only its frame may have changed. Nothing is said here about the order. -/
def Sourced (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (h : History (Held A) Built) (q : Query (Held A)) (f : Feed (Held A)) : Prop :=
  (∀ i ∈ f.items, ∀ p, i.item ≠ .post p) ∨
  ∃ u t r, let h' := Site.asked (h ++ u) q; let P := fun h => pairOf U (K h)
    q.userId ∉ Entry.testUsers ∧ (liveLinked U s).PhoenixDid h' q t r ∧ (P h').start r.query = none ∧ Pair.Followed P (liveLinked U s) h' q t r ∧
    ∀ i ∈ f.items, ∀ p, i.item = .post p → ∃ x ∈ r.selected, ∃ frame, p = { madeOf U s r.query x with supplementaryFrame := frame }

/-- **What is assumed of the query hydrators**: none writes `in_network_replies`. -/
structure Quiet (s : Live X) : Prop where
  outer : ∀ h m k q r, ((s.outerQuery h m k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies
  inner : ∀ h m k q r, ((s.innerQuery h m k).update q r).hidden.inNetworkReplies = q.hidden.inNetworkReplies

theorem Quiet.fresh {U : Rest A} {K : History (Held A) Built → Knobs A} {s : Live (Held A)} (z : Quiet s) : Pair.Fresh (fun h => pairOf U (K h)) s :=
  ⟨fun _ _ b => starts_empty U _ b, z.outer, z.inner⟩

theorem kept_blank {s : Live X} (z : Quiet s) {h : History X Built} {q : Query X} (b : ReplyProof.Blank q)
    {t : StageProof.Trace (Query X) (FeedItem X) Built} {r : Delivery.Result (Query X) (FeedItem X)} (did : s.ForYouDid h q t r) : ReplyProof.Blank r.query := by
  obtain ⟨⟨q₁, q₂, _, _, _, _, _, _, _, ⟨m, -, e1⟩, ⟨m', -, e2⟩, -, -, -, -, -, -, -, hv, -⟩, -⟩ := did
  have hq : r.query = q₂ := by
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq, StageProof.Val.query.injEq] at x
    exact x.2.2.2.2
  rw [hq, e2]
  refine ReplyProof.hydrate_blank (fun x mem => ?_) (e1 ▸ ReplyProof.hydrate_blank (fun x mem => ?_) b) <;>
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact z.outer _ _ c

/-- **From Phoenix to the feed.** -/
theorem from_phoenix (U : Rest A) (K : History (Held A) Built → Knobs A) (s : Live (Held A)) (d : (liveLinked U s).Sound)
    (J : Pair.InPhoenix (fun h => pairOf U (K h)) (liveLinked U s)) (z : Quiet s) (P : Passes s) {h : History (Held A) Built} {q : Query (Held A)}
    (b : ReplyProof.Blank q) {u : StageProof.Trace (Query (Held A)) (FeedItem (Held A)) Built} {r : Delivery.Result (Query (Held A)) (FeedItem (Held A))}
    (did : (liveLinked U s).ForYouDid h q u r) {S : ServerProof.Services (Held A) Built} {tr : Option (Held A)} {f : Feed (Held A)}
    (bl : S.Blended (ServerProof.answerOf r) tr f) : Sourced U K s h r.query f := by
  obtain ⟨frame, rest, fi, carded, -⟩ := bl.items
  have up : ∀ i ∈ f.items, ∀ p, i.item = .post p → ∃ x ∈ r.selected, ∃ p₀ frame, x.item = .post p₀ ∧ p = { p₀ with supplementaryFrame := frame } :=
    fun i m p e => carded_post carded (traced_post (fi ▸ m) e) e
  rcases selected_from d (s := liveLinked U s) ⟨P.others, P.answers, P.filters, P.selector⟩ did with none_ | ⟨items, -, got, from_⟩
  · refine .inl fun i m p e => ?_
    obtain ⟨x, mx, p₀, _, hx, -⟩ := up i m p e
    exact none_ x mx p₀ hx
  · have z' : Quiet (liveLinked U s) := ⟨z.outer, z.inner⟩
    rcases Pair.fetched d J z'.fresh (kept_blank z' b did) got with ⟨-, rfl⟩ | ⟨user, v, t, r', did', start, followed, rfl⟩
    · refine .inl fun i m p e => ?_
      obtain ⟨x, mx, p₀, _, hx, -⟩ := up i m p e
      obtain ⟨y, my, -⟩ := from_ x mx p₀ hx
      cases my
    · refine .inr ⟨v, t, r', user, did', start, followed, fun i m p e => ?_⟩
      obtain ⟨x, mx, p₀, frame, hx, rfl⟩ := up i m p e
      obtain ⟨y, my, hy⟩ := from_ x mx p₀ hx
      obtain ⟨c, mc, rfl⟩ := phoenix_post U s _ _ my hy
      exact ⟨c, mc, frame, rfl⟩

end SharedTimeline
