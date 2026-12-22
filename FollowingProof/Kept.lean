import FollowingProof.Inner

/-!
Which posts are left when the inner pipeline returns, and what an empty page does to the cursors.

`Inner.lean` lets every component do what it wants. The components of the release do less: `Plain` says what their texts show on reading. It is an assumption here.
-/
namespace FollowingProof
open WiringProof (Built Works Wiring reverseChron)
open ForYou
variable {X : Type}

abbrev Cand := Entry.Candidate

/-- The ID and the score of a post. -/
def mark (c : Cand) : Nat × Option Nat := (c.tweetId, c.score)

/-- **What the components of `ReverseChronPostsPipeline` do in the release, by reading.** Night Owl gives each post the score 0.0. No hydrator writes the ID or the score of
a post. A filter leaves some of the posts in their order. `PassthroughSelector` sorts by score, and the sort is stable, so equal scores stay as they are. -/
structure Plain (P : Works (ServerProof.Query X) Cand) : Prop where
  scores : ∀ q ps, P.source nightOwl q = some ps → ∀ p ∈ ps, p.score = some 0
  hydrators : ∀ k ∈ reverseChron.hydrators ++ reverseChron.post, ∀ q cs o, ((P.hydrator k).comp.toDelivery.apply q cs o).map mark = cs.map mark
  filters : ∀ k ∈ reverseChron.filters ++ reverseChron.postFilters, ∀ q cs, (P.filter k q cs).1.Sublist cs
  selector : ∀ q cs, (∀ c ∈ cs, c.score = some 0) → (P.select reverseChron.selector q cs).1 = cs

theorem filters_leave {Q C : Type} {fs : List (Delivery.Filter Q C)} (less : ∀ f ∈ fs, ∀ q cs, (f.run q cs).1.Sublist cs) (q : Q) (cs : List C) :
    (Delivery.runFilters fs q cs).1.Sublist cs := by
  unfold Delivery.runFilters
  have : ∀ (l : List (Delivery.Filter Q C)), (∀ f ∈ l, f ∈ fs) → ∀ acc : List C × List C, (l.foldl (Delivery.filterStep q) acc).1.Sublist acc.1 := by
    intro l
    induction l with
    | nil => exact fun _ acc => .refl _
    | cons f l ih => exact fun m acc => (ih (fun g x => m g (List.mem_cons_of_mem _ x)) _).trans (less f (m f (List.mem_cons_self ..)) q acc.1)
  exact this _ (fun f x => (List.mem_filter.mp x).1) (cs, [])

theorem disable_mem {Q C : Type} {lost : Nat → Bool} {hs : List (Delivery.Hydrator Q C)} {h : Delivery.Hydrator Q C} (m : h ∈ RunnerProof.disable lost hs) :
    ∃ g ∈ hs, ∃ on, h = { g with enable := on } := by
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
  unfold RunnerProof.disable at l ⊢
  rw [List.getElem_mapIdx]
  exact ⟨_, List.getElem_mem _, _, rfl⟩

theorem owl_scores {P : Works (ServerProof.Query X) Cand} (plain : Plain P) {q : ServerProof.Query X} : ∀ p ∈ nightOwlPosts P q, p.score = some 0 := by
  intro p m
  unfold nightOwlPosts at m
  split at m
  · cases e : P.source nightOwl q with
    | none => rw [e] at m; cases m
    | some ps => rw [e] at m; exact plain.scores q ps e p m
  · cases m

/-- **The posts that are left are some of those that Night Owl gave, in its order.** -/
theorem selected_marks {P : Works (ServerProof.Query X) Cand} (plain : Plain P) {q : ServerProof.Query X} {c : Chron X} (ran : (chronOf P).Ran q c) :
    (c.selected.map mark).Sublist ((nightOwlPosts P q).map mark) := by
  obtain ⟨L, F, sched, dropped, h, t, outs, o, sorts, done⟩ := ran
  obtain ⟨lost, _, _, v, _⟩ := WiringProof.wired_finished o sorts q done
  have r : c.selected = _ := (congrArg (fun r : Delivery.Result _ _ => r.selected) (WiringProof.returned_eq v) : (WiringProof.returned c).selected = _)
  have fetched : Delivery.fetchAll [P.sourceOf nightOwl] q = nightOwlPosts P q := by
    unfold Delivery.fetchAll nightOwlPosts
    simp only [List.filter_cons, List.filter_nil, Works.sourceOf]
    split <;> simp
  have hyd : ∀ (ks : List Built), (∀ k ∈ ks, k ∈ reverseChron.hydrators ++ reverseChron.post) → ∀ hs : List (Delivery.Hydrator (ServerProof.Query X) Cand),
      (∀ h ∈ hs, ∃ k ∈ ks, ∃ on, h = { (P.hydrator k).comp.toDelivery with enable := on }) → ∀ cs, (Delivery.runHydrators hs q cs).map mark = cs.map mark := by
    intro ks sub hs of cs
    refine Delivery.runHydrators_keys mark hs q cs fun h m => ?_
    obtain ⟨k, mk, on, rfl⟩ := of h m
    exact plain.hydrators k (sub k mk)
  have zero := owl_scores plain (q := q)
  have keep : ∀ {cs : List Cand}, (cs.map mark).Sublist ((nightOwlPosts P q).map mark) → ∀ c ∈ cs, c.score = some 0 := by
    intro cs s c m
    obtain ⟨p, mp, e⟩ := List.mem_map.mp (s.subset (List.mem_map_of_mem m))
    exact (congrArg Prod.snd e).symm.trans (zero p mp)
  have filt : ∀ (ks : List Built), (∀ k ∈ ks, k ∈ reverseChron.filters ++ reverseChron.postFilters) → ∀ cs,
      (Delivery.runFilters (ks.map P.filterOf) q cs).1.Sublist cs := fun ks sub cs => filters_leave (fun f m => by
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
    exact plain.filters k (sub k mk)) q cs
  let start := Delivery.runHydrators (RunnerProof.disable lost (reverseChron.hydrators.map fun k => (P.hydrator k).comp.toDelivery)) q (nightOwlPosts P q)
  let kept := (Delivery.runFilters (reverseChron.filters.map P.filterOf) q start).1
  let chosen := (Delivery.select (P.selectorOf reverseChron.selector) q kept).1
  let after := Delivery.runHydrators (reverseChron.post.map fun k => (P.hydrator k).comp.toDelivery) q chosen
  have is : c.selected = (Delivery.runFilters (reverseChron.postFilters.map P.filterOf) q after).1.take 101 := by
    rw [r]
    show ((Delivery.runFilters _ q (Delivery.runHydrators _ q (Delivery.select _ q (Delivery.runScorers [] q (Delivery.runFilters _ q
      (Delivery.runHydrators _ q (Delivery.fetchAll [P.sourceOf nightOwl] q))).1)).1)).1).take 101 = _
    rw [fetched]; rfl
  have s1 : start.map mark = (nightOwlPosts P q).map mark := hyd reverseChron.hydrators (fun k m => List.mem_append_left _ m) _ (fun h m => by
    obtain ⟨g, mg, on, rfl⟩ := disable_mem m
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mg
    exact ⟨k, mk, on, rfl⟩) _
  have s2 : (kept.map mark).Sublist ((nightOwlPosts P q).map mark) := s1 ▸ (filt reverseChron.filters (fun k m => List.mem_append_left _ m) start).map mark
  have s3 : chosen = kept := by
    show (Delivery.select _ q kept).1 = kept
    unfold Delivery.select
    split
    · exact plain.selector q kept (keep s2)
    · rfl
  have s4 : after.map mark = kept.map mark := (hyd reverseChron.post (fun k m => List.mem_append_right _ m) _ (fun h m => by
    obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
    exact ⟨k, mk, _, rfl⟩) _).trans (by rw [s3])
  rw [is]
  exact ((((List.take_sublist _ _).trans (filt reverseChron.postFilters (fun k m => List.mem_append_right _ m) after)).map mark).trans (s4 ▸ .refl _)).trans s2

/-- **What follows for the page of the release.** IDs that Night Owl gave from high to low come back from high to low. The ID of the page is one that Night Owl gave. If it
gave nothing, because of an error or an empty answer, nothing comes back and the page is `FollowingPaginationMeta::default()`. All posts have the score 0. -/
theorem plain_page {P : Works (ServerProof.Query X) Cand} (plain : Plain P) {q : ServerProof.Query X} {c : Chron X} (ran : (chronOf P).Ran q c) :
    (c.selected.map (·.tweetId)).Sublist ((nightOwlPosts P q).map (·.tweetId)) ∧
    (((nightOwlPosts P q).map (·.tweetId)).Pairwise (· ≥ ·) → (c.selected.map (·.tweetId)).Pairwise (· ≥ ·)) ∧
    (∀ b, (pageOf c).bottomTweetId = some b → ∃ p ∈ nightOwlPosts P q, p.tweetId = b) ∧
    (∀ p ∈ c.selected, p.score = some 0) ∧
    (nightOwlPosts P q = [] → c.selected = [] ∧ pageOf c = {}) := by
  have s := selected_marks plain ran
  have ids : (c.selected.map (·.tweetId)).Sublist ((nightOwlPosts P q).map (·.tweetId)) := by
    have x := s.map Prod.fst
    rwa [List.map_map, List.map_map] at x
  refine ⟨ids, fun d => d.sublist ids, fun b e => ?_, fun p m => ?_, fun none => ?_⟩
  · obtain ⟨-, ⟨p, m, rfl⟩, -⟩ := (page_bottom c).1 b e
    exact List.mem_map.mp (ids.subset (List.mem_map_of_mem m))
  · obtain ⟨p', m', e⟩ := List.mem_map.mp (s.subset (List.mem_map_of_mem m))
    exact (congrArg Prod.snd e).symm.trans (owl_scores plain p' m')
  · rw [none] at ids
    have nothing : c.selected = [] := List.map_eq_nil_iff.mp (List.sublist_nil.mp ids)
    refine ⟨nothing, ?_⟩
    rw [(inner_page ran).2.2.2, none, nothing]
    rfl

/-- **A full page of which nothing is left.** It is truncated and has no ID. This needs no assumption about the components, only that they came back with nothing. -/
theorem emptied {P : Works (ServerProof.Query X) Cand} {q : ServerProof.Query X} {c : Chron X} (ran : (chronOf P).Ran q c) (full : (nightOwlPosts P q).length ≥ 101)
    (nothing : c.selected = []) : pageOf c = ⟨true, none⟩ := by
  rw [(inner_page ran).2.2.2, nothing, decide_eq_true full]
  rfl

/-! ## The cursors -/

/-- **The cursors after a page without posts**, in the model of `Entry.lean`. The page may be truncated or not: there is no gap cursor, and both cursors have the ID of the
cursor that came with the request, if that is above 0. -/
theorem emptied_cursors (client : Entry.Client) (now : Int) (t : Entry.TimelineInput) (feed : List Entry.FeedItem) (page : t.pagination.bottomTweetId = none)
    (empty : Entry.postIds (feed.map (·.item)) = []) :
    let l := Entry.timeline client now .chronological t feed
    ∃ a b, (l.entries.head?.bind (·.cursor)) = some ⟨a, Entry.positive (t.cursor.bind (·.id)), some .top, none⟩ ∧
      (l.entries.getLast?.bind (·.cursor)) = some ⟨b, Entry.positive (t.cursor.bind (·.id)), some .bottom, none⟩ := by
  intro l
  let items := feed.map (·.item)
  let init := Entry.initialSortIndex now t.cursor
  let body := Entry.place init (Entry.renderAll .chronological init t.nonce none items)
  let top := (body.head?.map (·.sortIndex + 1)).getD (init + 1)
  let bottom := (body.getLast?.map (·.sortIndex - 1)).getD init
  have no : ∀ c, Entry.emitsGap c items t.pagination = false := by
    intro c
    simp [Entry.emitsGap, items, empty]
  have entries : l.entries = Entry.topCursor .chronological top t.cursor items :: body ++ [Entry.bottomCursor .chronological bottom t.cursor t.pagination items] := rfl
  refine ⟨top + 10000, bottom - 2, ?_, ?_⟩
  · rw [entries]
    simp [Entry.topCursor, Entry.cursorEntry, items, empty]
  · rw [entries, List.getLast?_append]
    simp [Entry.bottomCursor, Entry.cursorEntry, no, page, items, empty]

/-- The cursor as `Delivery.askFor` reads it. -/
def cursorOf (c : Entry.Cursor) : Delivery.Cursor := ⟨c.initialSortIndex, c.id, c.cursorType.bind fun
  | .top => some .top | .bottom => some .bottom | .gap => some .gap | .other => none, c.gapBoundaryId⟩

/-- **What the client then asks for**, in the model of `Delivery.lean`. If the page came for a request without a cursor or with a bottom cursor, the next bottom request asks
Night Owl for the same page. If it came for a refresh from the post `i`, the bottom cursor asks for posts below `i`. Then it does not ask for the posts above `i` that this
page did not reach, and no gap cursor marks them. The top cursor still asks for posts above `i`. After a gap from `i` down to `g`, the bottom cursor asks for posts below `i`
without the end at `g`. -/
theorem emptied_asks (b : Int) : let next := fun (c : Option Entry.Cursor) => Delivery.askFor (some (cursorOf ⟨b, Entry.positive (c.bind (·.id)), some .bottom, none⟩))
    next none = Delivery.askFor none ∧
    (∀ c : Entry.Cursor, c.cursorType = some .bottom → next (some c) = Delivery.askFor (some (cursorOf c))) ∧
    (∀ (c : Entry.Cursor) (i : Int), c.cursorType = some .top → c.id = some i → 0 < i →
      Delivery.askFor (some (cursorOf c)) = some (.since i none) ∧ next (some c) = some (.before i)) ∧
    (∀ (c : Entry.Cursor) (i g : Int), c.cursorType = some .gap → c.id = some i → 0 < i → c.gapBoundaryId = some g → 0 < g →
      Delivery.askFor (some (cursorOf c)) = some (.since g (some i)) ∧ next (some c) = some (.before i)) := by
  have twice : ∀ o, Delivery.positive (Entry.positive o) = Delivery.positive o := by
    intro o
    cases o with
    | none => rfl
    | some i => simp [Delivery.positive, Entry.positive]
  refine ⟨rfl, fun c is => ?_, fun c i is id pos => ?_, fun c i g is id pos gap low => ?_⟩
  · simp only [Delivery.askFor, cursorOf, Option.bind_some, is, twice]
    cases Delivery.positive c.id <;> rfl
  · simp only [Delivery.askFor, cursorOf, Option.bind_some, is, twice, id, Delivery.positive_some pos]
    exact ⟨trivial, trivial⟩
  · simp only [Delivery.askFor, cursorOf, Option.bind_some, is, twice, id, gap, Delivery.positive_some pos, Delivery.positive_some low, Option.map_some]
    exact ⟨trivial, trivial⟩

end FollowingProof
