import NetworkProof.Parsed
import NetworkProof.Cache

/-!
From the sources that were on to the posts in the response.

`Path.lean` says which sources of Phoenix a flagged query leaves on. That is not yet a statement about the feed: For You has other
sources, and every later stage could add an item. Here both are named as assumptions (`Passes`), and then each `Item::Post` of the feed
is a post in the answer of `ThunderSource` or `CachedPostsSource`. For components with state, `shared_reached` speaks of the run of
Phoenix that gave the posts, and not of any run.
-/
namespace NetworkProof
open ServerProof HandlerProof WiringProof PathProof PathProof.Site
open ForYou
open RunnerProof (without)
open Delivery (fetchAll)

/-! ## No stage adds anything -/

section
universe u
variable {Q C K : Type}

/-- **No stage after the sources adds a candidate.** `is c k` says that `c` is the post `k`. A stage may drop, repeat, reorder and rewrite
candidates. What is a post afterwards was that post before. `Delivery.Pipeline.Keeps` asks for more: that no candidate is lost either. -/
structure NoNew (p : Delivery.Pipeline Q C) (is : C → K → Prop) : Prop where
  hydrators : ∀ h ∈ p.hydrators ++ p.postHydrators, ∀ q cs o, ∀ c ∈ h.apply q cs o, ∀ k, is c k → ∃ d ∈ cs, is d k
  scorers : ∀ s ∈ p.scorers, ∀ c r k, is (s.update c r) k → is c k
  filters : ∀ f ∈ p.filters ++ p.postFilters, ∀ q cs, ∀ c ∈ (f.run q cs).1, ∀ k, is c k → ∃ d ∈ cs, is d k
  selector : ∀ q cs, ∀ c ∈ (p.selector.run q cs).1, ∀ k, is c k → ∃ d ∈ cs, is d k
  finalize : ∀ q cs, ∀ c ∈ p.finalize q cs, ∀ k, is c k → ∃ d ∈ cs, is d k

/-- `fold_keeps` for steps of any size. A `Delivery.Hydrator` holds a type. -/
theorem fold_all {A : Type u} {S : Type} {f : S → A → S} {P : S → Prop} {l : List A} (step : ∀ x ∈ l, ∀ acc, P acc → P (f acc x)) {acc : S} (s : P acc) :
    P (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => exact s
  | cons x l ih => exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) (step x List.mem_cons_self acc s)

theorem updateAll_from {is : C → K → Prop} {upd : C → C → C} (h : ∀ c r k, is (upd c r) k → is c k) :
    ∀ (cs : List C) (rs : List (Option C)), ∀ c ∈ Delivery.updateAll upd cs rs, ∀ k, is c k → ∃ d ∈ cs, is d k
  | [], _, c, hc, _, _ => by cases hc
  | a :: cs, [], c, hc, _, i => ⟨c, hc, i⟩
  | a :: cs, r :: rs, c, hc, k, i => by
    rcases List.mem_cons.mp hc with rfl | hc
    · cases r with
      | none => exact ⟨a, List.mem_cons_self, i⟩
      | some r => exact ⟨a, List.mem_cons_self, h a r k i⟩
    · obtain ⟨d, hd, i⟩ := updateAll_from h cs rs c hc k i
      exact ⟨d, List.mem_cons_of_mem _ hd, i⟩

/-- **Every selected post was fetched.** -/
theorem NoNew.origin {p : Delivery.Pipeline Q C} {is : C → K → Prop} (n : NoNew p is) (q₀ : Q) {c : C} (hc : c ∈ (p.execute q₀).selected) {k : K}
    (i : is c k) : ∃ d ∈ fetchAll p.sources (p.query q₀), is d k := by
  let From (cs : List C) : Prop := ∀ c ∈ cs, ∀ k, is c k → ∃ d ∈ fetchAll p.sources (p.query q₀), is d k
  have pass {cs ds : List C} (x : ∀ c ∈ ds, ∀ k, is c k → ∃ d ∈ cs, is d k) (f : From cs) : From ds := fun c hc k i =>
    let ⟨d, hd, i⟩ := x c hc k i; f d hd k i
  have hyd (hs : List (Delivery.Hydrator Q C)) (sub : ∀ h ∈ hs, h ∈ p.hydrators ++ p.postHydrators) (q : Q) (cs : List C) (f : From cs) :
      From (Delivery.runHydrators hs q cs) :=
    fold_all (P := From) (f := fun acc (h : Delivery.Hydrator Q C) => h.apply q acc (h.fetch q cs))
      (fun h hh acc s => pass (n.hydrators h (sub h (List.mem_filter.mp hh).1) q acc _) s) f
  have fil (fs : List (Delivery.Filter Q C)) (sub : ∀ f ∈ fs, f ∈ p.filters ++ p.postFilters) (q : Q) (cs : List C) (f : From cs) :
      From (Delivery.runFilters fs q cs).1 :=
    fold_all (P := fun acc : List C × List C => From acc.1) (f := Delivery.filterStep q)
      (fun g hg acc s => pass (n.filters g (sub g (List.mem_filter.mp hg).1) q acc.1) s) f
  have start : From (fetchAll p.sources (p.query q₀)) := fun c hc _ i => ⟨c, hc, i⟩
  have a := fil p.filters (fun _ h => List.mem_append_left _ h) (p.query q₀) _ (hyd p.hydrators (fun _ h => List.mem_append_left _ h) (p.query q₀) _ start)
  have b : From (Delivery.runScorers p.scorers (p.query q₀) _) :=
    fold_all (P := From) (f := fun acc (s : Delivery.Scorer Q C) => s.step (p.query q₀) acc) (fun s hs _ x => pass (updateAll_from (n.scorers s (List.mem_filter.mp hs).1) _ _) x) a
  have e : From (Delivery.select p.selector (p.query q₀) (Delivery.runScorers p.scorers (p.query q₀)
      (Delivery.runFilters p.filters (p.query q₀) (Delivery.runHydrators p.hydrators (p.query q₀) (fetchAll p.sources (p.query q₀)))).1)).1 := by
    unfold Delivery.select
    split
    · exact pass (n.selector _ _) b
    · exact b
  have g := fil p.postFilters (fun _ h => List.mem_append_right _ h) (p.query q₀) _ (hyd p.postHydrators (fun _ h => List.mem_append_right _ h) (p.query q₀) _ e)
  exact pass (n.finalize _ _) (fun c hc => g c (List.mem_of_mem_take hc)) c hc k i

theorem without_noNew {p : Delivery.Pipeline Q C} {is : C → K → Prop} (n : NoNew p is) (lost : Nat → Bool) : NoNew (without p lost) is where
  hydrators x hx q cs o := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
      exact n.hydrators _ (List.mem_append_left _ (List.getElem_mem _)) q cs o
    · exact n.hydrators x (List.mem_append_right _ hx) q cs o
  scorers := n.scorers
  filters := n.filters
  selector := n.selector
  finalize := n.finalize

/-- `Keeps` is the stronger assumption. -/
theorem noNew_of_keeps {p : Delivery.Pipeline Q C} {key : C → K} (k : p.Keeps key) : NoNew p fun c x => key c = x := by
  have back {cs ds : List C} (e : ds.map key = cs.map key) : ∀ c ∈ ds, ∀ x, key c = x → ∃ d ∈ cs, key d = x := fun c hc _ i =>
    let ⟨d, hd, e⟩ := List.mem_map.mp (e ▸ List.mem_map_of_mem hc : key c ∈ cs.map key); ⟨d, hd, e.trans i⟩
  have perm {cs kept lost : List C} (e : ((kept ++ lost).map key).Perm (cs.map key)) : ∀ c ∈ kept, ∀ x, key c = x → ∃ d ∈ cs, key d = x := fun c hc _ i =>
    let ⟨d, hd, e⟩ := List.mem_map.mp (e.mem_iff.mp (List.mem_map_of_mem (List.mem_append_left _ hc))); ⟨d, hd, e.trans i⟩
  exact ⟨fun h hh q cs o => back (k.hydrators h hh q cs o), fun s hs c r x i => (k.scorers s hs c r).symm.trans i,
    fun f hf q cs => perm (k.filters f hf q cs), fun q cs => perm (k.selector q cs), fun q cs c hc x i => ⟨c, k.finalize q cs ▸ hc, i⟩⟩
end

/-! ## The posts of a flagged feed -/

variable {X : Type}

/-- The feed item `i` is an `Item::Post` with the ID `p`. Ads, the carousel, prompts, frames and `Item::PushToHome` are none. -/
def IsPost (i : FeedItem X) (p : Nat) : Prop := ∃ post, i.item = .post post ∧ post.tweetId = p

theorem mem_tweets {is : List (FeedItem X)} {p : Nat} (h : p ∈ ServerProof.tweets is) : ∃ i ∈ is, IsPost i p := by
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp h
  refine ⟨i, hi, ?_⟩
  cases x : i.item with
  | post post => rw [x] at e; exact ⟨post, x, Option.some.inj e⟩
  | _ => rw [x] at e; cases e

/-- **What is assumed of the stages after the sources.** `id` is the post ID of a candidate of Phoenix. -/
structure Passes (s : Site X) (id : X → Nat) : Prop where
  /-- No hydrator, filter, scorer or selector of Phoenix adds a post. -/
  inner : ∀ h, NoNew ((s.inner h).pipeline phoenix) fun x p => id x = p
  /-- Here we assume that `candidates_to_scored_posts` in `home-mixer/scored_posts_server.rs` takes every output post ID from its input candidates. -/
  rows : ∀ w cs, ∀ x ∈ s.servers.posts w cs, ∃ c ∈ cs, id c = (s.post x).tweetId
  /-- Of the sources of For You only `ScoredPostsSource` gives an `Item::Post`. checks/NetworkFlag.py reads this off their texts. -/
  own : ∀ h, ∀ k ∈ forYou.sources.tail, ∀ q cs, (s.outer h).source k q = some cs → ∀ i ∈ cs, ∀ p, ¬ IsPost i p
  /-- No stage of For You adds an `Item::Post`. -/
  outer : ∀ h, NoNew ((s.outer h).pipeline forYou) IsPost

variable {s : Site X}

/-- **Every `Item::Post` in a flagged feed** is a post in the answer that `ThunderSource` or `CachedPostsSource` gave when Phoenix ran for this request.
It speaks of `Item::Post` only, and does not say who wrote the post. -/
theorem feed_origin (d : s.Sound) (t : Faithful s) {id : X → Nat} (a : Passes s id) {q : Query X} {h u : History X Built} {f : Feed X}
    (on : q.inNetworkOnly = true) (feed : ForYouPath.Delivers s q h u f) {p : Nat} (hp : p ∈ ServerProof.tweets f.items) :
    ∃ m, Ran s m (later s h q) ∧ (∃ v, m.start = h ++ v) ∧
      ∃ k, (k = thunder ∨ k = cachedPosts) ∧ ∃ cs, (within s h m q).source k (deep s h m q) = some cs ∧ ∃ c ∈ cs, id c = p := by
  rcases feed with ⟨-, rfl, -⟩ | ⟨-, m, happened, _, _, _, -, b⟩
  · cases hp
  rw [ServerProof.blended_tweets b] at hp
  obtain ⟨i, hi, post⟩ := mem_tweets hp
  have n : NoNew (whole s h m q) IsPost := ⟨(a.outer h).hydrators, (a.outer h).scorers, (a.outer h).filters, (a.outer h).selector, (a.outer h).finalize⟩
  obtain ⟨i, hi, post⟩ := n.origin q hi post
  obtain ⟨src, hs, hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨hs, runs⟩ := List.mem_filter.mp hs
  rcases List.mem_cons.mp hs with rfl | hs
  · -- `ScoredPostsSource`.
    have runs : (s.outer h).on scoredPosts (later s h q) = true := runs
    change i ∈ (PathProof.Site.within s m (later s h q)).feed m.lost (later s h q) at hi
    by_cases user : (later s h q).userId ∈ Entry.testUsers
    · simp [Inner.feed, PathProof.Site.within, user] at hi
    · simp only [Inner.feed, PathProof.Site.within, user, decide_false, Bool.false_eq_true, ite_false] at hi
      have ads : s.ads.only (later s h q) = false := by rw [switched d] at runs; simpa using runs
      refine ⟨m, happened.2 ads user, happened.1, ?_⟩
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        obtain ⟨_, e, rfl⟩ := post
        injection e with e
        subst e
        obtain ⟨c, hc, same⟩ := a.rows _ _ x hx
        obtain ⟨c', hc', same'⟩ := (without_noNew (a.inner _) m.lost).origin (later s h q) (k := id c) hc rfl
        obtain ⟨k, which, cs, e, hc'⟩ := flag_origin (W := within s h m q) (t.reads _) ((deep_same t h m q).flag.trans on) hc'
        exact ⟨k, which, cs, e, c', hc', same'.trans same⟩
      · obtain ⟨vs, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hi)
        obtain ⟨_, e, -⟩ := post
        cases e
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    cases e : (s.outer h).source k (later s h q) with
    | none => rw [show ((s.outer h).sourceOf k).run ((whole s h m q).query q) = none from e] at hi; cases hi
    | some cs =>
      rw [show ((s.outer h).sourceOf k).run ((whole s h m q).query q) = some cs from e] at hi
      exact absurd post (a.own h k hk _ cs e i hi p)

/-! ## The run that gave the posts, for components with state -/

/-- **`shared_carried` is about something.** Take the feed that a request got for the flagged query `q`. For everyone but the test users For You ran. Unless the
feed is an ads-only one, its sources answered, and the first answer holds what one run of Phoenix selected, on the query that For You had made of `q`. In
that run the sources that were asked are `ThunderSource` or `CachedPostsSource`. -/
theorem shared_reached {s : Live X} (t : FaithfulLive s) {q : Query X} {h u : History X Built} {f : Feed X} (on : q.inNetworkOnly = true)
    (feed : s.Delivers q h u f) : (q.userId ∈ Entry.testUsers ∧ f = ⟨[], none⟩) ∨
    ∃ v r, s.ForYouDid h q v r ∧ r.query.inNetworkOnly = true ∧ ServerProof.tweets f.items = ServerProof.tweets r.selected ∧
      (s.ads.only r.query = true ∨ ∃ items rest h' v' r',
        Within [] v ((s.outerRun h).fetches.join ((forYou.sources.filter ((s.outer h).on · r.query)).map (StageProof.sourceCall r.query))) (some items :: rest) ∧
        s.PhoenixDid h' r.query v' r' ∧ items = s.items (s.cells h' r.query v') (returned r') ∧ r'.query.inNetworkOnly = true ∧
        ∃ asked rs, asked = phoenix.sources.filter ((s.inner h').on · r'.query) ∧
          Within [] v' ((s.innerRun h').fetches.join (asked.map (StageProof.sourceCall r'.query))) rs ∧ ∀ k ∈ asked, k = thunder ∨ k = cachedPosts) := by
  rcases feed with ⟨user, e, -⟩ | ⟨user, v, r, _, did, -, b⟩
  · exact .inl ⟨user, e⟩
  obtain ⟨same, rs, joined⟩ := did_same (t.outer h) (by decide +kernel) did.1
  refine .inr ⟨v, r, did, same.flag.trans on, ServerProof.blended_tweets b, ?_⟩
  cases ads : s.ads.only r.query with
  | true => exact .inl rfl
  | false =>
    obtain ⟨items, rest, rfl, fetched⟩ := did.2 _ _ joined ads
    rcases fetched with ⟨user', -⟩ | ⟨-, w, v', r', ran, e⟩
    · exact absurd ((show r.query.userId = q.userId from congrArg KeyOf.user same.key) ▸ user') user
    · obtain ⟨same', asked, rs', ea, joined', closed⟩ := phoenix_did t ran
      exact .inr ⟨items, rest, _, v', r', joined, ran, e, same'.flag.trans (same.flag.trans on), asked, rs', ea, joined', closed (same.flag.trans on)⟩

end NetworkProof
