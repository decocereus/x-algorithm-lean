import PhoenixWitnessProof.Script

/-!
A Phoenix that replays a run on full posts has that run behind it.

`Replays c p` is about single calls of the components of `c` on one request. They do not look at earlier calls, they are on when the parsed `enable` says so, and `walk` holds. `replayed` concludes `Behind` for
the server that plays `p`, at every moment and for every query. The relation is stronger than `Behind` asks. At each stage the live posts are the notes of the full ones, one by one: id, author, repost, reply,
score, network and ancestors.
-/
namespace PhoenixWitnessProof
open StageProof RunnerProof
open StageRunner (Returns Ensures)
open WiringProof (Built phoenix works_obeyed_gives returns_reading gives_reading)
open LateSelectionProof.Examples (V)
open OuterComposition.Example (U Z Case)
open SharedTimeline (askedIn)
open ServerProof (Query)
open PhoenixToFeedProof
open PhoenixToFeedProof.Example (pair sim_known)

/-- **What is asked of the full side**, on the one request `c.q₀`. Nothing here is about the live side but `p`, which `walk` compares with what the calls of `c` left. -/
structure Replays (c : FullSide) (p : Script) : Prop where
  sound : c.Sound
  /-- The query hydrators leave the query as it is. -/
  first : Returns (c.crew.ask Team.query c.q₀) c.q₀
  second : Returns (c.crew.ask Team.dependent c.q₀) c.q₀
  /-- Each component is on when the parsed `enable` is, for a request without cached posts whose other answers are `false` or the default. -/
  sourceOn : ∀ k ∈ phoenix.sources, Returns (c.G.sourceOn k c.q₀) (isOn k)
  filterOn : ∀ k ∈ phoenix.filters ++ phoenix.postFilters, Returns (c.parts.filterOn k c.q₀) (isOn k)
  scorerOn : ∀ k ∈ phoenix.scorers, Returns (c.parts.scorerOn k c.q₀) (isOn k)
  selectorOn : Returns (c.parts.selectorOn phoenix.selector c.q₀) true
  /-- No call looks at earlier calls. -/
  join : ∀ vs, Steady (c.G.join vs)
  hydrate : ∀ cs, Steady (c.crew.hydrate c.q₀ cs)
  hydratePost : ∀ cs, Steady (c.crew.hydratePost c.q₀ cs)
  filterRun : ∀ k cs stage, Steady (c.parts.filterRun k c.q₀ cs stage)
  scorerRun : ∀ k cs, Steady (c.parts.scorerRun k c.q₀ cs)
  scorerApply : ∀ k cs rs, Steady (c.parts.scorerApply k cs rs)
  selectorRun : ∀ cs, Steady (c.parts.selectorRun phoenix.selector c.q₀ cs)
  telemetry : ∀ e, Returns (c.parts.telemetry e) ()
  spawn : ∀ v, Returns (c.parts.spawn v) ()
  walks : walk c p = true

/-- **What stands for what.** The live posts are the notes of the full ones, and the rest of the calls on the full ones goes as `p` says. -/
def stands (c : FullSide) (p : Script) : FullToLive Float OuterComposition.Example.Thing where
  moments := Moments.any
  start q' _ := q' = c.q₀
  asked q' q := q' = c.q₀ ∧ (askedIn q).cached = false
  query q' q := q' = c.q₀ ∧ (askedIn q).cached = false
  fetched cs' cs := fetchWalk c p cs' = true ∧ cs.map noteOf = p.arrived
  filtering left cs' cs := filterWalk c p left cs' = true ∧ cs.map noteOf = cs'.map look
  scoring left cs' cs := scoreWalk c p left cs' = true ∧ cs.map noteOf = cs'.map look
  picked cs' cs := postWalk c p cs' = true ∧ cs.map noteOf = cs'.map look
  late left cs' cs := lateWalk c p left cs' = true ∧ cs.map noteOf = cs'.map look

/-- The live component picks the posts that stand for those that the full one left. -/
theorem picked_same {want : List Note} {cs' next : List V} {cs : List Z} (a : chosenAs want cs' next = true) (s : cs.map noteOf = cs'.map look) : (pick want cs).map noteOf = next.map look := by
  obtain ⟨e, all⟩ := chosen_ok a
  exact (pick_notes fun n m => by rw [s]; exact all n m).trans e

/-- At the end the ids agree. -/
theorem ids_agree {c : FullSide} {p : Script} (as' : List V) (as : List Z) (l : (stands c p).late [] as' as) : as'.map tweetOf = as.map fun x => some (U.reads.candidate x).tweetId := by
  obtain ⟨w, s⟩ : lateWalk c p [] as' = true ∧ as.map noteOf = as'.map look := l
  have w : (as'.all fun v => decide (tweetOf v = some (look v).id)) = true := w
  have a : as'.map tweetOf = (as'.map look).map fun n => some n.id := by
    rw [List.map_map]
    exact List.map_congr_left fun v m => of_decide_eq_true (List.all_eq_true.mp w v m)
  have b : (as.map fun x => some (U.reads.candidate x).tweetId) = (as.map noteOf).map fun n => some n.id := by
    rw [List.map_map]
    rfl
  rw [a, b, s]

section
variable {c : FullSide} {p : Script} (f : Replays c p)
include f

theorem filter_returns {k : Built} {stage : String} {cs next : List V} (e : filterCall c k stage cs = some next) :
    ∃ r : List V × List V, r.1 = next ∧ Returns (c.parts.filterRun k c.q₀ cs stage) r := by
  obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.mp e
  exact ⟨r, b, (f.filterRun k cs stage).returns a⟩

theorem selector_returns {cs next : List V} (e : selectorCall c cs = some next) : ∃ r : List V × List V, r.1 = next ∧ Returns (c.parts.selectorRun phoenix.selector c.q₀ cs) r := by
  obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.mp e
  exact ⟨r, b, (f.selectorRun cs).returns a⟩

theorem scorer_returns {k : Built} {cs next : List V} (e : scorerCall c k cs = some next) : Returns (Leaves.scoreStep c.parts c.q₀ cs k) next := by
  obtain ⟨rs, a, b⟩ := Option.bind_eq_some_iff.mp e
  exact returns_reading.bind (returns_reading.call _ ((f.scorerRun k cs).returns a)) (returns_reading.call _ ((f.scorerApply k cs rs).returns b))

/-- One scorer. The full side has the text of `score` and `update_all`, and the live side writes the scores of the script. -/
theorem scorer_step (o : Case) (k : Built) (left : List Built) (q : Query Z) {cs' : List V} {cs : List Z} (w : scoreWalk c p (k :: left) cs' = true) (s : cs.map noteOf = cs'.map look) :
    Sim Moments.any ((stands c p).scoring left) (Leaves.scoreStep c.parts c.q₀ cs' k) (Leaves.scoreStep (player o p).leaves q cs k) := by
  obtain ⟨next, e, w⟩ := onward_ok (show onward (scorerCall c k cs') (fun next => scoredAs (p.turn k) cs' next && scoreWalk c p left next) = true from w)
  obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
  obtain ⟨len, wrote⟩ := scored_ok a
  have y : Gives (Leaves.scoreStep (player o p).leaves q cs k) (Delivery.updateAll rescore cs (Delivery.checkedLen ((p.turn k).map fun n => some n.post) cs.length)) :=
    gives_reading.bind (gives_reading.call _ ((works_obeyed_gives (player o p) false).scorerRun k q cs)) (gives_reading.call _ ((works_obeyed_gives (player o p) false).scorerApply k cs _))
  have same : cs.length = cs'.length := by
    have x := congrArg List.length s
    rwa [List.length_map, List.length_map] at x
  have fits : Delivery.checkedLen ((p.turn k).map fun n => some n.post) cs.length = (p.turn k).map fun n => some n.post := by
    unfold Delivery.checkedLen
    exact ite_eq_left (by rw [List.length_map, len, same])
  refine sim_known (scorer_returns f e) fun h b t x => ?_
  have x : b = Delivery.updateAll rescore cs (Delivery.checkedLen ((p.turn k).map fun n => some n.post) cs.length) := y h b t x
  rw [fits] at x
  refine ⟨w, ?_⟩
  rw [x, rescored, s]
  exact wrote

/-- **Each component of the live Phoenix, and the text on full posts.** -/
theorem alike (o : Case) : Matches (stands c p) phoenix (player o p).on c.parts (player o p).leaves c.G (pair.fetches (player o p)) c.crew (liveCrew o p) where
  first q' q e := by
    have e : q' = c.q₀ := e
    subst e
    refine sim_known f.first fun h b t x => ?_
    exact ⟨rfl, live_ask o p (list := Team.query) phoenix.query (fun _ => rfl) q (first_ready o p q) h b t x⟩
  second q' q e := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    refine sim_known f.second fun h b t x => ?_
    exact ⟨rfl, live_ask o p (list := Team.dependent) phoenix.dependent (fun _ => rfl) q (.inl fresh) h b t x⟩
  hydrate q' q cs' cs e r := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : fetchWalk c p cs' = true ∧ cs.map noteOf = p.arrived := r
    obtain ⟨next, x, w⟩ := onward_ok (show onward (hydrateCall c cs') (fun next => decide (next.map look = p.arrived) && filterWalk c p filtersOn next) = true from w)
    obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
    refine sim_known ((f.hydrate cs').returns x) fun h b t y => ?_
    show filterWalk c p (phoenix.filters.filter fun k => (player o p).on k q) next = true ∧ b.map noteOf = next.map look
    rw [on_list o p fresh]
    exact ⟨w, (live_hydrate o p q cs h b t y).trans (s.trans (of_decide_eq_true a).symm)⟩
  hydratePost q' q cs' cs e r := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : postWalk c p cs' = true ∧ cs.map noteOf = cs'.map look := r
    obtain ⟨next, x, w⟩ := onward_ok (show onward (postCall c cs') (fun next => unchanged cs' next && lateWalk c p lateOn next) = true from w)
    obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
    have a : next.map look = cs'.map look := of_decide_eq_true a
    refine sim_known ((f.hydratePost cs').returns x) fun h b t y => ?_
    show lateWalk c p (phoenix.postFilters.filter fun k => (player o p).on k q) next = true ∧ b.map noteOf = next.map look
    rw [on_list o p fresh]
    exact ⟨w, (live_post o p q cs h b t y).trans (s.trans a.symm)⟩
  sourceOn k m q' q e := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    exact sim_known (f.sourceOn k m) (Ensures.pure (on_is o p fresh k).symm)
  join q' q e := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    show Sim Moments.any _ (c.G.join ((phoenix.sources.filter fun k => (player o p).on k q).map (sourceCall c.q₀)))
      ((pair.fetches (player o p)).join ((phoenix.sources.filter fun k => (player o p).on k q).map (sourceCall q)))
    rw [on_list o p fresh]
    obtain ⟨posts, x, w⟩ := onward_ok f.walks
    obtain ⟨rs, x, eq⟩ := Option.map_eq_some_iff.mp x
    have eq : rs.flatMap (·.getD []) = posts := eq
    refine sim_known ((f.join _).returns x) fun h b t y => ?_
    show fetchWalk c p (rs.flatMap (·.getD [])) = true ∧ (b.flatMap (·.getD [])).map noteOf = p.arrived
    exact ⟨by rw [eq]; exact w, (live_join o p q _ h b t y).trans (only_popular _ one_popular _)⟩
  filterOn k m q' q e := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    exact sim_known (f.filterOn k m) (Ensures.pure (on_is o p fresh k).symm)
  filter k _ left q' q cs' cs _ e r := by
    obtain ⟨e, -⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : filterWalk c p (k :: left) cs' = true ∧ cs.map noteOf = cs'.map look := r
    obtain ⟨next, x, w⟩ := onward_ok (show onward (filterCall c k early cs') (fun next => chosenAs (p.turn k) cs' next && filterWalk c p left next) = true from w)
    obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
    obtain ⟨r, rfl, back⟩ := filter_returns f x
    refine sim_known back (Ensures.pure ?_)
    exact ⟨w, picked_same a s⟩
  filtered q' q cs' cs e r := by
    obtain ⟨-, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    show scoreWalk c p (phoenix.scorers.filter fun k => (player o p).on k q) cs' = true ∧ cs.map noteOf = cs'.map look
    rw [on_list o p fresh]
    exact r
  scorerOn k m q' q e := by
    obtain ⟨e, fresh⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    exact sim_known (f.scorerOn k m) (Ensures.pure (on_is o p fresh k).symm)
  scorer k _ left q' q cs' cs _ e r := by
    obtain ⟨e, -⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : scoreWalk c p (k :: left) cs' = true ∧ cs.map noteOf = cs'.map look := r
    exact scorer_step f o k left q w s
  selectorOn q' q e := by
    obtain ⟨e, -⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    exact sim_known f.selectorOn (Ensures.pure ⟨rfl, PhoenixToFeedProof.Example.selector_on o q⟩)
  selector q' q cs' cs e r := by
    obtain ⟨e, -⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : scoreWalk c p [] cs' = true ∧ cs.map noteOf = cs'.map look := r
    obtain ⟨next, x, w⟩ := onward_ok (show onward (selectorCall c cs') (fun next => chosenAs (p.turn phoenix.selector) cs' next && postWalk c p next) = true from w)
    obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
    obtain ⟨r, rfl, back⟩ := selector_returns f x
    refine sim_known back (Ensures.pure ?_)
    exact ⟨w, picked_same a s⟩
  lateFilter k _ left q' q cs' cs _ e r := by
    obtain ⟨e, -⟩ : q' = c.q₀ ∧ (askedIn q).cached = false := e
    subst e
    obtain ⟨w, s⟩ : lateWalk c p (k :: left) cs' = true ∧ cs.map noteOf = cs'.map look := r
    obtain ⟨next, x, w⟩ := onward_ok (show onward (filterCall c k afterwards cs') (fun next => chosenAs (p.turn k) cs' next && lateWalk c p left next) = true from w)
    obtain ⟨a, w⟩ := (Bool.and_eq_true _ _).mp w
    obtain ⟨r, rfl, back⟩ := filter_returns f x
    refine sim_known back (Ensures.pure ?_)
    exact ⟨w, picked_same a s⟩
  telemetry e' _ _ := sim_known (f.telemetry e') fun _ _ _ _ => trivial
  spawn v' _ := sim_known (f.spawn v') fun _ _ _ _ => trivial

/-- **Behind the Phoenix that plays `p` stand the components of `c`**, at every moment and for every query. -/
theorem replayed (o : Case) (h : ServerProof.History Z Built) (q : Query Z) : Behind U (server o p) h q c (stands c p) where
  sound := f.sound
  parts := alike f o
  start := rfl
  moment := trivial
  ids := ids_agree
end
end PhoenixWitnessProof
