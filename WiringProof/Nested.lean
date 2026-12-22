import WiringProof.Deliver
import WiringProof.Published

/-!
A pipeline inside a source of another one.

`ScoredPostsSource` of For You and of Ranked Following runs Phoenix, and `ReverseChronPostsSource` of Following runs
the reverse chronological pipeline. Each clones the outer query after both query stages, runs the inner pipeline on
it and turns the response into feed items. The turning is an input here (`items`), and so is the test for test users
in `ScoredPostsServer::run_pipeline` (`skip`).

`nested` says that any request that comes back has the response of one model, `nest`: the outer components in
their order, with the inner components in theirs at the first source.
-/
namespace WiringProof
open StageProof StageRunner RunnerProof RunnerComposition
open HydrationProof (Sched)
variable {Q C D : Type}

/-- What a caller of the pipeline gets to see: `PipelineResult` has no candidates that were not selected. -/
def returned (r : Delivery.Result Q C) : Delivery.Result Q C := { r with nonSelected := [] }

theorem returned_eq {K : Type} {r s : Delivery.Result Q C} (e : (ResponseV r : Val Q C K) = ResponseV s) : returned r = returned s := by
  cases r; cases s
  simp only [ResponseV] at e
  simp_all [returned]

/-- What the first source of an outer pipeline knows of the inner one. -/
structure Inner (Q C D : Type) where
  works : Works Q C
  wiring : Wiring
  /-- The source gives nothing, without a run. -/
  skip : Q → Bool
  /-- The feed items for the query that the source cloned and the response. The query is an argument since the run
  leaves things behind in its `OnceLock` cells that are not in the response, such as the video carousel. -/
  items : Q → Delivery.Result Q C → List D

/-- `r` is the response of some run of the text with the components of the inner pipeline. Any of them may have
panicked or been cancelled, if the run still came back. -/
def Inner.Ran (I : Inner Q C D) (q : Q) (r : Delivery.Result Q C) : Prop :=
  ∃ (L : Leaves Q C Built) (F : Fetches Q C Built) (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool)
    (h t : Trace Q C Built) (outs : List (Val Q C Built)),
    Obeys Gives I.works L F ∧ (I.works.crew I.wiring sched dropped).Sorts ∧
    run (composed (I.wiring.leaves I.works.flag L) (I.wiring.fetches F) (I.works.crew I.wiring sched dropped))
      Src.executeStages [.self, .query q] h = .ok (ResponseV r, outs) t

/-- What the source answers on `q`, if it answers. -/
def Inner.Answers (I : Inner Q C D) (q : Q) (a : Option (List D)) : Prop :=
  (I.skip q = true ∧ a = some []) ∨ (I.skip q = false ∧ ∃ r, I.Ran q r ∧ a = some (I.items q (returned r)))

/-- The items of the inner pipeline without the hydrators whose tasks were cancelled. -/
def Inner.feed (I : Inner Q C D) (lost : Nat → Bool) (q : Q) : List D :=
  if I.skip q then [] else I.items q (returned ((without (I.works.pipeline I.wiring) lost).execute q))

/-- **The model of both pipelines**: `outer` with the inner pipeline as the source `k`, before the other sources. -/
def nest (O : Works Q D) (outer : Wiring) (k : Built) (rest : List Built) (I : Inner Q C D) (lost : Nat → Bool) :
    Delivery.Pipeline Q D :=
  { O.pipeline outer with
    sources := { enable := O.on k, run := fun q => some (I.feed lost q) } :: rest.map O.sourceOf }

theorem Inner.answer (I : Inner Q C D) {q : Q} {a : Option (List D)} (x : I.Answers q a) : ∃ lost, a = some (I.feed lost q) := by
  rcases x with ⟨s, e⟩ | ⟨s, r, ⟨L, F, sched, dropped, h, t, outs, o, sorts, done⟩, e⟩
  · exact ⟨fun _ => false, by rw [e, Inner.feed, s]; rfl⟩
  · obtain ⟨lost, _, _, v, _⟩ := wired_finished o sorts q done
    exact ⟨lost, by rw [e, returned_eq v, Inner.feed, s]; rfl⟩

/-- A pipeline sees a source only through its answer to the query after both query stages. -/
theorem execute_sources (p : Delivery.Pipeline Q D) (ss : List (Delivery.Source Q D)) (q : Q)
    (e : Delivery.fetchAll p.sources (p.query q) = Delivery.fetchAll ss (p.query q)) :
    p.execute q = { p with sources := ss }.execute q := by
  have e' : Delivery.fetchAll p.sources (Delivery.hydrateQuery p.dependentQueryHydrators (Delivery.hydrateQuery p.queryHydrators q)) =
    Delivery.fetchAll ss (Delivery.hydrateQuery p.dependentQueryHydrators (Delivery.hydrateQuery p.queryHydrators q)) := e
  unfold Delivery.Pipeline.execute
  simp only [e']

theorem nest_execute {O : Works Q D} {outer : Wiring} {k : Built} {rest : List Built} {I : Inner Q C D} {lost : Nat → Bool}
    (src : outer.sources = k :: rest) (q : Q)
    (a : O.on k ((O.pipeline outer).query q) = true → O.source k ((O.pipeline outer).query q) = some (I.feed lost ((O.pipeline outer).query q))) :
    (O.pipeline outer).execute q = (nest O outer k rest I lost).execute q := by
  refine execute_sources (O.pipeline outer) _ q ?_
  show Delivery.fetchAll (outer.sources.map O.sourceOf) _ = _
  rw [src]
  unfold Delivery.fetchAll
  simp only [List.map_cons, List.filter_cons, Works.sourceOf]
  split
  · next on => simp only [List.flatMap_cons, a on]
  · rfl

/-- A pipeline without hydrators cannot lose one. -/
theorem without_plain {outer : Wiring} (plain : outer.hydrators = []) (O : Works Q D) (gone : Nat → Bool) :
    without (O.pipeline outer) gone = O.pipeline outer := by
  have n : (O.pipeline outer).hydrators = [] := by show outer.hydrators.map _ = []; rw [plain]; rfl
  show { O.pipeline outer with hydrators := disable gone (O.pipeline outer).hydrators } = _
  rw [n]; show { O.pipeline outer with hydrators := [] } = _; rw [← n]

/-- **One response for two pipelines.** The outer run is any run of the text that comes back, with the components of
`outer`. Its first source, if it is on, answered with a run of the text with the components of the inner pipeline, on
the query after both outer query stages. Then the outer response is that of `nest`. `lost` are inner hydrators whose
tasks were cancelled. The outer pipeline spawns none. -/
theorem nested {O : Works Q D} {outer : Wiring} {k : Built} {rest : List Built} (I : Inner Q C D)
    (src : outer.sources = k :: rest) (plain : outer.hydrators = [])
    {L : Leaves Q D Built} {F : Fetches Q D Built} {sched : Trace Q D Built → Sched Q D} {dropped : Trace Q D Built → Bool}
    (o : Obeys Gives O L F) (sorts : (O.crew outer sched dropped).Sorts) (q : Q)
    (answered : O.on k ((O.pipeline outer).query q) = true →
      I.Answers ((O.pipeline outer).query q) (O.source k ((O.pipeline outer).query q)))
    {h t : Trace Q D Built} {v : Val Q D Built} {outs : List (Val Q D Built)}
    (done : run (composed (outer.leaves O.flag L) (outer.fetches F) (O.crew outer sched dropped)) Src.executeStages
      [.self, .query q] h = .ok (v, outs) t) :
    ∃ lost, v = ResponseV ((nest O outer k rest I lost).execute q) ∧
      ∃ before inner, t = before ++ dispatched ((nest O outer k rest I lost).execute q) :: inner := by
  obtain ⟨gone, _, _, hv, before, inner, ht⟩ := wired_finished o sorts q done
  rw [without_plain plain] at hv ht
  have ⟨lost, e⟩ : ∃ lost, (O.pipeline outer).execute q = (nest O outer k rest I lost).execute q := by
    cases on : O.on k ((O.pipeline outer).query q) with
    | false => exact ⟨fun _ => false, nest_execute src q fun x => by rw [on] at x; cases x⟩
    | true =>
      obtain ⟨lost, a⟩ := I.answer (answered on)
      exact ⟨lost, nest_execute src q fun _ => a⟩
  exact ⟨lost, e ▸ hv, before, inner, e ▸ ht⟩

/-! ## Both can run -/

theorem works_obeyed_gives (W : Works Q C) (reversed : Bool) : Obeys Gives W W.leaves (W.fetches reversed) :=
  let o := works_obeyed W reversed
  ⟨fun k q => (o.filterOn k q).gives, fun k q cs t => (o.filterRun k q cs t).gives, fun k q => (o.scorerOn k q).gives,
    fun k q cs => (o.scorerRun k q cs).gives, fun k cs rs => (o.scorerApply k cs rs).gives, fun k q => (o.selectorOn k q).gives,
    fun k q cs => (o.selectorRun k q cs).gives, fun k q => (o.sourceOn k q).gives, fun ks q => (o.join ks q).gives,
    fun e => (o.telemetry e).gives⟩

/-- `O` with the inner pipeline in the source `k`. -/
def Works.holding (O : Works Q D) (k : Built) (I : Inner Q C D) : Works Q D :=
  { O with source := fun j q => if j = k then some (I.feed (fun _ => false) q) else O.source j q }

/-- For all outer and inner components without a panic there are runs as `nested` asks for, and they come back. So
`nested` is about something. -/
theorem nested_runs (O : Works Q D) (outer : Wiring) (k : Built) (rest : List Built) (I : Inner Q C D)
    (src : outer.sources = k :: rest) (new : k ∉ rest) (co : Calm O outer) (ci : Calm I.works I.wiring) (reversed : Bool) (q : Q)
    (h : Trace Q D Built) :
    let O' := O.holding k I
    (∀ q, I.Answers q (O'.source k q)) ∧
    ∃ before, run (composed (outer.leaves O'.flag O'.leaves) (outer.fetches (O'.fetches reversed))
        (O'.crew outer (fun _ => { pick := fun _ => 0 }) fun _ => false)) Src.executeStages [.self, .query q] h =
      .ok (ResponseV ((nest O outer k rest I fun _ => false).execute q), [])
        (before ++ [⟨.unit, "tokio::spawn", [taskOf outer.effects ((nest O outer k rest I fun _ => false).execute q)]⟩]) := by
  intro O'
  have hk : ∀ q, O'.source k q = some (I.feed (fun _ => false) q) := fun q => ite_eq_left rfl
  refine ⟨fun q => ?_, ?_⟩
  · rw [hk]
    cases s : I.skip q with
    | true => exact .inl ⟨s, by rw [Inner.feed, s]; rfl⟩
    | false =>
      obtain ⟨before, r⟩ := wired_runs I.works I.wiring ci reversed (fun _ _ => 0) q []
      refine .inr ⟨s, (I.works.pipeline I.wiring).execute q, ⟨_, _, _, _, _, _, _, ?_, ?_, r⟩, ?_⟩
      · exact works_obeyed_gives I.works reversed
      · exact fun _ => Hydration.calmSched_sorts
      · rw [Inner.feed, s, without_none]; rfl
  · obtain ⟨before, r⟩ := wired_runs O' outer ⟨co.query, co.hydrators⟩ reversed (fun _ _ => 0) q h
    have e : (O'.pipeline outer).execute q = (nest O outer k rest I fun _ => false).execute q := by
      rw [nest_execute (O := O') (I := I) (lost := fun _ => false) src q fun _ => hk _]
      have : rest.map O'.sourceOf = rest.map O.sourceOf := List.map_congr_left fun j m => by
        have ne : j ≠ k := fun e => new (e ▸ m)
        simp only [Works.sourceOf, O', Works.holding, ite_eq_right ne]
      unfold nest; rw [this]; rfl
    exact ⟨before, e ▸ r⟩

/-! ## The three published nestings -/

/-- The source that runs the inner pipeline: how the constructor makes it. -/
def scoredPosts : Built := .made "ScoredPostsSource" "{}" (.cons (.named "scored_posts_server"
  (.arg "scored_posts_server" (.ty "Arc" (.cons (.ty "ScoredPostsServer" .nil) .nil)))) .nil)
def reversePosts : Built := .made "ReverseChronPostsSource" "new" (.cons (.arg "reverse_chron_pipeline"
  (.ty "Arc" (.cons (.ty "ReverseChronPostsPipeline" .nil) .nil))) .nil)

/-- Each of the three outer pipelines has the source first and hands it the server or pipeline that the constructor
was given. No other source has this type. None of the three has hydrators, so `nested` and `nested_runs` apply. -/
theorem first_sources : [(forYou, scoredPosts), (rankedFollowing, scoredPosts), (following, reversePosts)].all (fun (w, k) =>
    w.sources == k :: w.sources.tail && !(w.sources.tail.map (·.type)).contains k.type && w.hydrators == []) = true := by
  decide +kernel

/-- **For You over Phoenix.** `P.skip` is the test for test users. The source has the
condition of its text (`scored_posts_text`). -/
theorem for_you_over_phoenix (O : Works Q D) (P : Works Q C) (skip : Q → Bool) (items : Q → Delivery.Result Q C → List D)
    {L : Leaves Q D Built} {F : Fetches Q D Built} {sched : Trace Q D Built → Sched Q D} {dropped : Trace Q D Built → Bool}
    (o : Obeys Gives O L F) (sorts : (O.crew forYou sched dropped).Sorts) (q : Q)
    (answered : O.on scoredPosts ((O.pipeline forYou).query q) = true →
      Inner.Answers ⟨P, phoenix, skip, items⟩ ((O.pipeline forYou).query q) (O.source scoredPosts ((O.pipeline forYou).query q)))
    {h t : Trace Q D Built} {v : Val Q D Built} {outs : List (Val Q D Built)}
    (done : run (composed (forYou.leaves O.flag L) (forYou.fetches F) (O.crew forYou sched dropped)) Src.executeStages
      [.self, .query q] h = .ok (v, outs) t) :
    ∃ lost, v = ResponseV ((nest O forYou scoredPosts forYou.sources.tail ⟨P, phoenix, skip, items⟩ lost).execute q) :=
  let ⟨lost, e, _⟩ := nested ⟨P, phoenix, skip, items⟩ (by decide +kernel) (by decide +kernel) o sorts q answered done
  ⟨lost, e⟩

/-- The source is on unless the feed is an ads-only one, by the text of its `enable`. -/
theorem scored_posts_text : (condition scoredPosts).map (·.enable) = some Activation.Src.ScoredPostsSource := by
  decide +kernel

end WiringProof
