import WiringProof.Runner

/-!
The response of a wired pipeline.

* `wired_finished`: any component may panic or never return, and a spawned task may be cancelled. If there is a
  response, it is that of `Works.pipeline w` without the cancelled hydrators.
* `wired_delivery`: if none does, there is a response, and it is that of `Works.pipeline w`.
* `wired_effects`: the spawned task starts the side effects of `w` that are on, in the order of `w`.
* `wired_runs`: every `Works` is met by some outside, so nothing above is empty.
-/
namespace WiringProof
open StageProof StageRunner RunnerProof RunnerComposition
open HydrationProof (QueryComp Comp Sched)
variable {Q C : Type}

section
variable (W : Works Q C) (w : Wiring)

/-- The team that `Works` gives to `w`. -/
abbrev Works.team : Team Q C where
  query := w.query.map W.queryComp
  dependent := w.dependent.map W.queryComp
  hydrators := w.hydrators.map W.hydrator
  spawned _ := w.spawned.isSome
  post := w.post.map W.hydrator

theorem asked_query (ks : List Built) (q : Q) :
    asked (ks.map W.queryComp) q = Delivery.hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q := by
  rw [asked, List.map_map]; rfl

theorem parts_delivery (ks : List Built) : ((ks.map W.hydrator).map Hydration.Part.comp).map Comp.toDelivery =
    ks.map fun k => (W.hydrator k).comp.toDelivery := by
  rw [List.map_map, List.map_map]; rfl

theorem model_parts (ks : List Built) (q : Q) (cs : List C) : Hydration.model (ks.map W.hydrator) q cs =
    Delivery.runHydrators (ks.map fun k => (W.hydrator k).comp.toDelivery) q cs := by
  rw [Hydration.model, parts_delivery]

end

variable {W : Works Q C} {w : Wiring} {L : Leaves Q C Built} {F : Fetches Q C Built} {sched : Trace Q C Built → Sched Q C}
  {dropped : Trace Q C Built → Bool}

theorem prepare_finished (o : Obeys Gives W L F) (q : Q) :
    Ensures ((((w.leaves W.flag L).sourced (w.fetches F)).hydrated (W.crew w sched dropped)).stages.prepare q) fun r =>
      ∃ (lost : Nat → Bool) (h : Trace Q C Built), (∀ i, lost i = true ↔ Cancelled (sched h) (W.team w) ((W.pipeline w).query q) i) ∧
        r = (without (W.pipeline w) lost).execute q := by
  -- The hydration stage cancels tasks at one moment of the trace. So split off that stage first.
  let S := (((w.leaves W.flag L).sourced (w.fetches F)).hydrated (W.crew w sched dropped)).stages
  have hyd : ∀ q cs, Ensures (S.hydrate q cs) fun r => ∃ (lost : Nat → Bool) (h : Trace Q C Built),
      (∀ i, lost i = true ↔ Cancelled (sched h) (W.team w) q i) ∧
        r = Delivery.runHydrators (disable lost (W.pipeline w).hydrators) q cs := by
    intro q cs
    refine ends_gives _ _ _ _ fun h => ?_
    obtain ⟨lost, a, b⟩ := after_without (sched h) (W.team w) q cs
    exact ⟨lost, h, a, b.trans (by rw [parts_delivery]; rfl)⟩
  have rd := gives_reading (Q := Q) (C := C)
  have tell := fun e e' => rd.tell o e e'
  have ask : ∀ (ks : List Built) (list : Team Q C → List (QueryComp Q)), list (W.team w) = ks.map W.queryComp → ∀ q,
      Gives ((W.crew w sched dropped).ask list q) (Delivery.hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q) :=
    fun ks list e q => ends_gives _ _ _ _ fun h => (congrArg (asked · q) e).trans (asked_query W ks q)
  have post : ∀ q cs, Gives (S.hydratePost q cs) (Delivery.runHydrators (W.pipeline w).postHydrators q cs) := fun q cs =>
    ends_gives _ _ _ _ fun h => (HydrationProof.merge_enabled ((w.post.map W.hydrator).map Hydration.Part.comp) q cs).trans
      (model_parts W w.post q cs)
  refine .bind _ (.any _) fun _ _ => .bind _ (Gives.call _ (ask w.query Team.query rfl q)) fun q₁ e₁ => ?_
  refine .bind _ (Gives.call _ (ask w.dependent Team.dependent rfl q₁)) fun q₂ e₂ => ?_
  subst e₁ e₂
  refine .bind _ (Gives.call _ (fetch_reads rd o w _)) fun cs e => .bind _ (Ensures.call _ (hyd _ cs)) fun hydrated eh => ?_
  subst e
  obtain ⟨lost, h, spec, rfl⟩ := eh
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (filterStage_reads rd o _ _ w.filters _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (score_reads rd o w W.flag _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (select_reads rd o w W.flag _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (post _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (filterStage_reads rd o _ _ w.postFilters _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  exact .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .pure ⟨lost, h, spec, rfl⟩

/-- **Every request that comes back.** Any component may panic or never return, a stage may be dropped and spawned
hydrators may be cancelled. The response is still that of the components of `w`, in the order of `w`, each under
its condition, cut to the limit of `w`. Only the hydrators whose task was cancelled are missing. The side effects
of `w` were dispatched once, with this response. -/
theorem wired_finished (o : Obeys Gives W L F) (sorts : (W.crew w sched dropped).Sorts) (q : Q) {h t : Trace Q C Built}
    {v : Val Q C Built} {outs : List (Val Q C Built)}
    (done : run (composed (w.leaves W.flag L) (w.fetches F) (W.crew w sched dropped)) Src.executeStages [.self, .query q] h =
      .ok (v, outs) t) :
    ∃ (lost : Nat → Bool) (at_ : Trace Q C Built),
      (∀ i, lost i = true ↔ Cancelled (sched at_) (W.team w) ((W.pipeline w).query q) i) ∧
      v = ResponseV ((without (W.pipeline w) lost).execute q) ∧
      ∃ before inner, t = before ++ dispatched ((without (W.pipeline w) lost).execute q) :: inner := by
  obtain ⟨r, before, inner, pr, hv, ht, -⟩ := dispatch_last _ _ (composed_serves _ _ _ sorts) q done
  obtain ⟨lost, at_, spec, e⟩ := prepare_finished o q h r before pr
  exact ⟨lost, at_, spec, e ▸ hv, before, inner, e ▸ ht⟩

theorem ends_ok {α : Type} {d c : Bool} {a b : α} {h : Trace Q C Built} (hd : d = false) (hc : c = true) (e : a = b) :
    (ends d c a : M Q C Built α) h = .ok b [] := by subst hd hc e; rfl

/-- No hydrator of `w` panics while it is on. -/
structure Calm (W : Works Q C) (w : Wiring) : Prop where
  query : ∀ k ∈ w.query ++ w.dependent, ∀ q, W.on k q = true → ((W.query k).hydrate q).isSome = true
  hydrators : ∀ k ∈ w.hydrators ++ w.post, ∀ q cs, W.on k q = true → ((W.hydrator k).comp.fetch q cs).isSome = true

/-- **A request that is not disturbed.** The text returns the response of `Works.pipeline w`, and the last thing it
does is hand `tokio::spawn` the side effects of `w` with that response. -/
theorem wired_delivery (o : Obeys Returns W L F) (sorts : (W.crew w sched dropped).Sorts) (calm : Calm W w)
    (kept : ∀ h k, (sched h).cancelled k = false) (stays : ∀ h, dropped h = false)
    (spawn : ∀ v h, L.spawn v h = .ok () []) (q : Q) (h : Trace Q C Built) :
    ∃ before, run (composed (w.leaves W.flag L) (w.fetches F) (W.crew w sched dropped)) Src.executeStages [.self, .query q] h =
      .ok (ResponseV ((W.pipeline w).execute q), [])
        (before ++ [⟨.unit, "tokio::spawn", [taskOf w.effects ((W.pipeline w).execute q)]⟩]) := by
  have rd := returns_reading (Q := Q) (C := C)
  have q_calm : ∀ ks : List Built, (∀ k ∈ ks, k ∈ w.query ++ w.dependent) → ∀ q, answered (ks.map W.queryComp) q = true :=
    fun ks sub q => answered_calm (by
      intro x m q on
      obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
      exact calm.query k (sub k mk) q on) q
  have h_calm : ∀ ks : List Built, (∀ k ∈ ks, k ∈ w.hydrators ++ w.post) → ∀ (S : Sched Q C) sp q cs,
      Hydration.calm S (ks.map W.hydrator) sp q cs = true := fun ks sub S sp q cs =>
    Hydration.calm_iff _ _ q cs (by
      intro x m on
      obtain ⟨k, mk, rfl⟩ := List.mem_map.mp m
      exact calm.hydrators k (sub k mk) q cs (by
        have := withEnable_on (W.on k) (W.part k)
        exact (congrFun this q).symm.trans on)) sp
  have p := prepare_reads rd o w (W.crew w sched dropped) (W.pipeline w) rfl q
    (fun q h => ⟨[], ends_ok (h := h) (stays h) (q_calm w.query (fun k m => List.mem_append_left _ m) q) (asked_query W _ q)⟩)
    (fun q h => ⟨[], ends_ok (h := h) (stays h) (q_calm w.dependent (fun k m => List.mem_append_right _ m) q) (asked_query W _ q)⟩)
    (fun cs h => ⟨[], ends_ok (h := h) (stays h) (h_calm w.hydrators (fun k m => List.mem_append_left _ m) _ _ _ _)
      ((after_model _ (kept h) _ _ _ _).trans (model_parts W w.hydrators _ _))⟩)
    (fun q cs h => ⟨[], ends_ok (h := h) (stays h) (h_calm w.post (fun k m => List.mem_append_right _ m) _ _ _ _)
      ((after_model _ (kept h) _ _ _ _).trans (model_parts W w.post _ _))⟩)
  let L' := ((w.leaves W.flag L).sourced (w.fetches F)).hydrated (W.crew w sched dropped)
  have disp : ∀ q sel non h, ∃ t, L'.dispatch q sel non h =
      .ok () (t ++ [⟨.unit, "tokio::spawn", [effectTask w.effects q sel non]⟩]) := by
    intro q sel non h
    obtain ⟨t, x⟩ := (Returns.pure (Q := Q) (C := C) (K := Built) w.effects).call (onSelf "side_effects" []) h
    obtain ⟨u, y⟩ := (o.telemetry (onSelf "name" [])).call (onSelf "name" []) (h ++ t)
    refine ⟨t ++ u, ?_⟩
    rw [List.append_assoc]
    exact run_bind x (run_bind y (run_call _ (spawn _ _)))
  let r := (W.pipeline w).execute q
  obtain ⟨t, x⟩ := p h
  obtain ⟨u, y⟩ := disp r.query r.selected r.nonSelected (h ++ t ++ [dispatched r])
  refine ⟨t ++ dispatched r :: u, ?_⟩
  rw [execute_composed _ _ _ sorts, execute_linked]
  have e : L'.stages.execute q h = .ok r (t ++ (dispatched r :: (u ++ [⟨.unit, "tokio::spawn", [taskOf w.effects r]⟩]) ++ [])) :=
    run_bind x (run_bind (run_call _ y) rfl)
  simpa using run_map _ e

/-- **The side effects.** When the runtime runs the task, one `join_all` gets the side effects of `w` that are on for
the query after both query stages, in the order of `w`. All get the same input. -/
theorem wired_effects (on : ∀ k q, Returns (L.effectOn k q) (W.on k q)) (join : ∀ vs h, L.joinAll vs h = .ok () [])
    (H : Crew Q C Built) (q : Q) (h : Trace Q C Built) :
    let r := (W.pipeline w).execute q
    ∃ before, runTask (composed (w.leaves W.flag L) (w.fetches F) H) (taskOf w.effects r) h =
      .ok .unit (before ++ [⟨.unit, "join_all", [.list ((w.effects.filter (W.on · ((W.pipeline w).query q))).map fun k =>
        .fut (.comp .effect k) "run" [InputV r.query r.selected r.nonSelected, .tag "PipelineStage::SideEffect"])]⟩]) :=
  composed_effects (w.leaves W.flag L) (w.fetches F) H W.on on join w.effects _ h

/-! ## An outside for every `Works` -/

/-- The components do what `W` says and make no recorded call of their own. -/
def Works.leaves (W : Works Q C) : Leaves Q C Built where
  hydrateQuery := pure
  hydrateDependentQuery := pure
  fetchCandidates _ := pure []
  hydrate _ := pure
  hydratePost _ := pure
  retain _ := pure false
  resultSize _ := pure 0
  finalize _ := pure
  filters := pure []
  postFilters := pure []
  scorers := pure []
  selector := pure .nil
  effects := pure []
  filterOn k q := pure (W.on k q)
  filterRun k q cs _ := pure (W.filter k q cs)
  scorerOn k q := pure (W.on k q)
  scorerRun k q cs := pure (Delivery.checkedLen (W.score k q cs) cs.length)
  scorerApply k cs rs := pure (Delivery.updateAll (W.update k) cs rs)
  selectorOn k q := pure (W.on k q)
  selectorRun k q cs := pure (W.select k q cs)
  effectOn k q := pure (W.on k q)
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

/-- Each source that is asked records its run. -/
def Works.asks (W : Works Q C) : Val Q C Built → M Q C Built (Option (List C))
  | .fut (.comp .source k) _ [.query q, t] => call ⟨.comp .source k, "run", [.query q, t]⟩ (pure (W.source k q))
  | _ => panic

/-- The sources run from first to last, or from last to first. -/
def Works.fetches (W : Works Q C) (reversed : Bool) : Fetches Q C Built where
  sources := pure []
  sourceOn k q := pure (W.on k q)
  join := inTurn W.asks reversed

theorem each_asks (W : Works Q C) (ks : List Built) (q : Q) :
    Returns (each W.asks (ks.map (sourceCall q))) (ks.map (W.source · q)) := by
  induction ks with
  | nil => exact .pure _
  | cons k ks ih => exact ((Returns.pure _).call _).bind (ih.bind (.pure _))

theorem works_obeyed (W : Works Q C) (reversed : Bool) : Obeys Returns W W.leaves (W.fetches reversed) where
  filterOn _ _ := .pure _
  filterRun _ _ _ _ := .pure _
  scorerOn _ _ := .pure _
  scorerRun _ _ _ := .pure _
  scorerApply _ _ _ := .pure _
  selectorOn _ _ := .pure _
  selectorRun _ _ _ := .pure _
  sourceOn _ _ := .pure _
  telemetry _ := .pure _
  join ks q := by
    cases reversed with
    | false => exact each_asks W ks q
    | true =>
      show Returns (List.reverse <$> each W.asks (ks.map (sourceCall q)).reverse) _
      rw [← List.map_reverse]
      have := (each_asks W ks.reverse q).map List.reverse
      rwa [← List.map_reverse, List.reverse_reverse] at this

/-- **Nothing here is empty.** For every `W` whose hydrators do not panic, the text runs the wired pipeline to its
response, whatever the order in which sources and tasks finish. -/
theorem wired_runs (W : Works Q C) (w : Wiring) (calm : Calm W w) (reversed : Bool)
    (pick : Trace Q C Built → List (Nat × HydrationProof.Val Q C) → Nat) (q : Q) (h : Trace Q C Built) :
    ∃ before, run (composed (w.leaves W.flag W.leaves) (w.fetches (W.fetches reversed))
        (W.crew w (fun h => { pick := pick h }) fun _ => false)) Src.executeStages [.self, .query q] h =
      .ok (ResponseV ((W.pipeline w).execute q), [])
        (before ++ [⟨.unit, "tokio::spawn", [taskOf w.effects ((W.pipeline w).execute q)]⟩]) :=
  let H := W.crew w (fun h => { pick := pick h }) fun _ => false
  have sorts : H.Sorts := fun _ => Hydration.calmSched_sorts
  wired_delivery (L := W.leaves) (F := W.fetches reversed) (works_obeyed W reversed) sorts calm (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) q h

end WiringProof
