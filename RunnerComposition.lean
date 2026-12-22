import RunnerProof.Finished
import RunnerProof.Flow

/-!
# The whole runner, with its hydration stages

`StageRunner.sourced_delivery` runs `execute_stages` and most of the stages it calls from their text, but assumes
that the four hydration stages return what `Delivery.lean` says. `Hydration.lean` proves what those stages do, in
another evaluator and each on its own. `RunnerProof` runs their text inside `execute_stages`. Here the four
assumptions are gone.

* `composed_delivery`: the text returns the response of `Delivery.Pipeline.execute`.
* `composed_finished`: the same for every request that comes back at all, whatever panics, with the cancelled
  hydrators taken out.
* `composed_flow`: what each stage was given and answered, for components with state.
* `composed_failed`: a request that panics or never returns has dispatched no side effect.
* `composed_runs`: every `Delivery` pipeline is an instance, so nothing here is empty.

`notes/RunnerComposition.md` says what is assumed and what is not covered.
-/
namespace RunnerComposition
open StageProof StageRunner RunnerProof
variable {Q C K : Type}

/-! ## The equation -/

/-- **What the composed text does**, for any components, any finish order, any cancelled task, any panic and any
stage that never returns: the calls of `Stages.execute`, with each hydration stage as `Crew.ask`, `Crew.hydrate`
and `Crew.hydratePost` say. -/
theorem composed_source (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (sorts : H.Sorts) (q : Q) :
    run (composed L F H) Src.executeStages [.self, .query q] =
      gives ResponseV (((L.sourced F).hydrated H).stages.execute q) :=
  execute_stages_source _ _ (composed_serves L F H sorts) q

/-- The four stages record no call of their own. -/
theorem crew_within {I : Trace Q C K → Prop} (none : I []) (H : Crew Q C K) :
    (∀ list q, Within I (H.ask list q)) ∧ (∀ q cs, Within I (H.hydrate q cs)) ∧ ∀ q cs, Within I (H.hydratePost q cs) := by
  have e : ∀ {α : Type} (d c : Bool) (a : α) h, match (ends d c a : M Q C K α) h with
      | .ok _ t | .panic t | .never t => I t
      | .stuck => False := by
    intro α d c a h
    cases d <;> cases c <;> exact none
  exact ⟨fun _ _ h => e _ _ _ h, fun _ _ h => e _ _ _ h, fun _ _ h => e _ _ _ h⟩

/-- `L` with nothing in the four fields for the hydration stages. `composed` never asks them. -/
def bare (L : Leaves Q C K) : Leaves Q C K :=
  { L with hydrateQuery := pure, hydrateDependentQuery := pure, hydrate := fun _ => pure, hydratePost := fun _ => pure }

theorem composed_bare (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (sorts : H.Sorts) (q : Q) :
    run (composed L F H) Src.executeStages [.self, .query q] =
      run (composed (bare L) F H) Src.executeStages [.self, .query q] := by
  rw [execute_composed L F H sorts, execute_composed (bare L) F H sorts]; rfl

/-- **The order.** A request that finishes made the seventeen calls of `StageRunner.order`, once each. If one
panics or never returns, the calls end with that one. `I` is about calls made inside a stage. Nothing is asked of
the four hydration stages, for any components, finish order, cancelled task, panic or dropped request. -/
theorem composed_order {I : Trace Q C K → Prop} (none : I []) (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K)
    (sorts : H.Sorts) (inner : StagesWithin I (bare (L.sourced F)).stages) (q : Q) :
    Follows I order (run (composed L F H) Src.executeStages [.self, .query q]) :=
  have c := crew_within none H
  execute_order _ _ (composed_serves L F H sorts)
    { hydrateQuery := c.1 _, hydrateDependentQuery := c.1 _, hydrate := c.2.1, hydratePost := c.2.2
      fetchCandidates := inner.fetchCandidates, retain := inner.retain, filter := inner.filter, score := inner.score
      select := inner.select, filterPost := inner.filterPost, resultSize := inner.resultSize, finalize := inner.finalize
      sideEffects := inner.sideEffects, telemetry := inner.telemetry } q

/-! ## Components with state -/

/-- **The stages of a finished request, for any components.** Each stage was given what the ones before it answered.
`Made` says at which moment it was called, and the component lists, answers, cancelled tasks and finish order are those
of that moment. So a component may read what an earlier one wrote. `composed_delivery` cannot say this, because it
fixes one answer for each argument. The conclusion names all stages of `Delivery.Pipeline.execute` in its order. -/
theorem composed_flow (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (sorts : H.Sorts) (q : Q)
    {h t : Trace Q C K} {v : Val Q C K} {outs : List (Val Q C K)}
    (done : run (composed L F H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ q₁ q₂ fetched hydrated retain f scored s post g n final,
      Made h t (onSelf "hydrate_query" [.query q]) (H.ask Team.query q) q₁ ∧
      Made h t (onSelf "hydrate_dependent_query" [.query q₁]) (H.ask Team.dependent q₁) q₂ ∧
      Made h t (onSelf "fetch_candidates" [.query q₂]) (F.fetch L.telemetry q₂) fetched ∧
      Made h t (onSelf "hydrate" [.query q₂, .cands fetched]) (H.hydrate q₂ fetched) hydrated ∧
      Made h t (onSelf "retain_retrieved_candidates" [.query q₂]) (L.retain q₂) retain ∧
      Made h t (onSelf "filter" [.query q₂, .cands hydrated])
        (L.filterStage "filters" L.filters "PipelineStage::Filter" q₂ hydrated) f ∧
      Made h t (onSelf "score" [.query q₂, .cands f.1]) (L.score q₂ f.1) scored ∧
      Made h t (onSelf "select" [.query q₂, .cands scored]) (L.select q₂ scored) s ∧
      Made h t (onSelf "hydrate_post_selection" [.query q₂, .cands s.1]) (H.hydratePost q₂ s.1) post ∧
      Made h t (onSelf "filter_post_selection" [.query q₂, .cands post])
        (L.filterStage "post_selection_filters" L.postFilters "PipelineStage::PostSelectionFilter" q₂ post) g ∧
      Made h t (onSelf "result_size_for" [.query q₂]) (L.resultSize q₂) n ∧
      Made h t (onSelf "finalize" [.query q₂, .cands (g.1.take n)]) (L.finalize q₂ (g.1.take n)) final ∧
      v = ResponseV { query := q₂, retrieved := if retain then hydrated else [], filtered := f.2 ++ g.2,
                      selected := final, nonSelected := s.2 ++ g.1.drop n } := by
  obtain ⟨r, before, inner, pr, hv, ht, -⟩ := dispatch_last _ _ (composed_serves L F H sorts) q done
  obtain ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final,
    m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, e⟩ := prepare_flow _ q pr
  subst ht e
  exact ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final, m1.more _, m2.more _, m3.more _, m4.more _,
    m5.more _, m6.more _, m7.more _, m8.more _, m9.more _, m10.more _, m11.more _, m12.more _, hv⟩

/-! ## The link to `Delivery` -/

/-- The hydrators of `p` are those of `T`, in the same order. They need to agree only on what the runner can see:
when one is on, and what its output makes of the candidates or of the query. -/
structure Staffed (T : Team Q C) (p : Delivery.Pipeline Q C) : Prop where
  query : ∀ q, asked T.query q = Delivery.hydrateQuery p.queryHydrators q
  dependent : ∀ q, asked T.dependent q = Delivery.hydrateQuery p.dependentQueryHydrators q
  hydrators : p.hydrators.map seen = ((T.hydrators.map Hydration.Part.comp).map HydrationProof.Comp.toDelivery).map seen
  post : p.postHydrators.map seen = ((T.post.map Hydration.Part.comp).map HydrationProof.Comp.toDelivery).map seen

/-- No enabled hydrator panics, on any input. A panic is not an error: see `panic_ends_request`. -/
structure Calm (T : Team Q C) : Prop where
  query : ∀ h ∈ T.query, ∀ q, h.enable q = true → (h.hydrate q).isSome = true
  dependent : ∀ h ∈ T.dependent, ∀ q, h.enable q = true → (h.hydrate q).isSome = true
  hydrators : ∀ h ∈ T.hydrators, ∀ q cs, h.comp.enable q = true → (h.comp.fetch q cs).isSome = true
  post : ∀ h ∈ T.post, ∀ q cs, h.comp.enable q = true → (h.comp.fetch q cs).isSome = true

theorem answered_calm {hs : List (HydrationProof.QueryComp Q)}
    (c : ∀ h ∈ hs, ∀ q, h.enable q = true → (h.hydrate q).isSome = true) (q : Q) : answered hs q = true := by
  simp only [answered, List.all_eq_true, List.mem_filter]
  exact fun h m => c h m.1 q m.2

/-- `after` is the sequential model on one snapshot if no task was cancelled. -/
theorem after_model (S : HydrationProof.Sched Q C) (hC : ∀ k, S.cancelled k = false) (ps : List (Hydration.Part Q C))
    (sp : Bool) (q : Q) (cs : List C) : Hydration.after S ps sp q cs = Hydration.model ps q cs := by
  have : Hydration.applied S ps sp q = HydrationProof.enabledIds (ps.map Hydration.Part.comp) q := by
    cases sp
    · rfl
    · exact HydrationProof.survivors_all S hC _
  rw [Hydration.after, this, HydrationProof.merge_enabled, Hydration.model]

section
variable {L : Leaves Q C (Part Q C)} {F : Fetches Q C (Part Q C)} {H : Crew Q C (Part Q C)} {p : Delivery.Pipeline Q C} {T : Team Q C}

/-- **The four assumptions of `StageRunner.ModelsRest` are theorems** once the stages run from their text. -/
theorem crew_models (o : ModelsOuter Returns L p) (staff : Staffed T p) (steady : ∀ h, H.team h = T) (calm : Calm T)
    (kept : ∀ h k, (H.sched h).cancelled k = false) (stays : ∀ h, H.dropped h = false) : ModelsRest (L.hydrated H) p where
  hydrateQuery q h := ⟨[], by
    show ends _ _ _ h = _
    rw [steady, stays, answered_calm calm.query, ← staff.query]; rfl⟩
  hydrateDependentQuery q h := ⟨[], by
    show ends _ _ _ h = _
    rw [steady, stays, answered_calm calm.dependent, ← staff.dependent]; rfl⟩
  hydrate q cs h := ⟨[], by
    show ends _ _ _ h = _
    rw [steady, stays, Hydration.calm_iff _ _ q cs fun x m => calm.hydrators x m q cs, after_model _ (kept h),
      runHydrators_congr staff.hydrators]; rfl⟩
  hydratePost q cs h := ⟨[], by
    show ends _ _ _ h = _
    rw [steady, stays, Hydration.calm_iff _ _ q cs fun x m => calm.post x m q cs, after_model _ (kept h),
      runHydrators_congr staff.post]; rfl⟩
  retain := o.retain
  resultSize := o.resultSize
  finalize := o.finalize
  filters := o.filters
  postFilters := o.postFilters
  scorers := o.scorers
  selector := o.selector
  filterOn := o.filterOn
  filterRun := o.filterRun
  scorerOn := o.scorerOn
  scorerRun := o.scorerRun
  scorerApply := o.scorerApply
  selectorOn := o.selectorOn
  selectorRun := o.selectorRun
  telemetry := o.telemetry

/-- **The whole runner.** `execute_stages` and every stage it calls, all from their text, return the response of
`Delivery.Pipeline.execute`, and the last thing they do is hand `tokio::spawn` the side effects with that response.

No stage is assumed to return anything. `o` and `s` describe the other components and `join_all`. `staff` says
which hydrators the pipeline has, `steady` that they are the same throughout, `calm` that none panics, `kept` that
no task is cancelled, and `stays` that no hydration stage waits for ever. The finish order of the tasks is free. -/
theorem composed_delivery (o : ModelsOuter Returns L p) (s : ModelsSources F p.sources) (sorts : H.Sorts)
    (staff : Staffed T p) (steady : ∀ h, H.team h = T) (calm : Calm T) (kept : ∀ h k, (H.sched h).cancelled k = false)
    (stays : ∀ h, H.dropped h = false) (ks : List (Part Q C)) (effects : Returns L.effects ks)
    (spawn : ∀ v h, L.spawn v h = .ok () []) (q : Q) (h : Trace Q C (Part Q C)) :
    ∃ before, run (composed L F H) Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) := by
  have := sourced_delivery (crew_models o staff steady calm kept stays) s ks effects spawn q h
  rw [execute_sourced] at this
  rw [execute_composed L F H sorts]
  exact this

/-- **Every request that comes back.** Any component may panic or never return, tasks may be cancelled and stages
dropped. If there is a response all the same, it is that of the model without the hydrators whose tasks were
cancelled in `hydrate`. Side effects were dispatched once, with this response, after everything in `before`. -/
theorem composed_finished (o : ModelsOuter Gives L p) (s : GivesSources F p.sources) (sorts : H.Sorts)
    (staff : Staffed T p) (steady : ∀ h, H.team h = T) (q : Q) {h t : Trace Q C (Part Q C)} {v : Val Q C (Part Q C)}
    {outs : List (Val Q C (Part Q C))} (done : run (composed L F H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ (lost : Nat → Bool) (at_ : Trace Q C (Part Q C)),
      (∀ i, lost i = true ↔ Cancelled (H.sched at_) T (p.query q) i) ∧
      v = ResponseV ((without p lost).execute q) ∧
      ∃ before inner, t = before ++ dispatched ((without p lost).execute q) :: inner := by
  obtain ⟨r, before, inner, pr, hv, ht, -⟩ := dispatch_last _ _ (composed_serves L F H sorts) q done
  obtain ⟨lost, at_, spec, e⟩ := prepare_gives o s steady staff.query staff.dependent staff.hydrators staff.post q h r before pr
  exact ⟨lost, at_, spec, e ▸ hv, before, inner, e ▸ ht⟩

/-- Without cancelled tasks every response is that of the model. Panics and dropped requests can only prevent it. -/
theorem composed_exact (o : ModelsOuter Gives L p) (s : GivesSources F p.sources) (sorts : H.Sorts)
    (staff : Staffed T p) (steady : ∀ h, H.team h = T) (kept : ∀ h k, (H.sched h).cancelled k = false) (q : Q)
    {h t : Trace Q C (Part Q C)} {v : Val Q C (Part Q C)} {outs : List (Val Q C (Part Q C))}
    (done : run (composed L F H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) : v = ResponseV (p.execute q) := by
  obtain ⟨lost, at_, spec, e, -⟩ := composed_finished o s sorts staff steady q done
  have : lost = fun _ => false := by
    funext i
    cases l : lost i
    · rfl
    · obtain ⟨-, k, -, c⟩ := (spec i).mp l
      rw [kept] at c; cases c
  rw [e, this, without_none]

end

/-! ## A request that fails, and the side effects -/

/-- **No side effects without a finished response.** `StageRunner.failed_request` for the whole text. The
hydrators may panic, be cancelled or never finish. Nothing about them is assumed. -/
theorem composed_failed {L : Leaves Q C K} {F : Fetches Q C K} (H : Crew Q C K) (sorts : H.Sorts)
    (l : QuietLeaves (bare (L.sourced F))) (q : Q) (h : Trace Q C K) :
    match run (composed L F H) Src.executeStages [.self, .query q] h with
    | .ok _ _ => True
    | .panic t | .never t =>
      Clear t ∨ ∃ r before inner,
        ((L.sourced F).hydrated H).stages.prepare q h = .ok r before ∧ t = before ++ dispatched r :: inner
    | .stuck => False := by
  have c := crew_within (I := Clear) (fun _ k => by cases k) H
  have all : QuietLeaves ((L.sourced F).hydrated H) := {
      hydrateQuery := c.1 _, hydrateDependentQuery := c.1 _, hydrate := c.2.1, hydratePost := c.2.2
      fetchCandidates := l.fetchCandidates, retain := l.retain, resultSize := l.resultSize, finalize := l.finalize
      filters := l.filters, postFilters := l.postFilters, scorers := l.scorers, selector := l.selector
      effects := l.effects, filterOn := l.filterOn, filterRun := l.filterRun, scorerOn := l.scorerOn
      scorerRun := l.scorerRun, scorerApply := l.scorerApply, selectorOn := l.selectorOn, selectorRun := l.selectorRun
      spawn := l.spawn, telemetry := l.telemetry }
  rw [execute_composed L F H sorts]
  exact failed_request all q h

/-- The task that was spawned runs in the same world as before, so `side_effects_run` is about it. -/
theorem composed_effects (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (on : K → Q → Bool)
    (enabled : ∀ k q, Returns (L.effectOn k q) (on k q)) (join : ∀ vs h, L.joinAll vs h = .ok () []) (ks : List K)
    (r : Delivery.Result Q C) (h : Trace Q C K) :
    ∃ before, runTask (composed L F H) (taskOf ks r) h = .ok .unit (before ++ [⟨.unit, "join_all",
      [.list ((ks.filter (on · r.query)).map fun k =>
        .fut (.comp .effect k) "run" [InputV r.query r.selected r.nonSelected, .tag "PipelineStage::SideEffect"])]⟩]) := by
  have := side_effects_run L on enabled join ks r h
  rw [effects_source _ L (linked_answers L)] at this
  rw [effects_source _ L (composed_answers L F H)]
  exact this

/-! ## The assumptions can be met -/

/-- A query hydrator of `Delivery` as a component for the text. -/
def ofQuery (h : Delivery.QueryHydrator Q) : HydrationProof.QueryComp Q where
  enable := h.enable
  hydrate q := some (match h.run q with | some r => .ok r | none => .error "message")
  update := h.update

theorem ofQuery_delivery (h : Delivery.QueryHydrator Q) : (ofQuery h).toDelivery = h := by
  have : (ofQuery h).toDelivery.run = h.run := by
    funext q
    simp only [ofQuery, HydrationProof.QueryComp.toDelivery, Option.bind_some]
    cases h.run q <;> rfl
  calc (ofQuery h).toDelivery = { enable := h.enable, run := (ofQuery h).toDelivery.run, update := h.update } := rfl
    _ = h := by rw [this]

/-- A hydrator of `Delivery` as a two-phase hydrator. It fetches the snapshot itself, and `apply` computes the output
from that. So `apply` can see which snapshot the pipeline handed over. -/
def ofHydrator (h : Delivery.Hydrator Q C) : Hydration.Part Q C := .two {
  enable := h.enable
  fetch := fun q cs => some (.ok (.list [.qry q, HydrationProof.cands cs]))
  apply := fun q cs v => match v with
    | .list [.qry q', .list us] => match HydrationProof.uncands us with
      | some read => h.apply q cs (h.fetch q' read)
      | none => cs
    | _ => cs
  len := fun q cs v => by split <;> (try split) <;> simp [h.len] }

theorem ofHydrator_seen (h : Delivery.Hydrator Q C) : seen (ofHydrator h).comp.toDelivery = seen h := by
  refine Prod.ext rfl ?_
  funext q cs acc
  simp [seen, ofHydrator, Hydration.Part.comp, HydrationProof.Two.comp, HydrationProof.Two.out, HydrationProof.output,
    HydrationProof.Two.encF, HydrationProof.Comp.toDelivery, HydrationProof.cands, HydrationProof.uncands_map]

/-- The hydrators of `p`. `spawned` says for which queries `hydrate` spawns them. -/
def teamOf (p : Delivery.Pipeline Q C) (spawned : Q → Bool) : Team Q C where
  query := p.queryHydrators.map ofQuery
  dependent := p.dependentQueryHydrators.map ofQuery
  hydrators := p.hydrators.map ofHydrator
  post := p.postHydrators.map ofHydrator
  spawned := spawned

theorem teamOf_staffed (p : Delivery.Pipeline Q C) (spawned : Q → Bool) : Staffed (teamOf p spawned) p := by
  constructor
  · intro q; simp [teamOf, asked, Function.comp_def, ofQuery_delivery]
  · intro q; simp [teamOf, asked, Function.comp_def, ofQuery_delivery]
  · simp [teamOf, Function.comp_def, ofHydrator_seen]
  · simp [teamOf, Function.comp_def, ofHydrator_seen]

theorem teamOf_calm (p : Delivery.Pipeline Q C) (spawned : Q → Bool) : Calm (teamOf p spawned) := by
  constructor <;> intro h m <;> obtain ⟨x, -, rfl⟩ := List.mem_map.mp m <;> intros <;> rfl

/-- The hydrators of `p`, with tasks that finish in the order `pick`. -/
def crewOf (p : Delivery.Pipeline Q C) (spawned : Q → Bool)
    (pick : Trace Q C K → List (Nat × HydrationProof.Val Q C) → Nat) : Crew Q C K where
  team _ := teamOf p spawned
  sched h := { pick := pick h }

theorem default_sorts (H : Crew Q C K) (h : ∀ t, (H.sched t).unstable = (Hydration.calmSched (Q := Q) (C := C)).unstable) :
    H.Sorts := fun t => h t ▸ Hydration.calmSched_sorts

theorem ofPipeline_outer (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) : ModelsOuter Returns (ofPipeline p ks) p := by
  constructor <;> intros <;> exact .pure _

/-- **Every `Delivery` pipeline is an instance**, whether its hydrators are spawned or not, whatever the order in
which their tasks finish, and whether its sources run from first to last or from last to first. -/
theorem composed_runs (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) (reversed : Bool) (spawned : Q → Bool)
    (pick : Trace Q C (Part Q C) → List (Nat × HydrationProof.Val Q C) → Nat) (q : Q) (h : Trace Q C (Part Q C)) :
    ∃ before, run (composed (ofPipeline p ks) (ofSources p.sources reversed) (crewOf p spawned pick))
        Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) :=
  composed_delivery (ofPipeline_outer p ks) (ofSources_models _ _) (default_sorts _ fun _ => rfl) (teamOf_staffed p spawned)
    (fun _ => rfl) (teamOf_calm p spawned) (fun _ _ => rfl) (fun _ => rfl) ks (.pure _) (fun _ _ => rfl) q h

/-- The assumptions of `composed_failed` can be met too, for any crew. -/
theorem composed_quiet (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) (reversed : Bool) :
    QuietLeaves (bare ((ofPipeline p ks).sourced (ofSources p.sources reversed))) :=
  { sourced_quiet p ks reversed with
    hydrateQuery := fun _ => .pure _ _, hydrateDependentQuery := fun _ => .pure _ _
    hydrate := fun _ _ => .pure _ _, hydratePost := fun _ _ => .pure _ _ }

/-! ## One pipeline, run by the kernel

The query is a number and a candidate is an ID with a text. Every kind of component has one that is off. One
source, one query hydrator and one answer fail, and one hydrator returns the wrong length. -/

abbrev Post := Nat × String

/-- Marks the text it has read. -/
def mark (m : String) (on : Bool := true) : HydrationProof.Hyd Nat Post where
  enable _ := on
  hydrate _ cs := some (cs.map fun c => .ok (c.1, c.2 ++ m))
  update c x := (c.1, x.2)

/-- Appends its mark to the text that is there when its output is applied. -/
def append (m : String) (on : Bool := true) : HydrationProof.Hyd Nat Post where
  enable _ := on
  hydrate _ cs := some (cs.map fun c => .ok (c.1, m))
  update c x := (c.1, c.2 ++ x.2)

/-- Answers for candidate 2 with an error. -/
def partly (m : String) : HydrationProof.Hyd Nat Post :=
  { append m with hydrate := fun _ cs => some (cs.map fun c => if c.1 = 2 then .error "e" else .ok (c.1, m)) }

def wrongLength (m : String) : HydrationProof.Hyd Nat Post :=
  { append m with hydrate := fun _ cs => some ((cs.map fun c => .ok (c.1, m)) ++ [.ok (0, m)]) }

/-- A hydrator that panics. -/
def panicking (on : Bool := true) : HydrationProof.Hyd Nat Post := { append "!" on with hydrate := fun _ _ => none }

def adds (n : Nat) (on : Bool := true) (ok : Bool := true) : HydrationProof.QueryComp Nat where
  enable _ := on
  hydrate q := some (if ok then .ok (q + n) else .error "e")
  update q r := q * 10 + r

def exampleTeam (hydrators : List (Hydration.Part Nat Post)) (spawned : Bool) : Team Nat Post where
  query := [adds 1, adds 2 (on := false), adds 3 (ok := false), adds 4]
  dependent := [adds 5 (on := false), adds 6]
  hydrators := hydrators
  spawned _ := spawned
  post := [.one (append "p"), .one (append "x" (on := false)), .one (append "q")]

def exampleHydrators : List (Hydration.Part Nat Post) :=
  [.one (append "a"), .one (append "x" (on := false)), .one (partly "b"), .one (wrongLength "y"),
   .one (panicking (on := false)), .one (append "c")]

def examplePipeline : Delivery.Pipeline Nat Post where
  sources := [{ run := fun _ => some [(1, ""), (2, "")] }, { enable := fun _ => false, run := fun _ => some [(9, "")] },
    { run := fun _ => none }, { run := fun _ => some [(3, ""), (4, "")] }]
  filters := [{ run := fun _ cs => cs.partition (·.1 != 3) }, { enable := fun _ => false, run := fun _ cs => ([], cs) }]
  scorers := [{ score := fun _ cs => cs.map fun _ => some (0, "s"), update := fun c x => (c.1, c.2 ++ x.2) },
    { enable := fun _ => false, score := fun _ cs => cs.map fun _ => some (0, "z"), update := fun c x => (c.1, c.2 ++ x.2) }]
  selector := { run := fun _ cs => (cs.reverse, []) }
  resultSize _ := 2

/-- Insertion sort by the key. The kernel can run it, and it cannot run `List.mergeSort`. -/
def insertKey (x : Nat × HydrationProof.Val Q C) : List (Nat × HydrationProof.Val Q C) → List (Nat × HydrationProof.Val Q C)
  | [] => [x]
  | y :: l => if x.1 ≤ y.1 then x :: y :: l else y :: insertKey x l

def sortKeys (l : List (Nat × HydrationProof.Val Q C)) : List (Nat × HydrationProof.Val Q C) := l.foldr insertKey []

theorem insertKey_perm (x : Nat × HydrationProof.Val Q C) (l : List (Nat × HydrationProof.Val Q C)) :
    (insertKey x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold insertKey
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y l)

theorem sortKeys_sorts : HydrationProof.SortsByKey (sortKeys (Q := Q) (C := C)) where
  perm l := by
    induction l with
    | nil => exact .refl _
    | cons x l ih => exact (insertKey_perm x _).trans (ih.cons x)
  sorted l := by
    induction l with
    | nil => exact .nil
    | cons x l ih =>
      show List.Pairwise _ (insertKey x (sortKeys l))
      generalize sortKeys l = s at ih
      induction s with
      | nil => simp [insertKey]
      | cons y s ih' =>
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ih
        unfold insertKey
        split
        · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · assumption
          · exact Nat.le_trans (by assumption) (h1 z hz)
        · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih' h2⟩
          rcases List.mem_cons.mp ((insertKey_perm x s).subset hz) with rfl | hz
          · omega
          · exact h1 z hz

/-- The finish order of the tasks is last to first if `backwards`. The stage named `dropped` never returns. -/
def exampleCrew (hydrators : List (Hydration.Part Nat Post)) (spawned : Bool) (backwards : Bool := false)
    (cancelled : Nat → Bool := fun _ => false) (dropped : String := "") : Crew Nat Post (Part Nat Post) where
  team _ := exampleTeam hydrators spawned
  sched _ := { pick := fun l => if backwards then l.length - 1 else 0, cancelled := cancelled, unstable := sortKeys }
  dropped h := h.getLast?.any (·.name == dropped)

theorem exampleCrew_sorts (hydrators : List (Hydration.Part Nat Post)) (spawned backwards : Bool) (cancelled : Nat → Bool)
    (dropped : String) : (exampleCrew hydrators spawned backwards cancelled dropped).Sorts := fun _ => sortKeys_sorts

/-- How a request ended, and the calls that `execute_stages` made itself. -/
inductive Ended
  | response (query : Nat) (retrieved filtered selected : List Post)
  | panicked
  | silent
  | other
  deriving DecidableEq

/-- The pipeline of the text, on the query 0. -/
def outcome (H : Crew Nat Post (Part Nat Post)) : Ended × List String :=
  let top := fun t : Trace Nat Post (Part Nat Post) => (t.map (·.name)).filter (order.contains ·)
  match run (composed (ofPipeline examplePipeline []) (ofSources examplePipeline.sources true) H)
      Src.executeStages [.self, .query 0] [] with
  | .ok (.struct "PipelineResult" [(_, .cands r), (_, .cands f), (_, .cands s), (_, .arc (.query q))], []) t =>
    (.response q r f s, top t)
  | .panic t => (.panicked, top t)
  | .never t => (.silent, top t)
  | _ => (.other, [])

/-- **A concrete request, plain and spawned.** All disabled and failed components leave no mark, and both ways to
run the hydrators give the same. The query is 0, then 14 after `hydrate_query`, then 160. Candidate 2 lacks `b`,
because `partly` answered it with an error. The calls are those of `order`. The last `name` is one that
`run_side_effects` makes. -/
theorem example_runs : ∀ spawned backwards : Bool, outcome (exampleCrew exampleHydrators spawned backwards) =
    (.response 160 [(1, "abc"), (2, "ac"), (3, "abc"), (4, "abc")] [(3, "abc")] [(4, "abcspq"), (2, "acspq")],
      order ++ ["name"]) := by decide +kernel

/-- The model of that request: the lists of `exampleTeam` as `Delivery` components. -/
def exampleModel (hydrators : List (Hydration.Part Nat Post)) : Delivery.Pipeline Nat Post :=
  let T := exampleTeam hydrators false
  { examplePipeline with
    queryHydrators := T.query.map HydrationProof.QueryComp.toDelivery
    dependentQueryHydrators := T.dependent.map HydrationProof.QueryComp.toDelivery
    hydrators := (T.hydrators.map Hydration.Part.comp).map HydrationProof.Comp.toDelivery
    postHydrators := (T.post.map Hydration.Part.comp).map HydrationProof.Comp.toDelivery }

/-- `composed_finished` applies to every request of the example, whichever hydrators it has, whoever is cancelled and
whichever stage never returns. -/
theorem example_finished (hydrators : List (Hydration.Part Nat Post)) (spawned backwards : Bool) (cancelled : Nat → Bool)
    (dropped : String) (q : Nat) {h t : Trace Nat Post (Part Nat Post)} {v : Val Nat Post (Part Nat Post)}
    {outs : List (Val Nat Post (Part Nat Post))}
    (done : run (composed (ofPipeline examplePipeline []) (ofSources examplePipeline.sources true)
      (exampleCrew hydrators spawned backwards cancelled dropped)) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ lost : Nat → Bool, (∀ i, lost i = true ↔ Cancelled { cancelled := cancelled } (exampleTeam hydrators spawned)
        ((exampleModel hydrators).query q) i) ∧
      v = ResponseV ((without (exampleModel hydrators) lost).execute q) := by
  have o : ModelsOuter Returns (ofPipeline examplePipeline []) (exampleModel hydrators) := by
    constructor <;> intros <;> exact .pure _
  obtain ⟨lost, _, spec, e, -⟩ := composed_finished o.gives (p := exampleModel hydrators) (T := exampleTeam hydrators spawned)
    (ofSources_models _ _).gives (exampleCrew_sorts hydrators spawned backwards cancelled dropped) ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩ (fun _ => rfl) q done
  exact ⟨lost, spec, e⟩

def shown (r : Delivery.Result Nat Post) : Ended := .response r.query r.retrieved r.filtered r.selected

/-- The kernel computes both sides. With task 1 cancelled, the response is that of the model without hydrator 2,
which is the second one that is on. -/
theorem example_model :
    (∀ spawned backwards : Bool, (outcome (exampleCrew exampleHydrators spawned backwards)).1 =
      shown ((exampleModel exampleHydrators).execute 0)) ∧
    (outcome (exampleCrew exampleHydrators true true (fun k => k == 1))).1 =
      shown ((without (exampleModel exampleHydrators) (· == 2)).execute 0) := by decide +kernel

/-! ## Why the assumptions are there

Each assumption of `composed_delivery` about the hydrators is needed. The runs below are of the same text. -/

/-- **Snapshot.** Two hydrators mark the text that they read. Both read the empty text, so the second replaces the
mark of the first. If each read what the one before it wrote, the text would be `ab`. -/
theorem snapshot_in_runner : ∀ spawned : Bool,
    (outcome (exampleCrew [.one (mark "a"), .one (mark "b")] spawned)).1 =
      .response 160 [(1, "b"), (2, "b"), (3, "b"), (4, "b")] [(3, "b")] [(4, "bspq"), (2, "bspq")] ∧
    Hydration.chained [.one (mark "a"), .one (mark "b")] 160 [(1, "")] = [(1, "ab")] := by decide +kernel

/-- **A failed answer does not undo the others.** `partly` answers candidate 2 with an error. The other three keep its
update in the response, and the request goes on as if nothing had failed. So the hydrator does not count as one that
contributed nothing: without it no candidate has a `b`. One with the wrong number of answers does contribute nothing. -/
theorem partial_in_runner : ∀ spawned : Bool,
    outcome (exampleCrew [.one (partly "b")] spawned) =
      (.response 160 [(1, "b"), (2, ""), (3, "b"), (4, "b")] [(3, "b")] [(4, "bspq"), (2, "spq")], order ++ ["name"]) ∧
    (outcome (exampleCrew [] spawned)).1 =
      .response 160 [(1, ""), (2, ""), (3, ""), (4, "")] [(3, "")] [(4, "spq"), (2, "spq")] ∧
    outcome (exampleCrew [.one (wrongLength "y")] spawned) = outcome (exampleCrew [] spawned) := by decide +kernel

/-- **A cancelled task** changes the response, and nothing reports it. Task 1 is that of `partly "b"`, the second
hydrator that is on. So `kept` is needed. `composed_finished` says what the response is instead. A pipeline that
does not spawn cannot lose a task. -/
theorem cancelled_in_runner :
    outcome (exampleCrew exampleHydrators true true (fun k => k == 1)) =
      (.response 160 [(1, "ac"), (2, "ac"), (3, "ac"), (4, "ac")] [(3, "ac")] [(4, "acspq"), (2, "acspq")],
        order ++ ["name"]) ∧
    outcome (exampleCrew exampleHydrators false true (fun k => k == 1)) = outcome (exampleCrew exampleHydrators false) := by
  decide +kernel

/-- **A panic ends the request**, while `Delivery` returns a response for every pipeline. So `calm` is needed. Only a
hydrator whose task was cancelled, or that is off, may panic. -/
theorem panic_ends_request :
    (∀ spawned : Bool, outcome (exampleCrew [.one (append "a"), .one panicking] spawned) = (.panicked, order.take 5)) ∧
    (outcome (exampleCrew [.one (append "a"), .one panicking] true (cancelled := fun k => k == 1))).1 =
      .response 160 [(1, "a"), (2, "a"), (3, "a"), (4, "a")] [(3, "a")] [(4, "aspq"), (2, "aspq")] := by decide +kernel

/-- A hydrator that keeps state: it marks with `a` in the first request and with `b` later. -/
def moodyCrew : Crew Nat Post (Part Nat Post) :=
  { exampleCrew [] false with
    team := fun h => exampleTeam [.one (append (if (h.filter (·.name == "hydrate")).length ≤ 1 then "a" else "b"))] false }

/-- **State.** The same query gets another response after an earlier request. So no `Delivery` pipeline gives the
responses of this one, and `steady` is needed. `composed_flow` applies to both requests. -/
theorem state_in_runner :
    let request := fun h => run (composed (ofPipeline examplePipeline []) (ofSources examplePipeline.sources true) moodyCrew)
      Src.executeStages [.self, .query 0] h
    ¬ ∃ p : Delivery.Pipeline Nat Post, ∀ h, ∃ t, request h = .ok (ResponseV (p.execute 0), []) t := by
  intro request
  rintro ⟨p, e⟩
  let first := fun o : Out Nat Post (Part Nat Post) (Val Nat Post (Part Nat Post) × List (Val Nat Post (Part Nat Post))) =>
    match o with
    | .ok (.struct _ [(_, .cands r), _, _, _], _) _ => r
    | _ => []
  have a : first (request []) = [(1, "a"), (2, "a"), (3, "a"), (4, "a")] := by decide +kernel
  have b : first (request [onSelf "hydrate" []]) = [(1, "b"), (2, "b"), (3, "b"), (4, "b")] := by decide +kernel
  obtain ⟨t, x⟩ := e []
  obtain ⟨u, y⟩ := e [onSelf "hydrate" []]
  rw [x] at a
  rw [y] at b
  have : [(1, "a"), (2, "a"), (3, "a"), (4, "a")] = [(1, "b"), (2, "b"), (3, "b"), (4, "b")] := a.symm.trans b
  exact absurd this (by decide)

/-- **A stage that never returns** ends the calls there. So `stays` is needed. -/
theorem dropped_in_runner :
    outcome (exampleCrew exampleHydrators false (dropped := "hydrate_query")) = (.silent, order.take 2) ∧
    outcome (exampleCrew exampleHydrators false (dropped := "hydrate_dependent_query")) = (.silent, order.take 3) ∧
    outcome (exampleCrew exampleHydrators true (dropped := "hydrate")) = (.silent, order.take 5) ∧
    outcome (exampleCrew exampleHydrators true (dropped := "hydrate_post_selection")) = (.silent, order.take 10) := by
  decide +kernel

end RunnerComposition
