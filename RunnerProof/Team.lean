import Hydration

/-!
The four hydration stages in one pipeline.

`HydrationProof` runs each stage in a context of its own, with one list of components that answers every list
the stage could ask for. So a stage that asked for the wrong list would satisfy the same theorem. Here one context
holds the whole pipeline: `query_hydrators`, `dependent_query_hydrators`, `hydrators`, `spawned_hydrators` and
`post_selection_hydrators` give components of different kinds. All four stages run in it. Their results are those
that `Hydration.lean` proves for the separate contexts.
-/
namespace RunnerProof
open Bridge (Rs)
open HydrationProof
open Hydration (Part after calm applied mapM_futOf)
variable {Q C : Type}

/-- The hydrators of a pipeline. `spawned q`: `spawned_hydrators(q)` is `Some`, with the list `hydrators`. In the
release it is `None`, or `Some(Arc::clone(&self.hydrators))` in `PhoenixCandidatePipeline`. -/
structure Team (Q C : Type) where
  query : List (QueryComp Q) := []
  dependent : List (QueryComp Q) := []
  hydrators : List (Part Q C) := []
  spawned : Q → Bool := fun _ => false
  post : List (Part Q C) := []

/-- A list of `n` components, known by their kind and number. -/
abbrev handles (kind : String) (n : Nat) : Val Q C := .list ((List.range n).map (.obj kind))

/-- A method of the pipeline without arguments. -/
def given (v : Val Q C) : Fun Q C := fun vs s => match vs with
  | [] => .ok v s
  | _ => .stuck "arguments"

/-- The components. Their own parsed methods come from `HydrationProof`. -/
def Team.parts (T : Team Q C) (S : Sched Q C) : Ctx Q C where
  sched := S
  fuel := T.hydrators.length + 1
  meth k m :=
    if k = "query" then (queryCtx C T.query).meth "query" m
    else if k = "dependent" then (queryCtx C T.dependent).meth "query" m
    else if k = "hydrator" then (Hydration.link S T.hydrators).meth "hydrator" m
    else if k = "post" then (Hydration.link S T.post).meth "hydrator" m
    else if k = "pipeline" ∧ m = "name" then some fun _ => nameM
    else none

/-- `spawned_hydrators`. -/
def Team.shared (T : Team Q C) : Fun Q C := fun vs s => match vs with
  | [.qry q] => .ok (if T.spawned q then .some (handles "hydrator" T.hydrators.length) else .none) s
  | _ => .stuck "arguments"

/-- The pipeline itself: its lists, and the parsed `run_hydrators` and `run_spawned_hydrators`. -/
def Team.pipeline (T : Team Q C) (S : Sched Q C) : Ctx Q C :=
  { T.parts S with
    meth := fun k m =>
      if k = "pipeline" ∧ m = "run_hydrators" then
        some fun i vs s => callFn (T.parts S) Src.runHydrators (.obj "pipeline" i :: vs) s
      else if k = "pipeline" ∧ m = "run_spawned_hydrators" then
        some fun i vs s => callFn (T.parts S) Src.runSpawnedHydrators (.obj "pipeline" i :: vs) s
      else if k = "pipeline" ∧ m = "query_hydrators" then
        some fun _ => given (handles "query" T.query.length)
      else if k = "pipeline" ∧ m = "dependent_query_hydrators" then
        some fun _ => given (handles "dependent" T.dependent.length)
      else if k = "pipeline" ∧ m = "hydrators" then
        some fun _ => given (handles "hydrator" T.hydrators.length)
      else if k = "pipeline" ∧ m = "post_selection_hydrators" then
        some fun _ => given (handles "post" T.post.length)
      else if k = "pipeline" ∧ m = "spawned_hydrators" then
        some fun _ => T.shared
      else (T.parts S).meth k m }

/-! ## The components do what `HydrationProof` says -/

theorem parts_hydrators (T : Team Q C) (S : Sched Q C) :
    Linked (T.parts S) "hydrator" (T.hydrators.map Part.comp) :=
  have L := Hydration.linked S T.hydrators
  ⟨L.enable, L.fetch, L.apply⟩

theorem parts_post (T : Team Q C) (S : Sched Q C) : Linked (T.parts S) "post" (T.post.map Part.comp) :=
  have L := Hydration.linked S T.post
  ⟨L.enable, L.fetch, L.apply⟩

/-- The methods of the query hydrators of kind `kind` in `G` behave as `hs` says. -/
structure Asks (G : Ctx Q C) (kind : String) (hs : List (QueryComp Q)) : Prop where
  enable : ∃ f, G.meth kind "enable" = some f ∧
    ∀ (i : Nat) h q s, hs[i]? = some h → f i [.qry q] s = .ok (.bool (h.enable q)) s
  run : ∃ f, G.meth kind "run" = some f ∧
    ∀ (i : Nat) h q t s, hs[i]? = some h → f i [.qry q, stage t] s = .ok (futOf ((h.hydrate q).map encQ)) s
  update : ∃ f, G.meth kind "update" = some f ∧
    ∀ (i : Nat) h a q r s, hs[i]? = some h → s.cells[a]? = some (.qry q) →
      f i [.ref a none, .qry r] s = .ok .unit { s with cells := s.cells.set a (.qry (h.update q r)) }

theorem queryCtx_asks (hs : List (QueryComp Q)) : Asks (queryCtx C hs) "query" hs where
  enable := ⟨_, rfl, fun i h q s hi => by simp only [hi]⟩
  run := ⟨_, rfl, fun i h q t s hi => query_run_run hs i h hi q t s⟩
  update := ⟨_, rfl, fun i h a q r s hi hs => by simp only [hi, hs]⟩

theorem pipeline_query (T : Team Q C) (S : Sched Q C) : Asks (T.pipeline S) "query" T.query :=
  have L := queryCtx_asks (C := C) T.query
  ⟨L.enable, L.run, L.update⟩

theorem pipeline_dependent (T : Team Q C) (S : Sched Q C) : Asks (T.pipeline S) "dependent" T.dependent :=
  have L := queryCtx_asks (C := C) T.dependent
  ⟨L.enable, L.run, L.update⟩

/-! ## `run_hydrators` for components of any kind

`HydrationProof.run_hydrators_run` with a kind of components in place of `"hydrator"`. -/

theorem run_hydrators_kind {G : Ctx Q C} {hs : List (Comp Q C)} {kind : String} (L : Linked G kind hs) (q : Q)
    (cs : List C) (t : String) (s : St Q C) :
    callFn G Src.runHydrators [.obj "pipeline" 0, .qry q, cands cs, handles kind hs.length, stage t] s =
    .ok (futOf (((enabledIds hs q).mapM (fetched hs q cs)).map fun _ => cands (merge hs q cs (enabledIds hs q)))) s := by
  obtain ⟨en, hen, en_run⟩ := L.enable
  obtain ⟨fe, hfe, fe_run⟩ := L.fetch
  obtain ⟨ap, hap, ap_run⟩ := L.apply
  simp only [cands] at fe_run
  simp [hyd, Src.runHydrators]
  rw [filterF_map (.obj kind) (fun i => (hs[i]?).any (·.enable q)),
    show (List.range hs.length).filter _ = enabledIds hs q from rfl]
  · simp [hyd]
    rw [mapF_map (.obj kind) (fun i => futOf (fetched hs q cs i))]
    · simp only [hyd, outcomes_map]
      cases m : (enabledIds hs q).mapM (fetched hs q cs) with
      | none => simp [hyd]
      | some outs =>
        obtain ⟨len, get⟩ := mapM_get _ m
        simp [hyd]
        rw [forLoop_steps (fun k => { cells := [cands (merge hs q cs ((enabledIds hs q).take k))], log := s.log })
          (enabledIds hs q).length (by simp [len]) (by simp [merge, cands])]
        · simp [hyd]
        · intro k hk
          have hk : k < (enabledIds hs q).length := by simpa [len] using hk
          have ho : k < outs.length := by omega
          left
          obtain ⟨x, hx, -⟩ := enabled_get (List.getElem_mem hk)
          have go := get k _ (List.getElem?_eq_getElem hk)
          rw [List.getElem?_eq_getElem ho] at go
          have go' : x.fetch q cs = some outs[k] := by rw [go]; simp [fetched, hx]
          have R := fun l => ap_run _ x q cs (merge hs q cs ((enabledIds hs q).take k)) _ 0
            { cells := [cands (merge hs q cs ((enabledIds hs q).take k))], log := l } hx go' rfl
          simp only [cands] at R
          have e : merge hs q cs ((enabledIds hs q).take (k+1)) =
              x.apply q (merge hs q cs ((enabledIds hs q).take k)) outs[k] := by
            rw [List.take_succ_eq_append_getElem hk, merge, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [applyAt, hx, ← go]; rfl
          simp [hyd, hap, R, e, St.put]
    · intro i hi
      obtain ⟨x, hx, -⟩ := enabled_get hi
      simp [hyd, hfe, fe_run i x _ _ _ _ hx, fetched, hx]
  · intro i hi
    simp at hi
    simp [hyd, hen, en_run i hs[i] _ _ (List.getElem?_eq_getElem hi), hi]

/-! ## The stages -/

/-- **`hydrate`**, in the pipeline. It returns `Hydration.after`, or panics if a hydrator that counts does. -/
theorem hydrate_in (T : Team Q C) (S : Sched Q C) (hS : SortsByKey S.unstable) (q : Q) (cs : List C) (s : St Q C) :
    callFn (T.pipeline S) Src.hydrate [.obj "pipeline" 0, .qry q, cands cs] s =
      .ok (if calm S T.hydrators (T.spawned q) q cs then .fut (cands (after S T.hydrators (T.spawned q) q cs))
        else .futPanic) s := by
  have F : (enabledIds (T.hydrators.map Part.comp) q).length < (T.parts S).fuel := by
    have := List.length_filter_le (fun i => ((T.hydrators.map Part.comp)[i]?).any (·.enable q))
      (List.range (T.hydrators.map Part.comp).length)
    simp only [List.length_range, List.length_map] at this
    simp only [Team.parts, enabledIds, List.length_map]; omega
  have A := fun s => run_hydrators_kind (parts_hydrators T S) q cs "PipelineStage::Hydrator" s
  have B := fun s => run_spawned_run (parts_hydrators T S) hS ⟨_, rfl, fun _ => rfl⟩ q cs "PipelineStage::Hydrator" s F
  have e : (handle : Nat → Val Q C) = .obj "hydrator" := rfl
  simp only [cands, handles, List.length_map, e, show (T.parts S).sched = S from rfl] at A B
  rw [calm, ← mapM_futOf]
  unfold after applied
  cases sp : T.spawned q
  · simp only [Bool.false_eq_true, ite_false]
    cases m : (enabledIds (T.hydrators.map Part.comp) q).mapM (fetched (T.hydrators.map Part.comp) q cs) <;> rw [m] at A <;>
      simp [hyd, Src.hydrate, Team.pipeline, Team.shared, given, sp, A]
  · simp only [ite_true]
    cases m : (survivors S (enabledIds (T.hydrators.map Part.comp) q)).mapM (fetched (T.hydrators.map Part.comp) q cs) <;>
      rw [m] at B <;> simp [hyd, Src.hydrate, Team.pipeline, Team.shared, handles, sp, B]

/-- **`hydrate_post_selection`**, in the pipeline. It has no spawned variant, so no task can be cancelled. -/
theorem hydrate_post_in (T : Team Q C) (S : Sched Q C) (q : Q) (cs : List C) (s : St Q C) :
    callFn (T.pipeline S) Src.hydratePostSelection [.obj "pipeline" 0, .qry q, cands cs] s =
      .ok (if calm S T.post false q cs then .fut (cands (after S T.post false q cs)) else .futPanic) s := by
  have A := fun s => run_hydrators_kind (parts_post T S) q cs "PipelineStage::PostSelectionHydrator" s
  simp only [cands, handles, List.length_map] at A
  rw [calm, ← mapM_futOf]
  unfold after applied
  simp only [Bool.false_eq_true, ite_false]
  cases m : (enabledIds (T.post.map Part.comp) q).mapM (fetched (T.post.map Part.comp) q cs) <;> rw [m] at A <;>
    simp [hyd, Src.hydratePostSelection, Team.pipeline, given, A]

/-- Both query stages end like this. It is the macro of `HydrationProof/Pipeline.lean` for components of any kind. -/
macro "asks_stage" L:term:max kind:term:max hs:term:max q:term:max s:term:max : tactic => `(tactic| (
  obtain ⟨en, hen, en_run⟩ := ($L).enable
  obtain ⟨ru, hru, ru_run⟩ := ($L).run
  obtain ⟨up, hup, up_run⟩ := ($L).update
  rw [filterF_map (.obj $kind) (fun i => (($hs)[i]?).any (·.enable $q)),
    show (List.range ($hs).length).filter _ = queryIds $hs $q from rfl]
  · simp [hyd]
    rw [mapF_map (.obj $kind) (fun i => futOf (($hs)[i]?.bind fun h => (QueryComp.hydrate h $q).map encQ))]
    · simp only [hyd, outcomes_map]
      have M := mapM_ids $hs (fun h => (QueryComp.hydrate h $q).map (encQ (C := C))) (queryIds $hs $q) query_ids_lt
      rw [show (queryIds $hs $q).filterMap (($hs)[·]?) = _ from ids_filterMap (QueryComp.enable · $q) $hs] at M
      have I := mapM_isSome (($hs).filter (QueryComp.enable · $q)) (QueryComp.hydrate · $q) (encQ (C := C))
      rw [← M] at I
      unfold queryResult
      rw [← query_fold]
      cases m : (queryIds $hs $q).mapM fun i => ($hs)[i]?.bind fun h => (QueryComp.hydrate h $q).map (encQ (C := C)) with
      | none =>
        rw [m] at I
        have : (($hs).filter (QueryComp.enable · $q)).mapM (QueryComp.hydrate · $q) = none := by simpa using I
        simp [hyd, this]
      | some outs =>
        rw [m] at I
        obtain ⟨qs, hq⟩ : ∃ qs, (($hs).filter (QueryComp.enable · $q)).mapM (QueryComp.hydrate · $q) = some qs := by
          simpa [Option.isSome_iff_exists] using I
        obtain ⟨len, get⟩ := mapM_get _ m
        simp [hyd, hq]
        rw [forLoop_steps (fun k => { cells := [.qry (((queryIds $hs $q).take k).foldl (queryStep $hs $q) $q)], log := ($s).log })
          (queryIds $hs $q).length (by simp [len]) (by simp)]
        · simp [hyd]
        · intro k hk
          have hk : k < (queryIds $hs $q).length := by simpa [len] using hk
          have ho : k < outs.length := by omega
          have hl := query_ids_lt _ (List.getElem_mem hk)
          have go := get k _ (List.getElem?_eq_getElem hk)
          rw [List.getElem?_eq_getElem ho, List.getElem?_eq_getElem hl] at go
          left
          have e : ((queryIds $hs $q).take (k+1)).foldl (queryStep $hs $q) $q =
              queryStep $hs $q (((queryIds $hs $q).take k).foldl (queryStep $hs $q) $q) (queryIds $hs $q)[k] := by
            rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl
          have U := fun r l => up_run _ _ 0 (((queryIds $hs $q).take k).foldl (queryStep $hs $q) $q) r
            { cells := [.qry (((queryIds $hs $q).take k).foldl (queryStep $hs $q) $q)], log := l } (List.getElem?_eq_getElem hl) rfl
          rcases h : (($hs)[(queryIds $hs $q)[k]]).hydrate $q with _ | r | r <;> simp [h] at go
          all_goals
            simp [hyd, go, encQ, e, queryStep, hl, QueryComp.toDelivery, h, Except.toOption, hup, U]
    · intro i hi
      have hl := query_ids_lt i hi
      have R := fun t s => ru_run i _ $q t s (List.getElem?_eq_getElem hl)
      simp only [stage] at R
      simp [hyd, hru, R, hl]
  · intro i hi
    simp at hi
    simp [hyd, hen, en_run i _ _ _ (List.getElem?_eq_getElem hi), hi]))

/-- **`hydrate_query`**, for query hydrators of any kind. -/
theorem hydrate_query_kind {G : Ctx Q C} {kind : String} {hs : List (QueryComp Q)} (L : Asks G kind hs)
    (all : G.meth "pipeline" "query_hydrators" = some fun _ => given (handles kind hs.length)) (q : Q) (s : St Q C) :
    callFn G Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = .ok (queryResult C hs q) s := by
  simp [hyd, Src.hydrateQuery, all, given]
  asks_stage L kind hs q s

theorem hydrate_dependent_kind {G : Ctx Q C} {kind : String} {hs : List (QueryComp Q)} (L : Asks G kind hs)
    (all : G.meth "pipeline" "dependent_query_hydrators" = some fun _ => given (handles kind hs.length)) (q : Q) (s : St Q C) :
    callFn G Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = .ok (queryResult C hs q) s := by
  by_cases ne : hs = []
  · subst ne
    simp [hyd, Src.hydrateDependentQuery, queryResult, Delivery.hydrateQuery, all, given]
  · simp [hyd, Src.hydrateDependentQuery, ne, all, given]
    asks_stage L kind hs q s

/-- None of the enabled query hydrators panics on `q`. -/
def answered (hs : List (QueryComp Q)) (q : Q) : Bool :=
  (hs.filter (QueryComp.enable · q)).all fun h => (h.hydrate q).isSome

/-- The query after the stage: every hydrator reads `q`, and the results that arrived are merged in list order. -/
abbrev asked (hs : List (QueryComp Q)) (q : Q) : Q := Delivery.hydrateQuery (hs.map QueryComp.toDelivery) q

theorem queryResult_eq (hs : List (QueryComp Q)) (q : Q) :
    (queryResult C hs q : Val Q C) = if answered hs q then .fut (.qry (asked hs q)) else .futPanic := by
  rw [queryResult, mapM_futOf]; rfl

theorem hydrate_query_in (T : Team Q C) (S : Sched Q C) (q : Q) (s : St Q C) :
    callFn (T.pipeline S) Src.hydrateQuery [.obj "pipeline" 0, .qry q] s =
      .ok (if answered T.query q then .fut (.qry (asked T.query q)) else .futPanic) s := by
  rw [hydrate_query_kind (pipeline_query T S) rfl, queryResult_eq]

theorem hydrate_dependent_in (T : Team Q C) (S : Sched Q C) (q : Q) (s : St Q C) :
    callFn (T.pipeline S) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s =
      .ok (if answered T.dependent q then .fut (.qry (asked T.dependent q)) else .futPanic) s := by
  rw [hydrate_dependent_kind (pipeline_dependent T S) rfl, queryResult_eq]

/-- **The same as in the contexts of `Hydration.lean`**, so its theorems are about these runs too. -/
theorem same_runs (T : Team Q C) (S : Sched Q C) (hS : SortsByKey S.unstable) (q : Q) (cs : List C) (s : St Q C) :
    callFn (T.pipeline S) Src.hydrateQuery [.obj "pipeline" 0, .qry q] s =
      callFn (queryCtx C T.query) Src.hydrateQuery [.obj "pipeline" 0, .qry q] s ∧
    callFn (T.pipeline S) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s =
      callFn (queryCtx C T.dependent) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s ∧
    callFn (T.pipeline S) Src.hydrate [.obj "pipeline" 0, .qry q, cands cs] s =
      Hydration.hydrate S T.hydrators (T.spawned q) q cs s ∧
    callFn (T.pipeline S) Src.hydratePostSelection [.obj "pipeline" 0, .qry q, cands cs] s =
      Hydration.hydratePost S T.post q cs s := by
  rw [hydrate_query_in, hydrate_dependent_in, hydrate_in T S hS, hydrate_post_in, hydrate_query_run,
    hydrate_dependent_query_run, Hydration.hydrate_stage S hS, Hydration.hydrate_post_stage, queryResult_eq, queryResult_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end RunnerProof
