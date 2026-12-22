import HydrationProof.Spawned

/-! The remaining stages of the pipeline that run components at the same time: the two hydration stages,
the sources and the query hydrators. Each is run from source and shown to compute a function of
`Delivery.lean`. -/
namespace HydrationProof
open Bridge (Rs)
variable {Q C : Type}

/-! ## Selecting components -/

theorem ids_filterMap {α} (p : α → Bool) (hs : List α) :
    ((List.range hs.length).filter fun i => (hs[i]?).any p).filterMap (hs[·]?) = hs.filter p := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    cases e : p h <;> simp [e, List.filterMap_map, Function.comp_def] <;> simpa using ih

/-- Folding over the numbers of components is folding over the components. -/
theorem foldl_ids {α β} (hs : List α) (f : β → α → β) (g : β → Nat → β)
    (h : ∀ b i, g b i = match hs[i]? with | some x => f b x | none => b) (ids : List Nat) (b : β) :
    ids.foldl g b = (ids.filterMap (hs[·]?)).foldl f b := by
  induction ids generalizing b with
  | nil => rfl
  | cons i ids ih => cases e : hs[i]? <;> simp [h, e, ih]

theorem mapM_ids {α β} (hs : List α) (f : α → Option β) (ids : List Nat) (h : ∀ i ∈ ids, i < hs.length) :
    ids.mapM (fun i => hs[i]?.bind f) = (ids.filterMap (hs[·]?)).mapM f := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have hi : i < hs.length := h i List.mem_cons_self
    simp only [List.mapM_cons, List.filterMap_cons, List.getElem?_eq_getElem hi, this, Option.bind_some]

/-! ## The hydration stages -/

/-- A component as `Delivery.lean` writes it. -/
def Comp.toDelivery (h : Comp Q C) : Delivery.Hydrator Q C where
  enable := h.enable
  Out := Option (Val Q C)
  fetch := h.fetch
  apply q cs o := match o with | some o => h.apply q cs o | none => cs
  len q cs o := by cases o <;> simp [h.len]

/-- Applying the outputs of the enabled hydrators in declaration order is `Delivery.runHydrators`. -/
theorem merge_enabled (hs : List (Comp Q C)) (q : Q) (cs : List C) :
    merge hs q cs (enabledIds hs q) = Delivery.runHydrators (hs.map Comp.toDelivery) q cs := by
  unfold merge Delivery.runHydrators
  rw [foldl_ids hs (fun acc h => h.toDelivery.apply q acc (h.toDelivery.fetch q cs)), enabledIds, ids_filterMap,
    List.filter_map, List.foldl_map]
  · rfl
  · intro b i
    unfold applyAt fetched
    cases hs[i]? with
    | none => rfl
    | some x => cases e : x.fetch q cs <;> simp [Comp.toDelivery, e]

/-- `run_hydrators` and `run_spawned_hydrators` give the same result if the runtime cancels no task. -/
theorem spawned_eq_plain {G : Ctx Q C} {hs : List (Comp Q C)} (L : Linked G "hydrator" hs)
    (hS : SortsByKey G.sched.unstable) (hC : ∀ k, G.sched.cancelled k = false)
    (hN : ∃ f, G.meth "pipeline" "name" = some f ∧ ∀ s, f 0 [] s = .ok (.str "name") s)
    (q : Q) (cs : List C) (t : String) (s : St Q C) (hF : (enabledIds hs q).length < G.fuel) :
    callFn G Src.runSpawnedHydrators [.obj "pipeline" 0, .qry q, cands cs,
        .list ((List.range hs.length).map handle), stage t] s =
      callFn G Src.runHydrators [.obj "pipeline" 0, .qry q, cands cs,
        .list ((List.range hs.length).map handle), stage t] s := by
  rw [run_spawned_run L hS hN q cs t s hF, run_hydrators_run L, survivors_all _ hC]

/-- **The parsed `hydrate`.** -/
theorem hydrate_run {G : Ctx Q C} {hs : List (Comp Q C)} (L : Linked G "hydrator" hs) (sp : Bool)
    (hS : SortsByKey G.sched.unstable)
    (hN : ∃ f, G.meth "pipeline" "name" = some f ∧ ∀ s, f 0 [] s = .ok (.str "name") s)
    (q : Q) (cs : List C) (s : St Q C) (hF : (enabledIds hs q).length < G.fuel) :
    let ids := if sp then survivors G.sched (enabledIds hs q) else enabledIds hs q
    callFn (hydrateCtx G hs.length sp) Src.hydrate [.obj "pipeline" 0, .qry q, cands cs] s =
      .ok (futOf ((ids.mapM (fetched hs q cs)).map fun _ => cands (merge hs q cs ids))) s := by
  have A := fun s => run_hydrators_run L q cs "PipelineStage::Hydrator" s
  have B := fun s => run_spawned_run L hS hN q cs "PipelineStage::Hydrator" s hF
  simp only [cands] at A B
  cases sp
  · intro ids
    have ids_eq : ids = enabledIds hs q := rfl
    clear_value ids
    subst ids_eq
    cases m : (enabledIds hs q).mapM (fetched hs q cs) <;> rw [m] at A <;>
      simp [hyd, Src.hydrate, hydrateCtx, A]
  · intro ids
    have ids_eq : ids = survivors G.sched (enabledIds hs q) := rfl
    clear_value ids
    subst ids_eq
    cases m : (survivors G.sched (enabledIds hs q)).mapM (fetched hs q cs) <;> rw [m] at B <;>
      simp [hyd, Src.hydrate, hydrateCtx, B]

/-- **The parsed `hydrate_post_selection`.** It has no spawned variant. -/
theorem hydrate_post_selection_run {G : Ctx Q C} {hs : List (Comp Q C)} (L : Linked G "hydrator" hs) (sp : Bool)
    (q : Q) (cs : List C) (s : St Q C) :
    callFn (hydrateCtx G hs.length sp) Src.hydratePostSelection [.obj "pipeline" 0, .qry q, cands cs] s =
      .ok (futOf (((enabledIds hs q).mapM (fetched hs q cs)).map fun _ => cands (merge hs q cs (enabledIds hs q)))) s := by
  have A := fun s => run_hydrators_run L q cs "PipelineStage::PostSelectionHydrator" s
  simp only [cands] at A
  cases m : (enabledIds hs q).mapM (fetched hs q cs) <;> rw [m] at A <;>
    simp [hyd, Src.hydratePostSelection, hydrateCtx, A]

/-! ## Query hydrators -/

section
variable (hs : List (QueryComp Q))
@[hyd] theorem queryCtx_run : (queryCtx C hs).meth "query" "run" =
    some fun i vs s => callFn (queryOwn C hs) Src.queryRun (.obj "query" i :: vs) s := rfl
@[hyd] theorem queryCtx_all : (queryCtx C hs).meth "pipeline" "query_hydrators" =
    some fun _ _ s => .ok (.list ((List.range hs.length).map queryHandle)) s := rfl
@[hyd] theorem queryCtx_dependent : (queryCtx C hs).meth "pipeline" "dependent_query_hydrators" =
    some fun _ _ s => .ok (.list ((List.range hs.length).map queryHandle)) s := rfl
@[hyd] theorem queryCtx_enable : (queryCtx C hs).meth "query" "enable" = some fun i vs s => match hs[i]?, vs with
    | some h, [.qry q] => .ok (.bool (h.enable q)) s
    | _, _ => .stuck "enable" := rfl
@[hyd] theorem queryCtx_update : (queryCtx C hs).meth "query" "update" = some fun i vs s => match hs[i]?, vs with
    | some h, [.ref a none, .qry r] => match s.cells[a]? with
      | some (.qry q) => .ok .unit { s with cells := s.cells.set a (.qry (h.update q r)) }
      | _ => .stuck "update"
    | _, _ => .stuck "update" := rfl
end

theorem query_run_run (hs : List (QueryComp Q)) (i : Nat) (h : QueryComp Q) (hi : hs[i]? = some h) (q : Q)
    (t : String) (s : St Q C) :
    callFn (queryOwn C hs) Src.queryRun [.obj "query" i, .qry q, stage t] s =
      .ok (futOf ((h.hydrate q).map encQ)) s := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
  rcases e : h.hydrate q with _ | e | v <;>
    simp [hyd, Src.queryRun, queryOwn, h1, h2, e, encQ]

/-- The numbers of the enabled query hydrators. -/
def queryIds (hs : List (QueryComp Q)) (q : Q) : List Nat :=
  (List.range hs.length).filter fun i => (hs[i]?).any (·.enable q)

/-- Merge the result of hydrator `i` into `acc`. `q` is the query as it was on entry. -/
def queryStep (hs : List (QueryComp Q)) (q acc : Q) (i : Nat) : Q :=
  match hs[i]? with
  | some h => match h.toDelivery.run q with
    | some r => h.toDelivery.update acc r
    | none => acc
  | none => acc

theorem query_fold (hs : List (QueryComp Q)) (q : Q) :
    (queryIds hs q).foldl (queryStep hs q) q = Delivery.hydrateQuery (hs.map QueryComp.toDelivery) q := by
  unfold Delivery.hydrateQuery
  rw [foldl_ids hs (fun acc h => match h.toDelivery.run q with
    | some r => h.toDelivery.update acc r
    | none => acc) (queryStep hs q) (fun b i => by unfold queryStep; cases hs[i]? <;> rfl), queryIds, ids_filterMap, List.filter_map, List.foldl_map]
  rfl

theorem query_ids_lt {hs : List (QueryComp Q)} {q : Q} : ∀ i ∈ queryIds hs q, i < hs.length := fun i h => by
  simpa using (List.mem_filter.mp h).1

theorem mapM_isSome {α β γ} (xs : List α) (f : α → Option β) (g : β → γ) :
    (xs.mapM fun x => (f x).map g).isSome = (xs.mapM f).isSome := by
  rw [mapM_all, mapM_all]; simp

/-- What the pipeline does with the query hydrators `hs`. -/
def queryResult (C : Type) (hs : List (QueryComp Q)) (q : Q) : Val Q C :=
  futOf (((hs.filter (QueryComp.enable · q)).mapM (QueryComp.hydrate · q)).map fun _ =>
    .qry (Delivery.hydrateQuery (hs.map QueryComp.toDelivery) q))

/-- Both query stages end like this. -/
macro "query_stage" hs:term:max q:term:max s:term:max R:term:max : tactic => `(tactic| (
  rw [filterF_map queryHandle (fun i => (($hs)[i]?).any (·.enable $q)),
    show (List.range ($hs).length).filter _ = queryIds $hs $q from rfl]
  · simp [hyd]
    rw [mapF_map queryHandle (fun i => futOf (($hs)[i]?.bind fun h => (QueryComp.hydrate h $q).map encQ))]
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
          rcases h : (($hs)[(queryIds $hs $q)[k]]).hydrate $q with _ | r | r <;> simp [h] at go
          all_goals
            simp [hyd, go, encQ, e, queryHandle, queryStep, hl, QueryComp.toDelivery, h, Except.toOption]
    · intro i hi
      have hl := query_ids_lt i hi
      have R := fun t s => $R i _ (List.getElem?_eq_getElem hl) t s
      simp [hyd, queryHandle, R, hl]
  · intro i hi
    simp at hi
    simp [hyd, queryHandle, hi]))

/-- **The parsed `hydrate_query`.** Every hydrator reads the query as it was on entry. The successful results
are merged in declaration order. -/
theorem hydrate_query_run (hs : List (QueryComp Q)) (q : Q) (s : St Q C) :
    callFn (queryCtx C hs) Src.hydrateQuery [.obj "pipeline" 0, .qry q] s = .ok (queryResult C hs q) s := by
  have R := fun i h hi t (s : St Q C) => query_run_run hs i h hi q t s
  simp only [stage] at R
  simp [hyd, Src.hydrateQuery]
  query_stage hs q s R

/-- **The parsed `hydrate_dependent_query`** does the same. -/
theorem hydrate_dependent_query_run (hs : List (QueryComp Q)) (q : Q) (s : St Q C) :
    callFn (queryCtx C hs) Src.hydrateDependentQuery [.obj "pipeline" 0, .qry q] s = .ok (queryResult C hs q) s := by
  have R := fun i h hi t (s : St Q C) => query_run_run hs i h hi q t s
  simp only [stage] at R
  by_cases ne : hs = []
  · subst ne
    simp [hyd, Src.hydrateDependentQuery, queryResult, Delivery.hydrateQuery]
  · simp [hyd, Src.hydrateDependentQuery, ne]
    query_stage hs q s R

end HydrationProof
