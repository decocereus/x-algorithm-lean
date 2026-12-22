import RunnerProof.Team
import StageRunner

/-!
The runner of `StageProof`, with its four hydration stages run by the evaluator of `HydrationProof`.

`execute_stages` calls `self.hydrate(..)` and awaits it. In `StageProof` such a call is an event that a `World`
answers. Here the answer is a run of the parsed `hydrate` in the pipeline of `Team.lean`:

* The arguments of the event are translated and given to the function. Nothing else is.
* The function returns a future. One that finishes is the answer. One that panics is a panic, because `.await`
  raises it. Any other result is `stuck`.
* A request can also be dropped while it waits, or a component may never finish. `Crew.dropped` decides that, and
  the call then never returns.
-/
namespace RunnerProof
open Bridge (Rs)
open StageProof
variable {Q C K : Type}

abbrev HVal (Q C : Type) := HydrationProof.Val Q C

/-- An argument for `HydrationProof`. The stages take the query and candidates only. -/
def encode : Val Q C K → Option (HVal Q C)
  | .query q => some (.qry q)
  | .cands cs => some (HydrationProof.cands cs)
  | _ => none

/-- A result of a stage. -/
def decode : HVal Q C → Option (Val Q C K)
  | .qry q => some (.query q)
  | .list us => (HydrationProof.uncands us).map .cands
  | _ => none

theorem decode_cands (cs : List C) : decode (K := K) (HydrationProof.cands (Q := Q) cs) = some (.cands cs) := by
  simp [decode, HydrationProof.cands, HydrationProof.uncands_map]

/-- What `.await` makes of a call of an async function. -/
def awaited : HydrationProof.Res Q C (HVal Q C) → M Q C K (Val Q C K × List (Val Q C K))
  | .ok (.fut v) _ => match decode v with
    | some w => pure (w, [])
    | none => stuck
  | .ok .futPanic _ => panic
  | _ => stuck

/-- Call the parsed method `f` of the pipeline and await it. -/
def runStage (T : Team Q C) (S : HydrationProof.Sched Q C) (f : Rs) (as : List (Val Q C K)) :
    M Q C K (Val Q C K × List (Val Q C K)) :=
  match as.mapM encode with
  | some vs => awaited (HydrationProof.callFn (T.pipeline S) f (.obj "pipeline" 0 :: vs) {})
  | none => stuck

/-- What the four stages leave open. Each part may depend on all calls made before, the current one included. So
the stages may meet different components, finish orders and cancelled tasks, and a component may answer
differently in the next request. Within one stage the components are fixed. -/
structure Crew (Q C K : Type) where
  team : Trace Q C K → Team Q C
  sched : Trace Q C K → HydrationProof.Sched Q C := fun _ => {}
  /-- The stage does not come back: a component never finishes, or the request is dropped. -/
  dropped : Trace Q C K → Bool := fun _ => false

/-- The documented contract of `sort_unstable_by_key`. -/
def Crew.Sorts (H : Crew Q C K) : Prop := ∀ h, HydrationProof.SortsByKey (H.sched h).unstable

def Crew.run (H : Crew Q C K) (f : Rs) (as : List (Val Q C K)) : M Q C K (Val Q C K × List (Val Q C K)) := fun h =>
  if H.dropped h then .never [] else runStage (H.team h) (H.sched h) f as h

/-- Answer the four hydration stages by running their text. All other calls go to `outer`. -/
def Crew.link (H : Crew Q C K) (outer : World Q C K) : World Q C K := fun e =>
  match e.who with
  | .self =>
    if e.name = "hydrate_query" then H.run HydrationProof.Src.hydrateQuery e.args
    else if e.name = "hydrate_dependent_query" then H.run HydrationProof.Src.hydrateDependentQuery e.args
    else if e.name = "hydrate" then H.run HydrationProof.Src.hydrate e.args
    else if e.name = "hydrate_post_selection" then H.run HydrationProof.Src.hydratePostSelection e.args
    else outer e
  | _ => outer e

/-! ## What the stages do -/

/-- How a stage ends: the request is gone, or a component that counts panicked, or the stage gives `a`. -/
def ends {α : Type} (dropped calm : Bool) (a : α) : M Q C K α := fun _ =>
  if dropped then .never [] else if calm then .ok a [] else .panic []

/-- A stage of query hydrators. All read `q`. One panic is a panic of the stage. -/
def Crew.ask (H : Crew Q C K) (list : Team Q C → List (HydrationProof.QueryComp Q)) (q : Q) : M Q C K Q := fun h =>
  let hs := list (H.team h)
  ends (H.dropped h) (answered hs q) (asked hs q) h

/-- `hydrate`. `Hydration.after` applies the outputs that arrived in list order. All were made from `cs`. -/
def Crew.hydrate (H : Crew Q C K) (q : Q) (cs : List C) : M Q C K (List C) := fun h =>
  let T := H.team h
  ends (H.dropped h) (Hydration.calm (H.sched h) T.hydrators (T.spawned q) q cs)
    (Hydration.after (H.sched h) T.hydrators (T.spawned q) q cs) h

/-- `hydrate_post_selection`. It never spawns. -/
def Crew.hydratePost (H : Crew Q C K) (q : Q) (cs : List C) : M Q C K (List C) := fun h =>
  let T := H.team h
  ends (H.dropped h) (Hydration.calm (H.sched h) T.post false q cs) (Hydration.after (H.sched h) T.post false q cs) h

/-- From a run of `HydrationProof` to an answer in the runner. -/
theorem run_ends {α : Type} (H : Crew Q C K) (f : Rs) (as : List (Val Q C K)) (vs : List (HVal Q C)) (e : as.mapM encode = some vs)
    (calm : Trace Q C K → Bool) (v : Trace Q C K → HVal Q C) (g : α → Val Q C K) (a : Trace Q C K → α)
    (r : ∀ h, HydrationProof.callFn ((H.team h).pipeline (H.sched h)) f (.obj "pipeline" 0 :: vs) {} =
      .ok (if calm h then .fut (v h) else .futPanic) {})
    (d : ∀ h, decode (v h) = some (g (a h))) :
    H.run f as = gives g fun h => ends (H.dropped h) (calm h) (a h) h := by
  funext h
  show _ = (match ends (H.dropped h) (calm h) (a h) h with
    | .ok a t => ((pure (g a, []) : M Q C K _) (h ++ t)).after t
    | .panic t => .panic t | .never t => .never t | .stuck => .stuck)
  simp only [Crew.run, runStage, e, r, ends]
  cases H.dropped h <;> cases calm h <;> simp [awaited, d, StageProof.panic, pure_def]

/-! **The four texts.** Each run is one of the three outcomes above, for every history. -/

theorem query_runs (H : Crew Q C K) (q : Q) :
    H.run HydrationProof.Src.hydrateQuery [.query q] = gives .query (H.ask Team.query q) :=
  run_ends H _ _ _ rfl _ _ .query _ (fun h => hydrate_query_in (H.team h) (H.sched h) q {}) fun _ => rfl

theorem dependent_runs (H : Crew Q C K) (q : Q) :
    H.run HydrationProof.Src.hydrateDependentQuery [.query q] = gives .query (H.ask Team.dependent q) :=
  run_ends H _ _ _ rfl _ _ .query _ (fun h => hydrate_dependent_in (H.team h) (H.sched h) q {}) fun _ => rfl

theorem hydrate_runs (H : Crew Q C K) (sorts : H.Sorts) (q : Q) (cs : List C) :
    H.run HydrationProof.Src.hydrate [.query q, .cands cs] = gives .cands (H.hydrate q cs) :=
  run_ends H _ _ _ rfl _ _ .cands _ (fun h => hydrate_in (H.team h) (H.sched h) (sorts h) q cs {}) fun _ => decode_cands _

theorem post_runs (H : Crew Q C K) (q : Q) (cs : List C) :
    H.run HydrationProof.Src.hydratePostSelection [.query q, .cands cs] = gives .cands (H.hydratePost q cs) :=
  run_ends H _ _ _ rfl _ _ .cands _ (fun h => hydrate_post_in (H.team h) (H.sched h) q cs {}) fun _ => decode_cands _

/-! ## In the runner -/

/-- The names of the four stages. -/
def stageNames : List String := ["hydrate_query", "hydrate_dependent_query", "hydrate", "hydrate_post_selection"]

theorem link_rest (H : Crew Q C K) (G : World Q C K) (e : Event Q C K) (h : e.name ∉ stageNames) : H.link G e = G e := by
  simp only [stageNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold Crew.link
  split <;> simp [h]

theorem link_component (H : Crew Q C K) (G : World Q C K) (e : Event Q C K) (h : e.who ≠ .self) : H.link G e = G e := by
  unfold Crew.link
  split
  · contradiction
  · rfl

/-- The stages `S` with the four hydration stages of `H`. -/
def _root_.StageProof.Stages.hydrated (S : Stages Q C K) (H : Crew Q C K) : Stages Q C K :=
  { S with
    hydrateQuery := H.ask Team.query
    hydrateDependentQuery := H.ask Team.dependent
    hydrate := H.hydrate
    hydratePost := H.hydratePost }

/-- **Any world that serves the runner still does after the four stages are answered by their text.** The
counterpart of `Serves.fetch`. -/
theorem _root_.StageProof.Serves.hydration {G : World Q C K} {S : Stages Q C K} (h : Serves G S) (H : Crew Q C K)
    (sorts : H.Sorts) : Serves (H.link G) (S.hydrated H) := by
  have o := fun e x => link_rest H G e x
  exact {
    hydrateQuery := query_runs H
    hydrateDependentQuery := dependent_runs H
    fetchCandidates := fun _ => (o _ (by simp [stageNames])).trans (h.fetchCandidates _)
    hydrate := hydrate_runs H sorts
    retain := fun _ => (o _ (by simp [stageNames])).trans (h.retain _)
    filter := fun _ _ => (o _ (by simp [stageNames])).trans (h.filter ..)
    score := fun _ _ => (o _ (by simp [stageNames])).trans (h.score ..)
    select := fun _ _ => (o _ (by simp [stageNames])).trans (h.select ..)
    hydratePost := post_runs H
    filterPost := fun _ _ => (o _ (by simp [stageNames])).trans (h.filterPost ..)
    resultSize := fun _ => (o _ (by simp [stageNames])).trans (h.resultSize _)
    finalize := fun _ _ => (o _ (by simp [stageNames])).trans (h.finalize ..)
    sideEffects := fun _ _ _ => (o _ (by simp [stageNames])).trans (h.sideEffects ..)
    now := (o _ (by simp [stageNames])).trans h.now
    size := fun _ => (o _ (by simp [stageNames])).trans (h.size _)
    name := (o _ (by simp [stageNames])).trans h.name
    emit := fun _ => (o _ (by simp [stageNames])).trans (h.emit _) }

/-- `L` with the four stages of `H` in place of its own. -/
def _root_.StageProof.Leaves.hydrated (L : Leaves Q C K) (H : Crew Q C K) : Leaves Q C K :=
  { L with
    hydrateQuery := H.ask Team.query
    hydrateDependentQuery := H.ask Team.dependent
    hydrate := H.hydrate
    hydratePost := H.hydratePost }

/-- **The whole runner.** `execute_stages` runs in this world with every stage it calls from its text: the four
hydration stages, `fetch_candidates`, both filter stages, `score`, `select` and `run_side_effects`. The parameters
are the components, the runtime and the hooks. The four hydration fields of `L` and its `fetchCandidates` are
never asked. -/
def composed (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) : World Q C K := H.link (L.withSources F)

theorem composed_serves (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (sorts : H.Sorts) :
    Serves (composed L F H) ((L.sourced F).hydrated H).stages :=
  (sourced_serves L F).hydration H sorts

/-- Running the four stages from their text is the same as answering them with `Crew.ask`, `Crew.hydrate` and
`Crew.hydratePost`. So every theorem about `Leaves.linked` applies to `(L.sourced F).hydrated H`. -/
theorem execute_composed (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) (sorts : H.Sorts) (q : Q) :
    run (composed L F H) Src.executeStages [.self, .query q] =
      run ((L.sourced F).hydrated H).linked Src.executeStages [.self, .query q] :=
  (execute_stages_source _ _ (composed_serves L F H sorts) q).trans (execute_linked _ q).symm

/-- The components that run after the response is ready are answered as before. -/
theorem composed_answers (L : Leaves Q C K) (F : Fetches Q C K) (H : Crew Q C K) : Answers (composed L F H) L := by
  have A : Answers (L.withSources F) L := (linked_answers L).link _ _ _ (by simp)
  have o := fun e x => link_rest H (L.withSources F) e x
  have a := fun e x => link_component H (L.withSources F) e x
  exact {
    filters := (o _ (by simp [stageNames])).trans A.filters
    postFilters := (o _ (by simp [stageNames])).trans A.postFilters
    scorers := (o _ (by simp [stageNames])).trans A.scorers
    selector := (o _ (by simp [stageNames])).trans A.selector
    effects := (o _ (by simp [stageNames])).trans A.effects
    name := (o _ (by simp [stageNames])).trans A.name
    filterOn := fun _ _ => (a _ (by simp)).trans (A.filterOn ..)
    filterRun := fun _ _ _ _ => (a _ (by simp)).trans (A.filterRun ..)
    scorerOn := fun _ _ => (a _ (by simp)).trans (A.scorerOn ..)
    scorerRun := fun _ _ _ => (a _ (by simp)).trans (A.scorerRun ..)
    scorerApply := fun _ _ _ => (a _ (by simp)).trans (A.scorerApply ..)
    selectorOn := fun _ _ => (a _ (by simp)).trans (A.selectorOn ..)
    selectorRun := fun _ _ _ => (a _ (by simp)).trans (A.selectorRun ..)
    effectOn := fun _ _ => (a _ (by simp)).trans (A.effectOn ..)
    begin := fun _ => (a _ (by simp)).trans (A.begin ..)
    spawn := fun _ => (a _ (by simp)).trans (A.spawn ..)
    joinAll := fun _ => (a _ (by simp)).trans (A.joinAll ..)
    stats := fun _ _ => (a _ (by simp)).trans (A.stats ..) }

end RunnerProof
