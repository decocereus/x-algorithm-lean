import StageProof.Order

/-!
The functions that `execute_stages` calls and that call components one after another: both filter stages,
`score`, `select` and `run_side_effects`. Each is run from its text for any behaviour of the components.
-/
namespace StageProof
open Bridge (Rs)
variable {Q C K : Type}

/-- What is left open once those functions are linked: the four concurrent stages, the hooks of a pipeline,
its components, `tokio::spawn`, `join_all` and telemetry. -/
structure Leaves (Q C K : Type) where
  hydrateQuery : Q → M Q C K Q
  hydrateDependentQuery : Q → M Q C K Q
  fetchCandidates : Q → M Q C K (List C)
  hydrate : Q → List C → M Q C K (List C)
  hydratePost : Q → List C → M Q C K (List C)
  retain : Q → M Q C K Bool
  resultSize : Q → M Q C K Nat
  finalize : Q → List C → M Q C K (List C)
  filters : M Q C K (List K)
  postFilters : M Q C K (List K)
  scorers : M Q C K (List K)
  selector : M Q C K K
  effects : M Q C K (List K)
  filterOn : K → Q → M Q C K Bool
  /-- `kept` and `removed`. The string is the stage. -/
  filterRun : K → Q → List C → String → M Q C K (List C × List C)
  scorerOn : K → Q → M Q C K Bool
  scorerRun : K → Q → List C → M Q C K (List (Option C))
  scorerApply : K → List C → List (Option C) → M Q C K (List C)
  selectorOn : K → Q → M Q C K Bool
  selectorRun : K → Q → List C → M Q C K (List C × List C)
  effectOn : K → Q → M Q C K Bool
  spawn : Val Q C K → M Q C K Unit
  joinAll : List (Val Q C K) → M Q C K Unit
  telemetry : Event Q C K → M Q C K Unit

abbrev FilterV (p : List C × List C) : Val Q C K :=
  .struct "FilterResult" [("kept", .cands p.1), ("removed", .cands p.2)]

abbrev gone {α : Type} (m : M Q C K α) : M Q C K (Val Q C K × List (Val Q C K)) := gives (fun _ => .unit) m
/-- A call that only changes its `&mut Vec<C>` argument. -/
abbrev writes (m : M Q C K (List C)) : M Q C K (Val Q C K × List (Val Q C K)) := (fun ds => (.unit, [.cands ds])) <$> m

/-- The outside, as a function from calls to answers. A call of another shape is `stuck`. -/
def Leaves.world (L : Leaves Q C K) : World Q C K := fun e =>
  match e with
  | ⟨.self, n, [.query q]⟩ =>
    if n = "hydrate_query" then gives .query (L.hydrateQuery q)
    else if n = "hydrate_dependent_query" then gives .query (L.hydrateDependentQuery q)
    else if n = "fetch_candidates" then gives .cands (L.fetchCandidates q)
    else if n = "retain_retrieved_candidates" then gives .bool (L.retain q)
    else if n = "result_size_for" then gives .nat (L.resultSize q) else stuck
  | ⟨.self, n, [.query q, .cands cs]⟩ =>
    if n = "hydrate" then gives .cands (L.hydrate q cs)
    else if n = "hydrate_post_selection" then gives .cands (L.hydratePost q cs)
    else if n = "finalize" then writes (L.finalize q cs) else stuck
  | ⟨.self, n, []⟩ =>
    if n = "filters" then gives (.comps .filter) L.filters
    else if n = "post_selection_filters" then gives (.comps .filter) L.postFilters
    else if n = "scorers" then gives (.comps .scorer) L.scorers
    else if n = "selector" then gives (.comp .selector) L.selector
    else if n = "side_effects" then gives (fun ks => .arc (.comps .effect ks)) L.effects
    else if n = "name" then gives (fun _ => .handle "name") (L.telemetry e) else stuck
  | ⟨.self, n, [.cands _]⟩ => if n = "stat_result_size" then gone (L.telemetry e) else stuck
  | ⟨.comp .filter k, n, [.query q]⟩ => if n = "enable" then gives .bool (L.filterOn k q) else stuck
  | ⟨.comp .filter k, n, [.query q, .cands cs, .tag t]⟩ =>
    if n = "run" then gives FilterV (L.filterRun k q cs t) else stuck
  | ⟨.comp .scorer k, n, [.query q]⟩ => if n = "enable" then gives .bool (L.scorerOn k q) else stuck
  | ⟨.comp .scorer k, n, [.query q, .cands cs, .tag t]⟩ =>
    if n = "run" ∧ t = "PipelineStage::Scorer" then gives .results (L.scorerRun k q cs) else stuck
  | ⟨.comp .scorer k, n, [.cands cs, .results rs]⟩ =>
    if n = "update_all" then writes (L.scorerApply k cs rs) else stuck
  | ⟨.comp .selector k, n, [.query q]⟩ => if n = "enable" then gives .bool (L.selectorOn k q) else stuck
  | ⟨.comp .selector k, n, [.query q, .cands cs, .tag t]⟩ =>
    if n = "run" ∧ t = "PipelineStage::Selector" then gives SelectV (L.selectorRun k q cs) else stuck
  | ⟨.comp .effect k, n, [.arc (.query q)]⟩ => if n = "enable" then gives .bool (L.effectOn k q) else stuck
  | ⟨.handle _, _, _⟩ => gone (L.telemetry e)
  | ⟨.unit, n, as⟩ =>
    if n = "Instant::now" then gives (fun _ => .handle n) (L.telemetry e)
    else if n = "StageStats::begin" then gives (fun _ => .handle n) (L.telemetry e)
    else if n = "pipeline_summary::emit" then gone (L.telemetry e)
    else if n = "tokio::spawn" then (match as with | [v] => gone (L.spawn v) | _ => stuck)
    else if n = "join_all" then (match as with | [.list vs] => gone (L.joinAll vs) | _ => stuck)
    else stuck
  | _ => stuck

/-- Answer calls of `self.n` by running the parsed `f`, whose own calls go to `inner`. -/
def link (n : String) (f : Rs) (inner outer : World Q C K) : World Q C K := fun e =>
  match e.who with
  | .self => if e.name = n then run inner f (.self :: e.args) else outer e
  | _ => outer e

/-- `run_filters` is linked first, because `filter` and `filter_post_selection` call it. -/
def Leaves.base (L : Leaves Q C K) : World Q C K := link "run_filters" Src.runFilters L.world L.world

/-- The world in which `execute_stages` runs: five parsed functions, and `Leaves` for the rest. -/
def Leaves.linked (L : Leaves Q C K) : World Q C K :=
  link "filter" Src.filter L.base <|
  link "filter_post_selection" Src.filterPostSelection L.base <|
  link "score" Src.score L.base <|
  link "select" Src.select L.base <|
  link "run_side_effects" Src.runSideEffects L.base L.world

/-! ## What they do -/

abbrev enable (kind : Kind) (k : K) (q : Q) : Event Q C K := ⟨.comp kind k, "enable", [.query q]⟩
abbrev stats (name : String) (args : List (Val Q C K)) : Event Q C K := ⟨.handle "StageStats::begin", name, args⟩
abbrev begin (stage : String) : Event Q C K := ⟨.unit, "StageStats::begin", [.tag stage]⟩

def Leaves.tell (L : Leaves Q C K) (e : Event Q C K) : M Q C K Unit := call e (L.telemetry e)

/-- One turn of the loop in `run_filters`. -/
def Leaves.filterStep (L : Leaves Q C K) (q : Q) (stage : String) (acc : List C × List C) (k : K) :
    M Q C K (List C × List C) := do
  let r ← call ⟨.comp .filter k, "run", [.query q, .cands acc.1, .tag stage]⟩ (L.filterRun k q acc.1 stage)
  return (r.1, acc.2 ++ r.2)

/-- `run_filters`: ask every filter once whether it is on, then run those that are, each on what the one
before it kept. -/
def Leaves.runFilters (L : Leaves Q C K) (q : Q) (cs : List C) (ks : List K) (stage : String) :
    M Q C K (List C × List C) := do
  L.tell (begin stage)
  let on ← keep (fun k => call (enable .filter k q) (L.filterOn k q)) ks
  L.tell (stats "record_components" [.nat ks.length, .nat on.length])
  let r ← on.foldlM (L.filterStep q stage) (cs, [])
  L.tell (stats "finish_filters" [.nat r.1.length, .nat r.2.length])
  return r

def Leaves.filterStage (L : Leaves Q C K) (list : String) (ks : M Q C K (List K)) (stage : String)
    (q : Q) (cs : List C) : M Q C K (List C × List C) := do
  let ks ← call (onSelf list []) ks
  call (onSelf "run_filters" [.query q, .cands cs, .comps .filter ks, .tag stage]) (L.runFilters q cs ks stage)

/-- One turn of the loop in `score`. -/
def Leaves.scoreStep (L : Leaves Q C K) (q : Q) (cs : List C) (k : K) : M Q C K (List C) := do
  let rs ← call ⟨.comp .scorer k, "run", [.query q, .cands cs, .tag "PipelineStage::Scorer"]⟩ (L.scorerRun k q cs)
  call ⟨.comp .scorer k, "update_all", [.cands cs, .results rs]⟩ (L.scorerApply k cs rs)

/-- `score`: the same for scorers. The scores of one are written back before the next one runs. -/
def Leaves.score (L : Leaves Q C K) (q : Q) (cs : List C) : M Q C K (List C) := do
  L.tell (begin "PipelineStage::Scorer")
  let ks ← call (onSelf "scorers" []) L.scorers
  let on ← keep (fun k => call (enable .scorer k q) (L.scorerOn k q)) ks
  L.tell (stats "record_components" [.nat ks.length, .nat on.length])
  let r ← on.foldlM (L.scoreStep q) cs
  L.tell (stats "finish_with_size" [.nat r.length])
  return r

/-- `select`: a selector that is off selects everything. `selector()` is called again before `run`. -/
def Leaves.select (L : Leaves Q C K) (q : Q) (cs : List C) : M Q C K (List C × List C) := do
  L.tell (begin "PipelineStage::Selector")
  let k ← call (onSelf "selector" []) L.selector
  let on ← call (enable .selector k q) (L.selectorOn k q)
  L.tell (stats "record_components" [.nat 1, .nat on.toNat])
  let r ← if on then do
      let k ← call (onSelf "selector" []) L.selector
      call ⟨.comp .selector k, "run", [.query q, .cands cs, .tag "PipelineStage::Selector"]⟩ (L.selectorRun k q cs)
    else pure (cs, [])
  L.tell (stats "finish_with_size" [.nat r.1.length])
  return r

/-- The body of the `async move` block in a function. -/
def asyncBody : Rs → Rs
  | .fn _ _ _ b => ((Bridge.gather (fun
    | .call (.var f) b => if f = "async move" then [b] else []
    | _ => []) b).head?).getD .nil
  | _ => .nil

/-- What `run_side_effects` hands to `tokio::spawn`: its `async move` block with the side effects and the input. -/
def effectTask (ks : List K) (q : Q) (sel non : List C) : Val Q C K :=
  .task (asyncBody Src.runSideEffects)
    [("side_effects", .arc (.comps .effect ks)), ("self", .self), ("input", InputV q sel non)]

/-- `run_side_effects` spawns one task and does not wait for it. -/
def Leaves.dispatch (L : Leaves Q C K) (q : Q) (sel non : List C) : M Q C K Unit := do
  let ks ← call (onSelf "side_effects" []) L.effects
  L.tell (onSelf "name" [])
  call ⟨.unit, "tokio::spawn", [effectTask ks q sel non]⟩ (L.spawn (effectTask ks q sel non))

/-- The task, when the runtime runs it. -/
def Leaves.effectsRun (L : Leaves Q C K) (ks : List K) (q : Q) (sel non : List C) : M Q C K Unit := do
  let on ← keep (fun k => call ⟨.comp .effect k, "enable", [.arc (.query q)]⟩ (L.effectOn k q)) ks
  let futures := on.map fun k => .fut (.comp .effect k) "run" [InputV q sel non, .tag "PipelineStage::SideEffect"]
  call ⟨.unit, "join_all", [.list futures]⟩ (L.joinAll futures)

def Leaves.stages (L : Leaves Q C K) : Stages Q C K where
  hydrateQuery := L.hydrateQuery
  hydrateDependentQuery := L.hydrateDependentQuery
  fetchCandidates := L.fetchCandidates
  hydrate := L.hydrate
  retain := L.retain
  filter := L.filterStage "filters" L.filters "PipelineStage::Filter"
  score := L.score
  select := L.select
  hydratePost := L.hydratePost
  filterPost := L.filterStage "post_selection_filters" L.postFilters "PipelineStage::PostSelectionFilter"
  resultSize := L.resultSize
  finalize := L.finalize
  sideEffects := L.dispatch
  telemetry := L.telemetry

/-! ## The parsed functions do that -/

theorem loop_eq {α β : Type} (f : α → Env Q C K → M Q C K (Env Q C K)) (g : β → α → M Q C K β)
    (env : β → Env Q C K) (h : ∀ k b, f k (env b) = env <$> g b k) (ks : List α) (b : β) :
    loop f ks (env b) = env <$> ks.foldlM g b := by
  induction ks generalizing b with
  | nil => simp [loop]
  | cons k ks ih =>
    rw [loop, h, List.foldlM_cons]
    simp only [bind_map_left, map_bind, ih]

theorem each_silent {α : Type} (f : K → α) (ks : List K) :
    each (fun k => silent (pure (f k) : M Q C K α)) ks = pure (ks.map f) := by
  have s : ∀ a : α, silent (pure a : M Q C K α) = pure a := fun a => rfl
  simp only [s]
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [each, ih]

/-- The answers that the parsed parts rely on. -/
structure Answers (G : World Q C K) (L : Leaves Q C K) : Prop where
  filters : G (onSelf "filters" []) = gives (.comps .filter) L.filters
  postFilters : G (onSelf "post_selection_filters" []) = gives (.comps .filter) L.postFilters
  scorers : G (onSelf "scorers" []) = gives (.comps .scorer) L.scorers
  selector : G (onSelf "selector" []) = gives (.comp .selector) L.selector
  effects : G (onSelf "side_effects" []) = gives (fun ks => .arc (.comps .effect ks)) L.effects
  name : G (onSelf "name" []) = gives (fun _ => .handle "name") (L.telemetry (onSelf "name" []))
  filterOn : ∀ k q, G ⟨.comp .filter k, "enable", [.query q]⟩ = gives .bool (L.filterOn k q)
  filterRun : ∀ k q cs t, G ⟨.comp .filter k, "run", [.query q, .cands cs, .tag t]⟩ =
    gives FilterV (L.filterRun k q cs t)
  scorerOn : ∀ k q, G ⟨.comp .scorer k, "enable", [.query q]⟩ = gives .bool (L.scorerOn k q)
  scorerRun : ∀ k q cs, G ⟨.comp .scorer k, "run", [.query q, .cands cs, .tag "PipelineStage::Scorer"]⟩ =
    gives .results (L.scorerRun k q cs)
  scorerApply : ∀ k cs rs, G ⟨.comp .scorer k, "update_all", [.cands cs, .results rs]⟩ =
    writes (L.scorerApply k cs rs)
  selectorOn : ∀ k q, G ⟨.comp .selector k, "enable", [.query q]⟩ = gives .bool (L.selectorOn k q)
  selectorRun : ∀ k q cs, G ⟨.comp .selector k, "run", [.query q, .cands cs, .tag "PipelineStage::Selector"]⟩ =
    gives SelectV (L.selectorRun k q cs)
  effectOn : ∀ k q, G ⟨.comp .effect k, "enable", [.arc (.query q)]⟩ = gives .bool (L.effectOn k q)
  stats : ∀ m as, G (stats m as) = gone (L.telemetry (stats m as))
  begin : ∀ t, G (begin t) = gives (fun _ => .handle "StageStats::begin") (L.telemetry (begin t))
  spawn : ∀ v, G ⟨.unit, "tokio::spawn", [v]⟩ = gone (L.spawn v)
  joinAll : ∀ vs, G ⟨.unit, "join_all", [.list vs]⟩ = gone (L.joinAll vs)

theorem world_answers (L : Leaves Q C K) : Answers L.world L := by
  constructor <;> intros <;> simp (decide := true) only [Leaves.world, ite_true, ite_false]

theorem link_other (n : String) (f : Rs) (inner outer : World Q C K) (e : Event Q C K)
    (h : e.name ≠ n) : link n f inner outer e = outer e := by
  unfold link
  split <;> simp [h]

theorem link_away (n : String) (f : Rs) (inner outer : World Q C K) (e : Event Q C K)
    (h : e.who ≠ .self) : link n f inner outer e = outer e := by
  unfold link
  split
  · contradiction
  · rfl

theorem link_self (n : String) (f : Rs) (inner outer : World Q C K) (as : List (Val Q C K)) :
    link n f inner outer (onSelf n as) = run inner f (.self :: as) := by
  simp [link]

theorem Answers.link {G : World Q C K} {L : Leaves Q C K} (h : Answers G L) (n : String) (f : Rs)
    (inner : World Q C K)
    (ok : n ∉ ["filters", "post_selection_filters", "scorers", "selector", "side_effects", "name"]) :
    Answers (link n f inner G) L := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ok
  have o := fun e x => link_other n f inner G e x
  have a := fun e x => link_away n f inner G e x
  exact {
    filters := (o _ (Ne.symm ok.1)).trans h.filters
    postFilters := (o _ (Ne.symm ok.2.1)).trans h.postFilters
    scorers := (o _ (Ne.symm ok.2.2.1)).trans h.scorers
    selector := (o _ (Ne.symm ok.2.2.2.1)).trans h.selector
    effects := (o _ (Ne.symm ok.2.2.2.2.1)).trans h.effects
    name := (o _ (Ne.symm ok.2.2.2.2.2)).trans h.name
    filterOn := fun _ _ => (a _ (by simp)).trans (h.filterOn ..)
    filterRun := fun _ _ _ _ => (a _ (by simp)).trans (h.filterRun ..)
    scorerOn := fun _ _ => (a _ (by simp)).trans (h.scorerOn ..)
    scorerRun := fun _ _ _ => (a _ (by simp)).trans (h.scorerRun ..)
    scorerApply := fun _ _ _ => (a _ (by simp)).trans (h.scorerApply ..)
    selectorOn := fun _ _ => (a _ (by simp)).trans (h.selectorOn ..)
    selectorRun := fun _ _ _ => (a _ (by simp)).trans (h.selectorRun ..)
    effectOn := fun _ _ => (a _ (by simp)).trans (h.effectOn ..)
    begin := fun _ => (a _ (by simp)).trans (h.begin ..)
    spawn := fun _ => (a _ (by simp)).trans (h.spawn ..)
    joinAll := fun _ => (a _ (by simp)).trans (h.joinAll ..)
    stats := fun _ _ => (a _ (by simp)).trans (h.stats ..) }

theorem base_answers (L : Leaves Q C K) : Answers L.base L :=
  (world_answers L).link _ _ _ (by simp)

variable (G : World Q C K) (L : Leaves Q C K) (h : Answers G L)
include h

theorem run_filters_source (q : Q) (cs : List C) (ks : List K) (stage : String) :
    run G Src.runFilters [.self, .query q, .cands cs, .comps .filter ks, .tag stage] =
      gives PairV (L.runFilters q cs ks stage) := by
  steps [Src.runFilters, Leaves.runFilters, Leaves.tell, h.begin, h.stats, h.filterOn, h.filterRun]
  simp only [bind_pure]
  refine step_congr rfl fun _ => step_congr rfl fun on => step_congr rfl fun _ => ?_
  let env := fun acc : List C × List C => ([("all_removed", .cands acc.2), ("enabled", .comps .filter on),
    ("stats", .handle "StageStats::begin"), ("self", .self), ("query", .query q), ("candidates", .cands acc.1),
    ("filters", .comps .filter ks), ("stage", .tag stage)] : Env Q C K)
  refine Eq.trans (step_congr (loop_eq _ (L.filterStep q stage) env (fun k acc => ?_) on (cs, [])) fun _ => rfl) ?_
  · steps [env, Leaves.filterStep, h.filterRun]
  · steps [env, h.stats]

theorem score_source (q : Q) (cs : List C) :
    run G Src.score [.self, .query q, .cands cs] = gives .cands (L.score q cs) := by
  steps [Src.score, Leaves.score, Leaves.tell, h.begin, h.stats, h.scorers, h.scorerOn]
  simp only [bind_pure]
  refine step_congr rfl fun _ => step_congr rfl fun ks => step_congr rfl fun on => step_congr rfl fun _ => ?_
  let env := fun acc : List C => ([("scorers", .comps .scorer on), ("all", .comps .scorer ks),
    ("stats", .handle "StageStats::begin"), ("self", .self), ("query", .query q), ("candidates", .cands acc)] :
      Env Q C K)
  refine Eq.trans (step_congr (loop_eq _ (L.scoreStep q) env (fun k acc => ?_) on cs) fun _ => rfl) ?_
  · steps [env, Leaves.scoreStep, h.scorerRun, h.scorerApply]
  · steps [env, h.stats]

theorem select_source (q : Q) (cs : List C) :
    run G Src.select [.self, .query q, .cands cs] = gives SelectV (L.select q cs) := by
  steps [Src.select, Leaves.select, Leaves.tell, h.begin, h.stats, h.selector, h.selectorOn]
  refine step_congr rfl fun _ => step_congr rfl fun k => step_congr rfl fun on => step_congr rfl fun _ => ?_
  cases on <;> steps [h.selectorRun, h.selector, h.stats]

theorem dispatch_source (q : Q) (sel non : List C) :
    run G Src.runSideEffects [.self, InputV q sel non] = gone (L.dispatch q sel non) := by
  steps [Src.runSideEffects, Leaves.dispatch, Leaves.tell, h.effects, h.name, effectTask, h.spawn]
  rfl

/-- The spawned task asks each side effect in order whether it is on, then starts all that are, with the same
input. How `join_all` interleaves them is not described. -/
theorem effects_source (ks : List K) (q : Q) (sel non : List C) :
    runTask G (effectTask ks q sel non) = (fun _ => .unit) <$> L.effectsRun ks q sel non := by
  unfold effectTask
  conv in asyncBody _ => whnf
  steps [runTask, Leaves.effectsRun, h.effectOn, each_silent, h.joinAll]
  simp only [bind_pure]

/-- Both filter stages, given a world that answers `run_filters`. -/
theorem filter_source (q : Q) (cs : List C)
    (r : ∀ ks t, G (onSelf "run_filters" [.query q, .cands cs, .comps .filter ks, .tag t]) =
      gives PairV (L.runFilters q cs ks t)) :
    run G Src.filter [.self, .query q, .cands cs] =
      gives PairV (L.filterStage "filters" L.filters "PipelineStage::Filter" q cs) := by
  steps [Src.filter, Leaves.filterStage, h.filters, r]

theorem filter_post_source (q : Q) (cs : List C)
    (r : ∀ ks t, G (onSelf "run_filters" [.query q, .cands cs, .comps .filter ks, .tag t]) =
      gives PairV (L.runFilters q cs ks t)) :
    run G Src.filterPostSelection [.self, .query q, .cands cs] =
      gives PairV (L.filterStage "post_selection_filters" L.postFilters "PipelineStage::PostSelectionFilter" q cs) := by
  steps [Src.filterPostSelection, Leaves.filterStage, h.postFilters, r]

omit h in
theorem base_runFilters (q : Q) (cs : List C) (ks : List K) (t : String) :
    L.base (onSelf "run_filters" [.query q, .cands cs, .comps .filter ks, .tag t]) =
      gives PairV (L.runFilters q cs ks t) := by
  rw [Leaves.base, link_self, run_filters_source _ L (world_answers L)]

omit h in
/-- With the five functions linked, the world serves the stages. -/
theorem linked_serves : Serves L.linked L.stages := by
  have b := base_answers L
  constructor <;> intros <;> unfold Leaves.linked
  case filter q cs => rw [link_self]; exact filter_source _ L b q cs (base_runFilters L q cs)
  case filterPost q cs =>
    rw [link_other _ _ _ _ _ (by simp), link_self]
    exact filter_post_source _ L b q cs (base_runFilters L q cs)
  all_goals simp (decide := true) only [link_other, ne_eq]
  case score q cs => rw [link_self]; exact score_source _ L b q cs
  case select q cs => rw [link_self]; exact select_source _ L b q cs
  case sideEffects q sel non => rw [link_self]; exact dispatch_source _ L b q sel non
  all_goals simp (decide := true) only [Leaves.world, ite_true, ite_false, Leaves.stages]

omit h in
theorem linked_answers : Answers L.linked L := by
  unfold Leaves.linked
  repeat refine Answers.link ?_ _ _ _ (by simp)
  exact world_answers L

omit h in
/-- **The runner, linked.** `execute_stages` and the five functions it calls to run components, all from
their published text, make exactly these calls in this order. -/
theorem execute_linked (q : Q) :
    run L.linked Src.executeStages [.self, .query q] = gives ResponseV (L.stages.execute q) :=
  execute_stages_source _ _ (linked_serves L) q

/-! ## Default hooks

A pipeline that does not override them gets these. -/

omit h in
theorem result_size_default (W : World Q C K) (q : Q) (n : M Q C K Nat)
    (w : W (onSelf "result_size" []) = gives .nat n) :
    run W Src.resultSizeFor [.self, .query q] = gives .nat (call (onSelf "result_size" []) n) := by
  steps [Src.resultSizeFor, w]

omit h in
theorem finalize_default (W : World Q C K) (q : Q) (cs : List C) :
    run W Src.finalize [.self, .query q, .cands cs] = writes (pure cs) := by
  steps [Src.finalize]

omit h in
theorem retain_default (W : World Q C K) (q : Q) :
    run W Src.retainRetrieved [.self, .query q] = gives .bool (pure true) := by
  steps [Src.retainRetrieved]

end StageProof
