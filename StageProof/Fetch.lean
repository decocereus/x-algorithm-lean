import StageProof.Parts

/-!
`fetch_candidates`, run from its text for any behaviour of the sources and of `join_all`, and linked into the
runner in place of the parameter `Leaves.fetchCandidates`.

`join_all` stays a parameter: it gets the futures of the enabled sources and gives a list of results. What it
documents about that list is `StageRunner.KeepsOrder`. Nothing here needs it.
-/
namespace StageProof
variable {Q C K : Type}

/-- What `fetch_candidates` leaves open. `join` is `join_all` on calls of `Source::run`, awaited. In its answer
`none` is an `Err`. It may record calls, such as those of the sources, panic, or never return. -/
structure Fetches (Q C K : Type) where
  sources : M Q C K (List K)
  sourceOn : K → Q → M Q C K Bool
  join : List (Val Q C K) → M Q C K (List (Option (List C)))

/-- `source.run(query, PipelineStage::Source)`, not yet awaited. -/
abbrev sourceCall (q : Q) (k : K) : Val Q C K := .fut (.comp .source k) "run" [.query q, .tag "PipelineStage::Source"]

/-- The outside of `fetch_candidates`, as a function from calls to answers. A call of another shape is `stuck`. -/
def Fetches.world (F : Fetches Q C K) (telemetry : Event Q C K → M Q C K Unit) : World Q C K := fun e =>
  match e with
  | ⟨.self, n, []⟩ => if n = "sources" then gives (.comps .source) F.sources else stuck
  | ⟨.comp .source k, n, [.query q]⟩ => if n = "enable" then gives .bool (F.sourceOn k q) else stuck
  | ⟨.handle _, _, _⟩ => gone (telemetry e)
  | ⟨.unit, n, as⟩ =>
    if n = "StageStats::begin" then gives (fun _ => .handle n) (telemetry e)
    else if n = "Span::current" then gives (fun _ => .handle n) (telemetry e)
    else if n = "join_all" then (match as with | [.list vs] => gives .fetched (F.join vs) | _ => stuck)
    else stuck
  | _ => stuck

/-- `fetch_candidates`: ask every source once whether it is on, hand the calls of those that are to one
`join_all`, in list order, and join the lists that came back, in the order of the answer. -/
def Fetches.fetch (F : Fetches Q C K) (telemetry : Event Q C K → M Q C K Unit) (q : Q) : M Q C K (List C) := do
  let tell e := call e (telemetry e)
  tell (begin "PipelineStage::Source")
  let ks ← call (onSelf "sources" []) F.sources
  let on ← keep (fun k => call (enable .source k q) (F.sourceOn k q)) ks
  tell (stats "record_components" [.nat ks.length, .nat on.length])
  let rs ← call ⟨.unit, "join_all", [.list (on.map (sourceCall q))]⟩ (F.join (on.map (sourceCall q)))
  let cs := rs.flatMap (·.getD [])
  tell ⟨.unit, "Span::current", []⟩
  tell ⟨.handle "Span::current", "record", [.str "candidate_count", .nat cs.length]⟩
  tell (stats "finish_with_size" [.nat cs.length])
  return cs

/-! ## Joining the lists -/

theorem keep_pure {α : Type} (b : α → Bool) (as : List α) :
    keep (fun a => silent (pure (b a) : M Q C K Bool)) as = pure (as.filter b) := by
  have s : ∀ a : α, silent (pure (b a) : M Q C K Bool) = pure (b a) := fun a => rfl
  simp only [s]
  induction as with
  | nil => rfl
  | cons a as ih => cases e : b a <;> simp [keep, ih, e]

theorem flatten_nonempty (bs : List (List C)) : (bs.filter (!·.isEmpty)).flatten = bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

/-- Taking the first list as it is and appending the others is the same as joining all. -/
theorem first_then_rest (bs : List (List C)) :
    bs.tail.foldl (· ++ ·) (bs.head?.getD []) = bs.flatten := by
  have go : ∀ (bs : List (List C)) (a : List C), bs.foldl (· ++ ·) a = a ++ bs.flatten := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => intro a; simp [ih]
  cases bs <;> simp [go]

theorem arrived (rs : List (Option (List C))) : (rs.filterMap id).flatten = rs.flatMap (·.getD []) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [ih]

/-- `total - collected.len()` does not go below zero. -/
theorem first_fits (bs : List (List C)) :
    ((bs.filter (!·.isEmpty)).head?.getD []).length ≤ (bs.map List.length).sum := by
  rw [← List.length_flatten, ← flatten_nonempty]
  cases bs.filter (!·.isEmpty) <;> simp

/-- **The text of `fetch_candidates` does what `Fetches.fetch` says**, whatever the sources and `join_all` do. -/
theorem fetch_source (F : Fetches Q C K) (telemetry : Event Q C K → M Q C K Unit) (q : Q) :
    run (F.world telemetry) Src.fetchCandidates [.self, .query q] = gives .cands (F.fetch telemetry q) := by
  generalize w : F.world telemetry = G
  have sources : G (onSelf "sources" []) = gives (.comps .source) F.sources := by subst w; rfl
  have on : ∀ k q, G ⟨.comp .source k, "enable", [.query q]⟩ = gives .bool (F.sourceOn k q) := by subst w; intros; rfl
  have join : ∀ vs, G ⟨.unit, "join_all", [.list vs]⟩ = gives .fetched (F.join vs) := by subst w; intros; rfl
  have started : ∀ t, G (begin t) = gives (fun _ => .handle "StageStats::begin") (telemetry (begin t)) := by
    subst w; intros; rfl
  have span : G ⟨.unit, "Span::current", []⟩ =
    gives (fun _ => .handle "Span::current") (telemetry ⟨.unit, "Span::current", []⟩) := by subst w; rfl
  have told : ∀ s m as, G ⟨.handle s, m, as⟩ = gone (telemetry ⟨.handle s, m, as⟩) := by subst w; intros; rfl
  steps [Src.fetchCandidates, Fetches.fetch, sources, on, join, started, span, told, each_silent]
  refine step_congr rfl fun _ => step_congr rfl fun ks => step_congr ?_ fun on => step_congr rfl fun _ =>
    step_congr rfl fun rs => ?_
  · simp only [bind_pure]
  rw [keep_pure, pure_bind]
  steps [first_fits, true_and]
  let bs := (rs.filterMap id).filter (!·.isEmpty)
  have joined : bs.tail.foldl (· ++ ·) (bs.head?.getD []) = rs.flatMap (·.getD []) := by
    rw [first_then_rest, flatten_nonempty, arrived]
  let env := fun acc : List C => ([("collected", .cands acc), ("sources", .batches bs.tail),
    ("total", .nat ((rs.filterMap id).map List.length).sum), ("results", .fetched rs),
    ("source_futures", .list (on.map (sourceCall q))), ("sources", .comps .source on), ("all", .comps .source ks),
    ("stats", .handle "StageStats::begin"), ("self", .self), ("query", .query q)] : Env Q C K)
  refine Eq.trans (step_congr (loop_eq _ (fun acc b => pure (acc ++ b)) env (fun b acc => ?_) bs.tail _) fun _ => rfl) ?_
  · steps [env]
  · rw [List.foldlM_pure, joined]
    steps [env, span, told]

/-! ## In the runner -/

/-- The outside of the runner when `fetch_candidates` is no longer a parameter. -/
def Leaves.sourced (L : Leaves Q C K) (F : Fetches Q C K) : Leaves Q C K :=
  { L with fetchCandidates := F.fetch L.telemetry }

/-- The world in which `execute_stages` runs with `fetch_candidates` from its text too: six parsed functions,
`Fetches` for the sources and `join_all`, and `Leaves` for the rest. `L.fetchCandidates` is never asked. -/
def Leaves.withSources (L : Leaves Q C K) (F : Fetches Q C K) : World Q C K :=
  link "fetch_candidates" Src.fetchCandidates (F.world L.telemetry) L.linked

/-- Any world that serves the runner still does after `fetch_candidates` is answered by its text. -/
theorem Serves.fetch {G inner : World Q C K} {S : Stages Q C K} (h : Serves G S) (f : Q → M Q C K (List C))
    (r : ∀ q, run inner Src.fetchCandidates [.self, .query q] = gives .cands (f q)) :
    Serves (link "fetch_candidates" Src.fetchCandidates inner G) { S with fetchCandidates := f } := by
  have o := fun e x => link_other "fetch_candidates" Src.fetchCandidates inner G e x
  exact {
    hydrateQuery := fun _ => (o _ (by simp)).trans (h.hydrateQuery _)
    hydrateDependentQuery := fun _ => (o _ (by simp)).trans (h.hydrateDependentQuery _)
    fetchCandidates := fun q => (link_self ..).trans (r q)
    hydrate := fun _ _ => (o _ (by simp)).trans (h.hydrate ..)
    retain := fun _ => (o _ (by simp)).trans (h.retain _)
    filter := fun _ _ => (o _ (by simp)).trans (h.filter ..)
    score := fun _ _ => (o _ (by simp)).trans (h.score ..)
    select := fun _ _ => (o _ (by simp)).trans (h.select ..)
    hydratePost := fun _ _ => (o _ (by simp)).trans (h.hydratePost ..)
    filterPost := fun _ _ => (o _ (by simp)).trans (h.filterPost ..)
    resultSize := fun _ => (o _ (by simp)).trans (h.resultSize _)
    finalize := fun _ _ => (o _ (by simp)).trans (h.finalize ..)
    sideEffects := fun _ _ _ => (o _ (by simp)).trans (h.sideEffects ..)
    now := (o _ (by simp)).trans h.now
    size := fun _ => (o _ (by simp)).trans (h.size _)
    name := (o _ (by simp)).trans h.name
    emit := fun _ => (o _ (by simp)).trans (h.emit _) }

theorem sourced_serves (L : Leaves Q C K) (F : Fetches Q C K) : Serves (L.withSources F) (L.sourced F).stages :=
  (linked_serves L).fetch _ (fetch_source F L.telemetry)

/-- **The runner with its sources.** Running `fetch_candidates` from its text is the same as answering it with
`Fetches.fetch`, so every theorem about `Leaves.linked` applies to `L.sourced F`. -/
theorem execute_sourced (L : Leaves Q C K) (F : Fetches Q C K) (q : Q) :
    run (L.withSources F) Src.executeStages [.self, .query q] =
      run (L.sourced F).linked Src.executeStages [.self, .query q] :=
  (execute_stages_source _ _ (sourced_serves L F) q).trans (execute_linked (L.sourced F) q).symm

end StageProof
