import StageProof.Fetch

/-!
# The order in which a request runs through the pipeline

`execute_stages` in `candidate-pipeline/candidate_pipeline.rs` is the body of every feed request. This file
runs its published text. `StageProof/Order.lean` shows that the text makes the calls of `Stages.execute`,
for any behaviour of the functions it calls. Here that gives the order of the calls, what happens when one
of them fails, what the side effects receive, and the link to `Delivery.Pipeline.execute`.

`notes/StageRunner.md` says what is assumed and what is not covered.
-/
namespace StageRunner
open StageProof
variable {Q C K : Type}

/-! ## Order -/

/-- The calls of a request, in order. -/
def order : List String :=
  ["Instant::now", "hydrate_query", "hydrate_dependent_query", "fetch_candidates", "hydrate",
   "retain_retrieved_candidates", "filter", "score", "select", "hydrate_post_selection", "filter_post_selection",
   "result_size_for", "finalize", "stat_result_size", "name", "pipeline_summary::emit", "run_side_effects"]

/-- Every trace of `m` satisfies `I`, and `m` is not `stuck`. -/
def Within {α : Type} (I : Trace Q C K → Prop) (m : M Q C K α) : Prop := ∀ h, match m h with
  | .ok _ t | .panic t | .never t => I t
  | .stuck => False

/-- `t` consists of one call for each name, in order, each followed by calls that satisfy `I`: those that
the called function made itself. -/
inductive Threaded (I : Trace Q C K → Prop) : List String → Trace Q C K → Prop
  | nil : Threaded I [] []
  | cons (e : Event Q C K) {u t : Trace Q C K} {ns : List String} :
      I u → Threaded I ns t → Threaded I (e.name :: ns) (e :: u ++ t)

/-- `m` makes the calls `names`, or stops within one of them, which panicked or did not return. -/
def Follows {α : Type} (I : Trace Q C K → Prop) (names : List String) (m : M Q C K α) : Prop := ∀ h, match m h with
  | .ok _ t => Threaded I names t
  | .panic t | .never t => ∃ k, k < names.length ∧ Threaded I (names.take (k + 1)) t
  | .stuck => False

variable {I : Trace Q C K → Prop}

theorem Threaded.append {a b : List String} {t u : Trace Q C K} (x : Threaded I a t) (y : Threaded I b u) :
    Threaded I (a ++ b) (t ++ u) := by
  induction x with
  | nil => exact y
  | cons e i _ ih =>
    rw [List.append_assoc]
    exact .cons e i ih

theorem Threaded.names {a : List String} {t : Trace Q C K} (x : Threaded (· = []) a t) : t.map (·.name) = a := by
  induction x with
  | nil => rfl
  | cons e i _ ih => subst i; simpa using ih

theorem Follows.pure {α : Type} (a : α) : Follows I [] (pure a : M Q C K α) := fun _ => .nil

theorem Follows.call {α : Type} (e : Event Q C K) {m : M Q C K α} (q : Within I m) :
    Follows I [e.name] (call e m) := by
  intro h
  have := q (h ++ [e])
  unfold StageProof.call
  have one := fun u (x : I u) => by simpa using Threaded.cons e x .nil
  cases x : m (h ++ [e]) <;> simp only [x] at this <;> simp only [Out.after]
  · exact one _ this
  · exact ⟨0, by simp, one _ this⟩
  · exact ⟨0, by simp, one _ this⟩

theorem Follows.bind {α β : Type} {a b : List String} {m : M Q C K α} {f : α → M Q C K β}
    (hm : Follows I a m) (hf : ∀ x, Follows I b (f x)) : Follows I (a ++ b) (m >>= f) := by
  intro h
  have x := hm h
  rw [bind_def, M.bind]
  cases e : m h with
  | ok v t =>
    rw [e] at x
    have y := hf v (h ++ t)
    simp only at x ⊢
    cases d : f v (h ++ t) with
    | ok w u => rw [d] at y; exact x.append y
    | panic u | never u =>
      rw [d] at y
      obtain ⟨k, l, p⟩ := y
      refine ⟨a.length + k, by simp; omega, ?_⟩
      have := x.append p
      rwa [Nat.add_assoc, List.take_length_add_append]
    | stuck => rw [d] at y; exact y
  | panic t | never t =>
    rw [e] at x
    obtain ⟨k, l, p⟩ := x
    refine ⟨k, by simp; omega, ?_⟩
    rwa [List.take_append_of_le_length (by omega)]
  | stuck => rw [e] at x; exact x

theorem Follows.map {α β : Type} {a : List String} {m : M Q C K α} (f : α → β) (h : Follows I a m) :
    Follows I a (f <$> m) := by
  have := h.bind (b := []) fun x => Follows.pure (I := I) (f x)
  simpa using this

/-- What every function called by `execute_stages` does itself satisfies `I`. -/
structure StagesWithin (I : Trace Q C K → Prop) (S : Stages Q C K) : Prop where
  hydrateQuery : ∀ q, Within I (S.hydrateQuery q)
  hydrateDependentQuery : ∀ q, Within I (S.hydrateDependentQuery q)
  fetchCandidates : ∀ q, Within I (S.fetchCandidates q)
  hydrate : ∀ q cs, Within I (S.hydrate q cs)
  retain : ∀ q, Within I (S.retain q)
  filter : ∀ q cs, Within I (S.filter q cs)
  score : ∀ q cs, Within I (S.score q cs)
  select : ∀ q cs, Within I (S.select q cs)
  hydratePost : ∀ q cs, Within I (S.hydratePost q cs)
  filterPost : ∀ q cs, Within I (S.filterPost q cs)
  resultSize : ∀ q, Within I (S.resultSize q)
  finalize : ∀ q cs, Within I (S.finalize q cs)
  sideEffects : ∀ q sel non, Within I (S.sideEffects q sel non)
  telemetry : ∀ e, Within I (S.telemetry e)

theorem prepare_order (S : Stages Q C K) (inner : StagesWithin I S) (q : Q) :
    Follows I (order.take 16) (S.prepare q) := by
  have c := fun {α : Type} (e : Event Q C K) {m : M Q C K α} (h : Within I m) => Follows.call e h
  exact (c _ (inner.telemetry _)).bind (b := (order.take 16).drop 1) fun _ =>
    (c _ (inner.hydrateQuery _)).bind (b := (order.take 16).drop 2) fun _ =>
    (c _ (inner.hydrateDependentQuery _)).bind (b := (order.take 16).drop 3) fun _ =>
    (c _ (inner.fetchCandidates _)).bind (b := (order.take 16).drop 4) fun _ =>
    (c _ (inner.hydrate _ _)).bind (b := (order.take 16).drop 5) fun _ =>
    (c _ (inner.retain _)).bind (b := (order.take 16).drop 6) fun _ =>
    (c _ (inner.filter _ _)).bind (b := (order.take 16).drop 7) fun _ =>
    (c _ (inner.score _ _)).bind (b := (order.take 16).drop 8) fun _ =>
    (c _ (inner.select _ _)).bind (b := (order.take 16).drop 9) fun _ =>
    (c _ (inner.hydratePost _ _)).bind (b := (order.take 16).drop 10) fun _ =>
    (c _ (inner.filterPost _ _)).bind (b := (order.take 16).drop 11) fun _ =>
    (c _ (inner.resultSize _)).bind (b := (order.take 16).drop 12) fun _ =>
    (c _ (inner.finalize _ _)).bind (b := (order.take 16).drop 13) fun _ =>
    (c _ (inner.telemetry _)).bind (b := (order.take 16).drop 14) fun _ =>
    (c _ (inner.telemetry _)).bind (b := (order.take 16).drop 15) fun _ =>
    (c _ (inner.telemetry _)).bind (b := []) fun _ => Follows.pure _

/-- **The order.** Whatever the called functions answer, a request that finishes has made these seventeen
calls, once each and in this order. If one panics or does not return, the calls are the list up to and
including that one, so nothing after it was started. In particular no side effect is dispatched for a
request that failed or was dropped before that point.

`I` says what is known about the calls made inside a stage. `execute_order_exact` takes none. -/
theorem execute_order (G : World Q C K) (S : Stages Q C K) (serves : Serves G S) (inner : StagesWithin I S) (q : Q) :
    Follows I order (run G Src.executeStages [.self, .query q]) := by
  rw [execute_stages_source G S serves]
  refine Follows.map _ ((prepare_order S inner q).bind (b := ["run_side_effects"]) fun r => ?_)
  exact (Follows.call (dispatched r) (inner.sideEffects _ _ _)).bind (b := []) fun _ => .pure _

/-- The same for stages that make no recorded call of their own: the trace is the list itself. -/
theorem execute_order_exact (G : World Q C K) (S : Stages Q C K) (serves : Serves G S)
    (quiet : StagesWithin (· = []) S) (q : Q) (h : Trace Q C K) :
    match run G Src.executeStages [.self, .query q] h with
    | .ok _ t => t.map (·.name) = order
    | .panic t | .never t => ∃ k, k < 17 ∧ t.map (·.name) = order.take (k + 1)
    | .stuck => False := by
  have := execute_order G S serves quiet q h
  cases e : run G Src.executeStages [.self, .query q] h <;> rw [e] at this
  · exact this.names
  · obtain ⟨k, l, x⟩ := this; exact ⟨k, l, x.names⟩
  · obtain ⟨k, l, x⟩ := this; exact ⟨k, l, x.names⟩
  · exact this

/-! ## Results -/

/-- `m` always comes back with `a`, whatever happened before. It may make calls. -/
def Returns {α : Type} (m : M Q C K α) (a : α) : Prop := ∀ h, ∃ t, m h = .ok a t

/-- If `m` comes back, its result satisfies `P`. -/
def Ensures {α : Type} (m : M Q C K α) (P : α → Prop) : Prop := ∀ h a t, m h = .ok a t → P a

theorem Returns.pure {α : Type} (a : α) : Returns (pure a : M Q C K α) a := fun _ => ⟨[], rfl⟩

theorem Returns.call {α : Type} (e : Event Q C K) {m : M Q C K α} {a : α} (x : Returns m a) :
    Returns (call e m) a := by
  intro h
  obtain ⟨t, x⟩ := x (h ++ [e])
  exact ⟨e :: t, run_call e x⟩

theorem Returns.bind {α β : Type} {m : M Q C K α} {f : α → M Q C K β} {a : α} {b : β}
    (x : Returns m a) (y : Returns (f a) b) : Returns (m >>= f) b := by
  intro h
  obtain ⟨t, x⟩ := x h
  obtain ⟨u, y⟩ := y (h ++ t)
  exact ⟨t ++ u, run_bind x y⟩

theorem Returns.map {α β : Type} {m : M Q C K α} {a : α} (f : α → β) (x : Returns m a) :
    Returns (f <$> m) (f a) := fun h =>
  let ⟨t, x⟩ := x h
  ⟨t, run_map f x⟩

theorem Ensures.bind {α β : Type} {m : M Q C K α} {f : α → M Q C K β} {P : β → Prop}
    (R : α → Prop) (x : Ensures m R) (y : ∀ a, R a → Ensures (f a) P) : Ensures (m >>= f) P := by
  intro h b t e
  rw [bind_def, M.bind] at e
  cases d : m h with
  | ok a u =>
    rw [d] at e
    simp only at e
    cases c : f a (h ++ u) with
    | ok b' v =>
      rw [c] at e
      injection e with e1 _
      subst e1
      exact y a (x _ _ _ d) _ _ _ c
    | _ => rw [c] at e; cases e
  | _ => rw [d] at e; cases e

theorem Ensures.any {α : Type} (m : M Q C K α) : Ensures m fun _ => True := fun _ _ _ _ => trivial

theorem Ensures.call {α : Type} (e : Event Q C K) {m : M Q C K α} {P : α → Prop} (x : Ensures m P) :
    Ensures (call e m) P := by
  intro h a t d
  unfold StageProof.call at d
  cases c : m (h ++ [e]) with
  | ok b u => rw [c] at d; injection d with d1 _; subst d1; exact x _ _ _ c
  | _ => rw [c] at d; cases d

/-! ## What the side effects receive -/

/-- **Dispatch.** When a request finishes, `run_side_effects` was its last call, after `finalize`. It received
the hydrated query and the finished candidates of the response, and as `non_selected_candidates` what the
selector left out followed by what the size limit cut off. -/
theorem dispatch_last (G : World Q C K) (S : Stages Q C K) (serves : Serves G S) (q : Q)
    {h t : Trace Q C K} {v : Val Q C K} {outs : List (Val Q C K)}
    (done : run G Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r before inner, S.prepare q h = .ok r before ∧ v = ResponseV r ∧ t = before ++ dispatched r :: inner ∧
      S.sideEffects r.query r.selected r.nonSelected (h ++ before ++ [dispatched r]) = .ok () inner := by
  rw [execute_stages_source G S serves] at done
  simp only [Stages.execute, gives, map_bind] at done
  rw [bind_def, M.bind] at done
  cases a : S.prepare q h with
  | ok r before =>
    rw [a] at done
    simp only [bind_def, M.bind, call, pure_def] at done
    cases b : S.sideEffects r.query r.selected r.nonSelected (h ++ before ++ [dispatched r]) with
    | ok x inner =>
      rw [b] at done
      simp only [after_ok] at done
      injection done with d1 d2
      injection d1 with d1 _
      exact ⟨r, before, inner, rfl, d1.symm, by simpa using d2.symm, b⟩
    | _ => rw [b] at done; cases done
  | _ => rw [a] at done; cases done

/-- **The size limit.** If `finalize` is the default, which changes nothing, the response has at most as many
candidates as `result_size_for` said. Nothing cuts the list after `finalize`. -/
theorem response_size (G : World Q C K) (S : Stages Q C K) (serves : Serves G S) (N : Nat)
    (size : ∀ q, Ensures (S.resultSize q) (· ≤ N)) (default : ∀ q cs, S.finalize q cs = pure cs) (q : Q) :
    Ensures (run G Src.executeStages [.self, .query q])
      (fun a => ∃ r : Delivery.Result Q C, a.1 = ResponseV r ∧ r.selected.length ≤ N) := by
  rw [execute_stages_source G S serves]
  simp only [gives, ← bind_pure_comp]
  refine Ensures.bind (fun r => r.selected.length ≤ N) ?_ fun r l => ?_
  · simp only [Stages.execute, Stages.prepare, default, bind_assoc, pure_bind]
    iterate 11 refine Ensures.bind _ (.any _) fun _ _ => ?_
    refine Ensures.bind (· ≤ N) (.call _ (size _)) fun n l => ?_
    refine Ensures.bind (fun cs => cs.length ≤ N) (.call _ ?_) fun cs k => ?_
    · intro h a t e
      injection e with e _
      subst e
      exact Nat.le_trans (List.length_take_le _ _) l
    · iterate 4 refine Ensures.bind _ (.any _) fun _ _ => ?_
      intro h a t e
      injection e with e _
      subst e
      exact k
  · intro h a t e
    injection e with e _
    subst e
    exact ⟨r, rfl, l⟩

/-! ## The link to `Delivery` -/

/-- Each called function returns what the ordered model of that stage gives. For the four stages whose parts
run at the same time this is the statement of framework-2. Calls made inside a stage are not restricted. -/
structure Agrees (S : Stages Q C K) (p : Delivery.Pipeline Q C) : Prop where
  hydrateQuery : ∀ q, Returns (S.hydrateQuery q) (Delivery.hydrateQuery p.queryHydrators q)
  hydrateDependentQuery : ∀ q, Returns (S.hydrateDependentQuery q) (Delivery.hydrateQuery p.dependentQueryHydrators q)
  fetchCandidates : ∀ q, Returns (S.fetchCandidates q) (Delivery.fetchAll p.sources q)
  hydrate : ∀ q cs, Returns (S.hydrate q cs) (Delivery.runHydrators p.hydrators q cs)
  retain : ∀ q, Returns (S.retain q) (p.retain q)
  filter : ∀ q cs, Returns (S.filter q cs) (Delivery.runFilters p.filters q cs)
  score : ∀ q cs, Returns (S.score q cs) (Delivery.runScorers p.scorers q cs)
  select : ∀ q cs, Returns (S.select q cs) (Delivery.select p.selector q cs)
  hydratePost : ∀ q cs, Returns (S.hydratePost q cs) (Delivery.runHydrators p.postHydrators q cs)
  filterPost : ∀ q cs, Returns (S.filterPost q cs) (Delivery.runFilters p.postFilters q cs)
  resultSize : ∀ q, Returns (S.resultSize q) (p.resultSize q)
  finalize : ∀ q cs, Returns (S.finalize q cs) (p.finalize q cs)
  telemetry : ∀ e, Returns (S.telemetry e) ()

theorem prepare_delivery {S : Stages Q C K} {p : Delivery.Pipeline Q C} (a : Agrees S p) (q : Q) :
    Returns (S.prepare q) (p.execute q) := by
  have tell := fun e => (a.telemetry e).call e
  exact (tell _).bind <| ((a.hydrateQuery _).call _).bind <| ((a.hydrateDependentQuery _).call _).bind <|
    ((a.fetchCandidates _).call _).bind <| ((a.hydrate _ _).call _).bind <| ((a.retain _).call _).bind <|
    ((a.filter _ _).call _).bind <| ((a.score _ _).call _).bind <| ((a.select _ _).call _).bind <|
    ((a.hydratePost _ _).call _).bind <| ((a.filterPost _ _).call _).bind <| ((a.resultSize _).call _).bind <|
    ((a.finalize _ _).call _).bind <| (tell _).bind <| (tell _).bind <| (tell _).bind <| .pure _

/-- **Refinement.** If the called functions agree with a `Delivery` pipeline, the text of `execute_stages`
returns the response of `Delivery.Pipeline.execute`, and its last call hands the side effects that response and
the model's `nonSelected`. -/
theorem execute_delivery (G : World Q C K) (S : Stages Q C K) (serves : Serves G S) (p : Delivery.Pipeline Q C)
    (a : Agrees S p) (effects : ∀ q sel non, Returns (S.sideEffects q sel non) ()) (q : Q) (h : Trace Q C K) :
    ∃ before inner, run G Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ dispatched (p.execute q) :: inner) := by
  obtain ⟨t, x⟩ := prepare_delivery a q h
  obtain ⟨u, y⟩ := effects (p.execute q).query (p.execute q).selected (p.execute q).nonSelected
    (h ++ t ++ [dispatched (p.execute q)])
  refine ⟨t, u, ?_⟩
  rw [execute_stages_source G S serves]
  have e : S.execute q h = .ok (p.execute q) (t ++ (dispatched (p.execute q) :: u ++ [])) :=
    run_bind x (run_bind (run_call _ y) rfl)
  simpa using run_map _ e

/-! ## The linked program -/

/-- A component of a `Delivery` pipeline. A side effect is known by a number. -/
inductive Part (Q C : Type)
  | filter (f : Delivery.Filter Q C)
  | scorer (s : Delivery.Scorer Q C)
  | selector (s : Delivery.Selector Q C)
  | effect (n : Nat)
  | source (s : Delivery.Source Q C)

/-- The components are those of `p`, and each method of a component does what `Delivery` says. `Scorer::run`
replaces a reply of the wrong length by errors, and `update_all` applies the scores that arrived. The hooks and
the four hydration stages are as in `Agrees`. Every call comes back, with an answer that depends on its
arguments only. `fetch_candidates` is not mentioned. -/
structure ModelsRest (L : Leaves Q C (Part Q C)) (p : Delivery.Pipeline Q C) : Prop where
  hydrateQuery : ∀ q, Returns (L.hydrateQuery q) (Delivery.hydrateQuery p.queryHydrators q)
  hydrateDependentQuery : ∀ q, Returns (L.hydrateDependentQuery q) (Delivery.hydrateQuery p.dependentQueryHydrators q)
  hydrate : ∀ q cs, Returns (L.hydrate q cs) (Delivery.runHydrators p.hydrators q cs)
  hydratePost : ∀ q cs, Returns (L.hydratePost q cs) (Delivery.runHydrators p.postHydrators q cs)
  retain : ∀ q, Returns (L.retain q) (p.retain q)
  resultSize : ∀ q, Returns (L.resultSize q) (p.resultSize q)
  finalize : ∀ q cs, Returns (L.finalize q cs) (p.finalize q cs)
  filters : Returns L.filters (p.filters.map .filter)
  postFilters : Returns L.postFilters (p.postFilters.map .filter)
  scorers : Returns L.scorers (p.scorers.map .scorer)
  selector : Returns L.selector (.selector p.selector)
  filterOn : ∀ f q, Returns (L.filterOn (.filter f) q) (f.enable q)
  filterRun : ∀ f q cs t, Returns (L.filterRun (.filter f) q cs t) (f.run q cs)
  scorerOn : ∀ s q, Returns (L.scorerOn (.scorer s) q) (s.enable q)
  scorerRun : ∀ s q cs, Returns (L.scorerRun (.scorer s) q cs) (Delivery.checkedLen (s.score q cs) cs.length)
  scorerApply : ∀ s cs rs, Returns (L.scorerApply (.scorer s) cs rs) (Delivery.updateAll s.update cs rs)
  selectorOn : ∀ s q, Returns (L.selectorOn (.selector s) q) (s.enable q)
  selectorRun : ∀ s q cs, Returns (L.selectorRun (.selector s) q cs) (s.run q cs)
  telemetry : ∀ e, Returns (L.telemetry e) ()

/-- The same, and `fetch_candidates` gives the lists of the enabled sources in order. `sourced_delivery` proves
that part. -/
structure Models (L : Leaves Q C (Part Q C)) (p : Delivery.Pipeline Q C) : Prop extends ModelsRest L p where
  fetchCandidates : ∀ q, Returns (L.fetchCandidates q) (Delivery.fetchAll p.sources q)

theorem Returns.keep {α : Type} (c : α → K) (f : K → M Q C K Bool) (b : α → Bool)
    (x : ∀ a, Returns (f (c a)) (b a)) (as : List α) :
    Returns (StageProof.keep f (as.map c)) ((as.filter b).map c) := by
  induction as with
  | nil => exact .pure _
  | cons a as ih =>
    refine (x a).bind (ih.bind ?_)
    cases e : b a <;> simpa [List.filter_cons, e] using Returns.pure _

theorem Returns.foldlM {α β : Type} (c : α → K) (f : β → K → M Q C K β) (g : β → α → β)
    (x : ∀ b a, Returns (f b (c a)) (g b a)) (as : List α) (b : β) :
    Returns ((as.map c).foldlM f b) (as.foldl g b) := by
  induction as generalizing b with
  | nil => exact .pure _
  | cons a as ih =>
    rw [List.map_cons, List.foldlM_cons]
    exact (x b a).bind (ih _)

variable {L : Leaves Q C (Part Q C)} {p : Delivery.Pipeline Q C}

theorem runFilters_delivery (m : Models L p) (fs : List (Delivery.Filter Q C)) (q : Q) (cs : List C) (t : String) :
    Returns (L.runFilters q cs (fs.map .filter) t) (Delivery.runFilters fs q cs) := by
  have tell := fun e => (m.telemetry e).call e
  refine (tell _).bind <| (Returns.keep Part.filter _ (·.enable q) (fun f => (m.filterOn f q).call _) fs).bind <|
    (tell _).bind <| (Returns.foldlM Part.filter _ (Delivery.filterStep q) (fun acc f => ?_) _ _).bind <|
    (tell _).bind <| .pure _
  exact ((m.filterRun f q acc.1 t).call _).bind (.pure _)

theorem models_agree (m : Models L p) : Agrees L.stages p where
  hydrateQuery := m.hydrateQuery
  hydrateDependentQuery := m.hydrateDependentQuery
  fetchCandidates := m.fetchCandidates
  hydrate := m.hydrate
  hydratePost := m.hydratePost
  retain := m.retain
  resultSize := m.resultSize
  finalize := m.finalize
  telemetry := m.telemetry
  filter q cs := (m.filters.call _).bind ((runFilters_delivery m _ q cs _).call _)
  filterPost q cs := (m.postFilters.call _).bind ((runFilters_delivery m _ q cs _).call _)
  score q cs := by
    have tell := fun e => (m.telemetry e).call e
    refine (tell _).bind <| (m.scorers.call _).bind <|
      (Returns.keep Part.scorer _ (·.enable q) (fun s => (m.scorerOn s q).call _) _).bind <| (tell _).bind <|
      (Returns.foldlM Part.scorer _ (fun acc (s : Delivery.Scorer Q C) => s.step q acc) (fun acc s => ?_) _ _).bind <| (tell _).bind <| .pure _
    exact ((m.scorerRun s q acc).call _).bind ((m.scorerApply s acc _).call _)
  select q cs := by
    have tell := fun e => (m.telemetry e).call e
    refine (tell _).bind <| (m.selector.call _).bind <| ((m.selectorOn _ q).call _).bind <| (tell _).bind ?_
    unfold Delivery.select
    cases p.selector.enable q <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]
    · exact (tell _).bind (.pure _)
    · exact (m.selector.call _).bind <| ((m.selectorRun _ q cs).call _).bind <| (tell _).bind (.pure _)

/-- What `run_side_effects` spawns for a response. -/
abbrev taskOf (ks : List K) (r : Delivery.Result Q C) : Val Q C K :=
  effectTask ks r.query r.selected r.nonSelected

/-- **The whole runner.** `execute_stages`, both filter stages, `run_filters`, `score`, `select` and
`run_side_effects`, all run from their text, return the response of `Delivery.Pipeline.execute`. The last thing
they do is hand `tokio::spawn` the task with the side effects, the query and the candidates of that response. -/
theorem linked_delivery (m : Models L p) (ks : List (Part Q C)) (effects : Returns L.effects ks)
    (spawn : ∀ v h, L.spawn v h = .ok () []) (q : Q) (h : Trace Q C (Part Q C)) :
    ∃ before, run L.linked Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) := by
  have disp : ∀ q sel non h, ∃ t, L.dispatch q sel non h =
      .ok () (t ++ [⟨.unit, "tokio::spawn", [effectTask ks q sel non]⟩]) := by
    intro q sel non h
    obtain ⟨t, x⟩ := effects.call (onSelf "side_effects" []) h
    obtain ⟨u, y⟩ := (m.telemetry (onSelf "name" [])).call (onSelf "name" []) (h ++ t)
    refine ⟨t ++ u, ?_⟩
    rw [List.append_assoc]
    exact run_bind x (run_bind y (run_call _ (spawn _ _)))
  obtain ⟨t, x⟩ := prepare_delivery (models_agree m) q h
  obtain ⟨u, y⟩ := disp (p.execute q).query (p.execute q).selected (p.execute q).nonSelected
    (h ++ t ++ [dispatched (p.execute q)])
  refine ⟨t ++ dispatched (p.execute q) :: u, ?_⟩
  rw [execute_linked]
  have e : L.stages.execute q h = .ok (p.execute q) (t ++ (dispatched (p.execute q) ::
      (u ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) ++ [])) :=
    run_bind x (run_bind (run_call _ y) rfl)
  simpa using run_map _ e

/-- **The side effects.** When the runtime runs that task, the side effects that are on for the query, in list
order, are handed to one `join_all`. All get the same input. -/
theorem side_effects_run (L : Leaves Q C K) (on : K → Q → Bool) (enabled : ∀ k q, Returns (L.effectOn k q) (on k q))
    (join : ∀ vs h, L.joinAll vs h = .ok () []) (ks : List K) (r : Delivery.Result Q C) (h : Trace Q C K) :
    ∃ before, runTask L.linked (taskOf ks r) h = .ok .unit (before ++ [⟨.unit, "join_all",
      [.list ((ks.filter (on · r.query)).map fun k =>
        .fut (.comp .effect k) "run" [InputV r.query r.selected r.nonSelected, .tag "PipelineStage::SideEffect"])]⟩]) := by
  rw [effects_source _ L (linked_answers L)]
  obtain ⟨t, x⟩ := Returns.keep id (fun k => call ⟨.comp .effect k, "enable", [.arc (.query r.query)]⟩
    (L.effectOn k r.query)) (on · r.query) (fun k => (enabled k r.query).call _) ks h
  refine ⟨t, ?_⟩
  simp only [List.map_id_fun, id_eq] at x
  exact run_map _ (run_bind x (run_call _ (join _ _)))

/-! ## Sources -/

/-- **The contract of `join_all`**, as the `futures` crate documents it: the output has one entry per future, in
the order of the futures, and each entry came from its own future. `gave v r` says that the future `v` can
give `r`. The contract says nothing about the order in which the futures run or finish, and nothing if one of
them panics or never finishes. -/
def KeepsOrder (join : List (Val Q C K) → M Q C K (List (Option (List C))))
    (gave : Val Q C K → Option (List C) → Prop) : Prop :=
  ∀ vs, Ensures (join vs) fun rs => rs.length = vs.length ∧
    ∀ (i : Nat) v r, vs[i]? = some v → rs[i]? = some r → gave v r

theorem Ensures.pure {α : Type} {P : α → Prop} {a : α} (x : P a) : Ensures (pure a : M Q C K α) P := by
  intro h b t e
  injection e with e _
  exact e ▸ x

theorem Ensures.keep {α : Type} (f : α → M Q C K Bool) (b : α → Bool) (x : ∀ a, Ensures (f a) (· = b a)) (as : List α) :
    Ensures (StageProof.keep f as) (· = as.filter b) := by
  induction as with
  | nil => exact .pure rfl
  | cons a as ih =>
    refine .bind _ (x a) fun c e => .bind _ ih fun r e' => .pure ?_
    subst e e'
    cases c : b a <;> simp [c]

/-- **The calls of `fetch_candidates`.** Its text is `Fetches.fetch`: ask each source once, in list order, whether
it is on, give one `join_all` the calls of those that are, in the same order, and join the lists that arrived. -/
theorem sources_calls (F : Fetches Q C K) (telemetry : Event Q C K → M Q C K Unit) (q : Q) :
    run (F.world telemetry) Src.fetchCandidates [.self, .query q] = gives .cands (F.fetch telemetry q) :=
  fetch_source F telemetry q

/-- **Concatenated sources.** Whenever the text of `fetch_candidates` comes back, `rs` holds what the call of each
enabled source gave, in the order of the sources, and nothing else. The result is the lists in `rs`, one after
another. An `Err`, which is `none`, adds nothing. Sources
may answer differently each time, and may run and finish in any order. -/
theorem sources_in_order (F : Fetches Q C K) (telemetry : Event Q C K → M Q C K Unit)
    (gave : Val Q C K → Option (List C) → Prop) (contract : KeepsOrder F.join gave) (ks : List K) (on : K → Q → Bool)
    (sources : Ensures F.sources (· = ks)) (enabled : ∀ k q, Ensures (F.sourceOn k q) (· = on k q)) (q : Q) :
    Ensures (run (F.world telemetry) Src.fetchCandidates [.self, .query q]) fun a =>
      ∃ rs : List (Option (List C)), rs.length = (ks.filter (on · q)).length ∧
        (∀ (i : Nat) k r, (ks.filter (on · q))[i]? = some k → rs[i]? = some r → gave (sourceCall q k) r) ∧
        a = (.cands (rs.flatMap (·.getD [])), []) := by
  rw [fetch_source]
  simp only [gives, ← bind_pure_comp, Fetches.fetch, bind_assoc]
  refine .bind _ (.any _) fun _ _ => .bind _ (.call _ sources) fun ks' e => ?_
  subst e
  refine .bind _ (Ensures.keep _ (on · q) (fun k => .call _ (enabled k q)) _) fun ks' e => ?_
  subst e
  refine .bind _ (.any _) fun _ _ => .bind _ (.call _ (contract _)) fun rs c => ?_
  refine .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .pure ?_
  refine ⟨rs, by simpa using c.1, fun i k r x y => c.2 i _ r ?_ y, rfl⟩
  simp [x]

/-- The sources are those of `p`, each gives what `Delivery` says, with `none` for an `Err`, and `join_all` keeps
its contract and comes back. -/
structure ModelsSources (F : Fetches Q C (Part Q C)) (ss : List (Delivery.Source Q C)) : Prop where
  sources : Returns F.sources (ss.map .source)
  sourceOn : ∀ s q, Returns (F.sourceOn (.source s) q) (s.enable q)
  contract : KeepsOrder F.join fun v r => ∀ s q, v = sourceCall q (.source s) → r = s.run q
  finishes : ∀ (on : List (Delivery.Source Q C)) q h, ∃ rs t, F.join (on.map fun s => sourceCall q (.source s)) h = .ok rs t

theorem fetch_delivery {F : Fetches Q C (Part Q C)} {ss : List (Delivery.Source Q C)} (m : ModelsSources F ss)
    {telemetry : Event Q C (Part Q C) → M Q C (Part Q C) Unit} (tell : ∀ e, Returns (telemetry e) ()) (q : Q) :
    Returns (F.fetch telemetry q) (Delivery.fetchAll ss q) := by
  have tell := fun e => (tell e).call e
  have join : ∀ on : List (Delivery.Source Q C),
      Returns (F.join ((on.map Part.source).map (sourceCall q))) (on.map (·.run q)) := by
    intro on h
    obtain ⟨rs, t, x⟩ := m.finishes on q h
    have c := m.contract _ _ _ _ x
    have e : rs = on.map (·.run q) := by
      refine List.ext_getElem (by simpa using c.1) fun i a b => ?_
      have b' : i < on.length := by simpa using b
      rw [List.getElem_map]
      exact c.2 i _ _ (by rw [List.getElem?_map, List.getElem?_eq_getElem b']; rfl) (List.getElem?_eq_getElem a) _ _ rfl
    rw [List.map_map]
    exact ⟨t, e ▸ x⟩
  refine (tell _).bind <| (m.sources.call _).bind <|
    (Returns.keep Part.source _ (·.enable q) (fun s => (m.sourceOn s q).call _) ss).bind <| (tell _).bind <|
    ((join _).call _).bind <| (tell _).bind <| (tell _).bind <| (tell _).bind ?_
  simpa [Delivery.fetchAll, List.flatMap_map] using Returns.pure _

/-- **The runner with its sources.** `linked_delivery` without its assumption about `fetch_candidates`, which now
runs from its text too. -/
theorem sourced_delivery {F : Fetches Q C (Part Q C)} (m : ModelsRest L p) (s : ModelsSources F p.sources)
    (ks : List (Part Q C)) (effects : Returns L.effects ks) (spawn : ∀ v h, L.spawn v h = .ok () []) (q : Q)
    (h : Trace Q C (Part Q C)) :
    ∃ before, run (L.withSources F) Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) := by
  have all : Models (L.sourced F) p :=
    { hydrateQuery := m.hydrateQuery, hydrateDependentQuery := m.hydrateDependentQuery, hydrate := m.hydrate
      hydratePost := m.hydratePost, retain := m.retain, resultSize := m.resultSize, finalize := m.finalize
      filters := m.filters, postFilters := m.postFilters, scorers := m.scorers, selector := m.selector
      filterOn := m.filterOn, filterRun := m.filterRun, scorerOn := m.scorerOn, scorerRun := m.scorerRun
      scorerApply := m.scorerApply, selectorOn := m.selectorOn, selectorRun := m.selectorRun
      telemetry := m.telemetry, fetchCandidates := fetch_delivery s m.telemetry }
  rw [execute_sourced]
  exact linked_delivery all ks effects spawn q h

/-! ## A request that fails, in the linked program -/

/-- The calls that the linked functions make. -/
def innerNames : List String :=
  ["filters", "post_selection_filters", "run_filters", "scorers", "selector", "StageStats::begin", "record_components",
   "enable", "run", "update_all", "finish_filters", "finish_with_size"]

/-- Every call in the trace satisfies `P`. -/
abbrev All (P : Event Q C K → Prop) (t : Trace Q C K) : Prop := ∀ e ∈ t, P e

abbrev Names (ns : List String) : Trace Q C K → Prop := All (·.name ∈ ns)

theorem Within.pure {α : Type} (P : Event Q C K → Prop) (a : α) : Within (All P) (pure a : M Q C K α) :=
  fun _ => by intro e x; cases x

theorem Within.bind {α β : Type} {P : Event Q C K → Prop} {m : M Q C K α} {f : α → M Q C K β}
    (x : Within (All P) m) (y : ∀ a, Within (All P) (f a)) : Within (All P) (m >>= f) := by
  intro h
  have x := x h
  rw [bind_def, M.bind]
  cases d : m h with
  | ok a t =>
    rw [d] at x
    have y := y a (h ++ t)
    simp only
    cases c : f a (h ++ t) <;> rw [c] at y
    case stuck => exact y
    all_goals exact fun e k => (List.mem_append.mp k).elim (x e) (y e)
  | _ => rw [d] at x; exact x

theorem Within.call {α : Type} {P : Event Q C K → Prop} (e : Event Q C K) {m : M Q C K α} (n : P e)
    (x : Within (· = []) m) : Within (All P) (call e m) := by
  intro h
  have x := x (h ++ [e])
  unfold StageProof.call
  cases c : m (h ++ [e]) <;> rw [c] at x
  case stuck => exact x
  all_goals
    simp only at x
    subst x
    intro d k
    rcases List.mem_cons.mp k with rfl | k
    · exact n
    · cases k

/-- A call of a linked function, which may make further calls. -/
theorem Within.nest {α : Type} {P : Event Q C K → Prop} (e : Event Q C K) {m : M Q C K α} (n : P e)
    (x : Within (All P) m) : Within (All P) (StageProof.call e m) := by
  intro h
  have x := x (h ++ [e])
  unfold StageProof.call
  cases c : m (h ++ [e]) <;> rw [c] at x
  case stuck => exact x
  all_goals
    intro d k
    rcases List.mem_cons.mp k with rfl | k
    · exact n
    · exact x d k

theorem Within.keep {P : Event Q C K → Prop} {f : K → M Q C K Bool} (x : ∀ k, Within (All P) (f k)) (ks : List K) :
    Within (All P) (StageProof.keep f ks) := by
  induction ks with
  | nil => exact .pure _ _
  | cons k ks ih => exact (x k).bind fun _ => ih.bind fun _ => .pure _ _

theorem Within.foldlM {β : Type} {P : Event Q C K → Prop} {f : β → K → M Q C K β}
    (x : ∀ b k, Within (All P) (f b k)) (ks : List K) (b : β) : Within (All P) (ks.foldlM f b) := by
  induction ks generalizing b with
  | nil => exact .pure _ _
  | cons k ks ih => rw [List.foldlM_cons]; exact (x b k).bind fun _ => ih _

/-- No side effects of this request are dispatched. -/
abbrev Clear : Trace Q C K → Prop := All fun e => e.name ≠ "run_side_effects" ∧ e.name ≠ "tokio::spawn"

/-- What the linked program leaves open makes no recorded call of its own, except that the five concurrent
stages may make any call that does not dispatch side effects. Each may panic or not return. -/
structure QuietLeaves (L : Leaves Q C K) : Prop where
  hydrateQuery : ∀ q, Within Clear (L.hydrateQuery q)
  hydrateDependentQuery : ∀ q, Within Clear (L.hydrateDependentQuery q)
  fetchCandidates : ∀ q, Within Clear (L.fetchCandidates q)
  hydrate : ∀ q cs, Within Clear (L.hydrate q cs)
  hydratePost : ∀ q cs, Within Clear (L.hydratePost q cs)
  retain : ∀ q, Within (· = []) (L.retain q)
  resultSize : ∀ q, Within (· = []) (L.resultSize q)
  finalize : ∀ q cs, Within (· = []) (L.finalize q cs)
  filters : Within (· = []) L.filters
  postFilters : Within (· = []) L.postFilters
  scorers : Within (· = []) L.scorers
  selector : Within (· = []) L.selector
  effects : Within (· = []) L.effects
  filterOn : ∀ k q, Within (· = []) (L.filterOn k q)
  filterRun : ∀ k q cs t, Within (· = []) (L.filterRun k q cs t)
  scorerOn : ∀ k q, Within (· = []) (L.scorerOn k q)
  scorerRun : ∀ k q cs, Within (· = []) (L.scorerRun k q cs)
  scorerApply : ∀ k cs rs, Within (· = []) (L.scorerApply k cs rs)
  selectorOn : ∀ k q, Within (· = []) (L.selectorOn k q)
  selectorRun : ∀ k q cs, Within (· = []) (L.selectorRun k q cs)
  spawn : ∀ v, Within (· = []) (L.spawn v)
  telemetry : ∀ e, Within (· = []) (L.telemetry e)

theorem Within.quiet {α : Type} {P : Event Q C K → Prop} {m : M Q C K α} (x : Within (· = []) m) :
    Within (All P) m := by
  intro h
  have x := x h
  cases c : m h <;> rw [c] at x
  case stuck => exact x
  all_goals (simp only at x; subst x; intro e k; cases k)

/-- The stages of the linked program, with the names their parts may use. Only `run_side_effects` spawns. -/
theorem linked_within {L : Leaves Q C K} (l : QuietLeaves L) :
    (∀ list ks stage q cs, list ∈ innerNames → Within (· = []) ks →
      Within (Names innerNames) (L.filterStage list ks stage q cs)) ∧
    (∀ q cs, Within (Names innerNames) (L.score q cs)) ∧ (∀ q cs, Within (Names innerNames) (L.select q cs)) ∧
    ∀ q sel non, Within (Names ["side_effects", "name", "tokio::spawn"]) (L.dispatch q sel non) := by
  have t := fun (e : Event Q C K) (n : e.name ∈ innerNames) =>
    Within.call (P := (·.name ∈ innerNames)) e n (l.telemetry e)
  refine ⟨fun list ks stage q cs n x => ?_, fun q cs => ?_, fun q cs => ?_, fun q sel non => ?_⟩
  · refine (Within.call _ n x).bind fun ks => Within.nest _ (by simp [innerNames]) ?_
    exact (t _ (by simp [innerNames])).bind fun _ =>
      (Within.keep (fun k => .call _ (by simp [innerNames]) (l.filterOn k q)) _).bind fun _ =>
      (t _ (by simp [innerNames])).bind fun _ =>
      (Within.foldlM (fun _ _ => (Within.call _ (by simp [innerNames]) (l.filterRun _ _ _ _)).bind fun _ => .pure _ _) _ _).bind
        fun _ => (t _ (by simp [innerNames])).bind fun _ => .pure _ _
  · exact (t _ (by simp [innerNames])).bind fun _ => (Within.call _ (by simp [innerNames]) l.scorers).bind fun _ =>
      (Within.keep (fun k => .call _ (by simp [innerNames]) (l.scorerOn k q)) _).bind fun _ =>
      (t _ (by simp [innerNames])).bind fun _ =>
      (Within.foldlM (fun _ _ => (Within.call _ (by simp [innerNames]) (l.scorerRun _ _ _)).bind fun _ =>
        .call _ (by simp [innerNames]) (l.scorerApply _ _ _)) _ _).bind
        fun _ => (t _ (by simp [innerNames])).bind fun _ => .pure _ _
  · refine (t _ (by simp [innerNames])).bind fun _ => (Within.call _ (by simp [innerNames]) l.selector).bind fun _ =>
      (Within.call _ (by simp [innerNames]) (l.selectorOn _ _)).bind fun on => (t _ (by simp [innerNames])).bind fun _ => ?_
    cases on <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]
    · exact (t _ (by simp [innerNames])).bind fun _ => .pure _ _
    · exact (Within.call _ (by simp [innerNames]) l.selector).bind fun _ =>
        (Within.call _ (by simp [innerNames]) (l.selectorRun _ _ _)).bind fun _ =>
        (t _ (by simp [innerNames])).bind fun _ => .pure _ _
  · exact (Within.call _ (by simp) l.effects).bind fun _ => (Within.call _ (by simp) (l.telemetry _)).bind fun _ =>
      .call _ (by simp) (l.spawn _)

theorem Within.mono {α : Type} {I J : Trace Q C K → Prop} {m : M Q C K α} (x : Within I m) (w : ∀ t, I t → J t) :
    Within J m := by
  intro h
  have x := x h
  cases c : m h <;> rw [c] at x
  case stuck => exact x
  all_goals exact w _ x

theorem Threaded.clear {ns : List String} {t : Trace Q C K} (x : Threaded Clear ns t)
    (n : "run_side_effects" ∉ ns ∧ "tokio::spawn" ∉ ns) : Clear t := by
  induction x with
  | nil => intro e k; cases k
  | cons e i _ ih =>
    simp only [List.mem_cons, not_or] at n
    intro d k
    rcases List.mem_cons.mp k with rfl | k
    · exact ⟨Ne.symm n.1.1, Ne.symm n.2.1⟩
    · exact (List.mem_append.mp k).elim (i d) (ih ⟨n.1.2, n.2.2⟩ d)

/-- **No side effects without a finished response.** In the linked program a request always has a meaning. If it
panics or never returns, then either no side effect was dispatched, or the response was already complete and
the failure lies in the dispatch itself. -/
theorem failed_request {L : Leaves Q C K} (l : QuietLeaves L) (q : Q) (h : Trace Q C K) :
    match run L.linked Src.executeStages [.self, .query q] h with
    | .ok _ _ => True
    | .panic t | .never t =>
      Clear t ∨
      ∃ r before inner, L.stages.prepare q h = .ok r before ∧ t = before ++ dispatched r :: inner
    | .stuck => False := by
  obtain ⟨filter, score, select, dispatch⟩ := linked_within l
  let S : Stages Q C K := { L.stages with sideEffects := fun _ _ _ => pure () }
  have named : ∀ {α : Type} {m : M Q C K α}, Within (Names innerNames) m → Within Clear m :=
    fun x => x.mono fun t n e k => by
      have m : e.name ∈ innerNames := n e k
      constructor <;> intro c <;> rw [c] at m <;> revert m <;> decide
  have w : StagesWithin Clear S := {
    hydrateQuery := l.hydrateQuery
    hydrateDependentQuery := l.hydrateDependentQuery
    fetchCandidates := l.fetchCandidates
    hydrate := l.hydrate
    retain := fun _ => (l.retain _).quiet
    filter := fun _ _ => named (filter _ _ _ _ _ (by simp [innerNames]) l.filters)
    score := fun _ _ => named (score _ _)
    select := fun _ _ => named (select _ _)
    hydratePost := l.hydratePost
    filterPost := fun _ _ => named (filter _ _ _ _ _ (by simp [innerNames]) l.postFilters)
    resultSize := fun _ => (l.resultSize _).quiet
    finalize := fun _ _ => (l.finalize _ _).quiet
    sideEffects := fun _ _ _ => .pure _ _
    telemetry := fun _ => (l.telemetry _).quiet }
  have o : Follows Clear (order.take 16) (L.stages.prepare q) := prepare_order S w q
  have clean : ∀ k (t : Trace Q C K), Threaded Clear ((order.take 16).take (k + 1)) t → Clear t := fun k t x =>
    x.clear ⟨fun m => absurd (List.mem_of_mem_take m) (by decide), fun m => absurd (List.mem_of_mem_take m) (by decide)⟩
  have o := o h
  rw [execute_linked]
  simp only [Stages.execute, gives, ← bind_pure_comp, bind_assoc]
  rw [bind_def, M.bind]
  cases c : L.stages.prepare q h with
  | stuck => rw [c] at o; exact o
  | panic t | never t => rw [c] at o; obtain ⟨k, _, x⟩ := o; exact .inl (clean k t x)
  | ok r before =>
    have d := dispatch r.query r.selected r.nonSelected (h ++ before ++ [dispatched r])
    simp only [bind_def, M.bind, call, Leaves.stages]
    cases b : L.dispatch r.query r.selected r.nonSelected (h ++ before ++ [dispatched r]) <;> rw [b] at d
    · trivial
    · exact .inr ⟨r, before, _, rfl, rfl⟩
    · exact .inr ⟨r, before, _, rfl, rfl⟩
    · exact d

/-- The same when `fetch_candidates` runs from its text, for sources that may fail in any way. -/
theorem failed_sourced {L : Leaves Q C K} {F : Fetches Q C K} (l : QuietLeaves (L.sourced F)) (q : Q)
    (h : Trace Q C K) :
    match run (L.withSources F) Src.executeStages [.self, .query q] h with
    | .ok _ _ => True
    | .panic t | .never t =>
      Clear t ∨ ∃ r before inner, (L.sourced F).stages.prepare q h = .ok r before ∧ t = before ++ dispatched r :: inner
    | .stuck => False := by
  rw [execute_sourced]
  exact failed_request l q h

/-- What `failed_sourced` asks of `fetch_candidates` follows from the same about its parts. -/
theorem fetch_clear {F : Fetches Q C K} {telemetry : Event Q C K → M Q C K Unit}
    (tell : ∀ e, Within (· = []) (telemetry e)) (sources : Within (· = []) F.sources)
    (on : ∀ k q, Within (· = []) (F.sourceOn k q)) (join : ∀ vs, Within Clear (F.join vs)) (q : Q) :
    Within Clear (F.fetch telemetry q) := by
  have told : ∀ e : Event Q C K, (e.name ≠ "run_side_effects" ∧ e.name ≠ "tokio::spawn") →
    Within Clear (call e (telemetry e)) := fun e n => .call e n (tell e)
  exact (told _ (by simp)).bind fun _ => (Within.call _ (by simp) sources).bind fun _ =>
    (Within.keep (fun k => .call _ (by simp) (on k q)) _).bind fun _ => (told _ (by simp)).bind fun _ =>
    (Within.nest _ (by simp) (join _)).bind fun _ => (told _ (by simp)).bind fun _ => (told _ (by simp)).bind fun _ =>
    (told _ (by simp)).bind fun _ => .pure _ _

/-! ## The assumptions can be met -/

/-- The outside for a `Delivery` pipeline with side effects `ks`: every call returns what the model says and does
nothing else. A component is never asked for a method of another kind, and would panic. -/
def ofPipeline (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) : Leaves Q C (Part Q C) where
  hydrateQuery q := pure (Delivery.hydrateQuery p.queryHydrators q)
  hydrateDependentQuery q := pure (Delivery.hydrateQuery p.dependentQueryHydrators q)
  fetchCandidates q := pure (Delivery.fetchAll p.sources q)
  hydrate q cs := pure (Delivery.runHydrators p.hydrators q cs)
  hydratePost q cs := pure (Delivery.runHydrators p.postHydrators q cs)
  retain q := pure (p.retain q)
  resultSize q := pure (p.resultSize q)
  finalize q cs := pure (p.finalize q cs)
  filters := pure (p.filters.map .filter)
  postFilters := pure (p.postFilters.map .filter)
  scorers := pure (p.scorers.map .scorer)
  selector := pure (.selector p.selector)
  effects := pure ks
  filterOn k q := match k with | .filter f => pure (f.enable q) | _ => panic
  filterRun k q cs _ := match k with | .filter f => pure (f.run q cs) | _ => panic
  scorerOn k q := match k with | .scorer s => pure (s.enable q) | _ => panic
  scorerRun k q cs := match k with | .scorer s => pure (Delivery.checkedLen (s.score q cs) cs.length) | _ => panic
  scorerApply k cs rs := match k with | .scorer s => pure (Delivery.updateAll s.update cs rs) | _ => panic
  selectorOn k q := match k with | .selector s => pure (s.enable q) | _ => panic
  selectorRun k q cs := match k with | .selector s => pure (s.run q cs) | _ => panic
  effectOn _ _ := pure true
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

theorem ofPipeline_rest (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) : ModelsRest (ofPipeline p ks) p := by
  constructor <;> intros <;> exact .pure _

theorem ofPipeline_models (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) : Models (ofPipeline p ks) p :=
  { ofPipeline_rest p ks with fetchCandidates := fun _ => .pure _ }

theorem ofPipeline_quiet (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) : QuietLeaves (ofPipeline p ks) := by
  have ok := fun {α : Type} (a : α) => show Within (· = []) (pure a : M Q C (Part Q C) α) from fun _ => rfl
  have clear := fun {α : Type} (a : α) => show Within Clear (pure a : M Q C (Part Q C) α) from
    fun _ _ k => by cases k
  have bad := fun {α : Type} => show Within (· = []) (panic : M Q C (Part Q C) α) from fun _ => rfl
  constructor
  all_goals first
    | exact ok _
    | exact fun _ => ok _
    | exact fun _ _ => ok _
    | exact fun _ => clear _
    | exact fun _ _ => clear _
    | intro k; cases k <;> intros <;> first | exact ok _ | exact bad

/-- `linked_delivery` without an assumption about the outside: every `Delivery` pipeline is an instance. -/
theorem pipeline_runs (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) (q : Q) (h : Trace Q C (Part Q C)) :
    ∃ before, run (ofPipeline p ks).linked Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) :=
  linked_delivery (ofPipeline_models p ks) ks (.pure _) (fun _ _ => rfl) q h

/-- Two ways to run futures that both keep the contract of `join_all`: from first to last, and from last to first
with each result put in its place. `ask` runs one future. -/
def inTurn (ask : Val Q C K → M Q C K (Option (List C))) (reversed : Bool) (vs : List (Val Q C K)) :
    M Q C K (List (Option (List C))) :=
  if reversed then List.reverse <$> each ask vs.reverse else each ask vs

theorem Ensures.each {α β : Type} (f : α → M Q C K β) (P : α → β → Prop) (x : ∀ a, Ensures (f a) (P a)) (as : List α) :
    Ensures (StageProof.each f as) fun bs => bs.length = as.length ∧
      ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → P a b := by
  induction as with
  | nil => exact .pure ⟨rfl, fun i a b e => by simp at e⟩
  | cons a as ih =>
    refine .bind _ (x a) fun b p => .bind _ ih fun bs c => .pure ⟨by simp [c.1], fun i a' b' e e' => ?_⟩
    cases i with
    | zero => simp at e e'; exact e ▸ e' ▸ p
    | succ i => simp at e e'; exact c.2 i a' b' e e'

/-- The contract does not depend on the order in which the futures run. -/
theorem inTurn_contract (ask : Val Q C K → M Q C K (Option (List C))) (gave : Val Q C K → Option (List C) → Prop)
    (x : ∀ v, Ensures (ask v) (gave v)) (reversed : Bool) : KeepsOrder (inTurn ask reversed) gave := by
  intro vs
  cases reversed with
  | false => exact Ensures.each ask gave x vs
  | true =>
    simp only [inTurn, ite_true, ← bind_pure_comp]
    refine .bind _ (Ensures.each ask gave x vs.reverse) fun rs c => .pure ⟨by simpa using c.1, fun i v r e e' => ?_⟩
    have n : rs.length = vs.length := by simpa using c.1
    have l : i < vs.length := (List.getElem?_eq_some_iff.mp e).1
    refine c.2 (vs.length - 1 - i) v r ?_ ?_
    · rw [List.getElem?_reverse (by omega), show vs.length - 1 - (vs.length - 1 - i) = i by omega]; exact e
    · rw [List.getElem?_reverse (by omega), n] at e'; exact e'

/-- Sources `ss`, run by `inTurn`. A run is recorded, and fails or gives what the model says. -/
def ofSources (ss : List (Delivery.Source Q C)) (reversed : Bool) : Fetches Q C (Part Q C) where
  sources := pure (ss.map .source)
  sourceOn k q := match k with | .source s => pure (s.enable q) | _ => panic
  join := inTurn (fun v => match v with
    | .fut (.comp .source (.source s)) _ [.query q, t] =>
      call ⟨.comp .source (.source s), "run", [.query q, t]⟩ (pure (s.run q))
    | _ => panic) reversed

theorem ofSources_models (ss : List (Delivery.Source Q C)) (reversed : Bool) :
    ModelsSources (ofSources ss reversed) ss where
  sources := .pure _
  sourceOn _ _ := .pure _
  contract := by
    refine inTurn_contract _ _ (fun v => ?_) reversed
    intro h a t e s q v'
    subst v'
    injection e with e _
    exact e.symm
  finishes on q h := by
    have all : ∀ (on : List (Delivery.Source Q C)), Returns (each (fun v : Val Q C (Part Q C) => match v with
        | .fut (.comp .source (.source s)) _ [.query q, t] =>
          call ⟨.comp .source (.source s), "run", [.query q, t]⟩ (pure (s.run q))
        | _ => panic) (on.map fun s => sourceCall q (.source s))) (on.map (·.run q)) := by
      intro on
      induction on with
      | nil => exact .pure _
      | cons s on ih => exact ((Returns.pure _).call _).bind (ih.bind (.pure _))
    cases reversed with
    | false => obtain ⟨t, x⟩ := all on h; exact ⟨_, t, x⟩
    | true =>
      obtain ⟨t, x⟩ := (all on.reverse).map List.reverse h
      rw [List.map_reverse] at x
      exact ⟨_, t, x⟩

/-- `sourced_delivery` without an assumption about the outside: every `Delivery` pipeline is an instance, whether
its sources run from first to last or from last to first. -/
theorem sourced_runs (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) (reversed : Bool) (q : Q)
    (h : Trace Q C (Part Q C)) :
    ∃ before, run ((ofPipeline p ks).withSources (ofSources p.sources reversed)) Src.executeStages [.self, .query q] h =
      .ok (ResponseV (p.execute q), []) (before ++ [⟨.unit, "tokio::spawn", [taskOf ks (p.execute q)]⟩]) :=
  sourced_delivery (ofPipeline_rest p ks) (ofSources_models _ _) ks (.pure _) (fun _ _ => rfl) q h

theorem Within.each {α : Type} {P : Event Q C K → Prop} {β : Type} {f : β → M Q C K α} (x : ∀ b, Within (All P) (f b))
    (bs : List β) : Within (All P) (StageProof.each f bs) := by
  induction bs with
  | nil => exact .pure _ _
  | cons b bs ih => exact (x b).bind fun _ => ih.bind fun _ => .pure _ _

/-- The assumptions of `failed_sourced` can be met too. -/
theorem sourced_quiet (p : Delivery.Pipeline Q C) (ks : List (Part Q C)) (reversed : Bool) :
    QuietLeaves ((ofPipeline p ks).sourced (ofSources p.sources reversed)) := by
  refine { ofPipeline_quiet p ks with fetchCandidates := fetch_clear (fun _ _ => rfl) (fun _ => rfl) ?_ fun vs => ?_ }
  · intro k; cases k <;> intro _ _ <;> rfl
  · have one : ∀ v : Val Q C (Part Q C), Within Clear (match v with
        | .fut (.comp .source (.source s)) _ [.query q, t] =>
          call ⟨.comp .source (.source s), "run", [.query q, t]⟩ (pure (s.run q))
        | _ => (panic : M Q C (Part Q C) (Option (List C)))) := by
      intro v
      split
      · exact .call _ (by simp) fun _ => rfl
      · exact Within.quiet fun _ => rfl
    cases reversed with
    | false => exact .each one vs
    | true =>
      show Within Clear (List.reverse <$> _)
      rw [← bind_pure_comp]
      exact (Within.each one vs.reverse).bind fun _ => .pure _ _

/-- Five sources: one on, one off, one that fails, one that finds nothing, one on. The kernel runs the text. -/
theorem sources_example :
    let source on out : Delivery.Source Nat Nat := { enable := fun _ => on, run := fun _ => out }
    let ss := [source true (some [1, 2]), source false (some [9]), source true none, source true (some []),
      source true (some [2, 3])]
    ∀ reversed, (match run ((ofSources ss reversed).world fun _ => pure ()) Src.fetchCandidates [.self, .query 0] [] with
      | .ok (.cands cs, []) _ => some cs
      | _ => none) = some [1, 2, 2, 3] := by
  intro source ss reversed
  cases reversed <;> rfl

/-! ## Default hooks -/

/-- A pipeline that does not replace the three hooks gets these: `result_size_for` asks `result_size`, `finalize`
changes nothing, and the retrieved candidates are kept. -/
theorem default_hooks (W : World Q C K) (q : Q) (cs : List C) (n : M Q C K Nat)
    (size : W (onSelf "result_size" []) = gives .nat n) :
    run W Src.resultSizeFor [.self, .query q] = gives .nat (call (onSelf "result_size" []) n) ∧
    run W Src.finalize [.self, .query q, .cands cs] = writes (pure cs) ∧
    run W Src.retainRetrieved [.self, .query q] = gives .bool (pure true) :=
  ⟨result_size_default W q n size, finalize_default W q cs, retain_default W q⟩

end StageRunner
