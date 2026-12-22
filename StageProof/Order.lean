import Delivery
import StageProof.Laws
import StageProof.Source

/-!
`execute_stages`, run from its text, is `Stages.execute`: seventeen calls and the list operations between them.
-/
namespace StageProof
variable {Q C K : Type}

/-- What the functions called by `execute_stages` do. -/
structure Stages (Q C K : Type) where
  hydrateQuery : Q → M Q C K Q
  hydrateDependentQuery : Q → M Q C K Q
  fetchCandidates : Q → M Q C K (List C)
  hydrate : Q → List C → M Q C K (List C)
  retain : Q → M Q C K Bool
  filter : Q → List C → M Q C K (List C × List C)
  score : Q → List C → M Q C K (List C)
  select : Q → List C → M Q C K (List C × List C)
  hydratePost : Q → List C → M Q C K (List C)
  filterPost : Q → List C → M Q C K (List C × List C)
  resultSize : Q → M Q C K Nat
  finalize : Q → List C → M Q C K (List C)
  sideEffects : Q → List C → List C → M Q C K Unit
  /-- `Instant::now`, `stat_result_size`, `name` and `pipeline_summary::emit`. -/
  telemetry : Event Q C K → M Q C K Unit

/-! The values that Rust uses for these results. -/

abbrev PairV (p : List C × List C) : Val Q C K := .tup [.cands p.1, .cands p.2]
abbrev SelectV (p : List C × List C) : Val Q C K :=
  .struct "SelectResult" [("selected", .cands p.1), ("non_selected", .cands p.2)]
abbrev InputV (q : Q) (sel non : List C) : Val Q C K :=
  .arc (.struct "SideEffectInput"
    [("query", .arc (.query q)), ("selected_candidates", .cands sel), ("non_selected_candidates", .cands non)])

/-- A call that gives `f a` when `m` gives `a`, and has no `&mut` argument. -/
abbrev gives {α : Type} (f : α → Val Q C K) (m : M Q C K α) : M Q C K (Val Q C K × List (Val Q C K)) :=
  (fun a => (f a, [])) <$> m

/-- A call of a method of the pipeline. -/
abbrev onSelf (name : String) (args : List (Val Q C K)) : Event Q C K := ⟨.self, name, args⟩

/-- `G` answers each call of `execute_stages` as `S` says. A call of an `async` method means the call and its
`.await`. Any behaviour with results of the right type can be given as an `S`. -/
structure Serves (G : World Q C K) (S : Stages Q C K) : Prop where
  hydrateQuery : ∀ q, G (onSelf "hydrate_query" [.query q]) = gives .query (S.hydrateQuery q)
  hydrateDependentQuery : ∀ q, G (onSelf "hydrate_dependent_query" [.query q]) =
    gives .query (S.hydrateDependentQuery q)
  fetchCandidates : ∀ q, G (onSelf "fetch_candidates" [.query q]) = gives .cands (S.fetchCandidates q)
  hydrate : ∀ q cs, G (onSelf "hydrate" [.query q, .cands cs]) = gives .cands (S.hydrate q cs)
  retain : ∀ q, G (onSelf "retain_retrieved_candidates" [.query q]) = gives .bool (S.retain q)
  filter : ∀ q cs, G (onSelf "filter" [.query q, .cands cs]) = gives PairV (S.filter q cs)
  score : ∀ q cs, G (onSelf "score" [.query q, .cands cs]) = gives .cands (S.score q cs)
  select : ∀ q cs, G (onSelf "select" [.query q, .cands cs]) = gives SelectV (S.select q cs)
  hydratePost : ∀ q cs, G (onSelf "hydrate_post_selection" [.query q, .cands cs]) =
    gives .cands (S.hydratePost q cs)
  filterPost : ∀ q cs, G (onSelf "filter_post_selection" [.query q, .cands cs]) = gives PairV (S.filterPost q cs)
  resultSize : ∀ q, G (onSelf "result_size_for" [.query q]) = gives .nat (S.resultSize q)
  finalize : ∀ q cs, G (onSelf "finalize" [.query q, .cands cs]) =
    (fun ds => (.unit, [.cands ds])) <$> S.finalize q cs
  sideEffects : ∀ q sel non, G (onSelf "run_side_effects" [InputV q sel non]) =
    gives (fun _ => .unit) (S.sideEffects q sel non)
  now : G ⟨.unit, "Instant::now", []⟩ =
    gives (fun _ => .handle "Instant::now") (S.telemetry ⟨.unit, "Instant::now", []⟩)
  size : ∀ cs, G (onSelf "stat_result_size" [.cands cs]) =
    gives (fun _ => .unit) (S.telemetry (onSelf "stat_result_size" [.cands cs]))
  name : G (onSelf "name" []) = gives (fun _ => .handle "name") (S.telemetry (onSelf "name" []))
  emit : ∀ as, G ⟨.unit, "pipeline_summary::emit", as⟩ =
    gives (fun _ => .unit) (S.telemetry ⟨.unit, "pipeline_summary::emit", as⟩)

/-- The calls up to `run_side_effects`, and what each one gets. The result holds the fields of the response
and the candidates that were not selected. -/
def Stages.prepare (S : Stages Q C K) (q₀ : Q) : M Q C K (Delivery.Result Q C) := do
  let tell e := call e (S.telemetry e)
  tell ⟨.unit, "Instant::now", []⟩
  let q₁ ← call (onSelf "hydrate_query" [.query q₀]) (S.hydrateQuery q₀)
  let q ← call (onSelf "hydrate_dependent_query" [.query q₁]) (S.hydrateDependentQuery q₁)
  let fetched ← call (onSelf "fetch_candidates" [.query q]) (S.fetchCandidates q)
  let hydrated ← call (onSelf "hydrate" [.query q, .cands fetched]) (S.hydrate q fetched)
  let retain ← call (onSelf "retain_retrieved_candidates" [.query q]) (S.retain q)
  let f ← call (onSelf "filter" [.query q, .cands hydrated]) (S.filter q hydrated)
  let scored ← call (onSelf "score" [.query q, .cands f.1]) (S.score q f.1)
  let s ← call (onSelf "select" [.query q, .cands scored]) (S.select q scored)
  let post ← call (onSelf "hydrate_post_selection" [.query q, .cands s.1]) (S.hydratePost q s.1)
  let g ← call (onSelf "filter_post_selection" [.query q, .cands post]) (S.filterPost q post)
  let n ← call (onSelf "result_size_for" [.query q]) (S.resultSize q)
  let final ← call (onSelf "finalize" [.query q, .cands (g.1.take n)]) (S.finalize q (g.1.take n))
  tell (onSelf "stat_result_size" [.cands final])
  tell (onSelf "name" [])
  tell ⟨.unit, "pipeline_summary::emit", [.handle "name", .handle "Instant::now", .nat final.length]⟩
  return { query := q, retrieved := if retain then hydrated else [], filtered := f.2 ++ g.2,
           selected := final, nonSelected := s.2 ++ g.1.drop n }

/-- The call that dispatches the side effects of a response. -/
abbrev dispatched (r : Delivery.Result Q C) : Event Q C K :=
  onSelf "run_side_effects" [InputV r.query r.selected r.nonSelected]

/-- The whole of `execute_stages`. -/
def Stages.execute (S : Stages Q C K) (q : Q) : M Q C K (Delivery.Result Q C) := do
  let r ← S.prepare q
  call (dispatched r) (S.sideEffects r.query r.selected r.nonSelected)
  return r

abbrev ResponseV (r : Delivery.Result Q C) : Val Q C K :=
  .struct "PipelineResult" [("retrieved_candidates", .cands r.retrieved), ("filtered_candidates", .cands r.filtered),
    ("selected_candidates", .cands r.selected), ("query", .arc (.query r.query))]

/-- An `if` whose branches leave the variables alone only chooses a value. -/
theorem pure_choice (c : Prop) [Decidable c] (v w : Val Q C K) (e : Env Q C K) :
    (if c then pure (v, e) else pure (w, e) : M Q C K _) = pure (if c then v else w, e) := by
  split <;> rfl

theorem choose_cands (c : Prop) [Decidable c] (a b : List C) :
    (if c then .cands a else .cands b : Val Q C K) = .cands (if c then a else b) := by
  split <;> rfl

theorem take_cut (n : Nat) (cs : List C) : cs.take (min n cs.length) = cs.take n := by
  rw [← List.take_take, List.take_length]

theorem drop_cut (n : Nat) (cs : List C) : cs.drop (min n cs.length) = cs.drop n := by
  by_cases h : n ≤ cs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

/-- Unfold the evaluator on concrete syntax and bring both sides to a flat sequence of calls. -/
macro "steps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) only [run, params, mutParams, getAll, eval, seq, args, inits, get, set, defined, leave,
    bindPat, bindPat.bindAll, bindPat.bindFields, fieldOf, field, function, method, await, ask, isAsync, isHandle,
    changes, change, libMethod, noMuts, writeBack, asBool, gives, onSelf,
    Option.map_some, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_eq_true,
    List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.add_sub_cancel_left, Nat.sub_self,
    bind_assoc, pure_bind, bind_pure_comp, map_bind, bind_map_left, Functor.map_map, map_pure, call_bind, call_map,
    stuck_bind, panic_bind, ite_true, ite_false, pure_choice, choose_cands, Nat.min_le_right, take_cut, drop_cut, $ls,*])

/-- **The text of `execute_stages` does what `Stages.execute` says**, in every world that answers its calls,
whatever the answers are: values that depend on everything that happened before, a panic, or no return. -/
theorem execute_stages_source (G : World Q C K) (S : Stages Q C K) (h : Serves G S) (q : Q) :
    run G Src.executeStages [.self, .query q] = gives ResponseV (S.execute q) := by
  steps [Src.executeStages, Stages.execute, Stages.prepare, h.now, h.hydrateQuery, h.hydrateDependentQuery, h.fetchCandidates,
    h.hydrate, h.retain, h.filter, h.score, h.select, h.hydratePost, h.filterPost, h.resultSize, h.finalize,
    h.sideEffects, h.size, h.name, h.emit]

end StageProof
