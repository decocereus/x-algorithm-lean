import WiringProof.Eval
import RouteProof.Wiring
import RunnerComposition

/-!
A pipeline that was read from its text, in the runner that was read from its text.

`RunnerComposition.composed` runs `execute_stages` and all its stages for any component lists. Here those lists,
the size limit and the hooks are the ones in a `Wiring`, so the components are known by how the constructor made
them. What a component does, except when it is on, stays open: `Works`. Clients, remote answers and the bodies of
the components are in there.
-/
namespace WiringProof
open StageProof StageRunner RunnerProof RouteProof
open HydrationProof (QueryComp Comp Sched)
open Activation (Component)
variable {Q C : Type}

/-! ## The runner with these lists -/

/-- The runner's questions about the pipeline, answered by `w`. The getters return fields that nothing changes after
the constructor, so each gives the same list every time. `flag f q` is the field `f` of the query. -/
def Wiring.leaves (w : Wiring) (flag : String → Q → Bool) (L : Leaves Q C Built) : Leaves Q C Built :=
  { L with
    filters := pure w.filters
    postFilters := pure w.postFilters
    scorers := pure w.scorers
    selector := pure w.selector
    effects := pure w.effects
    resultSize := fun _ => pure w.size
    finalize := fun _ cs => pure cs
    retain := fun q => pure (match w.retain with | .always => true | .field f => flag f q) }

def Wiring.fetches (w : Wiring) (F : Fetches Q C Built) : Fetches Q C Built := { F with sources := pure w.sources }

/-- The hydrators. A component may do something else after other calls. `RunnerProof.Team` can spawn only the list
that `hydrators()` returns, and `Published.lean` proves that it is the same list. -/
def Wiring.crew (w : Wiring) (query : Trace Q C Built → Built → QueryComp Q)
    (part : Trace Q C Built → Built → Hydration.Part Q C) (sched : Trace Q C Built → Sched Q C)
    (dropped : Trace Q C Built → Bool) : Crew Q C Built where
  team h :=
    { query := w.query.map (query h), dependent := w.dependent.map (query h), hydrators := w.hydrators.map (part h)
      spawned := fun _ => w.spawned.isSome, post := w.post.map (part h) }
  sched := sched
  dropped := dropped

/-- **The stages of a finished request, for components with state.** `RunnerComposition.composed_flow` with the
lists of `w`. `L`, `F`, `query` and `part` are arbitrary programs that see all earlier calls. So a source may write
a cell that a later hydrator reads, as `ThunderSource` and `FollowingRepliedUsersHydrator` do. Every stage after the
two that change the query asks its components about `q₂`, and not about the query `q` of the request. -/
theorem wired_flow (w : Wiring) (flag : String → Q → Bool) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (query : Trace Q C Built → Built → QueryComp Q) (part : Trace Q C Built → Built → Hydration.Part Q C)
    (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool)
    (sorts : (w.crew query part sched dropped).Sorts) (q : Q) {h t : Trace Q C Built} {v : Val Q C Built}
    {outs : List (Val Q C Built)}
    (done : run (composed (w.leaves flag L) (w.fetches F) (w.crew query part sched dropped)) Src.executeStages
      [.self, .query q] h = .ok (v, outs) t) :
    let H := w.crew query part sched dropped
    let L := w.leaves flag L
    ∃ q₁ q₂ fetched hydrated f scored s post g,
      Made h t (onSelf "hydrate_query" [.query q]) (H.ask Team.query q) q₁ ∧
      Made h t (onSelf "hydrate_dependent_query" [.query q₁]) (H.ask Team.dependent q₁) q₂ ∧
      Made h t (onSelf "fetch_candidates" [.query q₂]) ((w.fetches F).fetch L.telemetry q₂) fetched ∧
      Made h t (onSelf "hydrate" [.query q₂, .cands fetched]) (H.hydrate q₂ fetched) hydrated ∧
      Made h t (onSelf "filter" [.query q₂, .cands hydrated])
        (L.filterStage "filters" (pure w.filters) "PipelineStage::Filter" q₂ hydrated) f ∧
      Made h t (onSelf "score" [.query q₂, .cands f.1]) (L.score q₂ f.1) scored ∧
      Made h t (onSelf "select" [.query q₂, .cands scored]) (L.select q₂ scored) s ∧
      Made h t (onSelf "hydrate_post_selection" [.query q₂, .cands s.1]) (H.hydratePost q₂ s.1) post ∧
      Made h t (onSelf "filter_post_selection" [.query q₂, .cands post])
        (L.filterStage "post_selection_filters" (pure w.postFilters) "PipelineStage::PostSelectionFilter" q₂ post) g ∧
      v = ResponseV {
        query := q₂
        retrieved := if (match w.retain with | .always => true | .field f => flag f q₂) then hydrated else []
        filtered := f.2 ++ g.2, selected := g.1.take w.size, nonSelected := s.2 ++ g.1.drop w.size } := by
  obtain ⟨q₁, q₂, fetched, hydrated, retain, f, scored, s, post, g, n, final,
    m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, e⟩ := RunnerComposition.composed_flow _ _ _ sorts q done
  have pure_eq : ∀ {α : Type} {e : Event Q C Built} {a b : α}, Made h t e (pure a : M Q C Built α) b → b = a := by
    rintro α e a b ⟨_, _, _, -, y⟩
    injection y with y _
    exact y.symm
  rw [pure_eq m5, pure_eq m11] at e
  rw [pure_eq m11] at m12
  rw [pure_eq m12] at e
  exact ⟨q₁, q₂, fetched, hydrated, f, scored, s, post, g, m1, m2, m3, m4, m6, m7, m8, m9, m10, e⟩

/-! ## What the components do -/

/-- The entry of `Activation.wiring` for a component: its name and the text of its `enable`. -/
def condition (k : Built) : Option Component := components.find? (·.name == k.type)

/-- Everything about the components that this file leaves open, by how they were made. Each answer may depend on
the constructor's arguments, so on every client. `on` is the exception: where the text of `enable` gives a Boolean
for a query, `on` is that Boolean (`on_text`). It is free for a query on which the text leaves the fragment. -/
structure Works (Q C : Type) where
  /-- The fields and switches of a query. No switch is assumed to have its default. -/
  store : Q → Store
  /-- All else that `enable` can read, such as a decider or the environment: any value at each place. -/
  other : Built → Q → List Nat → Activation.V
  on : Built → Q → Bool
  on_text : ∀ k c q b, condition k = some c → (store q).enabled (other k q) c = some b → on k q = b
  /-- A Boolean field of the query. -/
  flag : String → Q → Bool
  flag_store : ∀ f q b, (store q).field f = .ofBool b → flag f q = b
  /-- Query hydrators and hydrators. Their own `enable` is not used. `on` replaces it. -/
  query : Built → QueryComp Q
  part : Built → Hydration.Part Q C
  /-- `none` is an `Err`. -/
  source : Built → Q → Option (List C)
  filter : Built → Q → List C → List C × List C
  score : Built → Q → List C → List (Option C)
  update : Built → C → C → C
  select : Built → Q → List C → List C × List C

def withEnable (on : Q → Bool) : Hydration.Part Q C → Hydration.Part Q C
  | .one h => .one { h with enable := on }
  | .two h => .two { h with enable := on }

theorem withEnable_on (on : Q → Bool) (p : Hydration.Part Q C) : (withEnable on p).comp.enable = on := by cases p <;> rfl

namespace Works
variable (W : Works Q C)

def queryComp (k : Built) : QueryComp Q := { W.query k with enable := W.on k }
def hydrator (k : Built) : Hydration.Part Q C := withEnable (W.on k) (W.part k)
def sourceOf (k : Built) : Delivery.Source Q C := { enable := W.on k, run := W.source k }
def filterOf (k : Built) : Delivery.Filter Q C := { enable := W.on k, run := W.filter k }
def scorerOf (k : Built) : Delivery.Scorer Q C := { enable := W.on k, score := W.score k, update := W.update k }
def selectorOf (k : Built) : Delivery.Selector Q C := { enable := W.on k, run := W.select k }

/-- **The model of a wired pipeline**: exactly the components of `w`, in its order, each under its own condition,
with its limit and hooks. -/
def pipeline (w : Wiring) : Delivery.Pipeline Q C where
  queryHydrators := w.query.map fun k => (W.queryComp k).toDelivery
  dependentQueryHydrators := w.dependent.map fun k => (W.queryComp k).toDelivery
  sources := w.sources.map W.sourceOf
  hydrators := w.hydrators.map fun k => (W.hydrator k).comp.toDelivery
  filters := w.filters.map W.filterOf
  scorers := w.scorers.map W.scorerOf
  selector := W.selectorOf w.selector
  postHydrators := w.post.map fun k => (W.hydrator k).comp.toDelivery
  postFilters := w.postFilters.map W.filterOf
  resultSize _ := w.size
  retain q := match w.retain with | .always => true | .field f => W.flag f q

/-- The crew of `w` with these hydrators. -/
abbrev crew (w : Wiring) (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool) : Crew Q C Built :=
  w.crew (fun _ => W.queryComp) (fun _ => W.hydrator) sched dropped

end Works

/-! ## Two readings of "the component gives this" -/

/-- What `Returns` and `Gives` share. -/
structure Reading (R : ∀ {α : Type}, M Q C Built α → α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), R (pure a) a
  call : ∀ {α : Type} (e : Event Q C Built) {m : M Q C Built α} {a : α}, R m a → R (call e m) a
  bind : ∀ {α β : Type} {m : M Q C Built α} {f : α → M Q C Built β} {a : α} {b : β}, R m a → R (f a) b → R (m >>= f) b

theorem returns_reading : Reading (Q := Q) (C := C) Returns := ⟨.pure, fun e _ _ x => Returns.call e x, .bind⟩
theorem gives_reading : Reading (Q := Q) (C := C) Gives := ⟨.pure, .call, .bind⟩

/-- The components in `L` and `F` do what `W` says. With `Returns` each call comes back. With `Gives` any of them may
panic or never return. -/
structure Obeys (R : ∀ {α : Type}, M Q C Built α → α → Prop) (W : Works Q C) (L : Leaves Q C Built)
    (F : Fetches Q C Built) : Prop where
  filterOn : ∀ k q, R (L.filterOn k q) (W.on k q)
  filterRun : ∀ k q cs t, R (L.filterRun k q cs t) (W.filter k q cs)
  scorerOn : ∀ k q, R (L.scorerOn k q) (W.on k q)
  scorerRun : ∀ k q cs, R (L.scorerRun k q cs) (Delivery.checkedLen (W.score k q cs) cs.length)
  scorerApply : ∀ k cs rs, R (L.scorerApply k cs rs) (Delivery.updateAll (W.update k) cs rs)
  selectorOn : ∀ k q, R (L.selectorOn k q) (W.on k q)
  selectorRun : ∀ k q cs, R (L.selectorRun k q cs) (W.select k q cs)
  sourceOn : ∀ k q, R (F.sourceOn k q) (W.on k q)
  /-- One answer for each source, in the order of the sources. -/
  join : ∀ (ks : List Built) q, R (F.join (ks.map (sourceCall q))) (ks.map (W.source · q))
  telemetry : ∀ e, R (L.telemetry e) ()

/-- `join` follows from the contract that the `futures` crate documents, whatever the order in which the sources
finish. -/
theorem join_keeps {W : Works Q C} {F : Fetches Q C Built}
    (contract : KeepsOrder F.join fun v r => ∀ k q, v = sourceCall q k → r = W.source k q) (ks : List Built) (q : Q) :
    Gives (F.join (ks.map (sourceCall q))) (ks.map (W.source · q)) := by
  intro h rs t x
  have c := contract _ _ _ _ x
  refine List.ext_getElem (by simpa using c.1) fun i a b => ?_
  have b' : i < ks.length := by simpa using b
  rw [List.getElem_map]
  exact c.2 i _ _ (by rw [List.getElem?_map, List.getElem?_eq_getElem b']; rfl) (List.getElem?_eq_getElem a) _ _ rfl

section
variable {R : ∀ {α : Type}, M Q C Built α → α → Prop} (rd : Reading (Q := Q) (C := C) R)
include rd

theorem Reading.keep {f : Built → M Q C Built Bool} {b : Built → Bool} (x : ∀ k, R (f k) (b k)) (ks : List Built) :
    R (StageProof.keep f ks) (ks.filter b) := by
  induction ks with
  | nil => exact rd.pure _
  | cons k ks ih =>
    refine rd.bind (x k) (rd.bind ih ?_)
    cases e : b k <;> simpa [List.filter_cons, e] using rd.pure _

theorem Reading.foldlM {β : Type} {f : β → Built → M Q C Built β} {g : β → Built → β} (x : ∀ b k, R (f b k) (g b k))
    (ks : List Built) (b : β) : R (ks.foldlM f b) (ks.foldl g b) := by
  induction ks generalizing b with
  | nil => exact rd.pure _
  | cons k ks ih => rw [List.foldlM_cons]; exact rd.bind (x b k) (ih _)

variable {W : Works Q C} {L : Leaves Q C Built} {F : Fetches Q C Built} (o : Obeys R W L F)
include o

theorem Reading.tell (e e' : Event Q C Built) : R (StageProof.call e (L.telemetry e')) () := rd.call _ (o.telemetry _)

theorem filterStage_reads (list stage : String) (ks : List Built) (q : Q) (cs : List C) :
    R (L.filterStage list (pure ks) stage q cs) (Delivery.runFilters (ks.map W.filterOf) q cs) := by
  have step : ∀ acc k, R (L.filterStep q stage acc k) (Delivery.filterStep q acc (W.filterOf k)) := fun acc k =>
    rd.bind (rd.call _ (o.filterRun k q acc.1 stage)) (rd.pure _)
  refine rd.bind (rd.call _ (rd.pure ks)) (rd.call _ ?_)
  rw [Delivery.runFilters, List.filter_map, List.foldl_map]
  exact rd.bind (rd.tell o _ _) <| rd.bind (rd.keep (fun k => rd.call _ (o.filterOn k q)) ks) <|
    rd.bind (rd.tell o _ _) <| rd.bind (rd.foldlM step _ _) <| rd.bind (rd.tell o _ _) <| rd.pure _

theorem score_reads (w : Wiring) (flag : String → Q → Bool) (q : Q) (cs : List C) :
    R ((w.leaves flag L).score q cs) (Delivery.runScorers (w.scorers.map W.scorerOf) q cs) := by
  have step : ∀ acc k, R ((w.leaves flag L).scoreStep q acc k) ((W.scorerOf k).step q acc) := fun acc k =>
    rd.bind (rd.call _ (o.scorerRun k q acc)) (rd.call _ (o.scorerApply k acc _))
  rw [Delivery.runScorers, List.filter_map, List.foldl_map]
  exact rd.bind (rd.tell o _ _) <| rd.bind (rd.call _ (rd.pure w.scorers)) <|
    rd.bind (rd.keep (fun k => rd.call _ (o.scorerOn k q)) _) <| rd.bind (rd.tell o _ _) <|
    rd.bind (rd.foldlM step _ _) <| rd.bind (rd.tell o _ _) <| rd.pure _

theorem select_reads (w : Wiring) (flag : String → Q → Bool) (q : Q) (cs : List C) :
    R ((w.leaves flag L).select q cs) (Delivery.select (W.selectorOf w.selector) q cs) := by
  refine rd.bind (rd.tell o _ _) <| rd.bind (rd.call _ (rd.pure w.selector)) <|
    rd.bind (rd.call _ (o.selectorOn w.selector q)) <| rd.bind (rd.tell o _ _) ?_
  show R _ (if W.on w.selector q then W.select w.selector q cs else (cs, []))
  cases W.on w.selector q <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]
  · exact rd.bind (rd.tell o _ _) (rd.pure _)
  · exact rd.bind (rd.call _ (rd.pure w.selector)) <| rd.bind (rd.call _ (o.selectorRun _ q cs)) <|
      rd.bind (rd.tell o _ _) (rd.pure _)

theorem fetch_reads (w : Wiring) (q : Q) :
    R ((w.fetches F).fetch L.telemetry q) (Delivery.fetchAll (w.sources.map W.sourceOf) q) := by
  have e : Delivery.fetchAll (w.sources.map W.sourceOf) q =
      ((w.sources.filter (W.on · q)).map (W.source · q)).flatMap (·.getD []) := by
    rw [Delivery.fetchAll, List.filter_map, List.flatMap_map, List.flatMap_map]; rfl
  rw [e]
  exact rd.bind (rd.tell o _ _) <| rd.bind (rd.call _ (rd.pure w.sources)) <|
    rd.bind (rd.keep (fun k => rd.call _ (o.sourceOn k q)) _) <| rd.bind (rd.tell o _ _) <|
    rd.bind (rd.call _ (o.join _ q)) <| rd.bind (rd.tell o _ _) <| rd.bind (rd.tell o _ _) <|
    rd.bind (rd.tell o _ _) <| rd.pure _

/-- The stages of `w` other than the four hydration stages, and then the response. -/
theorem prepare_reads (w : Wiring) (H : Crew Q C Built) (p : Delivery.Pipeline Q C)
    (same : p = { W.pipeline w with hydrators := p.hydrators }) (q : Q)
    (ask : ∀ q, R (H.ask Team.query q) (Delivery.hydrateQuery (W.pipeline w).queryHydrators q))
    (dep : ∀ q, R (H.ask Team.dependent q) (Delivery.hydrateQuery (W.pipeline w).dependentQueryHydrators q))
    (hyd : ∀ cs, R (H.hydrate ((W.pipeline w).query q) cs) (Delivery.runHydrators p.hydrators ((W.pipeline w).query q) cs))
    (post : ∀ q cs, R (H.hydratePost q cs) (Delivery.runHydrators (W.pipeline w).postHydrators q cs)) :
    R ((((w.leaves W.flag L).sourced (w.fetches F)).hydrated H).stages.prepare q) (p.execute q) := by
  rw [same]
  exact rd.bind (rd.tell o _ _) <| rd.bind (rd.call _ (ask q)) <| rd.bind (rd.call _ (dep _)) <|
    rd.bind (rd.call _ (fetch_reads rd o w _)) <| rd.bind (rd.call _ (hyd _)) <| rd.bind (rd.call _ (rd.pure _)) <|
    rd.bind (rd.call _ (filterStage_reads rd o _ _ w.filters _ _)) <| rd.bind (rd.call _ (score_reads rd o w W.flag _ _)) <|
    rd.bind (rd.call _ (select_reads rd o w W.flag _ _)) <| rd.bind (rd.call _ (post _ _)) <|
    rd.bind (rd.call _ (filterStage_reads rd o _ _ w.postFilters _ _)) <| rd.bind (rd.call _ (rd.pure _)) <|
    rd.bind (rd.call _ (rd.pure _)) <| rd.bind (rd.tell o _ _) <| rd.bind (rd.tell o _ _) <| rd.bind (rd.tell o _ _) <|
    rd.pure _

end
end WiringProof
