import WiringProof.Runner

/-!
Components that a model leaves out.

`Works.pipeline w` has every component of `w`. A smaller model is right in two cases:

* the components it lacks are off (`pruned`), for example at the published defaults;
* it only speaks about a part of the query and of a candidate, and each component it lacks does not change that part
  (`Models`, `models_response`). The components it has must do on the part what the real ones do on the whole.
-/
namespace WiringProof
open Delivery
universe u v
variable {Q C : Type}

/-! ## Components that are off -/

/-- `w` with the components that `keep` keeps. The selector stays, since a selector that is off selects all. -/
def Wiring.prune (w : Wiring) (keep : Built → Bool) : Wiring :=
  { w with
    query := w.query.filter keep, dependent := w.dependent.filter keep, sources := w.sources.filter keep
    hydrators := w.hydrators.filter keep, filters := w.filters.filter keep, scorers := w.scorers.filter keep
    post := w.post.filter keep, postFilters := w.postFilters.filter keep, effects := w.effects.filter keep }

/-- The components of `w`, without the selector. -/
def Wiring.members (w : Wiring) : List Built := w.query ++ w.dependent ++ w.sources ++ w.hydrators ++ w.filters ++
  w.scorers ++ w.post ++ w.postFilters ++ w.effects

theorem filter_pruned {α : Type u} (f : Built → α) (on : α → Bool) (keep : Built → Bool) (ks : List Built)
    (off : ∀ k ∈ ks, keep k = false → on (f k) = false) : ((ks.filter keep).map f).filter on = (ks.map f).filter on := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ih := ih fun k m => off k (.tail _ m)
    cases e : keep k
    · simp only [List.filter_cons, e, List.map_cons, off k (.head _) e, Bool.false_eq_true, ite_false, ih]
    · simp only [List.filter_cons, e, List.map_cons, ite_true, ih]

/-- **Components that are off can be left out.** The response is the same, and the same side effects are started. -/
theorem pruned (W : Works Q C) (w : Wiring) (keep : Built → Bool)
    (off : ∀ k ∈ w.members, keep k = false → ∀ q, W.on k q = false) (q : Q) :
    (W.pipeline (w.prune keep)).execute q = (W.pipeline w).execute q ∧
      ∀ q, (w.prune keep).effects.filter (W.on · q) = w.effects.filter (W.on · q) := by
  have sub : ∀ ks : List Built, (∀ k ∈ ks, k ∈ w.members) → ∀ k ∈ ks, keep k = false → ∀ q, W.on k q = false :=
    fun _ s k m e => off k (s k m) e
  simp only [Wiring.members, List.mem_append] at sub
  have hq := sub w.query (fun k m => by simp [m])
  have hd := sub w.dependent (fun k m => by simp [m])
  have hs := sub w.sources (fun k m => by simp [m])
  have hh := sub w.hydrators (fun k m => by simp [m])
  have hf := sub w.filters (fun k m => by simp [m])
  have hc := sub w.scorers (fun k m => by simp [m])
  have hp := sub w.post (fun k m => by simp [m])
  have hg := sub w.postFilters (fun k m => by simp [m])
  have he := sub w.effects (fun k m => by simp [m])
  have en : ∀ k, (W.hydrator k).comp.toDelivery.enable = W.on k := fun k => withEnable_on (W.on k) (W.part k)
  have e1 : ∀ q, hydrateQuery (W.pipeline (w.prune keep)).queryHydrators q = hydrateQuery (W.pipeline w).queryHydrators q := fun q => by
    unfold hydrateQuery; exact congrArg (List.foldl _ q) (filter_pruned _ _ keep _ fun k m e => hq k m e q)
  have e2 : ∀ q, hydrateQuery (W.pipeline (w.prune keep)).dependentQueryHydrators q =
      hydrateQuery (W.pipeline w).dependentQueryHydrators q := fun q => by
    unfold hydrateQuery; exact congrArg (List.foldl _ q) (filter_pruned _ _ keep _ fun k m e => hd k m e q)
  have e3 : ∀ q, fetchAll (W.pipeline (w.prune keep)).sources q = fetchAll (W.pipeline w).sources q := fun q => by
    unfold fetchAll; exact congrArg (List.flatMap _) (filter_pruned _ _ keep _ fun k m e => hs k m e q)
  have e4 : ∀ q cs, runHydrators (W.pipeline (w.prune keep)).hydrators q cs = runHydrators (W.pipeline w).hydrators q cs := fun q cs => by
    unfold runHydrators
    exact congrArg (List.foldl _ cs) (filter_pruned _ _ keep _ fun k m e => (congrFun (en k) q).trans (hh k m e q))
  have e5 : ∀ q cs, runFilters (W.pipeline (w.prune keep)).filters q cs = runFilters (W.pipeline w).filters q cs := fun q cs => by
    unfold runFilters; exact congrArg (List.foldl _ _) (filter_pruned _ _ keep _ fun k m e => hf k m e q)
  have e6 : ∀ q cs, runScorers (W.pipeline (w.prune keep)).scorers q cs = runScorers (W.pipeline w).scorers q cs := fun q cs => by
    unfold runScorers; exact congrArg (List.foldl _ _) (filter_pruned _ _ keep _ fun k m e => hc k m e q)
  have e7 : ∀ q cs, runHydrators (W.pipeline (w.prune keep)).postHydrators q cs = runHydrators (W.pipeline w).postHydrators q cs :=
    fun q cs => by
      unfold runHydrators
      exact congrArg (List.foldl _ cs) (filter_pruned _ _ keep _ fun k m e => (congrFun (en k) q).trans (hp k m e q))
  have e8 : ∀ q cs, runFilters (W.pipeline (w.prune keep)).postFilters q cs = runFilters (W.pipeline w).postFilters q cs := fun q cs => by
    unfold runFilters; exact congrArg (List.foldl _ _) (filter_pruned _ _ keep _ fun k m e => hg k m e q)
  refine ⟨?_, fun q => ?_⟩
  · unfold Pipeline.execute
    simp only [e1, e2, e3, e4, e5, e6, e7, e8]
    rfl
  · have := filter_pruned id (W.on · q) keep w.effects fun k m e => he k m e q
    rwa [List.map_id, List.map_id] at this

/-! ## Components that do not show -/

/-- `bs` models `as`: in order, each of `as` is matched by the next of `bs`, or does not show. -/
inductive Covers {α : Type u} {β : Type v} (same : α → β → Prop) (hidden : α → Prop) : List α → List β → Prop
  | nil : Covers same hidden [] []
  | keep {a b as bs} : same a b → Covers same hidden as bs → Covers same hidden (a :: as) (b :: bs)
  | skip {a as bs} : hidden a → Covers same hidden as bs → Covers same hidden (a :: as) bs

theorem foldl_covers {α : Type u} {β : Type v} {A B : Type} {same : α → β → Prop} {hidden : α → Prop} (f : A → B) {on : α → Bool} {on' : β → Bool}
    {g : A → α → A} {g' : B → β → B} {as : List α} {bs : List β} (c : Covers same hidden as bs)
    (hs : ∀ x y, same x y → on x = on' y ∧ (on x = true → ∀ acc, f (g acc x) = g' (f acc) y))
    (hh : ∀ x, hidden x → on x = true → ∀ acc, f (g acc x) = f acc) (acc : A) :
    f ((as.filter on).foldl g acc) = (bs.filter on').foldl g' (f acc) := by
  induction c generalizing acc with
  | nil => rfl
  | @keep a b as bs m _ ih =>
    obtain ⟨e, s⟩ := hs a b m
    cases o : on a
    · rw [o] at e; simp only [List.filter_cons, o, ← e, Bool.false_eq_true, ite_false, ih]
    · have s := s o; rw [o] at e; simp only [List.filter_cons, o, ← e, ite_true, List.foldl_cons, ih, s]
  | @skip a as bs h _ ih =>
    cases o : on a
    · simp only [List.filter_cons, o, Bool.false_eq_true, ite_false, ih]
    · simp only [List.filter_cons, o, ite_true, List.foldl_cons, ih, hh a h o]

section
variable {Q' C' : Type} (a : Q → Q') (b : C → C')

/-- What a query hydrator makes of `acc` after reading `q`. -/
def queryStep (h : QueryHydrator Q) (q acc : Q) : Q := match h.run q with
  | some r => h.update acc r
  | none => acc

def hydratorStep (h : Hydrator Q C) (q : Q) (cs acc : List C) : List C := h.apply q acc (h.fetch q cs)

/-- The part of a response that a model speaks about. -/
def part (r : Result Q C) : Result Q' C' where
  query := a r.query
  retrieved := r.retrieved.map b
  filtered := r.filtered.map b
  selected := r.selected.map b
  nonSelected := r.nonSelected.map b

/-- **`m` is a model of `p` for the parts `a` and `b`.** Each component of `p` is on exactly when its partner is and
does the same to the part, or it has no partner and, while it is on, leaves the part as it is. A source without a
partner gives nothing, and a filter without a partner removes nothing. -/
structure Models (p : Pipeline Q C) (m : Pipeline Q' C') : Prop where
  query : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ acc, a (queryStep h q acc) = queryStep h' (a q) (a acc)))
    (fun h => ∀ q, h.enable q = true → ∀ acc, a (queryStep h q acc) = a acc) p.queryHydrators m.queryHydrators
  dependent : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ acc, a (queryStep h q acc) = queryStep h' (a q) (a acc)))
    (fun h => ∀ q, h.enable q = true → ∀ acc, a (queryStep h q acc) = a acc) p.dependentQueryHydrators m.dependentQueryHydrators
  sources : Covers (fun s s' => ∀ q, s.enable q = s'.enable (a q) ∧ (s.enable q = true → ((s.run q).getD []).map b = (s'.run (a q)).getD []))
    (fun s => ∀ q, s.enable q = true → (s.run q).getD [] = []) p.sources m.sources
  hydrators : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b =
      hydratorStep h' (a q) (cs.map b) (acc.map b)))
    (fun h => ∀ q, h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b = acc.map b) p.hydrators m.hydrators
  filters : Covers (fun f f' => ∀ q, f.enable q = f'.enable (a q) ∧ (f.enable q = true → ∀ cs, ((f.run q cs).1.map b, (f.run q cs).2.map b) =
      f'.run (a q) (cs.map b)))
    (fun f => ∀ q, f.enable q = true → ∀ cs, (f.run q cs).1.map b = cs.map b ∧ (f.run q cs).2 = []) p.filters m.filters
  scorers : Covers (fun s s' => ∀ q, s.enable q = s'.enable (a q) ∧ (s.enable q = true → ∀ cs, (s.step q cs).map b = s'.step (a q) (cs.map b)))
    (fun s => ∀ q, s.enable q = true → ∀ cs, (s.step q cs).map b = cs.map b) p.scorers m.scorers
  selector : ∀ q cs, ((select p.selector q cs).1.map b, (select p.selector q cs).2.map b) = select m.selector (a q) (cs.map b)
  post : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b =
      hydratorStep h' (a q) (cs.map b) (acc.map b)))
    (fun h => ∀ q, h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b = acc.map b) p.postHydrators m.postHydrators
  postFilters : Covers (fun f f' => ∀ q, f.enable q = f'.enable (a q) ∧ (f.enable q = true → ∀ cs, ((f.run q cs).1.map b, (f.run q cs).2.map b) =
      f'.run (a q) (cs.map b)))
    (fun f => ∀ q, f.enable q = true → ∀ cs, (f.run q cs).1.map b = cs.map b ∧ (f.run q cs).2 = []) p.postFilters m.postFilters
  size : ∀ q, p.resultSize q = m.resultSize (a q)
  finalize : ∀ q cs, (p.finalize q cs).map b = m.finalize (a q) (cs.map b)
  retain : ∀ q, p.retain q = m.retain (a q)

variable {a b} {p : Pipeline Q C} {m : Pipeline Q' C'}

theorem query_covered {hs : List (QueryHydrator Q)} {hs' : List (QueryHydrator Q')}
    (c : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ acc, a (queryStep h q acc) = queryStep h' (a q) (a acc)))
      (fun h => ∀ q, h.enable q = true → ∀ acc, a (queryStep h q acc) = a acc) hs hs') (q : Q) :
    a (hydrateQuery hs q) = hydrateQuery hs' (a q) :=
  foldl_covers a (g := fun acc h => queryStep h q acc) (g' := fun acc h => queryStep h (a q) acc) c (fun _ _ s => s q) (fun _ h => h q) q

theorem hydrators_covered {hs : List (Hydrator Q C)} {hs' : List (Hydrator Q' C')}
    (c : Covers (fun h h' => ∀ q, h.enable q = h'.enable (a q) ∧ (h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b =
        hydratorStep h' (a q) (cs.map b) (acc.map b)))
      (fun h => ∀ q, h.enable q = true → ∀ cs acc, (hydratorStep h q cs acc).map b = acc.map b) hs hs') (q : Q) (cs : List C) :
    (runHydrators hs q cs).map b = runHydrators hs' (a q) (cs.map b) :=
  foldl_covers (List.map b) (g := fun acc h => hydratorStep h q cs acc) (g' := fun acc h => hydratorStep h (a q) (cs.map b) acc) c
    (fun _ _ s => ⟨(s q).1, fun o => (s q).2 o cs⟩) (fun _ h o => h q o cs) cs

theorem filters_covered {fs : List (Filter Q C)} {fs' : List (Filter Q' C')}
    (c : Covers (fun f f' => ∀ q, f.enable q = f'.enable (a q) ∧ (f.enable q = true → ∀ cs, ((f.run q cs).1.map b, (f.run q cs).2.map b) =
        f'.run (a q) (cs.map b)))
      (fun f => ∀ q, f.enable q = true → ∀ cs, (f.run q cs).1.map b = cs.map b ∧ (f.run q cs).2 = []) fs fs') (q : Q) (cs : List C) :
    ((runFilters fs q cs).1.map b, (runFilters fs q cs).2.map b) = runFilters fs' (a q) (cs.map b) :=
  foldl_covers (fun r : List C × List C => (r.1.map b, r.2.map b)) (g := filterStep q) (g' := filterStep (a q)) c
    (fun x y s => ⟨(s q).1, fun o acc => by
      have := (s q).2 o acc.1
      simp only [filterStep, List.map_append]; rw [← this]⟩)
    (fun x h o acc => by have := h q o acc.1; simp only [filterStep, this.1, this.2, List.append_nil]) (cs, [])

theorem scorers_covered (M : Models a b p m) (q : Q) (cs : List C) :
    (runScorers p.scorers q cs).map b = runScorers m.scorers (a q) (cs.map b) :=
  foldl_covers (List.map b) (g := fun acc (s : Scorer Q C) => s.step q acc) (g' := fun acc (s : Scorer Q' C') => s.step (a q) acc) M.scorers
    (fun _ _ s => s q) (fun _ h => h q) cs

theorem sources_covered (M : Models a b p m) (q : Q) : (fetchAll p.sources q).map b = fetchAll m.sources (a q) := by
  unfold fetchAll
  have c := M.sources
  generalize p.sources = ss at c ⊢
  generalize m.sources = ss' at c ⊢
  induction c with
  | nil => rfl
  | @keep s s' _ _ e _ ih =>
    obtain ⟨e, r⟩ := e q
    cases o : s.enable q
    · rw [o] at e; simp only [List.filter_cons, o, ← e, Bool.false_eq_true, ite_false, ih]
    · have r := r o; rw [o] at e
      simp only [List.filter_cons, o, ← e, ite_true, List.flatMap_cons, List.map_append, ih, r]
  | @skip s _ _ e _ ih =>
    cases o : s.enable q
    · simp only [List.filter_cons, o, Bool.false_eq_true, ite_false, ih]
    · simp only [List.filter_cons, o, ite_true, List.flatMap_cons, e q o, List.nil_append, ih]

/-- **A model may leave out what does not show.** Then its response is the part of the real response, for every query:
the query, the candidates of each kind, and their order. -/
theorem models_response (M : Models a b p m) (q : Q) : part a b (p.execute q) = m.execute (a q) := by
  have q2 : a (p.query q) = m.query (a q) := (query_covered M.dependent _).trans (congrArg _ (query_covered M.query q))
  have hyd : (runHydrators p.hydrators (p.query q) (fetchAll p.sources (p.query q))).map b =
      runHydrators m.hydrators (m.query (a q)) (fetchAll m.sources (m.query (a q))) := by
    rw [hydrators_covered M.hydrators, sources_covered M, q2]
  have fil := filters_covered M.filters (p.query q) (runHydrators p.hydrators (p.query q) (fetchAll p.sources (p.query q)))
  rw [hyd, q2] at fil
  have sel := M.selector (p.query q) (runScorers p.scorers (p.query q)
    (runFilters p.filters (p.query q) (runHydrators p.hydrators (p.query q) (fetchAll p.sources (p.query q)))).1)
  have f1 := congrArg Prod.fst fil
  simp only at f1
  rw [scorers_covered M, q2, f1] at sel
  have pos := filters_covered M.postFilters (p.query q) (runHydrators p.postHydrators (p.query q) (select p.selector (p.query q)
    (runScorers p.scorers (p.query q)
      (runFilters p.filters (p.query q) (runHydrators p.hydrators (p.query q) (fetchAll p.sources (p.query q)))).1)).1)
  have s1 := congrArg Prod.fst sel
  simp only at s1
  rw [hydrators_covered M.post, q2, s1] at pos
  have f2 := congrArg Prod.snd fil
  have s2 := congrArg Prod.snd sel
  have g1 := congrArg Prod.fst pos
  have g2 := congrArg Prod.snd pos
  simp only at f2 s2 g1 g2
  have ret := M.retain (p.query q)
  have siz := M.size (p.query q)
  rw [q2] at ret siz
  show Result.mk _ _ _ _ _ = Result.mk _ _ _ _ _
  congr 1
  · show List.map b (if p.retain (p.query q) then _ else []) = if m.retain (m.query (a q)) then _ else []
    rw [ret]; split
    · exact hyd
    · rfl
  · show List.map b (_ ++ _) = _ ++ _
    rw [List.map_append]; exact congr (congrArg _ f2) g2
  · show List.map b (p.finalize (p.query q) _) = m.finalize (m.query (a q)) _
    rw [M.finalize, q2]
    refine congrArg _ ?_
    show List.map b (List.take (p.resultSize (p.query q)) _) = List.take (m.resultSize (m.query (a q))) _
    rw [List.map_take, siz]; exact congrArg _ g1
  · show List.map b (_ ++ List.drop (p.resultSize (p.query q)) _) = _ ++ List.drop (m.resultSize (m.query (a q))) _
    rw [List.map_append, List.map_drop, siz]; exact congr (congrArg _ s2) (congrArg _ g1)

/-- Nothing of `xs` shows. -/
theorem Covers.none {α : Type u} {β : Type v} {same : α → β → Prop} {hidden : α → Prop} :
    ∀ {xs}, (∀ x ∈ xs, hidden x) → Covers same hidden xs []
  | [], _ => .nil
  | _ :: _, h => .skip (h _ (.head _)) (Covers.none fun x m => h x (.tail _ m))

/-- Each has a partner. -/
theorem Covers.all {ι : Type} {α : Type u} {β : Type v} {same : α → β → Prop} {hidden : α → Prop} (f : ι → α) (g : ι → β)
    (r : ∀ i, same (f i) (g i)) : ∀ is : List ι, Covers same hidden (is.map f) (is.map g)
  | [] => .nil
  | i :: is => .keep (r i) (Covers.all f g r is)

end
end WiringProof
