import NetworkProof.Update
import WiringProof.Decided

/-!
The flag through both query stages of each of the six pipelines, and through a pipeline inside a pipeline.
-/
namespace NetworkProof
open ServerProof WiringProof
open Delivery (QueryHydrator hydrateQuery)
variable {X C : Type}

theorem queryV_inj {a b : Query X} (h : queryV a = queryV b) : a = b :=
  Option.some.inj ((asQuery_enc a).symm.trans ((congrArg asQuery h).trans (asQuery_enc b)))

/-- **What is assumed of the query hydrators of `w`**: `update` is the published text. Nothing is said about `enable` and
`hydrate`. They may answer anything on any query, fail or panic. -/
def Follows (W : Works (Query X) C) (w : Wiring) : Prop :=
  ∀ k ∈ w.query ++ w.dependent, ∀ q h, applied k.type (queryV q) (queryV h) = some (queryV ((W.query k).update q h))

/-- **Every query hydrator that is in some pipeline has its text in `Src.updates`.** One text belongs to none. -/
theorem wired_have_text : (∀ w ∈ pipelines, ∀ k ∈ w.query ++ w.dependent, k.type ∈ Src.updates.map (·.1)) ∧
    (Src.updates.map (·.1)).filter (fun t => !(pipelines.flatMap fun w => (w.query ++ w.dependent).map (·.type)).contains t) =
      ["ImpressedPostsQueryHydrator"] := by decide +kernel

variable {W : Works (Query X) C} {w : Wiring}

/-- So `update` is `effect`. -/
theorem Follows.effect (f : Follows W w) (m : w ∈ pipelines) {k : Built} (hk : k ∈ w.query ++ w.dependent) (q h : Query X) :
    (W.query k).update q h = NetworkProof.effect k.type q h := by
  have a := f k hk q h
  rw [update_text k.type (wired_have_text.1 w m k hk)] at a
  exact (queryV_inj (Option.some.inj a)).symm

theorem fold_keeps {A Q : Type} {f : Q → A → Q} {P : Q → Prop} {l : List A} (step : ∀ x ∈ l, ∀ acc, P acc → P (f acc x))
    {acc : Q} (s : P acc) : P (l.foldl f acc) := by
  induction l generalizing acc with
  | nil => exact s
  | cons x l ih => exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) (step x List.mem_cons_self acc s)

/-- One stage. Each hydrator may be off, fail, or return any query. -/
theorem hydrate_keeps {Q : Type} {P : Q → Prop} {hs : List (QueryHydrator Q)} {q : Q}
    (keeps : ∀ x ∈ hs, ∀ r, x.run q = some r → ∀ acc, P acc → P (x.update acc r)) (start : P q) : P (hydrateQuery hs q) := by
  refine fold_keeps (fun x hx acc s => ?_) start
  cases e : x.run q with
  | none => exact s
  | some r => exact keeps x (List.mem_filter.mp hx).1 r e acc s

theorem hydrate_same {hs : List (QueryHydrator (Query X))} (keeps : ∀ x ∈ hs, ∀ q r, Same (x.update q r) q) (q : Query X) :
    Same (hydrateQuery hs q) q :=
  hydrate_keeps (P := (Same · q)) (fun x hx r _ acc s => (keeps x hx acc r).trans s) (.refl q)

/-- **Both query stages of each pipeline keep the flag**, and every other field that is not in the list of `rest`. -/
theorem query_same (f : Follows W w) (m : w ∈ pipelines) (q : Query X) : Same ((W.pipeline w).query q) q := by
  have one : ∀ ks : List Built, (∀ k ∈ ks, k ∈ w.query ++ w.dependent) → ∀ q, Same (hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q) q := by
    intro ks sub q
    refine hydrate_same (fun x hx q r => ?_) q
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    show Same ((W.query k).update q r) q
    rw [f.effect m (sub k hk)]
    exact effect_same _ _ _
  exact (one w.dependent (fun k hk => List.mem_append_right _ hk) _).trans (one w.query (fun k hk => List.mem_append_left _ hk) q)

/-- The flag after the first stage alone, which the dependent hydrators read. -/
theorem first_stage_same (f : Follows W w) (m : w ∈ pipelines) (q : Query X) :
    Same (hydrateQuery (W.pipeline w).queryHydrators q) q := by
  refine hydrate_same (fun x hx q r => ?_) q
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  show Same ((W.query k).update q r) q
  rw [f.effect m (List.mem_append_left _ hk)]
  exact effect_same _ _ _

/-- **A pipeline inside a pipeline.** The inner one gets the hydrated query of the outer one, and hydrates it again. -/
theorem nested_same {D : Type} {O : Works (Query X) D} {o : Wiring} (fo : Follows O o) (mo : o ∈ pipelines) (f : Follows W w) (m : w ∈ pipelines)
    (q : Query X) : Same ((W.pipeline w).query ((O.pipeline o).query q)) q :=
  (query_same f m _).trans (query_same fo mo q)

/-! ## The assumption can be met, and it is needed -/

/-- Any components, with the published updates. -/
def published (W : Works (Query X) C) : Works (Query X) C := { W with query := fun k => { W.query k with update := effect k.type } }

theorem published_follows (W : Works (Query X) C) (m : w ∈ pipelines) : Follows (published W) w :=
  fun k hk q h => update_text k.type (wired_have_text.1 w m k hk) q h

/-- Changing the flag in one update is enough to lose it. -/
theorem flag_needs_follows (W : Works (Query X) C) (k : Built) (h : Query X) (off : h.inNetworkOnly = false) (q : Query X) (on : q.inNetworkOnly = true)
    (enabled : W.on k q = true) :
    let W' := { W with query := fun _ => { hydrate := fun _ => some (.ok h), update := fun q h => { q with inNetworkOnly := h.inNetworkOnly } } }
    (hydrateQuery [(W'.queryComp k).toDelivery] q).inNetworkOnly = false ∧ q.inNetworkOnly = true := by
  refine ⟨?_, on⟩
  have : (W.on k q) = true := enabled
  simp only [hydrateQuery, Works.queryComp, HydrationProof.QueryComp.toDelivery, List.filter_cons, List.filter_nil, this, ite_true, List.foldl_cons,
    List.foldl_nil, Option.bind_some, Except.toOption]
  exact off

end NetworkProof
