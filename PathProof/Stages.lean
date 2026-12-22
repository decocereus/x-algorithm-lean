import PipelineWiring

/-!
The runner with a source that is a program.

In `WiringProof.Obeys` each source has one answer for a query. The first source of For You runs another pipeline, whose
hydrators may be cancelled, so it may answer in several ways. Here the join only has to keep its contract, and a source
may give any answer that `gave` allows. The rest of the runner is as in `WiringProof.wired_finished`.
-/
namespace PathProof
open StageProof StageRunner RunnerProof RunnerComposition WiringProof
open HydrationProof (Sched QueryComp)
variable {Q C : Type}

/-- The sources without their answers. `Obeys Gives W L F.mute` says nothing about `F.join`. -/
def mute (F : Fetches Q C Built) : Fetches Q C Built := { F with join := fun _ _ => .never [] }

/-- `F.join` keeps the order of `join_all`, and each source gives what `gave` allows for it. -/
abbrev Joins (F : Fetches Q C Built) (gave : Built → Q → Option (List C) → Prop) : Prop :=
  KeepsOrder F.join fun v r => ∀ k q, v = sourceCall q k → gave k q r

theorem ensures_gives {α : Type} {f : α → Val Q C Built} {m : M Q C Built α} {P : Val Q C Built × List (Val Q C Built) → Prop}
    (x : Ensures (gives f m) P) : Ensures m fun a => P (f a, []) := by
  intro h a t e
  refine x h _ t ?_
  show M.bind m _ h = _
  simp only [M.bind, e]
  show Out.ok _ (t ++ []) = _
  rw [List.append_nil]

/-- The source `k` gives what `A` allows, and every other source its answer in `W`. -/
def Answer₁ (W : Works Q C) (k : Built) (A : Q → Option (List C) → Prop) (j : Built) (q : Q) (r : Option (List C)) : Prop :=
  (j = k → A q r) ∧ (j ≠ k → r = W.source j q)

/-- **The first source is a program, the others are as in `W`.** If the stage comes back and that source is on, then it
answered, and its answer is one that it can give. -/
theorem fetch_first {W : Works Q C} {w : Wiring} {L : Leaves Q C Built} {F : Fetches Q C Built} {k : Built} {rest : List Built}
    (src : w.sources = k :: rest) (new : k ∉ rest) (sourceOn : ∀ k q, Gives (F.sourceOn k q) (W.on k q))
    {A : Q → Option (List C) → Prop} (join : Joins F (Answer₁ W k A)) (q : Q) :
    Ensures ((w.fetches F).fetch L.telemetry q) fun cs => ∃ a, (W.on k q = true → A q a) ∧
      cs = Delivery.fetchAll ({ enable := W.on k, run := fun _ => a } :: rest.map W.sourceOf) q := by
  have x := ensures_gives ((fetch_source (w.fetches F) L.telemetry q) ▸
    sources_in_order (w.fetches F) L.telemetry _ join (k :: rest) W.on (src ▸ Gives.pure _) sourceOn q)
  intro h cs t e
  obtain ⟨rs, len, each, y⟩ := x h cs t e
  injection y with y _
  injection y with y
  subst y
  have others : ∀ rs : List (Option (List C)), rs.length = (rest.filter (W.on · q)).length →
      (∀ (i : Nat) j r, (rest.filter (W.on · q))[i]? = some j → rs[i]? = some r → r = W.source j q) →
      rs = (rest.filter (W.on · q)).map (W.source · q) := by
    intro rs len each
    refine List.ext_getElem (by simpa using len) fun i a b => ?_
    have b' : i < (rest.filter (W.on · q)).length := by simpa using b
    rw [List.getElem_map]
    exact each i _ _ (List.getElem?_eq_getElem b') (List.getElem?_eq_getElem a)
  have tail : Delivery.fetchAll (rest.map W.sourceOf) q = ((rest.filter (W.on · q)).map (W.source · q)).flatMap (·.getD []) := by
    rw [Delivery.fetchAll, List.filter_map, List.flatMap_map, List.flatMap_map]; rfl
  have ne : ∀ {j}, j ∈ rest.filter (W.on · q) → j ≠ k := fun m e => new (e ▸ (List.mem_filter.mp m).1)
  cases on : W.on k q with
  | false =>
    rw [List.filter_cons, on] at len each
    refine ⟨none, by simp, ?_⟩
    rw [others rs len fun i j r a b => (each i j r a b j q rfl).2 (ne (List.mem_of_getElem? a)), ← tail]
    simp only [Delivery.fetchAll, List.filter_cons, on, Bool.false_eq_true, ite_false]
  | true =>
    rw [List.filter_cons, on] at len each
    cases rs with
    | nil => cases len
    | cons r rs =>
      refine ⟨r, fun _ => (each 0 k r rfl rfl k q rfl).1 rfl, ?_⟩
      have t := others rs (by simpa using len) fun i j r a b =>
        (each (i + 1) j r (by simpa using a) (by simpa using b) j q rfl).2 (ne (List.mem_of_getElem? a))
      subst t
      rw [List.flatMap_cons, ← tail]
      simp only [Delivery.fetchAll, List.filter_cons, on, ite_true, List.flatMap_cons]

variable {W : Works Q C} {w : Wiring} {L : Leaves Q C Built} {F : Fetches Q C Built} {sched : Trace Q C Built → Sched Q C}
  {dropped : Trace Q C Built → Bool}

/-- `WiringProof.prepare_finished` for sources `ss` that are known only after the stage. -/
theorem prepare_over (o : Obeys Gives W L (mute F)) {Good : Q → List (Delivery.Source Q C) → Prop}
    (fetch : ∀ q, Ensures ((w.fetches F).fetch L.telemetry q) fun cs => ∃ ss, Good q ss ∧ cs = Delivery.fetchAll ss q) (q : Q) :
    Ensures ((((w.leaves W.flag L).sourced (w.fetches F)).hydrated (W.crew w sched dropped)).stages.prepare q) fun r =>
      ∃ (lost : Nat → Bool) (h : Trace Q C Built) (ss : List (Delivery.Source Q C)),
        (∀ i, lost i = true ↔ Cancelled (sched h) (W.team w) ((W.pipeline w).query q) i) ∧ Good ((W.pipeline w).query q) ss ∧
        r = (without { W.pipeline w with sources := ss } lost).execute q := by
  let S := (((w.leaves W.flag L).sourced (w.fetches F)).hydrated (W.crew w sched dropped)).stages
  have hyd : ∀ q cs, Ensures (S.hydrate q cs) fun r => ∃ (lost : Nat → Bool) (h : Trace Q C Built),
      (∀ i, lost i = true ↔ Cancelled (sched h) (W.team w) q i) ∧
        r = Delivery.runHydrators (disable lost (W.pipeline w).hydrators) q cs := by
    intro q cs
    refine ends_gives _ _ _ _ fun h => ?_
    obtain ⟨lost, a, b⟩ := after_without (sched h) (W.team w) q cs
    exact ⟨lost, h, a, b.trans (by rw [parts_delivery]; rfl)⟩
  have rd := gives_reading (Q := Q) (C := C)
  have ask : ∀ (ks : List Built) (list : Team Q C → List (QueryComp Q)), list (W.team w) = ks.map W.queryComp → ∀ q,
      Gives ((W.crew w sched dropped).ask list q) (Delivery.hydrateQuery (ks.map fun k => (W.queryComp k).toDelivery) q) :=
    fun ks list e q => ends_gives _ _ _ _ fun h => (congrArg (asked · q) e).trans (asked_query W ks q)
  have post : ∀ q cs, Gives (S.hydratePost q cs) (Delivery.runHydrators (W.pipeline w).postHydrators q cs) := fun q cs =>
    ends_gives _ _ _ _ fun h => (HydrationProof.merge_enabled ((w.post.map W.hydrator).map Hydration.Part.comp) q cs).trans
      (model_parts W w.post q cs)
  refine .bind _ (.any _) fun _ _ => .bind _ (Gives.call _ (ask w.query Team.query rfl q)) fun q₁ e₁ => ?_
  refine .bind _ (Gives.call _ (ask w.dependent Team.dependent rfl q₁)) fun q₂ e₂ => ?_
  subst e₁ e₂
  refine .bind _ (Ensures.call _ (fetch _)) fun cs e => .bind _ (Ensures.call _ (hyd _ cs)) fun hydrated eh => ?_
  obtain ⟨ss, good, e⟩ := e
  subst e
  obtain ⟨lost, h, spec, rfl⟩ := eh
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (filterStage_reads rd o _ _ w.filters _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (score_reads rd o w W.flag _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (select_reads rd o w W.flag _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (post _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (filterStage_reads rd o _ _ w.postFilters _ _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  refine .bind _ (Gives.call _ (Gives.pure _)) fun _ e => ?_
  subst e
  exact .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .pure ⟨lost, h, ss, spec, good, rfl⟩

/-- `WiringProof.wired_finished` for such sources. -/
theorem finished_over (o : Obeys Gives W L (mute F)) {Good : Q → List (Delivery.Source Q C) → Prop}
    (fetch : ∀ q, Ensures ((w.fetches F).fetch L.telemetry q) fun cs => ∃ ss, Good q ss ∧ cs = Delivery.fetchAll ss q)
    (sorts : (W.crew w sched dropped).Sorts) (q : Q) {h t : Trace Q C Built} {v : Val Q C Built} {outs : List (Val Q C Built)}
    (done : run (composed (w.leaves W.flag L) (w.fetches F) (W.crew w sched dropped)) Src.executeStages [.self, .query q] h =
      .ok (v, outs) t) :
    ∃ (lost : Nat → Bool) (at_ : Trace Q C Built) (ss : List (Delivery.Source Q C)),
      (∀ i, lost i = true ↔ Cancelled (sched at_) (W.team w) ((W.pipeline w).query q) i) ∧ Good ((W.pipeline w).query q) ss ∧
      let r := (without { W.pipeline w with sources := ss } lost).execute q
      v = ResponseV r ∧ ∃ before inner, t = before ++ dispatched r :: inner := by
  obtain ⟨r, before, inner, pr, hv, ht, -⟩ := dispatch_last _ _ (composed_serves _ _ _ sorts) q done
  obtain ⟨lost, at_, ss, spec, good, e⟩ := prepare_over o fetch q h r before pr
  exact ⟨lost, at_, ss, spec, good, e ▸ hv, before, inner, e ▸ ht⟩

end PathProof
