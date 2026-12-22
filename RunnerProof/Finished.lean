import RunnerProof.Link

/-!
What a request returned, if it returned.

`StageRunner.Returns` says that a stage always comes back. Here a stage may also panic or never return, and only
what it gives when it comes back is fixed. A cancelled hydrator is then the one thing that can change a response.
-/
namespace RunnerProof
open StageProof StageRunner
open HydrationProof (Comp QueryComp Sched enabledIds survivors merge applyAt fetched)
variable {Q C K : Type}

/-! ## What the runner can see of a hydrator -/

/-- When a hydrator is on, and what it makes of `acc` after reading the snapshot. The type of its output and the
split into two methods do not show. -/
def seen (h : Delivery.Hydrator Q C) : (Q → Bool) × (Q → List C → List C → List C) :=
  (h.enable, fun q cs acc => h.apply q acc (h.fetch q cs))

theorem runHydrators_seen (hs : List (Delivery.Hydrator Q C)) (q : Q) (cs : List C) :
    Delivery.runHydrators hs q cs = ((hs.map seen).filter (·.1 q)).foldl (fun acc v => v.2 q cs acc) cs := by
  rw [List.filter_map, List.foldl_map]; rfl

theorem runHydrators_congr {hs hs' : List (Delivery.Hydrator Q C)} (e : hs.map seen = hs'.map seen) (q : Q) (cs : List C) :
    Delivery.runHydrators hs q cs = Delivery.runHydrators hs' q cs := by
  rw [runHydrators_seen, runHydrators_seen, e]

/-- `hs` with the hydrators at the positions `lost` switched off. -/
def disable (lost : Nat → Bool) (hs : List (Delivery.Hydrator Q C)) : List (Delivery.Hydrator Q C) :=
  hs.mapIdx fun i h => { h with enable := fun q => h.enable q && !lost i }

theorem disable_congr {hs hs' : List (Delivery.Hydrator Q C)} (lost : Nat → Bool) (e : hs.map seen = hs'.map seen) :
    (disable lost hs).map seen = (disable lost hs').map seen := by
  have f : ∀ hs : List (Delivery.Hydrator Q C), (disable lost hs).map seen =
      (hs.map seen).mapIdx fun i v => ((fun q => v.1 q && !lost i), v.2) := by
    intro hs
    refine List.ext_getElem? fun i => ?_
    simp only [disable, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl
  rw [f, f, e]

theorem disable_none (hs : List (Delivery.Hydrator Q C)) : disable (fun _ => false) hs = hs := by
  refine List.ext_getElem? fun i => ?_
  simp only [disable, List.getElem?_mapIdx, Bool.not_false, Bool.and_true]
  cases hs[i]? <;> rfl

/-- `p` without the hydrators at the positions `lost`. -/
def without (p : Delivery.Pipeline Q C) (lost : Nat → Bool) : Delivery.Pipeline Q C :=
  { p with hydrators := disable lost p.hydrators }

theorem without_none (p : Delivery.Pipeline Q C) : without p (fun _ => false) = p := by
  simp only [without, disable_none]

/-! ## Cancelled tasks -/

/-- Hydrator `i` was spawned and its task was cancelled. Tasks are numbered in the order of the enabled hydrators. -/
def Cancelled (S : Sched Q C) (T : Team Q C) (q : Q) (i : Nat) : Prop :=
  T.spawned q = true ∧ ∃ k, (enabledIds (T.hydrators.map Hydration.Part.comp) q)[k]? = some i ∧ S.cancelled k = true

theorem filter_mem {l m : List Nat} (s : l.Sublist m) (n : m.Pairwise (· < ·)) : m.filter (fun i => decide (i ∈ l)) = l := by
  induction s with
  | slnil => rfl
  | @cons l m a s ih =>
    have n := List.pairwise_cons.mp n
    have : a ∉ l := fun h => Nat.lt_irrefl _ (n.1 a (s.subset h))
    simp only [List.filter_cons, this, decide_false, Bool.false_eq_true, ite_false]
    exact ih n.2
  | @cons_cons l m a s ih =>
    have n := List.pairwise_cons.mp n
    simp only [List.filter_cons, List.mem_cons_self, decide_true, ite_true]
    congr 1
    refine Eq.trans (List.filter_congr fun x hx => ?_) (ih n.2)
    have : x ≠ a := fun e => Nat.lt_irrefl _ (e ▸ n.1 x hx)
    simp [this]

theorem mem_survivors {S : Sched Q C} {ids : List Nat} (n : ids.Pairwise (· < ·)) {i : Nat} (hi : i ∈ ids) :
    i ∉ survivors S ids ↔ ∃ k, ids[k]? = some i ∧ S.cancelled k = true := by
  have inj : ∀ {j k : Nat}, ids[j]? = some i → ids[k]? = some i → j = k := by
    intro j k a b
    obtain ⟨hj, a⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨hk, b⟩ := List.getElem?_eq_some_iff.mp b
    rw [List.pairwise_iff_getElem] at n
    rcases Nat.lt_trichotomy j k with l | l | l
    · have := n j k hj hk l; omega
    · exact l
    · have := n k j hk hj l; omega
  have mem : i ∈ survivors S ids ↔ ∃ k, ids[k]? = some i ∧ S.cancelled k = false := by
    simp only [survivors, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨a, k⟩, ⟨x, y⟩, rfl⟩; exact ⟨k, x, by simpa using y⟩
    · rintro ⟨k, x, y⟩; exact ⟨(i, k), ⟨x, by simpa using y⟩, rfl⟩
  rw [mem]
  constructor
  · intro no
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    refine ⟨k, hk, ?_⟩
    cases c : S.cancelled k
    · exact absurd ⟨k, hk, c⟩ no
    · rfl
  · rintro ⟨k, hk, c⟩ ⟨j, hj, d⟩
    rw [inj hj hk, c] at d; cases d

/-- **What the stage makes of the outputs that arrived** is the sequential model without the cancelled hydrators. -/
theorem after_without (S : Sched Q C) (T : Team Q C) (q : Q) (cs : List C) :
    ∃ lost : Nat → Bool, (∀ i, lost i = true ↔ Cancelled S T q i) ∧
      Hydration.after S T.hydrators (T.spawned q) q cs =
        Delivery.runHydrators (disable lost ((T.hydrators.map Hydration.Part.comp).map Comp.toDelivery)) q cs := by
  let hs := T.hydrators.map Hydration.Part.comp
  let ids := enabledIds hs q
  let kept := Hydration.applied S T.hydrators (T.spawned q) q
  let lost : Nat → Bool := fun i => decide (i ∈ ids) && !decide (i ∈ kept)
  have sub : kept.Sublist ids := by
    show (Hydration.applied S T.hydrators (T.spawned q) q).Sublist _
    unfold Hydration.applied
    split
    · exact HydrationProof.survivors_sublist S _
    · exact List.Sublist.refl _
  have lt : ids.Pairwise (· < ·) := HydrationProof.enabledIds_lt hs q
  refine ⟨lost, fun i => ?_, ?_⟩
  · simp only [lost, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Cancelled]
    cases sp : T.spawned q
    · have : kept = ids := by simp only [kept, Hydration.applied, sp]; rfl
      simp [this]
    · have : kept = survivors S ids := by simp only [kept, Hydration.applied, sp]; rfl
      rw [this]
      constructor
      · rintro ⟨hi, no⟩; exact ⟨rfl, (mem_survivors lt hi).mp no⟩
      · rintro ⟨-, k, hk, c⟩
        have hi : i ∈ ids := List.mem_of_getElem? hk
        exact ⟨hi, (mem_survivors lt hi).mpr ⟨k, hk, c⟩⟩
  · let hs' : List (Comp Q C) := hs.mapIdx fun i h => { h with enable := fun q => h.enable q && !lost i }
    have e1 : disable lost (hs.map Comp.toDelivery) = hs'.map Comp.toDelivery := by
      refine List.ext_getElem? fun i => ?_
      simp only [disable, hs', List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
      rfl
    have e2 : enabledIds hs' q = kept := by
      rw [← filter_mem sub lt]
      simp only [ids, enabledIds, hs', List.length_mapIdx, List.filter_filter, List.getElem?_mapIdx, Option.any_map]
      refine List.filter_congr fun i hi => ?_
      have il : i < hs.length := by simpa using hi
      simp only [List.getElem?_eq_getElem il, Option.any_some, lost]
      have m : i ∈ ids ↔ hs[i].enable q = true := by
        simp [ids, enabledIds, il]
      cases en : hs[i].enable q
      · simp
      · simp [m.mpr en]
    have e3 : ∀ is, merge hs' q cs is = merge hs q cs is := by
      intro is
      unfold merge
      congr 1
      funext acc i
      simp only [applyAt, fetched, hs', List.getElem?_mapIdx]
      cases hs[i]? with
      | none => rfl
      | some x => simp only [Option.map_some, Option.bind_some]; cases x.fetch q cs <;> rfl
    show merge hs q cs kept = _
    rw [e1, ← HydrationProof.merge_enabled, e2, e3]

/-! ## Stages that may fail -/

/-- If `m` comes back, then with `a`. -/
abbrev Gives {α : Type} (m : M Q C K α) (a : α) : Prop := Ensures m (· = a)

theorem Gives.pure {α : Type} (a : α) : Gives (pure a : M Q C K α) a := Ensures.pure rfl

theorem Gives.call {α : Type} (e : Event Q C K) {m : M Q C K α} {a : α} (x : Gives m a) : Gives (call e m) a :=
  Ensures.call e x

theorem Gives.bind {α β : Type} {m : M Q C K α} {f : α → M Q C K β} {a : α} {b : β}
    (x : Gives m a) (y : Gives (f a) b) : Gives (m >>= f) b := Ensures.bind _ x fun _ e => e ▸ y

theorem Gives.next {α β : Type} {m : M Q C K α} {f : α → M Q C K β} {b : β} (y : ∀ a, Gives (f a) b) :
    Gives (m >>= f) b := Ensures.bind _ (.any _) fun a _ => y a

theorem _root_.StageRunner.Returns.gives {α : Type} {m : M Q C K α} {a : α} (x : Returns m a) : Gives m a := by
  intro h b t e
  obtain ⟨u, x⟩ := x h
  rw [x] at e
  injection e with e _
  exact e.symm

theorem Gives.keep {α : Type} (c : α → K) (f : K → M Q C K Bool) (b : α → Bool)
    (x : ∀ a, Gives (f (c a)) (b a)) (as : List α) : Gives (StageProof.keep f (as.map c)) ((as.filter b).map c) := by
  induction as with
  | nil => exact .pure _
  | cons a as ih =>
    refine (x a).bind (ih.bind ?_)
    cases e : b a <;> simpa [List.filter_cons, e] using Gives.pure _

theorem Gives.foldlM {α β : Type} (c : α → K) (f : β → K → M Q C K β) (g : β → α → β)
    (x : ∀ b a, Gives (f b (c a)) (g b a)) (as : List α) (b : β) : Gives ((as.map c).foldlM f b) (as.foldl g b) := by
  induction as generalizing b with
  | nil => exact .pure _
  | cons a as ih =>
    rw [List.map_cons, List.foldlM_cons]
    exact (x b a).bind (ih _)

theorem ends_gives {α : Type} (d c : Trace Q C K → Bool) (a : Trace Q C K → α) (P : α → Prop) (x : ∀ h, P (a h)) :
    Ensures (fun h => (ends (d h) (c h) (a h) : M Q C K α) h) P := by
  intro h b t e
  simp only [ends] at e
  split at e
  · cases e
  · split at e
    · injection e with e _; exact e ▸ x h
    · cases e

/-- `StageRunner.ModelsRest` without its four assumptions about hydration, for a reading `R` of "gives". With
`Returns` every call comes back. With `Gives` any call may panic or never return. -/
structure ModelsOuter (R : ∀ {α : Type}, M Q C (Part Q C) α → α → Prop) (L : Leaves Q C (Part Q C))
    (p : Delivery.Pipeline Q C) : Prop where
  retain : ∀ q, R (L.retain q) (p.retain q)
  resultSize : ∀ q, R (L.resultSize q) (p.resultSize q)
  finalize : ∀ q cs, R (L.finalize q cs) (p.finalize q cs)
  filters : R L.filters (p.filters.map .filter)
  postFilters : R L.postFilters (p.postFilters.map .filter)
  scorers : R L.scorers (p.scorers.map .scorer)
  selector : R L.selector (.selector p.selector)
  filterOn : ∀ f q, R (L.filterOn (.filter f) q) (f.enable q)
  filterRun : ∀ f q cs t, R (L.filterRun (.filter f) q cs t) (f.run q cs)
  scorerOn : ∀ s q, R (L.scorerOn (.scorer s) q) (s.enable q)
  scorerRun : ∀ s q cs, R (L.scorerRun (.scorer s) q cs) (Delivery.checkedLen (s.score q cs) cs.length)
  scorerApply : ∀ s cs rs, R (L.scorerApply (.scorer s) cs rs) (Delivery.updateAll s.update cs rs)
  selectorOn : ∀ s q, R (L.selectorOn (.selector s) q) (s.enable q)
  selectorRun : ∀ s q cs, R (L.selectorRun (.selector s) q cs) (s.run q cs)
  telemetry : ∀ e, R (L.telemetry e) ()

theorem ModelsOuter.gives {L : Leaves Q C (Part Q C)} {p : Delivery.Pipeline Q C} (o : ModelsOuter Returns L p) :
    ModelsOuter Gives L p where
  retain q := (o.retain q).gives
  resultSize q := (o.resultSize q).gives
  finalize q cs := (o.finalize q cs).gives
  filters := o.filters.gives
  postFilters := o.postFilters.gives
  scorers := o.scorers.gives
  selector := o.selector.gives
  filterOn f q := (o.filterOn f q).gives
  filterRun f q cs t := (o.filterRun f q cs t).gives
  scorerOn s q := (o.scorerOn s q).gives
  scorerRun s q cs := (o.scorerRun s q cs).gives
  scorerApply s cs rs := (o.scorerApply s cs rs).gives
  selectorOn s q := (o.selectorOn s q).gives
  selectorRun s q cs := (o.selectorRun s q cs).gives
  telemetry e := (o.telemetry e).gives

/-- `StageRunner.ModelsSources` for sources that may panic or never return. The contract of `join_all` stays. -/
structure GivesSources (F : Fetches Q C (Part Q C)) (ss : List (Delivery.Source Q C)) : Prop where
  sources : Gives F.sources (ss.map .source)
  sourceOn : ∀ s q, Gives (F.sourceOn (.source s) q) (s.enable q)
  contract : KeepsOrder F.join fun v r => ∀ s q, v = sourceCall q (.source s) → r = s.run q

theorem _root_.StageRunner.ModelsSources.gives {F : Fetches Q C (Part Q C)} {ss : List (Delivery.Source Q C)}
    (m : ModelsSources F ss) : GivesSources F ss :=
  ⟨m.sources.gives, fun s q => (m.sourceOn s q).gives, m.contract⟩

theorem fetch_gives {F : Fetches Q C (Part Q C)} {ss : List (Delivery.Source Q C)} (m : GivesSources F ss)
    (telemetry : Event Q C (Part Q C) → M Q C (Part Q C) Unit) (q : Q) :
    Gives (F.fetch telemetry q) (Delivery.fetchAll ss q) := by
  have join : ∀ on : List (Delivery.Source Q C),
      Gives (F.join ((on.map Part.source).map (sourceCall q))) (on.map (·.run q)) := by
    intro on h rs t x
    have c := m.contract _ _ _ _ x
    refine List.ext_getElem (by simpa using c.1) fun i a b => ?_
    have b' : i < on.length := by simpa using b
    rw [List.getElem_map]
    exact c.2 i _ _ (by rw [List.map_map, List.getElem?_map, List.getElem?_eq_getElem b']; rfl) (List.getElem?_eq_getElem a) _ _ rfl
  refine .next fun _ => (m.sources.call _).bind <|
    (Gives.keep Part.source _ (·.enable q) (fun s => (m.sourceOn s q).call _) ss).bind <| .next fun _ =>
    ((join _).call _).bind <| .next fun _ => .next fun _ => .next fun _ => ?_
  simpa [Delivery.fetchAll, List.flatMap_map] using Gives.pure _

section
variable {L : Leaves Q C (Part Q C)} {p : Delivery.Pipeline Q C}

theorem filterStage_gives (o : ModelsOuter Gives L p) (list stage : String) (ks : M Q C (Part Q C) (List (Part Q C)))
    (fs : List (Delivery.Filter Q C)) (hk : Gives ks (fs.map .filter)) (q : Q) (cs : List C) :
    Gives (L.filterStage list ks stage q cs) (Delivery.runFilters fs q cs) := by
  refine (hk.call _).bind (Gives.call _ ?_)
  refine .next fun _ => (Gives.keep Part.filter _ (·.enable q) (fun f => (o.filterOn f q).call _) fs).bind <|
    .next fun _ => (Gives.foldlM Part.filter _ (Delivery.filterStep q) (fun acc f => ?_) _ _).bind <|
    .next fun _ => .pure _
  exact ((o.filterRun f q acc.1 _).call _).bind (.pure _)

theorem score_gives (o : ModelsOuter Gives L p) (q : Q) (cs : List C) : Gives (L.score q cs) (Delivery.runScorers p.scorers q cs) := by
  refine .next fun _ => (o.scorers.call _).bind <|
    (Gives.keep Part.scorer _ (·.enable q) (fun s => (o.scorerOn s q).call _) _).bind <| .next fun _ =>
    (Gives.foldlM Part.scorer _ (fun acc (s : Delivery.Scorer Q C) => s.step q acc) (fun acc s => ?_) _ _).bind <|
    .next fun _ => .pure _
  exact ((o.scorerRun s q acc).call _).bind ((o.scorerApply s acc _).call _)

theorem select_gives (o : ModelsOuter Gives L p) (q : Q) (cs : List C) : Gives (L.select q cs) (Delivery.select p.selector q cs) := by
  refine .next fun _ => (o.selector.call _).bind <| ((o.selectorOn _ q).call _).bind <| .next fun _ => ?_
  unfold Delivery.select
  cases p.selector.enable q <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]
  · exact .next fun _ => .pure _
  · exact (o.selector.call _).bind <| ((o.selectorRun _ q cs).call _).bind <| .next fun _ => .pure _

/-- **A response, if there is one.** `lost` is what the scheduler cancelled during `hydrate`. -/
theorem prepare_gives {F : Fetches Q C (Part Q C)} {H : Crew Q C (Part Q C)} {T : Team Q C} (o : ModelsOuter Gives L p)
    (s : GivesSources F p.sources) (steady : ∀ h, H.team h = T)
    (query : ∀ q, asked T.query q = Delivery.hydrateQuery p.queryHydrators q)
    (dependent : ∀ q, asked T.dependent q = Delivery.hydrateQuery p.dependentQueryHydrators q)
    (hydrators : p.hydrators.map seen = ((T.hydrators.map Hydration.Part.comp).map Comp.toDelivery).map seen)
    (post : p.postHydrators.map seen = ((T.post.map Hydration.Part.comp).map Comp.toDelivery).map seen) (q : Q) :
    Ensures (((L.sourced F).hydrated H).stages.prepare q) fun r =>
      ∃ (lost : Nat → Bool) (h : Trace Q C (Part Q C)), (∀ i, lost i = true ↔ Cancelled (H.sched h) T (p.query q) i) ∧
        r = (without p lost).execute q := by
  have ask : ∀ (list : Team Q C → List (QueryComp Q)) q, Gives (H.ask list q) (asked (list T) q) := fun list q =>
    ends_gives _ _ _ _ fun h => by rw [steady]
  have hyd : ∀ q cs, Ensures (H.hydrate q cs) fun r => ∃ (lost : Nat → Bool) (h : Trace Q C (Part Q C)),
      (∀ i, lost i = true ↔ Cancelled (H.sched h) T q i) ∧ r = Delivery.runHydrators (disable lost p.hydrators) q cs := by
    intro q cs
    refine ends_gives _ _ _ _ fun h => ?_
    rw [steady]
    obtain ⟨lost, a, b⟩ := after_without (H.sched h) T q cs
    exact ⟨lost, h, a, b.trans (runHydrators_congr (disable_congr lost hydrators.symm) q cs)⟩
  have aft : ∀ q cs, Gives (H.hydratePost q cs) (Delivery.runHydrators p.postHydrators q cs) := by
    intro q cs
    refine ends_gives _ _ _ _ fun h => ?_
    rw [steady, runHydrators_congr post, ← HydrationProof.merge_enabled]; rfl
  unfold Stages.prepare
  refine .bind _ (.any _) fun _ _ => ?_
  refine .bind _ (Gives.call _ (ask Team.query q)) fun q1 e => ?_
  rw [query] at e
  refine .bind _ (Gives.call _ (ask Team.dependent q1)) fun q2 e2 => ?_
  rw [dependent, e] at e2
  refine .bind _ (Gives.call _ (fetch_gives s L.telemetry q2)) fun cs ec => ?_
  refine .bind _ (Ensures.call _ (hyd q2 cs)) fun hydrated eh => ?_
  obtain ⟨lost, h, spec, eh⟩ := eh
  refine .bind _ (Gives.call _ (o.retain q2)) fun keep ek => ?_
  refine .bind _ (Gives.call _ (filterStage_gives o _ _ _ _ o.filters q2 hydrated)) fun f ef => ?_
  refine .bind _ (Gives.call _ (score_gives o q2 _)) fun scored es => ?_
  refine .bind _ (Gives.call _ (select_gives o q2 _)) fun sel esel => ?_
  refine .bind _ (Gives.call _ (aft q2 _)) fun posted ep => ?_
  refine .bind _ (Gives.call _ (filterStage_gives o _ _ _ _ o.postFilters q2 _)) fun g eg => ?_
  refine .bind _ (Gives.call _ (o.resultSize q2)) fun n en => ?_
  refine .bind _ (Gives.call _ (o.finalize q2 _)) fun final efin => ?_
  refine .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .bind _ (.any _) fun _ _ => .pure ⟨lost, h, ?_, ?_⟩
  · rw [e2] at spec; exact spec
  · subst efin en eg ep esel es ef ek eh ec e2 e
    rfl

end
end RunnerProof
