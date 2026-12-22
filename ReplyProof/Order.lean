import PathProof.Shared

/-!
When the stages of one request ran.

`WiringProof.Did` says for each stage what it was given and what it answered, at some moment of the request. It does not say
that the sources ran before the late hydrators. For a cell that one writes and the other reads, this order is the point.
`timeline` has it: the join of the sources is one stretch of the calls, the late hydrators read at a later moment, and in
between no source ran. It is about the same text and the same runner.
-/
namespace ReplyProof
open StageProof (Trace Event Leaves Fetches Val sourceCall onSelf ResponseV)
open StageRunner (All)
open WiringProof
open RunnerProof (composed disable Cancelled ask_ok hydrate_ok post_ok)
open HydrationProof (QueryComp Sched)
variable {Q C α β : Type}

/-- The query that `ThunderSource` was called with, if this call is one of `ThunderSource`. -/
def asksThunder (e : Event Q C Built) : Option Q := match e.who, e.name, e.args with
  | .comp .source k, n, .query q :: _ => if n = "run" ∧ k.type = "ThunderSource" then some q else none
  | _, _, _ => none

/-- `ThunderSource` was not called. -/
abbrev Quiet (t : Trace Q C Built) : Prop := All (asksThunder · = none) t

theorem Quiet.append {t u : Trace Q C Built} (a : Quiet t) (b : Quiet u) : Quiet (t ++ u) := fun e m =>
  (List.mem_append.mp m).elim (a e) (b e)

/-- This part of the runner never calls `ThunderSource`. -/
abbrev Keeps (m : StageProof.M Q C Built α) : Prop := StageRunner.Within Quiet m

theorem Keeps.quiet {m : StageProof.M Q C Built α} (k : Keeps m) {h t : Trace Q C Built} {a : α} (e : m h = .ok a t) : Quiet t := by
  have := k h
  rw [e] at this
  exact this

theorem calls (e : Event Q C Built) (n : asksThunder e = none) {m : StageProof.M Q C Built α} (k : Keeps m) : Keeps (StageProof.call e m) :=
  StageRunner.Within.nest (P := (asksThunder · = none)) e n k

theorem gives (a : α) : Keeps (pure a : StageProof.M Q C Built α) := StageRunner.Within.pure _ a

/-- **Only the join runs sources.** A component does not run `ThunderSource` on its own, and neither do statistics. -/
structure Still (L : Leaves Q C Built) (F : Fetches Q C Built) : Prop where
  sourceOn : ∀ k q, Keeps (F.sourceOn k q)
  filterOn : ∀ k q, Keeps (L.filterOn k q)
  filterRun : ∀ k q cs t, Keeps (L.filterRun k q cs t)
  scorerOn : ∀ k q, Keeps (L.scorerOn k q)
  scorerRun : ∀ k q cs, Keeps (L.scorerRun k q cs)
  scorerApply : ∀ k cs rs, Keeps (L.scorerApply k cs rs)
  selectorOn : ∀ k q, Keeps (L.selectorOn k q)
  selectorRun : ∀ k q cs, Keeps (L.selectorRun k q cs)
  telemetry : ∀ e, Keeps (L.telemetry e)

/-! ## Taking a run apart -/

theorem split {m : StageProof.M Q C Built α} {f : α → StageProof.M Q C Built β} {h t : Trace Q C Built} {b : β}
    (x : (m >>= f) h = .ok b t) : ∃ a t₁ t₂, m h = .ok a t₁ ∧ f a (h ++ t₁) = .ok b t₂ ∧ t = t₁ ++ t₂ := by
  rw [StageProof.bind_def, StageProof.M.bind] at x
  cases c : m h with
  | ok a t₁ =>
    simp only [c] at x
    cases d : f a (h ++ t₁) with
    | ok b' t₂ => rw [d] at x; injection x with x y; subst x y; exact ⟨a, t₁, t₂, rfl, d, rfl⟩
    | _ => rw [d] at x; cases x
  | _ => rw [c] at x; cases x

theorem called {e : Event Q C Built} {m : StageProof.M Q C Built α} {h t : Trace Q C Built} {a : α}
    (x : StageProof.call e m h = .ok a t) : ∃ u, m (h ++ [e]) = .ok a u ∧ t = e :: u := by
  unfold StageProof.call at x
  cases c : m (h ++ [e]) with
  | ok b u => rw [c] at x; injection x with x y; subst x y; exact ⟨u, rfl, rfl⟩
  | _ => rw [c] at x; cases x

theorem made {a b : α} {h t : Trace Q C Built} (x : (pure a : StageProof.M Q C Built α) h = .ok b t) : b = a ∧ t = [] := by
  injection x with x y; exact ⟨x.symm, y.symm⟩

theorem within {m : StageProof.M Q C Built α} {t before inner rest : Trace Q C Built} {a : α} (x : m before = .ok a inner)
    (e : t = before ++ inner ++ rest) : Within [] t m a := ⟨before, inner, rest, e, x⟩

/-- What came later does not matter. -/
theorem _root_.WiringProof.Within.more {m : StageProof.M Q C Built α} {t u : Trace Q C Built} {a : α} (x : Within [] t m a) (e : t <+: u) :
    Within [] u m a := by
  obtain ⟨b, i, r, rfl, x⟩ := x
  obtain ⟨r', rfl⟩ := e
  exact ⟨b, i, r ++ r', by simp, x⟩

section
variable {L : Leaves Q C Built} {F : Fetches Q C Built} (s : Still L F)
include s

theorem tells (e : Event Q C Built) (n : asksThunder e = none) : Keeps (StageProof.call e (L.telemetry e)) := calls e n (s.telemetry e)

theorem filter_keeps (list stage : String) (ks : List Built) (q : Q) (cs : List C) : Keeps (L.filterStage list (pure ks) stage q cs) :=
  (calls _ rfl (gives _)).bind fun _ => calls _ rfl <|
    (tells s _ rfl).bind fun _ => (StageRunner.Within.keep (fun _ => calls _ rfl (s.filterOn _ _)) _).bind fun _ =>
    (tells s _ rfl).bind fun _ =>
    (StageRunner.Within.foldlM (fun _ _ => (calls _ rfl (s.filterRun _ _ _ _)).bind fun _ => gives _) _ _).bind fun _ =>
    (tells s _ rfl).bind fun _ => gives _

theorem score_keeps (w : Wiring) (flag : String → Q → Bool) (q : Q) (cs : List C) : Keeps ((w.leaves flag L).score q cs) :=
  (tells s _ rfl).bind fun _ => (calls _ rfl (gives _)).bind fun _ =>
    (StageRunner.Within.keep (fun _ => calls _ rfl (s.scorerOn _ _)) _).bind fun _ => (tells s _ rfl).bind fun _ =>
    (StageRunner.Within.foldlM (fun _ _ => (calls _ rfl (s.scorerRun _ _ _)).bind fun _ => calls _ rfl (s.scorerApply _ _ _)) _ _).bind fun _ =>
    (tells s _ rfl).bind fun _ => gives _

theorem select_keeps (w : Wiring) (flag : String → Q → Bool) (q : Q) (cs : List C) : Keeps ((w.leaves flag L).select q cs) := by
  refine (tells s _ rfl).bind fun _ => (calls _ rfl (gives _)).bind fun _ =>
    (calls _ rfl (s.selectorOn _ _)).bind fun on => (tells s _ rfl).bind fun _ => ?_
  cases on <;> simp only [Bool.false_eq_true, ite_true, ite_false, pure_bind]
  · exact (tells s _ rfl).bind fun _ => gives _
  · exact (calls _ rfl (gives _)).bind fun _ => (calls _ rfl (s.selectorRun _ _ _)).bind fun _ =>
      (tells s _ rfl).bind fun _ => gives _

/-- **The join is one stretch of `fetch_candidates`.** -/
theorem fetch_split {w : Wiring} {on : Built → Q → Bool} (o : ∀ k q, RunnerProof.Gives (F.sourceOn k q) (on k q)) {q : Q}
    {h t : Trace Q C Built} {cs : List C} (x : (w.fetches F).fetch L.telemetry q h = .ok cs t) :
    ∃ a rs ran b, F.join ((w.sources.filter (on · q)).map (sourceCall q)) (h ++ a) = .ok rs ran ∧ Quiet a ∧ Quiet b ∧ t = a ++ ran ++ b ∧
      cs = rs.flatMap (·.getD []) := by
  obtain ⟨_, t1, _, x1, y1, e1⟩ := split x
  obtain ⟨ks, t2, _, x2, y2, e2⟩ := split y1
  obtain ⟨u2, x2', e2'⟩ := called x2
  obtain ⟨hk, hu⟩ := made x2'
  subst hk hu
  obtain ⟨on', t3, _, x3, y3, e3⟩ := split y2
  have hon := StageRunner.Ensures.keep _ _ (fun k => RunnerProof.Gives.call _ (o k q)) _ _ _ _ x3
  subst hon
  obtain ⟨_, t4, _, x4, y4, e4⟩ := split y3
  obtain ⟨rs, t5, _, x5, y5, e5⟩ := split y4
  obtain ⟨ran, x5', e5'⟩ := called x5
  obtain ⟨_, t6, _, x6, y6, e6⟩ := split y5
  obtain ⟨_, t7, _, x7, y7, e7⟩ := split y6
  obtain ⟨_, t8, _, x8, y8, e8⟩ := split y7
  obtain ⟨hc, e9⟩ := made y8
  subst e9 e8 e7 e6 e5' e5 e4 e3 e2' e2 e1
  have q3 : Quiet t3 := Keeps.quiet (StageRunner.Within.keep (fun _ => calls _ (by simp [asksThunder]) (s.sourceOn _ _)) _) x3
  refine ⟨t1 ++ onSelf "sources" [] :: t3 ++ t4 ++ [⟨.unit, "join_all", [.list ((w.sources.filter (on · q)).map (sourceCall q))]⟩], rs, ran,
    t6 ++ t7 ++ t8, ?_, ?_, ?_, by simp, hc⟩
  · show (w.fetches F).join _ _ = _
    simpa using x5'
  · have one : ∀ (e : Event Q C Built), asksThunder e = none → Quiet [e] := fun e n d m => by
      rw [List.mem_singleton.mp m]; exact n
    exact ((((tells s _ rfl).quiet x1).append (Quiet.append (one _ rfl) q3)).append ((tells s _ rfl).quiet x4)).append (one _ rfl)
  · exact (((tells s _ rfl).quiet x6).append ((tells s _ rfl).quiet x7)).append ((tells s _ rfl).quiet x8)

/-! ## The whole request -/

/-- **The order in which one request used its components.** `Did`, with the moments. `before` are the calls until the sources
were joined, `ran` those of the join, and `mid` those from there until the late hydrators read. Neither `before` nor `mid`
has a call of `ThunderSource`. The late hydrators saw `before ++ ran ++ mid`. -/
def Timeline (on : Built → Q → Bool) (w : Wiring) (L : Leaves Q C Built) (F : Fetches Q C Built)
    (query : Trace Q C Built → Built → QueryComp Q) (part : Trace Q C Built → Built → Hydration.Part Q C)
    (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool) (q : Q) (t : Trace Q C Built)
    (before ran mid : Trace Q C Built) (rs : List (Option (List C))) (picked : List C) (r : Delivery.Result Q C) : Prop :=
  ∃ q₁ lost m hydrated f scored rest post g,
    (∃ m, m <+: before ∧ q₁ = Delivery.hydrateQuery ((w.query.filter (on · q)).map fun k => (query m k).toDelivery) q) ∧
    (∃ m, m <+: before ∧ r.query = Delivery.hydrateQuery ((w.dependent.filter (on · q₁)).map fun k => (query m k).toDelivery) q₁) ∧
    Quiet before ∧ F.join ((w.sources.filter (on · r.query)).map (sourceCall r.query)) before = .ok rs ran ∧ Quiet mid ∧
    before ++ ran ++ mid <+: t ∧
    (∀ i, lost i = true ↔ Cancelled (sched m) ((w.crew query part sched dropped).team m) r.query i) ∧
    hydrated = Delivery.runHydrators (disable lost (w.hydrators.map fun k => (part m k).comp.toDelivery)) r.query (rs.flatMap (·.getD [])) ∧
    Within [] t ((w.filters.filter (on · r.query)).foldlM (L.filterStep r.query "PipelineStage::Filter") (hydrated, [])) f ∧
    Within [] t ((w.scorers.filter (on · r.query)).foldlM (L.scoreStep r.query) f.1) scored ∧
    (if on w.selector r.query then Within [] t (L.selectorRun w.selector r.query scored) (picked, rest) else (picked, rest) = (scored, [])) ∧
    post = Delivery.runHydrators ((w.post.filter (on · r.query)).map fun k => (part (before ++ ran ++ mid) k).comp.toDelivery) r.query picked ∧
    Within [] t ((w.postFilters.filter (on · r.query)).foldlM (L.filterStep r.query "PipelineStage::PostSelectionFilter") (post, [])) g ∧
    r.selected = g.1.take w.size

theorem timeline {on : Built → Q → Bool} {query : Trace Q C Built → Built → QueryComp Q} {part : Trace Q C Built → Built → Hydration.Part Q C}
    (o : Conditioned on L F query part) (w : Wiring) (flag : String → Q → Bool) {sched : Trace Q C Built → Sched Q C}
    {dropped : Trace Q C Built → Bool} (sorts : (w.crew query part sched dropped).Sorts) {q : Q} {t : Trace Q C Built}
    {r : Delivery.Result Q C} {outs : List (Val Q C Built)}
    (done : StageProof.run (composed (w.leaves flag L) (w.fetches F) (w.crew query part sched dropped)) StageProof.Src.executeStages
      [.self, .query q] [] = .ok (ResponseV r, outs) t) :
    ∃ before ran mid rs picked, Timeline on w L F query part sched dropped q t before ran mid rs picked r := by
  obtain ⟨r', pre, inner, pr, hv, ht, -⟩ := StageRunner.dispatch_last _ _ (RunnerProof.composed_serves _ _ _ sorts) q done
  have same : r'.query = r.query ∧ r'.selected = r.selected := by
    injection hv with _ x
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, StageProof.Val.cands.injEq, StageProof.Val.arc.injEq,
      StageProof.Val.query.injEq] at x
    exact ⟨x.2.2.2.2.symm, x.2.2.1.2.symm⟩
  unfold StageProof.Stages.prepare at pr
  obtain ⟨_, u0, _, x0, y0, e0⟩ := split pr
  obtain ⟨q₁, u1, _, x1, y1, e1⟩ := split y0
  obtain ⟨q₂, u2, _, x2, y2, e2⟩ := split y1
  obtain ⟨fetched, u3, _, x3, y3, e3⟩ := split y2
  obtain ⟨hydrated, u4, _, x4, y4, e4⟩ := split y3
  obtain ⟨retain, u5, _, x5, y5, e5⟩ := split y4
  obtain ⟨f, u6, _, x6, y6, e6⟩ := split y5
  obtain ⟨scored, u7, _, x7, y7, e7⟩ := split y6
  obtain ⟨sel, u8, _, x8, y8, e8⟩ := split y7
  obtain ⟨post, u9, _, x9, y9, e9⟩ := split y8
  obtain ⟨g, u10, _, x10, y10, e10⟩ := split y9
  obtain ⟨n, u11, _, x11, y11, e11⟩ := split y10
  obtain ⟨final, u12, _, x12, y12, e12⟩ := split y11
  obtain ⟨_, u13, _, x13, y13, e13⟩ := split y12
  obtain ⟨_, u14, _, x14, y14, e14⟩ := split y13
  obtain ⟨_, u15, _, x15, y15, e15⟩ := split y14
  obtain ⟨hr, e16⟩ := made y15
  -- What each call did besides its answer.
  obtain ⟨v1, z1, d1⟩ := called x1
  obtain ⟨-, -, a1, v1e⟩ := ask_ok.mp z1
  obtain ⟨v2, z2, d2⟩ := called x2
  obtain ⟨-, -, a2, v2e⟩ := ask_ok.mp z2
  obtain ⟨v3, z3, d3⟩ := called x3
  obtain ⟨a, rs, ran, b, join, qa, qb, d3', fe⟩ := fetch_split s o.sourceOn z3
  obtain ⟨v4, z4, d4⟩ := called x4
  obtain ⟨-, -, a4, v4e⟩ := hydrate_ok.mp z4
  obtain ⟨v5, z5, d5⟩ := called x5
  obtain ⟨-, v5e⟩ := made z5
  obtain ⟨v6, z6, d6⟩ := called x6
  obtain ⟨v7, z7, d7⟩ := called x7
  obtain ⟨v8, z8, d8⟩ := called x8
  obtain ⟨v9, z9, d9⟩ := called x9
  obtain ⟨-, -, a9, v9e⟩ := post_ok.mp z9
  obtain ⟨v10, z10, d10⟩ := called x10
  obtain ⟨v11, z11, d11⟩ := called x11
  obtain ⟨hn, v11e⟩ := made z11
  obtain ⟨v12, z12, d12⟩ := called x12
  obtain ⟨hf, v12e⟩ := made z12
  have k0 := (tells s _ rfl).quiet x0
  have k6 := (filter_keeps s _ _ _ _ _).quiet z6
  have k7 := (score_keeps s w flag _ _).quiet z7
  have k8 := (select_keeps s w flag _ _).quiet z8
  have one : ∀ (n : String) (as : List (Val Q C Built)) (t : Trace Q C Built), Quiet t → Quiet (onSelf n as :: t) := fun n as t k d m => by
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact k d m
  have nil : Quiet ([] : Trace Q C Built) := fun _ m => by cases m
  have hq : r.query = q₂ := by rw [← same.1, hr]
  subst v1e v2e v4e v5e v9e v11e v12e hn hf d3' fe hq
  subst d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
  subst e16 e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  subst ht
  obtain ⟨lost, lost_iff, after⟩ := RunnerProof.after_without (sched _) ((w.crew query part sched dropped).team _) r.query (rs.flatMap (·.getD []))
  have a4 := a4.trans after
  have w6 := filters_within o (within (rest := []) z6 rfl)
  have w7 := scorers_within o (flag := flag) (within (rest := []) z7 rfl)
  have w8 := selector_within o (flag := flag) (within (rest := []) z8 rfl)
  have w10 := filters_within o (within (rest := []) z10 rfl)
  clear x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 pr after
  let before := u0 ++ [onSelf "hydrate_query" [.query q]] ++ [onSelf "hydrate_dependent_query" [.query q₁]] ++
    onSelf "fetch_candidates" [.query r.query] :: a
  let mid := b ++ [onSelf "hydrate" [.query r.query, .cands (rs.flatMap (·.getD []))]] ++
    [onSelf "retain_retrieved_candidates" [.query r.query]] ++ onSelf "filter" [.query r.query, .cands hydrated] :: v6 ++
    onSelf "score" [.query r.query, .cands f.1] :: v7 ++ onSelf "select" [.query r.query, .cands scored] :: v8 ++
    [onSelf "hydrate_post_selection" [.query r.query, .cands sel.1]]
  refine ⟨before, ran, mid, rs, sel.1, q₁, lost, _, hydrated, f, scored, sel.2, post, g,
    ⟨[] ++ u0 ++ [onSelf "hydrate_query" [.query q]], by simp [before], a1.trans (query_on (o.queryOn _) w.query q)⟩,
    ⟨[] ++ u0 ++ [onSelf "hydrate_query" [.query q]] ++ [onSelf "hydrate_dependent_query" [.query q₁]], by simp [before],
      a2.trans (query_on (o.queryOn _) w.dependent q₁)⟩,
    ?_, by simpa [before] using join, ?_, by simp [before, mid], lost_iff, a4.trans ?_, w6.more (by simp), w7.more (by simp), ?_, a9.trans ?_,
    w10.more (by simp), ?_⟩
  · exact ((k0.append (one _ _ _ nil)).append (one _ _ _ nil)).append (one _ _ _ qa)
  · exact (((((qb.append (one _ _ _ nil)).append (one _ _ _ nil)).append (one _ _ _ k6)).append (one _ _ _ k7)).append (one _ _ _ k8)).append
      (one _ _ _ nil)
  · simp only [Wiring.crew, List.map_map]
    rfl
  · split
    · next h => rw [ite_eq_left h] at w8; exact w8.more (by simp)
    · next h => rw [ite_eq_right h] at w8; exact w8
  · have e : ∀ H, H = before ++ ran ++ mid → Hydration.after (sched H) ((w.crew query part sched dropped).team H).post false r.query sel.1 =
        Delivery.runHydrators ((w.post.filter (on · r.query)).map fun k => (part (before ++ ran ++ mid) k).comp.toDelivery) r.query sel.1 := by
      rintro H rfl
      refine Eq.trans (HydrationProof.merge_enabled ((w.post.map (part (before ++ ran ++ mid))).map Hydration.Part.comp) r.query sel.1) ?_
      rw [List.map_map, List.map_map]
      exact parts_on (o.partOn _) w.post r.query sel.1
    exact e _ (by simp [before, mid])
  · rw [← same.2, hr]

end
end ReplyProof
