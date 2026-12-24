import PhoenixToFeedProof.Sim

/-!
From the components to the whole run.

`Stands` says which queries and which lists of posts stand for each other, stage by stage. `Matches` asks of each component of the live side, of each call of its own, that the component of the other side does the
same on what stands for it. `runs` concludes that whenever the live `execute_stages` comes back, so does the other one, and that the selected lists stand for each other.

A relation for each stage is needed, and not one for all. A late hydrator may write only a field that the live posts do not have. The live list is then the same before and after it, and the full one is not.
The same holds of each scorer and each filter, so the relations of the three loops also know which components are still to run.
-/
namespace PhoenixToFeedProof
open StageProof RunnerProof
open WiringProof (Built Wiring)
variable {Q' C' Q C : Type}

/-- **What stands for what.** The first of two related things is the full one. -/
structure Stands (Q' C' Q C : Type) where
  moments : Moments Q' C' Q C
  /-- The query of the request, after the first and after the second round of query hydrators. -/
  start : Q' → Q → Prop
  asked : Q' → Q → Prop
  query : Q' → Q → Prop
  /-- What the sources gave, joined. -/
  fetched : List C' → List C → Prop
  /-- The posts when these filters, scorers or late filters are still to run. -/
  filtering : List Built → List C' → List C → Prop
  scoring : List Built → List C' → List C → Prop
  picked : List C' → List C → Prop
  late : List Built → List C' → List C → Prop

abbrev early : String := "PipelineStage::Filter"
abbrev afterwards : String := "PipelineStage::PostSelectionFilter"

/-- **Each component of the live side, and what the one with its name does on the full posts.** `on` says which components of the live side are on. No field speaks of a run, of the list that a later stage gets,
of the ids of posts or of copies. -/
structure Matches (S : Stands Q' C' Q C) (w : Wiring) (on : Built → Q → Bool) (L' : Leaves Q' C' Built) (L : Leaves Q C Built) (F' : Fetches Q' C' Built) (F : Fetches Q C Built)
    (H' : Crew Q' C' Built) (H : Crew Q C Built) : Prop where
  /-- The two rounds of query hydrators, the hydrators and the late hydrators. -/
  first : ∀ q' q, S.start q' q → Sim S.moments S.asked (H'.ask Team.query q') (H.ask Team.query q)
  second : ∀ q' q, S.asked q' q → Sim S.moments S.query (H'.ask Team.dependent q') (H.ask Team.dependent q)
  hydrate : ∀ q' q cs' cs, S.query q' q → S.fetched cs' cs → Sim S.moments (S.filtering (w.filters.filter (on · q))) (H'.hydrate q' cs') (H.hydrate q cs)
  hydratePost : ∀ q' q cs' cs, S.query q' q → S.picked cs' cs → Sim S.moments (S.late (w.postFilters.filter (on · q))) (H'.hydratePost q' cs') (H.hydratePost q cs)
  /-- The sources, by what the join of those that are on gives. -/
  sourceOn : ∀ k ∈ w.sources, ∀ q' q, S.query q' q → Sim S.moments Eq (F'.sourceOn k q') (F.sourceOn k q)
  join : ∀ q' q, S.query q' q → Sim S.moments (fun rs' rs => S.fetched (rs'.flatMap (·.getD [])) (rs.flatMap (·.getD [])))
    (F'.join ((w.sources.filter (on · q)).map (sourceCall q'))) (F.join ((w.sources.filter (on · q)).map (sourceCall q)))
  /-- The filters before the scorers. -/
  filterOn : ∀ k ∈ w.filters ++ w.postFilters, ∀ q' q, S.query q' q → Sim S.moments Eq (L'.filterOn k q') (L.filterOn k q)
  filter : ∀ k ∈ w.filters, ∀ left q' q cs' cs, on k q = true → S.query q' q → S.filtering (k :: left) cs' cs →
    Sim S.moments (fun r' r => S.filtering left r'.1 r.1) (L'.filterRun k q' cs' early) (L.filterRun k q cs early)
  filtered : ∀ q' q cs' cs, S.query q' q → S.filtering [] cs' cs → S.scoring (w.scorers.filter (on · q)) cs' cs
  /-- A scorer: its `run`, and then its `update_all` on the answer. -/
  scorerOn : ∀ k ∈ w.scorers, ∀ q' q, S.query q' q → Sim S.moments Eq (L'.scorerOn k q') (L.scorerOn k q)
  scorer : ∀ k ∈ w.scorers, ∀ left q' q cs' cs, on k q = true → S.query q' q → S.scoring (k :: left) cs' cs → Sim S.moments (S.scoring left) (L'.scoreStep q' cs' k) (L.scoreStep q cs k)
  /-- The selector is on. -/
  selectorOn : ∀ q' q, S.query q' q → Sim S.moments (fun b' b => b' = true ∧ b = true) (L'.selectorOn w.selector q') (L.selectorOn w.selector q)
  selector : ∀ q' q cs' cs, S.query q' q → S.scoring [] cs' cs → Sim S.moments (fun r' r => S.picked r'.1 r.1) (L'.selectorRun w.selector q' cs') (L.selectorRun w.selector q cs)
  /-- The filters after the selection. -/
  lateFilter : ∀ k ∈ w.postFilters, ∀ left q' q cs' cs, on k q = true → S.query q' q → S.late (k :: left) cs' cs →
    Sim S.moments (fun r' r => S.late left r'.1 r.1) (L'.filterRun k q' cs' afterwards) (L.filterRun k q cs afterwards)
  /-- Statistics, tracing and `tokio::spawn` come back. What they do to the posts is not asked, as they get no list that they could change. -/
  telemetry : ∀ e' e, Plain e' e → Sim S.moments (fun _ _ => True) (L'.telemetry e') (L.telemetry e)
  spawn : ∀ v' v, Sim S.moments (fun _ _ => True) (L'.spawn v') (L.spawn v)

/-- **How the two responses are related.** The selected posts are the first `w.size` of two lists that stand for each other when no late filter is left. -/
def Final (S : Stands Q' C' Q C) (w : Wiring) (r' : Delivery.Result Q' C') (r : Delivery.Result Q C) : Prop :=
  S.query r'.query r.query ∧ ∃ as' as, S.late [] as' as ∧ r'.selected = as'.take w.size ∧ r.selected = as.take w.size

section
variable {S : Stands Q' C' Q C} {w : Wiring} {on : Built → Q → Bool} {L' : Leaves Q' C' Built} {L : Leaves Q C Built} {F' : Fetches Q' C' Built} {F : Fetches Q C Built}
  {H' : Crew Q' C' Built} {H : Crew Q C Built}

/-! ## The stages -/

/-- **A component that is no source, called at the same place on both sides.** `runner_call` is for calls with another name than `run`. -/
theorem Plain.component {d : StageProof.Kind} (other : d ≠ .source) (n : String) (k : Built) (as' : List (Val Q' C' Built)) (as : List (Val Q C Built)) :
    Plain (⟨.comp d k, n, as'⟩ : Event Q' C' Built) (⟨.comp d k, n, as⟩ : Event Q C Built) :=
  ⟨rfl, fun _ => ⟨fun _ x => other (StageProof.Val.comp.inj x).1, fun _ x => other (StageProof.Val.comp.inj x).1⟩⟩

/-- A call that only statistics see. -/
theorem told {T : Moments Q' C' Q C} (tells : ∀ e' e, Plain e' e → Sim T (fun _ _ => True) (L'.telemetry e') (L.telemetry e)) (e' : Event Q' C' Built) (e : Event Q C Built) (p : Plain e' e) :
    Sim T (fun _ _ => True) (StageProof.call e' (L'.telemetry e')) (StageProof.call e (L.telemetry e)) := Sim.call e' e (tells e' e p) p

/-- Both filter stages. `rel` is the relation of the stage. -/
theorem filter_stage {T : Moments Q' C' Q C} (tells : ∀ e' e, Plain e' e → Sim T (fun _ _ => True) (L'.telemetry e') (L.telemetry e)) {rel : List Built → List C' → List C → Prop} {list stage : String}
    (named : list ≠ "run") {ks : List Built} {q' : Q'} {q : Q} {cs' : List C'} {cs : List C} (asks : ∀ k ∈ ks, Sim T Eq (L'.filterOn k q') (L.filterOn k q)) (gives : ∀ k, Gives (L.filterOn k q) (on k q))
    (step : ∀ k ∈ ks, ∀ left as' as, on k q = true → rel (k :: left) as' as → Sim T (fun r' r => rel left r'.1 r.1) (L'.filterRun k q' as' stage) (L.filterRun k q as stage))
    (start : rel (ks.filter (on · q)) cs' cs) :
    Sim T (fun r' r => rel [] r'.1 r.1) (L'.filterStage list (Pure.pure ks) stage q' cs') (L.filterStage list (Pure.pure ks) stage q cs) := by
  unfold Leaves.filterStage
  refine Sim.getter ks ks ⟨rfl, fun n => absurd n named⟩ (Sim.call _ _ ?_ (by runner_call))
  unfold Leaves.runFilters
  refine Sim.bind (told tells _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (Sim.keep (b := (on · q)) ks fun k m => Sim.call _ _ (Sim.known (asks k m) (gives k)) (by runner_call)) fun _ _ r => ?_
  obtain ⟨r1, r2⟩ := r
  subst r1 r2
  refine Sim.bind (told tells _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (R := fun r' r => rel [] r'.1 r.1) (Sim.foldlM (R := fun left (p' : List C' × List C') (p : List C × List C) => rel left p'.1 p.1) _ (fun k left p' p m r => ?_) _ _ start) fun _ _ x => ?_
  · have m := List.mem_filter.mp m
    unfold Leaves.filterStep
    exact Sim.bind (Sim.call _ _ (step k m.1 left p'.1 p.1 m.2 r) (Plain.component (by decide) _ _ _ _)) fun _ _ x => Sim.pure x
  · exact Sim.bind (told tells _ _ (by runner_call)) fun _ _ _ => Sim.pure x

variable (m : Matches S w on L' L F' F H' H)
include m

theorem fetch_stage (gives : ∀ k q, Gives (F.sourceOn k q) (on k q)) {q' : Q'} {q : Q} (rq : S.query q' q) :
    Sim S.moments S.fetched ((w.fetches F').fetch L'.telemetry q') ((w.fetches F).fetch L.telemetry q) := by
  have tell := told (L' := L') (L := L) m.telemetry
  unfold Fetches.fetch
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.getter w.sources w.sources (by runner_call) ?_
  refine Sim.bind (Sim.keep (b := (on · q)) w.sources fun k mk => Sim.call _ _ (Sim.known (m.sourceOn k mk q' q rq) (gives k q)) (by runner_call)) fun _ _ r => ?_
  obtain ⟨r1, r2⟩ := r
  subst r1 r2
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (Sim.call _ _ (m.join q' q rq) (by runner_call)) fun _ _ x => ?_
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  exact Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => Sim.pure x

variable {flag' : String → Q' → Bool} {flag : String → Q → Bool}

theorem score_stage (gives : ∀ k q, Gives (L.scorerOn k q) (on k q)) {q' : Q'} {q : Q} (rq : S.query q' q) {cs' : List C'} {cs : List C} (start : S.scoring (w.scorers.filter (on · q)) cs' cs) :
    Sim S.moments (S.scoring []) ((w.leaves flag' L').score q' cs') ((w.leaves flag L).score q cs) := by
  have tell := told (L' := L') (L := L) m.telemetry
  unfold Leaves.score
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.getter w.scorers w.scorers (by runner_call) ?_
  refine Sim.bind (Sim.keep (b := (on · q)) w.scorers fun k mk => Sim.call _ _ (Sim.known (m.scorerOn k mk q' q rq) (gives k q)) (by runner_call)) fun _ _ r => ?_
  obtain ⟨r1, r2⟩ := r
  subst r1 r2
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (R := S.scoring []) (Sim.foldlM (R := S.scoring) _ (fun k left as' as mk r => ?_) _ _ start) fun _ _ x => ?_
  · have mk := List.mem_filter.mp mk
    exact m.scorer k mk.1 left q' q as' as mk.2 rq r
  · exact Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => Sim.pure x

theorem select_stage {q' : Q'} {q : Q} (rq : S.query q' q) {cs' : List C'} {cs : List C} (start : S.scoring [] cs' cs) :
    Sim S.moments (fun r' r => S.picked r'.1 r.1) ((w.leaves flag' L').select q' cs') ((w.leaves flag L).select q cs) := by
  have tell := told (L' := L') (L := L) m.telemetry
  have go := Sim.call (T := S.moments) ⟨.comp .selector w.selector, "run", [.query q', .cands cs', .tag "PipelineStage::Selector"]⟩
    ⟨.comp .selector w.selector, "run", [.query q, .cands cs, .tag "PipelineStage::Selector"]⟩ (m.selector q' q cs' cs rq start) (Plain.component (by decide) _ _ _ _)
  unfold Leaves.select
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.getter w.selector w.selector (by runner_call) ?_
  refine Sim.bind (Sim.call _ _ (m.selectorOn q' q rq) (by runner_call)) fun _ _ r => ?_
  obtain ⟨r1, r2⟩ := r
  subst r1 r2
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  simp only [ite_true]
  first
    | exact Sim.getter w.selector w.selector (by runner_call) (Sim.bind go fun _ _ x => Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => Sim.pure x)
    | exact Sim.bind (Sim.getter w.selector w.selector (by runner_call) go) fun _ _ x => Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => Sim.pure x

/-- `run_side_effects` hands a task to `tokio::spawn`. The posts of the response are ready by then. -/
theorem dispatch_stage (q' : Q') (q : Q) (sel' non' : List C') (sel non : List C) : Sim S.moments (fun _ _ => True) ((w.leaves flag' L').dispatch q' sel' non') ((w.leaves flag L).dispatch q sel non) := by
  unfold Leaves.dispatch
  refine Sim.getter w.effects w.effects (by runner_call) ?_
  refine Sim.bind (told (L' := L') (L := L) m.telemetry _ _ (by runner_call)) fun _ _ _ => ?_
  exact Sim.call _ _ (m.spawn _ _) (by runner_call)

/-! ## The whole run -/

theorem prepare_stage (filterOn : ∀ k q, Gives (L.filterOn k q) (on k q)) (scorerOn : ∀ k q, Gives (L.scorerOn k q) (on k q)) (sourceOn : ∀ k q, Gives (F.sourceOn k q) (on k q))
    {q' : Q'} {q : Q} (start : S.start q' q) :
    Sim S.moments (Final S w) ((((w.leaves flag' L').sourced (w.fetches F')).hydrated H').stages.prepare q') ((((w.leaves flag L).sourced (w.fetches F)).hydrated H).stages.prepare q) := by
  have tell := told (L' := L') (L := L) m.telemetry
  unfold Stages.prepare
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (Sim.call _ _ (m.first q' q start) (by runner_call)) fun p' p r₁ => ?_
  refine Sim.bind (Sim.call _ _ (m.second p' p r₁) (by runner_call)) fun q' q rq => ?_
  refine Sim.bind (Sim.call _ _ (fetch_stage m sourceOn rq) (by runner_call)) fun fetched' fetched r₂ => ?_
  refine Sim.bind (Sim.call _ _ (m.hydrate q' q fetched' fetched rq r₂) (by runner_call)) fun hydrated' hydrated r₃ => ?_
  refine Sim.bind (R := fun _ _ => True) (Sim.call _ _ (Sim.pure trivial) (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (Sim.call _ _ (filter_stage (L' := L') (L := L) (on := on) (rel := S.filtering) (list := "filters") (ks := w.filters) (stage := early) (q' := q') (q := q) (cs' := hydrated') (cs := hydrated) m.telemetry (by simp)
    (fun k mk => m.filterOn k (List.mem_append_left _ mk) q' q rq) (fun k => filterOn k q) (fun k mk left as' as o r => m.filter k mk left q' q as' as o rq r) r₃) (by runner_call)) fun f' f r₄ => ?_
  refine Sim.bind (Sim.call _ _ (score_stage m (flag' := flag') (flag := flag) scorerOn rq (m.filtered q' q f'.1 f.1 rq r₄)) (by runner_call)) fun _ _ r₅ => ?_
  refine Sim.bind (Sim.call _ _ (select_stage m (flag' := flag') (flag := flag) rq r₅) (by runner_call)) fun s' s r₆ => ?_
  refine Sim.bind (Sim.call _ _ (m.hydratePost q' q s'.1 s.1 rq r₆) (by runner_call)) fun post' post r₇ => ?_
  refine Sim.bind (Sim.call _ _ (filter_stage (L' := L') (L := L) (on := on) (rel := S.late) (list := "post_selection_filters") (ks := w.postFilters) (stage := afterwards) (q' := q') (q := q) (cs' := post') (cs := post) m.telemetry (by simp)
    (fun k mk => m.filterOn k (List.mem_append_right _ mk) q' q rq) (fun k => filterOn k q) (fun k mk left as' as o r => m.lateFilter k mk left q' q as' as o rq r) r₇) (by runner_call)) fun g' g r₈ => ?_
  refine Sim.getter w.size w.size (by runner_call) ?_
  refine Sim.getter (g'.1.take w.size) (g.1.take w.size) (by runner_call) ?_
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  refine Sim.bind (tell _ _ (by runner_call)) fun _ _ _ => ?_
  exact Sim.pure ⟨rq, g'.1, g.1, r₈, rfl, rfl⟩

/-- **If the live `execute_stages` came back, so does the one on full posts**, and the posts that the two selected stand for each other. Both are runs of the parsed text of upstream, with every stage from its own
text, in which `w` lists the components. That the second run ends is a conclusion, and so is what it selected. -/
theorem runs (filterOn : ∀ k q, Gives (L.filterOn k q) (on k q)) (scorerOn : ∀ k q, Gives (L.scorerOn k q) (on k q)) (sourceOn : ∀ k q, Gives (F.sourceOn k q) (on k q))
    (sorts' : H'.Sorts) (sorts : H.Sorts) {q' : Q'} {q : Q} (start : S.start q' q) {h' : Trace Q' C' Built} {h t : Trace Q C Built} (now : S.moments.same h' h) {v : Val Q C Built}
    {outs : List (Val Q C Built)} (done : run (composed (w.leaves flag L) (w.fetches F) H) Src.executeStages [.self, .query q] h = .ok (v, outs) t) :
    ∃ r' r t', run (composed (w.leaves flag' L') (w.fetches F') H') Src.executeStages [.self, .query q'] h' = .ok (ResponseV r', []) t' ∧ v = ResponseV r ∧ Final S w r' r := by
  rw [execute_stages_source _ _ (composed_serves _ _ _ sorts)] at done
  obtain ⟨r, ran, e⟩ := of_map done
  have all : Sim S.moments (Final S w) ((((w.leaves flag' L').sourced (w.fetches F')).hydrated H').stages.execute q') ((((w.leaves flag L).sourced (w.fetches F)).hydrated H).stages.execute q) := by
    unfold Stages.execute
    refine Sim.bind (prepare_stage m filterOn scorerOn sourceOn start) fun _ _ x => ?_
    exact Sim.bind (Sim.call _ _ (dispatch_stage m (flag' := flag') (flag := flag) _ _ _ _ _ _) (by runner_call)) fun _ _ _ => Sim.pure x
  obtain ⟨r', t', ran', x, -⟩ := all h' h now r t ran
  refine ⟨r', r, t', ?_, congrArg Prod.fst e, x⟩
  rw [execute_stages_source _ _ (composed_serves _ _ _ sorts')]
  exact run_map _ ran'
end
end PhoenixToFeedProof
