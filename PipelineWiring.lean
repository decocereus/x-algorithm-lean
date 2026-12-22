import WiringProof.Example
import WiringProof.Refused
import WiringProof.Stateful

/-!
# From the text of the six pipelines to their responses

`home-mixer/candidate_pipeline/` has six pipelines: a constructor and an `impl CandidatePipeline` each. Lean parses
that text (`WiringProof.Source`), runs the constructor and the getters (`WiringProof.Eval`) and gets the component
lists, the limit and the hooks (`WiringProof.Published`). These go into the runner that was parsed from
`candidate-pipeline/` (`WiringProof.Runner`, `WiringProof.Deliver`).

1. `wired_response`: every request that comes back has the response of exactly those components, in that order, each
   under the condition in its own text. `wired_exact` adds that no condition is free, and `wired_stateful` is for
   components that share state.
2. `WiringProof.models_response`: a smaller model is right if each component that it leaves out does not change what
   the model speaks about. `published_off` lists the components that are off at the published defaults, and
   `defaults_pruned` leaves them out.
3. `for_you_over_phoenix`: For You and Phoenix as one model.

What the components themselves do is an input (`WiringProof.Works`): their clients, all remote answers and their
bodies, except for `enable`. `notes/PipelineWiring.md` says what is trusted.
-/
namespace PipelineWiring
open WiringProof StageProof StageRunner RunnerProof RunnerComposition RouteProof
open HydrationProof (Sched)
variable {Q C D : Type}

/-! ## 1. The wired components, in the wired order, under their conditions -/

/-- All components of a pipeline, stage by stage. -/
def allOf (w : Wiring) : List Built := w.stages.flatMap (·.2)

theorem conditions_known : pipelines.all (fun w => (allOf w).all fun k => match condition k with
    | some c => c.name == k.type
    | none => false) = true := by decide +kernel

/-- **From the text to the response.** Take the text `t` of one of the six pipelines. It gives a wiring `w`, and the
text of every component's `enable` is known. Put `w` into the parsed runner, with components that do what `W` says.
Any of them may panic or never return, and spawned hydrators may be cancelled. If the request comes back, its
response is that of `W.pipeline w`: the components of `w`, in the order of `w`, under their own conditions, with the
limit and hooks of `w`. Only cancelled hydrators are missing. -/
theorem wired_response {t : Text} (m : t ∈ texts) : ∃ w ∈ pipelines, wire t = some w ∧
    (∀ k ∈ allOf w, ∃ c, condition k = some c ∧ c.name = k.type) ∧
    ∀ (Q C : Type) (W : Works Q C) (L : Leaves Q C Built) (F : Fetches Q C Built) (sched : Trace Q C Built → Sched Q C)
      (dropped : Trace Q C Built → Bool), Obeys Gives W L F → (W.crew w sched dropped).Sorts →
      ∀ (q : Q) (h t : Trace Q C Built) (v : Val Q C Built) (outs : List (Val Q C Built)),
        run (composed (w.leaves W.flag L) (w.fetches F) (W.crew w sched dropped)) StageProof.Src.executeStages [.self, .query q] h =
          .ok (v, outs) t →
        ∃ (lost : Nat → Bool) (at_ : Trace Q C Built),
          (∀ i, lost i = true ↔ Cancelled (sched at_) (W.team w) ((W.pipeline w).query q) i) ∧
          v = ResponseV ((without (W.pipeline w) lost).execute q) := by
  have r : wire t ∈ pipelines.map some := read_from_text ▸ List.mem_map_of_mem m
  obtain ⟨w, mw, e⟩ := List.mem_map.mp r
  refine ⟨w, mw, e.symm, fun k mk => ?_, fun Q C W L F sched dropped o sorts q h t v outs done => ?_⟩
  · have c := List.all_eq_true.mp (List.all_eq_true.mp conditions_known w mw) k mk
    cases x : condition k with
    | none => rw [x] at c; cases c
    | some c' => rw [x] at c; exact ⟨c', rfl, eq_of_beq c⟩
  · obtain ⟨lost, at_, a, b, _⟩ := wired_finished o sorts q done
    exact ⟨lost, at_, a, b⟩

/-- Each condition is asked with the Boolean that its text gives. `WiringProof.conditions_decided` has queries on which
every text gives one. -/
theorem enable_text (W : Works Q C) {k : Built} {c : Activation.Component} (h : condition k = some c) {q : Q} {b : Bool}
    (e : (W.store q).enabled (W.other k q) c = some b) :
    (W.sourceOf k).enable q = b ∧ (W.filterOf k).enable q = b ∧ (W.scorerOf k).enable q = b ∧ (W.selectorOf k).enable q = b ∧
      (W.queryComp k).enable q = b ∧ (W.hydrator k).comp.enable q = b :=
  have o := W.on_text k c q b h e
  ⟨o, o, o, o, o, (congrFun (withEnable_on (W.on k) (W.part k)) q).trans o⟩

/-- **No condition is free.** `wired_response` for queries whose values have the types that Rust gives them (`W.Typed`).
Then every component of `w` is on exactly if its text says so, on every query, and so is the hook of Phoenix. No
component is there twice, so `W` cannot mix up two of them. -/
theorem wired_exact {t : Text} (m : t ∈ texts) : ∃ w ∈ pipelines, wire t = some w ∧ ((allOf w).map (·.type)).Nodup ∧
    ∀ (Q C : Type) (W : Works Q C), W.Typed →
      (∀ k ∈ allOf w, ∃ c, condition k = some c ∧ c.name = k.type ∧
        ∀ q, (W.store q).enabled (W.other k q) c = some (W.on k q)) ∧
      (∀ f, w.retain = .field f → ∀ q, (W.store q).field f = .ofBool (W.flag f q)) ∧
      ∀ (L : Leaves Q C Built) (F : Fetches Q C Built) (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool),
        Obeys Gives W L F → (W.crew w sched dropped).Sorts →
        ∀ (q : Q) (h t : Trace Q C Built) (v : Val Q C Built) (outs : List (Val Q C Built)),
          run (composed (w.leaves W.flag L) (w.fetches F) (W.crew w sched dropped)) StageProof.Src.executeStages [.self, .query q] h =
            .ok (v, outs) t →
          ∃ (lost : Nat → Bool) (at_ : Trace Q C Built),
            (∀ i, lost i = true ↔ Cancelled (sched at_) (W.team w) ((W.pipeline w).query q) i) ∧
            v = ResponseV ((without (W.pipeline w) lost).execute q) := by
  obtain ⟨w, mw, e, known, all⟩ := wired_response m
  refine ⟨w, mw, e, of_decide_eq_true (List.all_eq_true.mp components_distinct w mw), fun Q C W T => ⟨fun k mk => ?_, fun f r q => ?_, all Q C W⟩⟩
  · obtain ⟨c, h, n⟩ := known k mk
    exact ⟨c, h, n, T.exact h⟩
  · have d : pipelines.all (fun w => w.retain == .always || w.retain == .field "is_debug_request") = true := by decide +kernel
    have d := List.all_eq_true.mp d w mw
    rw [r] at d
    have : f = "is_debug_request" := by simpa using d
    exact this ▸ T.flag_exact q

/-- **Components that share state.** `Conditioned` fixes only when a component is on. All bodies are programs that see
the calls before them, so they may read what others wrote to a cell, as `FollowingRepliedUsersHydrator` does with
`ThunderSource`. Of `W` only the query, the conditions and the hook are used. A request that comes back did what `Did`
says: in each stage the components of `w` that their text turns on, in the order of `w`, and no other. -/
theorem wired_stateful {t : Text} (m : t ∈ texts) : ∃ w ∈ pipelines, wire t = some w ∧
    ∀ (Q C : Type) (W : Works Q C), W.Typed →
      (∀ k ∈ allOf w, ∃ c, condition k = some c ∧ c.name = k.type ∧
        ∀ q, (W.store q).enabled (W.other k q) c = some (W.on k q)) ∧
      ∀ (L : Leaves Q C Built) (F : Fetches Q C Built) (query : Trace Q C Built → Built → HydrationProof.QueryComp Q)
        (part : Trace Q C Built → Built → Hydration.Part Q C) (sched : Trace Q C Built → Sched Q C) (dropped : Trace Q C Built → Bool),
        Conditioned W.on L F query part → (w.crew query part sched dropped).Sorts →
        ∀ (q : Q) (h t : Trace Q C Built) (v : Val Q C Built) (outs : List (Val Q C Built)),
          run (composed (w.leaves W.flag L) (w.fetches F) (w.crew query part sched dropped)) StageProof.Src.executeStages
            [.self, .query q] h = .ok (v, outs) t →
          Did W.on w W.flag L F query part sched dropped q h t v := by
  obtain ⟨w, mw, e, -, all⟩ := wired_exact m
  exact ⟨w, mw, e, fun Q C W T => ⟨(all Q C W T).1, fun L F query part sched dropped o sorts q h t v outs done =>
    wired_stages o w W.flag sorts done⟩⟩

/-- `Typed` can be met: `marks` has the published defaults for all switches. With `WiringProof.Example.text_runs` this
gives runs that `wired_exact` is about. -/
theorem marks_typed (found : Bool) : (Example.marks found).Typed where
  reads k c q h a m := by
    have d : RouteProof.components.all (fun c => (EnableProof.needs c).all fun
      | .switch p => EnableProof.isBool ((Activation.published p).getD (.ofBool false))
      | _ => true) = true := by decide +kernel
    have d := List.all_eq_true.mp (List.all_eq_true.mp d c (condition_mem h)) a m
    cases a with
    | switch p => exact d
    | field f => rfl
    | other π => rfl
  debug _ := rfl

/-! ## 2. Components that a model leaves out -/

/-- `Activation` calls `k` off: at the published defaults its text gives `false` on every query. -/
def isOff (k : Built) : Bool := (condition k).any (·.state == .off)

/-- **At the published defaults** a model may leave out every component that is off. The response is the same for every
query, and so are the side effects that start. `W.AtDefaults` is about switches only. -/
theorem defaults_pruned (W : Works Q C) (d : W.AtDefaults) (w : Wiring) (q : Q) :
    (W.pipeline (w.prune (!isOff ·))).execute q = (W.pipeline w).execute q ∧
      ∀ q, (w.prune (!isOff ·)).effects.filter (W.on · q) = w.effects.filter (W.on · q) := by
  refine pruned W w _ (fun k _ e q => ?_) q
  simp only [isOff, Bool.not_eq_false'] at e
  cases c : condition k with
  | none => rw [c] at e; cases e
  | some c' =>
    rw [c] at e
    exact (at_defaults d c q).2 (by simpa using e)

/-- The components that are off at the defaults. The other four pipelines have none. -/
theorem published_off : pipelines.map (fun w => ((allOf w).filter isOff).map (·.type)) = [
    ["UnderTheHoodSettingQueryHydrator", "AdsUserStateQueryHydrator", "VideoCarouselTapperQueryHydrator",
      "FeedSurveySource", "AdAdjacentServedFilter"],
    ["ImmersiveScoringSequenceQueryHydrator", "RecentViewsQueryHydrator", "MutualFollowQueryHydrator",
      "VideoCarouselCtrModelQueryHydrator", "VideoCarouselSeeLessOftenQueryHydrator",
      "VideoCarouselBackoffQueryHydrator", "VideoCarouselBackoffScheduleQueryHydrator",
      "VideoCarouselSeenQueryHydrator", "UserNsfwConsumptionQueryHydrator", "TweetMixerSource", "PhoenixMOESource",
      "PopularVideoSource", "SidSource", "PhoenixReplyAncestorsHydrator", "SoftNsfwLabelHydrator",
      "ZeroFavCodivertFilter", "NewUserSoftNsfwFilter", "NonNsfwConsumerSoftNsfwFilter", "NewUserMinEngagementFilter",
      "InventoryHoldoutFilter", "FavHoldoutFilter", "ImmersiveVideoScorer", "PageDecodeRerankScorer",
      "PageRlExplorationScorer", "FollowingRepliedUsersHydrator", "MutualFollowJaccardHydrator",
      "TopicFeedbackContextHydrator", "AiTrendFeedbackContextHydrator", "VideoMediaHydrator",
      "VideoEmbeddingHydrator", "VideoCarouselFilter", "MutualFollowStatsSideEffect"],
    [], [], [], []] := by decide +kernel

/-! ## 3. For You over Phoenix -/

/-- **One model for both pipelines.** `P` is what the components of Phoenix do and `O` what those of For You do. If the
source `ScoredPostsSource` is on, it either skips (`skip`, for test users) or runs the text with the components of
Phoenix, on the query after both query stages of For You, and `items` turns that response into feed items. Then every
request of For You that comes back has the response of `nest`: the components of For You in their order, with those of
Phoenix inside the first source. `lost` are hydrators of Phoenix whose tasks were cancelled. -/
theorem for_you_over_phoenix (O : Works Q D) (P : Works Q C) (skip : Q → Bool) (items : Q → Delivery.Result Q C → List D)
    {L : Leaves Q D Built} {F : Fetches Q D Built} {sched : Trace Q D Built → Sched Q D} {dropped : Trace Q D Built → Bool}
    (o : Obeys Gives O L F) (sorts : (O.crew forYou sched dropped).Sorts) (q : Q)
    (answered : O.on scoredPosts ((O.pipeline forYou).query q) = true →
      Inner.Answers ⟨P, phoenix, skip, items⟩ ((O.pipeline forYou).query q) (O.source scoredPosts ((O.pipeline forYou).query q)))
    {h t : Trace Q D Built} {v : Val Q D Built} {outs : List (Val Q D Built)}
    (done : run (composed (forYou.leaves O.flag L) (forYou.fetches F) (O.crew forYou sched dropped)) StageProof.Src.executeStages
      [.self, .query q] h = .ok (v, outs) t) :
    ∃ lost, v = ResponseV ((nest O forYou scoredPosts forYou.sources.tail ⟨P, phoenix, skip, items⟩ lost).execute q) :=
  WiringProof.for_you_over_phoenix O P skip items o sorts q answered done

/-! ## 4. For theorems about `Delivery.Pipeline`

`RunnerComposition` and `ServerPath` know components as `Part`s of a `Delivery.Pipeline`, and take three facts about
it: `ModelsOuter`, `GivesSources` and `Staffed`. Here they are for the pipelines of the text. -/

/-- The runner's questions about the pipeline, answered by `w`, with the components as parts. -/
def partLeaves (W : Works Q C) (w : Wiring) (L : Leaves Q C (Part Q C)) : Leaves Q C (Part Q C) :=
  { L with
    filters := pure (w.filters.map fun k => .filter (W.filterOf k))
    postFilters := pure (w.postFilters.map fun k => .filter (W.filterOf k))
    scorers := pure (w.scorers.map fun k => .scorer (W.scorerOf k))
    selector := pure (.selector (W.selectorOf w.selector))
    resultSize := fun _ => pure w.size
    finalize := fun _ cs => pure cs
    retain := fun q => pure (match w.retain with | .always => true | .field f => W.flag f q) }

def partFetches (W : Works Q C) (w : Wiring) (F : Fetches Q C (Part Q C)) : Fetches Q C (Part Q C) :=
  { F with sources := pure (w.sources.map fun k => .source (W.sourceOf k)) }

/-- If each part does what it says, then `partLeaves` is the outside of the wired pipeline. The lists, the limit and
the hooks are not among the assumptions. -/
theorem wired_outer (W : Works Q C) (w : Wiring) (L : Leaves Q C (Part Q C))
    (filterOn : ∀ f q, Gives (L.filterOn (.filter f) q) (f.enable q))
    (filterRun : ∀ f q cs t, Gives (L.filterRun (.filter f) q cs t) (f.run q cs))
    (scorerOn : ∀ s q, Gives (L.scorerOn (.scorer s) q) (s.enable q))
    (scorerRun : ∀ s q cs, Gives (L.scorerRun (.scorer s) q cs) (Delivery.checkedLen (s.score q cs) cs.length))
    (scorerApply : ∀ s cs rs, Gives (L.scorerApply (.scorer s) cs rs) (Delivery.updateAll s.update cs rs))
    (selectorOn : ∀ s q, Gives (L.selectorOn (.selector s) q) (s.enable q))
    (selectorRun : ∀ s q cs, Gives (L.selectorRun (.selector s) q cs) (s.run q cs))
    (telemetry : ∀ e, Gives (L.telemetry e) ()) : ModelsOuter Gives (partLeaves W w L) (W.pipeline w) where
  retain q := .pure _
  resultSize q := .pure _
  finalize q cs := .pure _
  filters := by show Gives (pure _) ((w.filters.map W.filterOf).map _); rw [List.map_map]; exact .pure _
  postFilters := by show Gives (pure _) ((w.postFilters.map W.filterOf).map _); rw [List.map_map]; exact .pure _
  scorers := by show Gives (pure _) ((w.scorers.map W.scorerOf).map _); rw [List.map_map]; exact .pure _
  selector := .pure _
  filterOn := filterOn
  filterRun := filterRun
  scorerOn := scorerOn
  scorerRun := scorerRun
  scorerApply := scorerApply
  selectorOn := selectorOn
  selectorRun := selectorRun
  telemetry := telemetry

theorem wired_sources (W : Works Q C) (w : Wiring) (F : Fetches Q C (Part Q C))
    (sourceOn : ∀ s q, Gives (F.sourceOn (.source s) q) (s.enable q))
    (contract : KeepsOrder F.join fun v r => ∀ s q, v = sourceCall q (.source s) → r = s.run q) :
    GivesSources (partFetches W w F) (W.pipeline w).sources where
  sources := by show Gives (pure _) ((w.sources.map W.sourceOf).map _); rw [List.map_map]; exact .pure _
  sourceOn := sourceOn
  contract := contract

theorem wired_staff (W : Works Q C) (w : Wiring) : Staffed (W.team w) (W.pipeline w) where
  query q := asked_query W w.query q
  dependent q := asked_query W w.dependent q
  hydrators := by rw [parts_delivery]; rfl
  post := by rw [parts_delivery]; rfl

/-! ## 4. The results of `WiringProof/` that the claims name

A claim can name only theorems of its own module. Each of these has the statement and the proof of the theorem it names. -/

/-- The parsed text of each pipeline evaluates to its wiring. -/
theorem read_from_text : type_of% @WiringProof.read_from_text := @WiringProof.read_from_text
/-- For You, stage by stage. -/
theorem for_you_lists : type_of% @WiringProof.for_you_lists := @WiringProof.for_you_lists
/-- Phoenix, stage by stage. -/
theorem phoenix_lists : type_of% @WiringProof.phoenix_lists := @WiringProof.phoenix_lists
/-- The table of `Activation` has the same components in the same stages and order. -/
theorem table_is_text : type_of% @WiringProof.table_is_text := @WiringProof.table_is_text
/-- The result limits. -/
theorem limits : type_of% @WiringProof.limits := @WiringProof.limits
/-- When each pipeline keeps the retrieved posts. -/
theorem retained : type_of% @WiringProof.retained := @WiringProof.retained
/-- Which list is spawned. -/
theorem spawned_lists : type_of% @WiringProof.spawned_lists := @WiringProof.spawned_lists
/-- Which trait methods each `impl` replaces. -/
theorem overrides : type_of% @WiringProof.overrides := @WiringProof.overrides
/-- What a constructor builds and never returns. -/
theorem built_and_unused : type_of% @WiringProof.built_and_unused := @WiringProof.built_and_unused
/-- Each getter returns the field that the constructor filled. -/
theorem fields_returned : type_of% @WiringProof.fields_returned := @WiringProof.fields_returned
/-- No pipeline has a component twice. -/
theorem components_distinct : type_of% @WiringProof.components_distinct := @WiringProof.components_distinct
/-- With Booleans where Rust declares them, every `enable` gives a Boolean. -/
theorem typed_decides : type_of% @EnableProof.typed_decides := @EnableProof.typed_decides
/-- The fields and switches that this takes to be Boolean. -/
theorem needed_names : type_of% @EnableProof.needed_names := @EnableProof.needed_names
/-- Edits of a constructor that change the wiring are read as changes. -/
theorem text_changed : type_of% @WiringProof.Refused.changed := @WiringProof.Refused.changed
/-- The same for an `impl`. -/
theorem impl_changed : type_of% @WiringProof.Refused.changed_impl := @WiringProof.Refused.changed_impl
/-- Constructors that the evaluator does not follow are refused. -/
theorem text_refused : type_of% @WiringProof.Refused.refused := @WiringProof.Refused.refused
/-- The same for an `impl`. -/
theorem impl_refused : type_of% @WiringProof.Refused.refused_impl := @WiringProof.Refused.refused_impl
/-- A request that comes back is there for all components that come back. -/
theorem wired_runs : type_of% @WiringProof.wired_runs := @WiringProof.wired_runs
/-- The side effects that start, for components without state. -/
theorem wired_effects : type_of% @WiringProof.wired_effects := @WiringProof.wired_effects
/-- The side effects that start, for components with state. -/
theorem effects_started : type_of% @WiringProof.effects_started := @WiringProof.effects_started
/-- Once cached posts are found, only `CachedPostsSource` runs. -/
theorem phoenix_cached : type_of% @WiringProof.Example.phoenix_cached := @WiringProof.Example.phoenix_cached
/-- A run in which one component reads a cell that another one wrote. -/
theorem cell_runs : type_of% @WiringProof.Cell.cell_runs := @WiringProof.Cell.cell_runs
/-- There the same component gives two answers for the same arguments, so no `Works` describes it. -/
theorem cell_is_state : type_of% @WiringProof.Cell.cell_is_state := @WiringProof.Cell.cell_is_state
/-- A smaller model is right if it `Models` the pipeline. -/
theorem models_response : type_of% @WiringProof.models_response := @WiringProof.models_response
/-- Components that are off can be left out. -/
theorem pruned : type_of% @WiringProof.pruned := @WiringProof.pruned
/-- A model of Phoenix, for components that keep every post. -/
theorem origins_response : type_of% @WiringProof.Example.origins_response := @WiringProof.Example.origins_response
/-- For You without its filters is no model of For You. -/
theorem filters_matter : type_of% @WiringProof.Example.filters_matter := @WiringProof.Example.filters_matter
/-- A run for the assumptions of `for_you_over_phoenix`. -/
theorem nested_runs : type_of% @WiringProof.nested_runs := @WiringProof.nested_runs
/-- The source in front of each outer pipeline. -/
theorem first_sources : type_of% @WiringProof.first_sources := @WiringProof.first_sources

end PipelineWiring
