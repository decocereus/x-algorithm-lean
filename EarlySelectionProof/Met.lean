import EarlySelectionProof.Examples
import TopKSelection

/-! The assumptions of `in_request` hold for the made-up requests, and the kernel runs them through the whole parsed pipeline. -/
namespace EarlySelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History Fits)
open WiringProof (Built phoenix Conditioned)
set_option linter.unusedSimpArgs false

section
variable (c : Case)

/-! ## The components -/

def known : List String := ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer",
  dropName, oonName, retweetName, graph, "ThunderSource", "TopKScoreSelector"]

/-- One source, the three filters, a filter for muted authors and the selector are on. The five scorers ask their parsed `enable`. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => (earlyFilter c.outer.fm k.type).isSome || (k.type = graph || (k.type = "ThunderSource" || k.type = "TopKScoreSelector"))

/-- The author is muted. Here this is a definition in Lean. `muted_run` runs the parsed text. -/
def Case.mutes (c : Case) (v : V) : Bool := match fieldV "author_id" v with | some (.int _ n) => c.muted.contains n | _ => false

def others : Components Float where
  hydrateQuery q := pure q
  hydrateDependentQuery q := pure q
  fetchCandidates _ := pure []
  hydrate _ cs := pure cs
  hydratePost _ cs := pure cs
  retain _ := pure false
  resultSize _ := pure 0
  finalize _ cs := pure cs
  filters := pure []
  postFilters := pure []
  scorers := pure []
  selector := pure phoenix.selector
  effects := pure []
  filterOn k q := pure (on c k q)
  filterRun _ _ cs _ := pure (cs.filter (fun v => !c.mutes v), cs.filter c.mutes)
  scorerOn k q := pure (on c k q)
  scorerRun _ _ _ := StageProof.stuck
  scorerApply _ _ _ := StageProof.stuck
  selectorOn k q := pure (on c k q)
  selectorRun _ _ _ := StageProof.stuck
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

def passing (_ : Built) (_ : History Float) : Wrap := .passes
def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (earlyLeaves c.outer.fm passing (others c))
def fetches : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map fun _ => some (c.rows.map fun r => r.whole.enc))
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => v }
abbrev crew := phoenix.crew (query c) (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

/-! ## The assumptions about the components -/

theorem thins : Thins c.outer.fm (others c) := by
  intro k _ _ q cs h r u e
  have e : StageProof.Out.ok (cs.filter (fun v => !c.mutes v), cs.filter c.mutes) [] = StageProof.Out.ok r u := e
  injection e with e _
  rw [← e]
  exact List.filter_sublist

theorem early_names {fm : FloatModel Float} {t : String} {f : Parsed Float} (h : earlyFilter fm t = some f) : f.on = alwaysFn fm ∧ (t = dropName ∨ t = oonName ∨ t = retweetName) := by
  unfold earlyFilter at h
  split at h
  · rename_i e; cases h; exact ⟨rfl, .inl e⟩
  · split at h
    · rename_i e; cases h; exact ⟨rfl, .inr (.inl e)⟩
    · split at h
      · rename_i e; cases h; exact ⟨rfl, .inr (.inr e)⟩
      · cases h

theorem conditioned : Conditioned (on c) (live c) (fetches c) (query c) (part c) where
  filterOn k q := by
    intro h b t e
    unfold live at e
    rw [live_filterOn] at e
    cases p : earlyFilter c.outer.fm k.type with
    | none =>
      simp only [earlyLeaves, p] at e
      injection e with e; exact e.symm
    | some f =>
      obtain ⟨a, n⟩ := early_names p
      simp only [earlyLeaves, p] at e
      rw [a, FiveProof.query_enc, always_run] at e
      have e : StageProof.Out.ok true [] = StageProof.Out.ok b t := (answer_ok (v := (.bool true : V)) (a := true) (read := FiveProof.boolOf) rfl [] h).symm.trans e
      injection e with e _
      have no : c.outer.part ⟨false, false⟩ k.type = none := by rcases n with n | n | n <;> rw [n] <;> rfl
      rw [← e]
      unfold on
      rw [no]
      dsimp only
      simp [p]
  scorerOn k q := by
    intro h b t e
    simp only [live, Outer.live] at e
    unfold on
    cases p : c.outer.part ⟨false, false⟩ k.type with
    | none => rw [p] at e; injection e with e; rw [← e]; simp only [on, p]
    | some x =>
      obtain ⟨v, s⟩ := x
      rw [p] at e
      obtain ⟨w, _, a, c⟩ := FiveProof.ran_ok e
      simp only [a]
      cases w <;> cases c
      rfl
  selectorOn _ _ := .pure _
  sourceOn _ _ := .pure _
  queryOn _ _ := rfl
  partOn _ _ := rfl

theorem sorts : (crew c).Sorts := fun _ => RunnerComposition.sortKeys_sorts

theorem selector_on (q : AttachProof.Query Float) : on c phoenix.selector q = true := by
  have name : phoenix.selector.type = "TopKScoreSelector" := by decide +kernel
  simp [on, name, Outer.part]

/-! ## The assumptions about the posts and the switches -/

def dials : AttachProof.Dials Float := ⟨0, false, false, true, [], 0, .str "Experiment3Fou", false, 1, 0⟩
def later : FiveProof.Later Float := ⟨false, 0.2, 64, false, false, false, false, false, 0⟩
def switches : ColdProof.Switches Float := { ColdStartSelection.published c.outer.A.core.cold.fm with enabled := false }
def knobs : OutcomeProof.Knobs Float := ⟨false, false, false, 0, 0.2, .str "Experiment1", .str ""⟩

theorem fits (n : c.rows.length < 99) : Fits c.outer c.query dials later [] (fun _ => 0) (c.rows.map Row.whole).length where
  reads := by constructor <;> rfl
  later := by constructor <;> rfl
  seen := rfl
  float := SelectorOrder.f64_laws _
  total := TopKSelection.total64 _
  stable := PageProof.kernel_contracts.1
  unstable := PageProof.kernel_contracts.2.1
  nth := PageProof.kernel_contracts.2.2
  blank := rfl
  fuel := by rw [List.length_map]; exact n
  size := by rw [List.length_map]; omega
  count m h := TopKSelection.count64 _ (Nat.lt_of_le_of_lt h (by decide))
  carousel := ⟨rfl, fun _ _ => rfl⟩

theorem ranks : AttachProof.RankSetting c.outer.A c.query ((c.rows.map Row.whole).map Whole.full) (switches c) knobs where
  laws := (ColdStartSelection.calm64 _ _).laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published, switches]
  knobs := by constructor <;> rfl
  counts := by
    intro p m f e
    rw [List.map_map, List.map_map] at m
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp m
    cases e

theorem new : ∀ w ∈ c.rows.map Row.whole, w.post.marks.attached = none := by
  intro w m
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp m
  rfl
theorem typed : ∀ w ∈ c.rows.map Row.whole, Typed w := by
  intro w m
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp m
  exact ⟨r.kind, r.typed⟩
theorem replies : Replies c.query.req.base.params c.allow c.rootOnly := ⟨rfl, rfl⟩

/-! ## What the hydrators left in these requests -/

theorem on_off {k : Built} (h : k.type ∉ known) (q : AttachProof.Query Float) : on c k q = false := by
  simp only [known, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, d, o, r, g, s, t⟩ := h
  have a : c.outer.part ⟨false, false⟩ k.type = none := by unfold Outer.part; split <;> simp_all
  have b : earlyFilter c.outer.fm k.type = none := early_other _ d o r
  unfold on
  rw [a]
  dsimp only
  rw [b]
  simp [g, s, t]

/-- No hydrator is on, and one source. -/
theorem only_source (q : AttachProof.Query Float) : phoenix.query.filter (on c · q) = [] ∧ phoenix.dependent.filter (on c · q) = [] ∧ (∀ k ∈ phoenix.hydrators, on c k q = false) ∧
    (phoenix.sources.filter (on c · q)).length = 1 := by
  have off : ∀ ks : List Built, (ks.all fun k => decide (k.type ∉ known)) = true → ∀ k ∈ ks, on c k q = false := fun ks h k m =>
    on_off c (of_decide_eq_true (List.all_eq_true.mp h k m)) q
  have empty : ∀ ks : List Built, (ks.all fun k => decide (k.type ∉ known)) = true → ks.filter (on c · q) = [] := fun ks h =>
    List.filter_eq_nil_iff.mpr fun k m => by simp [off ks h k m]
  refine ⟨empty _ (by decide +kernel), empty _ (by decide +kernel), off _ (by decide +kernel), ?_⟩
  have names : ∀ k ∈ phoenix.sources, on c k q = decide (k.type = "ThunderSource") := by
    intro k m
    have all : (phoenix.sources.all fun k => decide (k.type = "ThunderSource" ∨ k.type ∉ known)) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp all k m) with e | e
    · have a : c.outer.part ⟨false, false⟩ k.type = none := by rw [e]; rfl
      unfold on
      rw [a]
      dsimp only
      rw [e]
      simp
    · rw [on_off c e q]
      have : k.type ≠ "ThunderSource" := fun x => e (by rw [x]; simp [known])
      simp [this]
  rw [List.filter_congr names]
  decide +kernel

/-- **What the hydrators left is the list of the case**, and the query is its query. -/
theorem hydrated_is {t : History Float} {q₂ : AttachProof.Query Float} {hydrated : List V} (a : Hydrated (on c) (fetches c) (query c) (part c) c.query [] t q₂ hydrated) :
    q₂ = c.query ∧ hydrated = (c.rows.map Row.whole).map Whole.enc := by
  obtain ⟨q₁, rs, ⟨_, -, e1⟩, ⟨_, -, e2⟩, s, ⟨_, lost, -, e3⟩⟩ := a
  rw [(only_source c c.query).1] at e1
  rw [(only_source c q₁).2.1] at e2
  have e1 : q₁ = c.query := e1
  have e2 : q₂ = q₁ := e2
  refine ⟨e2.trans e1, ?_⟩
  have s := s.pure
  have fetched : rs.flatMap (·.getD []) = (c.rows.map Row.whole).map Whole.enc := by
    have o := (only_source c q₂).2.2.2
    generalize phoenix.sources.filter (on c · q₂) = ss at o s
    match ss, o with
    | [k], _ => rw [s]; simp [List.map_map, Function.comp_def]
  rw [e3, fetched]
  unfold Delivery.runHydrators
  rw [List.filter_eq_nil_iff.mpr fun x m => ?_]
  · rfl
  · obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp m
    have g := (only_source c q₂).2.2.1
    have lt' : i < phoenix.hydrators.length := by simpa [RunnerProof.disable] using lt
    have o := g _ (List.getElem_mem lt')
    intro x
    simp only [RunnerProof.disable, List.getElem_mapIdx, List.getElem_map] at x
    have x : (on c phoenix.hydrators[i] q₂ && !lost i) = true := x
    rw [o] at x; cases x

/-! ## The whole pipeline -/

/-- The parsed `execute_stages` on the request of the case. -/
def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
/-- The posts that the pipeline's result has, and those that its filters removed. -/
def through : Option (List Nat × List Nat) := match ran_ c with
  | .ok (.struct _ fs, _) _ => match assoc "selected_candidates" fs, assoc "filtered_candidates" fs with
    | some (.cands a), some (.cands b) => some (a.map idOf, b.map idOf)
    | _, _ => none
  | _ => none

theorem through_ok {r : List Nat × List Nat} (h : through c = some r) : ∃ v outs t, ran_ c = .ok (v, outs) t := by
  unfold through at h
  split at h
  · rename_i e; exact ⟨_, _, _, e⟩
  · cases h

/-- **`in_request` applies to the made-up requests**, and its premises about the posts are met. `ws` are the posts that the filters of this finished run left. They are settled.
This statement does not tie `final` and `order` to the run. `in_request` does. -/
theorem applies (n : c.rows.length < 99) {r : List Nat × List Nat} (h : through c = some r) :
    ∃ v outs t removed, ∃ (ws final order : List (Whole Float)), ran_ c = .ok (v, outs) t ∧
      WiringProof.Within [] t ((phoenix.filters.filter (on c · c.query)).foldlM ((live c).filterStep c.query filterStage) ((c.rows.map Row.whole).map Whole.enc, [])) (ws.map Whole.enc, removed) ∧
      Settled (c.rows.map Row.whole) ws ∧ final.map Whole.id = ws.map Whole.id ∧ (order.map Whole.id).Nodup ∧ (order.map Whole.original).Nodup := by
  obtain ⟨v, outs, t, done⟩ := through_ok c h
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, a, filters, -, -, inner, -⟩ := in_request (X := c.outer) (b := ⟨false, false⟩) (past := fun _ => {}) (wrap := passing)
    (L := others c) (conditioned c) (thins c) (selector_on c) (sorts c) done
  obtain ⟨rfl, e⟩ := hydrated_is c a
  obtain ⟨ws, left, settled, more⟩ := inner (c.rows.map Row.whole) c.allow c.rootOnly e (typed c) (replies c)
  obtain ⟨first, second, third, final, order, P, -, -, -, -, -, i, o⟩ := more dials later [] (fun _ => 0) (switches c) knobs false (fits c n) (ranks c) rfl (new c)
  rw [e, left] at filters
  exact ⟨v, outs, t, removed, ws, final, order, done, filters, settled, P.posts_stay.2.1, i, o⟩
end

/-- **The kernel runs the parsed `execute_stages`** with the published list of filters. No post has a score, so the selection keeps the order in memory. A copy by id, a repost from outside, a second
repost of one post and a muted repost are all left out before the scorers. -/
theorem small_requests : through copies = some ([2, 1], [1, 30]) ∧ through crossed = some ([2], [40]) ∧ through muted = some ([], [2, 40]) ∧
    through { muted with rows := muted.rows.reverse } = some ([2], [40]) := by decide +kernel
end EarlySelectionProof.Examples
