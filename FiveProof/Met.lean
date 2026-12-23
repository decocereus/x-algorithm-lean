import FiveProof.Examples
import FiveProof.Request

/-! The assumptions of the theorems hold for the made-up requests, and the kernel runs one of them through the whole parsed pipeline. -/
namespace FiveProof.Examples
open Bridge SelectorProof
open WiringProof (Built phoenix Conditioned)
open StageProof (run)

/-! ## The assumptions of `one_request` and `comes_back` -/

def journeyDials : AttachProof.Dials Float := ⟨0, true, true, true, [], 0, .str "Experiment3Fou", false, 1, 0⟩
def journeyLater : Later Float := ⟨false, 0.2, 64, false, false, false, false, false, 0⟩
def journeySwitches : ColdProof.Switches Float := { ColdStartSelection.published journey.outer.A.core.cold.fm with enabled := false }
def journeyKnobs : OutcomeProof.Knobs Float := ⟨true, true, false, 0, 0.2, .str "Experiment1", .str ""⟩

theorem journey_fits : Fits journey.outer journey.query journeyDials journeyLater [] (fun _ => 0) journey.posts.length where
  reads := by constructor <;> rfl
  later := by constructor <;> rfl
  seen := rfl
  float := SelectorOrder.f64_laws _
  total := TopKSelection.total64 _
  stable := PageProof.kernel_contracts.1
  unstable := PageProof.kernel_contracts.2.1
  nth := PageProof.kernel_contracts.2.2
  blank := rfl
  fuel := by decide
  size := by decide
  count m h := TopKSelection.count64 _ (Nat.lt_of_le_of_lt h (by decide))
  carousel := ⟨rfl, fun _ _ => rfl⟩

theorem journey_ranks : AttachProof.RankSetting journey.outer.A journey.query (journey.posts.map Whole.full) journeySwitches journeyKnobs where
  laws := (ColdStartSelection.calm64 _ _).laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published, journeySwitches]
  knobs := by constructor <;> rfl
  counts := by
    intro c m f e
    simp only [journey, Case.posts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> cases e

theorem journey_new : ∀ w ∈ journey.posts, w.post.marks.attached = none := by
  intro w m
  simp only [journey, Case.posts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> rfl

theorem journey_answers : journey.outer.A.Answers ∧ journey.outer.A.core.Answers ∧ journey.outer.page.Quiet ∧ ∀ n a b, journey.outer.records n a b = some () := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => ?_⟩
  · constructor <;> intros <;> first | exact ⟨_, rfl, by simp [journey]⟩ | exact ⟨_, rfl⟩ | (simp only [Case.outer, AttachProof.Examples.Case.services]; split <;> exact ⟨_, rfl⟩)
  · constructor <;> intros <;> exact ⟨_, rfl⟩
  · intro m l v n; rfl
  · rfl

/-- The assumptions hold for the request in which all five run. -/
def everyoneDials : AttachProof.Dials Float := ⟨0, true, false, true, [], 0, .str "Experiment3Fou", true, 1, 0⟩
def everyoneLater : Later Float := ⟨true, 0.2, 2, false, false, false, false, false, 0⟩
def everyoneSwitches : ColdProof.Switches Float := { ColdStartSelection.published everyone.outer.A.core.cold.fm with enabled := false }
def everyoneKnobs : OutcomeProof.Knobs Float := ⟨false, false, false, 0, 0.2, .str "Experiment1", .str ""⟩

theorem everyone_fits : Fits everyone.outer everyone.query everyoneDials everyoneLater [] (fun _ => 0) everyone.posts.length where
  reads := by constructor <;> rfl
  later := by constructor <;> rfl
  seen := rfl
  float := SelectorOrder.f64_laws _
  total := TopKSelection.total64 _
  stable := PageProof.kernel_contracts.1
  unstable := PageProof.kernel_contracts.2.1
  nth := PageProof.kernel_contracts.2.2
  blank := rfl
  fuel := by decide
  size := by decide
  count m h := TopKSelection.count64 _ (Nat.lt_of_le_of_lt h (by decide))
  carousel := ⟨rfl, fun _ _ => rfl⟩

theorem everyone_ranks : AttachProof.RankSetting everyone.outer.A everyone.query (everyone.posts.map Whole.full) everyoneSwitches everyoneKnobs where
  laws := (ColdStartSelection.calm64 _ _).laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published, everyoneSwitches]
  knobs := by constructor <;> rfl
  counts := by
    intro c m f e
    simp only [everyone, Case.posts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> cases e

theorem everyone_new : ∀ w ∈ everyone.posts, w.post.marks.attached = none := by
  intro w m
  simp only [everyone, Case.posts, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> rfl

theorem everyone_answers : everyone.outer.A.Answers ∧ everyone.outer.A.core.Answers ∧ everyone.outer.page.Quiet ∧ ∀ n a b, everyone.outer.records n a b = some () := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => ?_⟩
  · constructor <;> intros <;> first | exact ⟨_, rfl, by simp [everyone]⟩ | exact ⟨_, rfl⟩ | (simp only [Case.outer, AttachProof.Examples.Case.services]; split <;> exact ⟨_, rfl⟩)
  · constructor <;> intros <;> exact ⟨_, rfl⟩
  · intro m l v n; rfl
  · rfl

/-- **In this request the parsed loop is `run` and `update_all` of all five**, in the order of the constructor. -/
theorem everyone_turns : everyone.outer.stage5 ⟨false, false⟩ everyone.query everyone.posts = (do
    let c ← AttachProof.rounds everyone.query.enc (everyone.outer.five ⟨false, false⟩ everyone.query everyoneDials everyoneLater true) (.list (everyone.posts.map Whole.enc))
    let _ ← AttachProof.Lib.len c []
    pure c) := by
  have on : (everyone.outer.five ⟨false, false⟩ everyone.query everyoneDials everyoneLater true).all (·.on) = true := by decide +kernel
  have h := (five_turns everyone.outer ⟨false, false⟩ (on := true) everyone_fits.reads everyone_fits.later rfl everyone.posts).2
  rwa [List.filter_eq_self.mpr (List.all_eq_true.mp on)] at h

/-! ## The whole pipeline -/

section
variable (c : Case)

/-- One source gives the posts of the case. The five scorers ask their parsed `enable`. Every other component is off. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => k.type = "ThunderSource" || k.type = "TopKScoreSelector"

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
  filterRun _ _ cs _ := pure (cs, [])
  scorerOn k q := pure (on c k q)
  scorerRun _ _ _ := StageProof.stuck
  scorerApply _ _ _ := StageProof.stuck
  selectorOn k q := pure (on c k q)
  selectorRun _ _ _ := StageProof.stuck
  effectOn _ _ := pure false
  spawn _ := pure ()
  joinAll _ := pure ()
  telemetry _ := pure ()

def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (others c)
def fetches : StageProof.Fetches (AttachProof.Query Float) (Val Float) Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map fun _ => some (c.posts.map Whole.enc))
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) (Val Float) :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun c _ => c }
abbrev crew := phoenix.crew (query c) (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

/-- The assumption of `in_request` about `enable` holds. -/
theorem conditioned : Conditioned (on c) (live c) (fetches c) (query c) (part c) where
  filterOn _ _ := .pure _
  scorerOn k q := by
    intro h b t e
    simp only [live, Outer.live] at e
    unfold on
    cases p : c.outer.part ⟨false, false⟩ k.type with
    | none => rw [p] at e; injection e with e; rw [← e]; simp only [on, p]
    | some x =>
      obtain ⟨v, s⟩ := x
      rw [p] at e
      obtain ⟨w, _, a, c⟩ := ran_ok e
      simp only [a]
      cases w <;> cases c
      rfl
  selectorOn _ _ := .pure _
  sourceOn _ _ := .pure _
  queryOn _ _ := rfl
  partOn _ _ := rfl

theorem selector_on (q : AttachProof.Query Float) : on c phoenix.selector q = true := by
  have name : phoenix.selector.type = "TopKScoreSelector" := by decide +kernel
  simp [on, name, Outer.part]

/-- The parsed `execute_stages` on the request of the case. -/
def ran_ := run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []

def through : Option (List Nat) := match ran_ c with
  | .ok (.struct _ [_, _, (_, .cands s), _], _) _ => some (s.map fun v => (AttachProof.Examples.look v).id)
  | _ => none

theorem through_ok {ids : List Nat} (h : through c = some ids) : ∃ v outs t, ran_ c = .ok (v, outs) t := by
  unfold through at h
  split at h
  · rename_i e; exact ⟨_, _, _, e⟩
  · cases h

/-- Which components other than the five and the selector are on: one source. -/
theorem only_source : (∀ q, phoenix.query.filter (on c · q) = []) ∧ (∀ q, phoenix.dependent.filter (on c · q) = []) ∧ (∀ q, phoenix.filters.filter (on c · q) = []) ∧
    (∀ q, ∀ k ∈ phoenix.hydrators, on c k q = false) ∧ ∀ q, (phoenix.sources.filter (on c · q)).length = 1 := by
  have key : ∀ k : Built, c.outer.part ⟨false, false⟩ k.type = none → ∀ q, on c k q = (k.type = "ThunderSource" || k.type = "TopKScoreSelector" : Bool) := by
    intro k e q; unfold on; rw [e]
  have none_ : ∀ t : String, t ∉ ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"] → c.outer.part ⟨false, false⟩ t = none := by
    intro t h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    unfold Outer.part
    split <;> simp_all
  let five := ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]
  have off : ∀ ks : List Built, (ks.all fun k => decide (k.type ∉ five) && !(decide (k.type = "ThunderSource") || decide (k.type = "TopKScoreSelector"))) = true →
      ∀ q, ∀ k ∈ ks, on c k q = false := by
    intro ks h q k m
    have := List.all_eq_true.mp h k m
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rw [key k (none_ _ this.1) q]; exact this.2
  have empty : ∀ ks : List Built, (∀ q, ∀ k ∈ ks, on c k q = false) → ∀ q, ks.filter (on c · q) = [] := by
    intro ks h q; exact List.filter_eq_nil_iff.mpr fun k m => by simp [h q k m]
  refine ⟨empty _ (off _ (by decide +kernel)), empty _ (off _ (by decide +kernel)), empty _ (off _ (by decide +kernel)), off _ (by decide +kernel), fun q => ?_⟩
  have names : ∀ k ∈ phoenix.sources, on c k q = (decide (k.type = "ThunderSource") || decide (k.type = "TopKScoreSelector")) := by
    intro k m
    have : (phoenix.sources.all fun k => decide (k.type ∉ five)) = true := by decide +kernel
    exact key k (none_ _ (of_decide_eq_true (List.all_eq_true.mp this k m))) q
  rw [List.filter_congr names]
  decide +kernel

/-- **The list that the scorers of this run got is the list of the case**, and the query is its query. -/
theorem arrives {t : History Float} {q₂ : AttachProof.Query Float} {kept : List (Val Float)} (a : Arrives (on c) (live c) (fetches c) (query c) (part c) c.query [] t q₂ kept) :
    q₂ = c.query ∧ kept = c.posts.map Whole.enc := by
  obtain ⟨no1, no2, no3, no4, one⟩ := only_source c
  obtain ⟨q₁, rs, hydrated, dropped, ⟨_, -, e1⟩, ⟨_, -, e2⟩, s, ⟨_, lost, -, e3⟩, f⟩ := a
  rw [no1] at e1; rw [no2] at e2
  have e1 : q₁ = c.query := e1
  have e2 : q₂ = q₁ := e2
  refine ⟨e2.trans e1, ?_⟩
  rw [no3] at f
  have f := f.pure
  have s := s.pure
  have fetched : rs.flatMap (·.getD []) = c.posts.map Whole.enc := by
    have o := one q₂
    generalize phoenix.sources.filter (on c · q₂) = ss at o s
    match ss, o with
    | [k], _ => rw [s]; simp
  rw [fetched] at e3
  have e3 : hydrated = c.posts.map Whole.enc := by
    rw [e3]; unfold Delivery.runHydrators
    rw [List.filter_eq_nil_iff.mpr fun x m => ?_]
    · rfl
    · obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp m
      have g : ∀ k ∈ phoenix.hydrators, on c k q₂ = false := no4 q₂
      have lt' : i < phoenix.hydrators.length := by simpa [RunnerProof.disable] using lt
      have o := g _ (List.getElem_mem lt')
      intro x
      simp only [RunnerProof.disable, List.getElem_mapIdx, List.getElem_map] at x
      have x : (on c phoenix.hydrators[i] q₂ && !lost i) = true := x
      rw [o] at x; cases x
  exact (congrArg Prod.fst f).trans e3
end

/-- **The kernel runs the parsed `execute_stages`** with the published lists of components and the five parsed scorers. The repost 9 is first in the
response, as in `journey_run` and `everyone_run`, and 3 as in `unpicked_run`. -/
theorem through_run : through journey = some [9, 3, 2] ∧ through everyone = some [9, 3, 2] ∧ through unpicked = some [3, 2, 9] := by decide +kernel
end FiveProof.Examples
