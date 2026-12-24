import ActivePhoenixProof.Met
import PhoenixWitnessProof.Behind

/-!
The full side for the requests of `ActivePhoenixProof`.

`ActivePhoenixProof.Examples.on` says that every early filter is on. That is a list that is written down there, and it cannot be the one of a live Phoenix (`Clash.lean`). Here the early filters are on when
their parsed `enable` says so for a request without cached posts, as on the live side. The five scorers and the five late filters ask their parsed `enable` on the full query, as before. The posts, the
predictions, the rows of the ranker, the value model, the verdicts and the answers of the 19 partition filters are those of `ActivePhoenixProof.Examples`.

Of the hydrators only the one for visibility is on. `Published` asks each one that is on for the exact writes of its text, and the others have none here.
-/
namespace PhoenixWitnessProof
open Bridge SelectorProof
open FiveProof (Components History)
open WiringProof (Built phoenix Conditioned)
open EarlySelectionProof (earlyFilter earlyLeaves dropName oonName retweetName)
open PartitionFilterProof (partitionLeaves withRun partitionRun readOf)
open LateSelectionProof (Published lateFilter lateWriters)
open LateSelectionProof.Examples (V meters)
open PhoenixSelectionProof (lateNames late_name stack stack_late late_on_none early_on_none partition_on base early_run_none partition_run_none late_run_none)
open ActivePhoenixProof.Examples (Case Row world passing others scorerNames no_part no_late)
open PhoenixToFeedProof (Full)

/-! ## Which components are on -/

/-- The filters and sources whose parsed `enable` says yes, the selector and the hydrator for visibility. -/
def listed : List String := ((phoenix.filters ++ phoenix.sources).filter isOn).map (·.type) ++ ["TopKScoreSelector", "VFCandidateHydrator"]
/-- Everything that can be on. -/
def known : List String := scorerNames ++ (lateNames ++ listed)

section
variable (c : Case)

/-- **The five scorers and the five late filters ask their parsed `enable`** on the query of the request. Of the others those in `listed` are on. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => match lateFilter c.outer.fm c.late.picker k.type with
    | some f => (match f.on [.val me, .val q.enc] [] with | .ok (.bool b) _ => b | _ => false)
    | none => listed.contains k.type

/-- Everything that is neither a scorer, a filter nor the selector. -/
def rest : Components Float := { others c with
  filterOn := fun k q => pure (on c k q)
  scorerOn := fun k q => pure (on c k q)
  selectorOn := fun k q => pure (on c k q) }

/-- The values of the posts of the case. -/
def rowsV : List V := (c.rows.map Row.whole).map FiveProof.Whole.enc

/-- The answer of one source. `PopularPostsSource` has all the posts, as on the live side. -/
def reply : StageProof.Val (AttachProof.Query Float) V Built → Option (List V)
  | .fut (.comp .source k) _ _ => some (if k.type = "PopularPostsSource" then rowsV c else [])
  | _ => none

def sources : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map (reply c))

def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => if k.type = "VFCandidateHydrator" then c.late.verdict v else v }

/-- **The full side**, with X's texts for the five scorers, the selector and the 27 filters. -/
def whole : FullSide where
  X := c.outer
  b := ⟨false, false⟩
  past := fun _ => {}
  wrap := passing
  inner := passing
  w := world
  P := c.late.picker
  meters := fun _ => meters
  L := rest c
  on := on c
  G := sources c
  query := query c
  part := part c
  sched := fun _ => { unstable := RunnerComposition.sortKeys }
  dropped := fun _ => false
  flag := fun _ _ => true
  q₀ := c.query
  h₀ := []

/-! ## `Full.Sound` -/

theorem on_is {c : Case} {k : Built} (a : k.type ∉ scorerNames) (b : k.type ∉ lateNames) (q : AttachProof.Query Float) : on c k q = listed.contains k.type := by
  unfold on
  rw [no_part c.outer a]
  dsimp only
  rw [no_late c.outer.fm c.late.picker b]

theorem on_off {c : Case} {k : Built} (n : (!known.contains k.type) = true) (q : AttachProof.Query Float) : on c k q = false := by
  have out : k.type ∉ known := by simpa using n
  rw [on_is (fun s => out (List.mem_append_left _ s)) (fun l => out (List.mem_append_right _ (List.mem_append_left _ l))) q]
  have quiet : k.type ∉ listed := fun m => out (List.mem_append_right _ (List.mem_append_right _ m))
  simpa using quiet

theorem off {ks : List Built} (h : (ks.all fun k => !known.contains k.type) = true) (q : AttachProof.Query Float) : ∀ k ∈ ks, on c k q = false :=
  fun k m => on_off (List.all_eq_true.mp h k m) q
theorem empty {ks : List Built} (h : (ks.all fun k => !known.contains k.type) = true) (q : AttachProof.Query Float) : ks.filter (on c · q) = [] :=
  List.filter_eq_nil_iff.mpr fun k m => by simp [off c h q k m]

theorem full_selector (q : AttachProof.Query Float) : on c phoenix.selector q = true := by
  rw [on_is (by decide +kernel) (by decide +kernel) q]
  decide +kernel

/-- The three filters that `earlyLeaves` answers for. -/
def three : List String := [dropName, oonName, retweetName]
theorem three_on : ∀ t ∈ three, t ∉ scorerNames ∧ t ∉ lateNames ∧ listed.contains t = true := by decide +kernel

theorem early_three {fm : FloatModel Float} {t : String} {f : EarlySelectionProof.Parsed Float} (h : earlyFilter fm t = some f) : f.on = EarlySelectionProof.alwaysFn fm ∧ t ∈ three := by
  unfold earlyFilter at h
  split at h
  · rename_i e; cases h; exact ⟨rfl, by simp [three, e]⟩
  · split at h
    · rename_i e; cases h; exact ⟨rfl, by simp [three, e]⟩
    · split at h
      · rename_i e; cases h; exact ⟨rfl, by simp [three, e]⟩
      · cases h

/-- **Each condition of the full side is what its component says.** As `ActivePhoenixProof.Examples.conditioned`, for the conditions here. -/
theorem conditioned : Conditioned (on c) (whole c).parts (sources c) (query c) (part c) where
  filterOn k q := by
    intro h b t e
    have e : (stack c.outer.fm passing passing world c.late.picker (fun _ => meters) (rest c)).filterOn k q h = .ok b t := e
    rw [stack_late] at e
    cases p : lateFilter c.outer.fm c.late.picker k.type with
    | some f =>
      rw [LateSelectionProof.late_filterOn _ _ p] at e
      have no : c.outer.part ⟨false, false⟩ k.type = none := no_part c.outer fun s => (ActivePhoenixProof.Examples.scorers_apart _ s).1 (late_name p)
      unfold on
      rw [no]
      dsimp only
      rw [p]
      dsimp only
      generalize f.on [.val me, .val q.enc] [] = r at e
      cases r with
      | ok w s => cases w with
        | bool b' => cases e; rfl
        | _ => cases e
      | _ => cases e
    | none =>
      rw [late_on_none p] at e
      unfold base at e
      cases p' : earlyFilter c.outer.fm k.type with
      | some f =>
        obtain ⟨a, m⟩ := early_three p'
        simp only [earlyLeaves, p'] at e
        have run : f.on [.val me, .val q.enc] [] = .ok (.bool true) [] := by
          rw [a]; exact EarlySelectionProof.always_run c.outer.fm (FiveProof.queryFields q) []
        rw [run] at e
        have e := (EarlySelectionProof.answer_ok (v := (.bool true : V)) (a := true) (read := FiveProof.boolOf) rfl [] h).symm.trans e
        injection e with e _
        obtain ⟨s, l, yes⟩ := three_on _ m
        exact e.symm.trans ((on_is s l q).trans yes).symm
      | none =>
        rw [early_on_none p', partition_on] at e
        have e : (StageProof.Out.ok (on c k q) [] : StageProof.Out (AttachProof.Query Float) V Built Bool) = .ok b t := e
        injection e with e _
        exact e.symm
  scorerOn k q := by
    intro h b t e
    have e : (c.outer.live ⟨false, false⟩ (fun _ => {}) (stack c.outer.fm passing passing world c.late.picker (fun _ => meters) (rest c))).scorerOn k q h = .ok b t := e
    simp only [FiveProof.Outer.live] at e
    cases p : c.outer.part ⟨false, false⟩ k.type with
    | none =>
      rw [p] at e
      have e : (StageProof.Out.ok (on c k q) [] : StageProof.Out (AttachProof.Query Float) V Built Bool) = .ok b t := e
      injection e with e _
      exact e.symm
    | some x =>
      obtain ⟨v, s⟩ := x
      rw [p] at e
      obtain ⟨w, _, a, c⟩ := FiveProof.ran_ok e
      unfold on
      rw [p]
      simp only [a]
      cases w <;> cases c
      rfl
  selectorOn _ _ := .pure _
  sourceOn _ _ := .pure _
  queryOn _ _ := rfl
  partOn _ _ := rfl

/-- The visibility hydrator writes what its text may write, and the other late hydrators are off. -/
theorem published (h : History Float) (q : AttachProof.Query Float) : Published (on c · q) (part c h) := by
  intro k m o
  have o : on c k q = true := o
  have others_off : (phoenix.post.all fun k => decide (k.type = "VFCandidateHydrator") || !known.contains k.type) = true := by decide +kernel
  have which := List.all_eq_true.mp others_off k m
  rw [Bool.or_eq_true, decide_eq_true_eq] at which
  rcases which with e | n
  · have there : LateSelectionProof.Examples.on c.late k q = true := by
      rw [LateSelectionProof.Examples.on_plain c.late (by rw [e]; decide +kernel) q]
      simp [e]
    obtain ⟨f, i, d⟩ := LateSelectionProof.Examples.published c.late h q k m there
    have i : (k.type, f, HydrationProof.Fields.updateWrites f) ∈ lateWriters := i
    exact ⟨f, i, fun v x => d v x⟩
  · rw [on_off n q] at o
    cases o

theorem whole_sound : (whole c).Sound where
  on := conditioned c
  selects := full_selector c
  sorts := fun _ => RunnerComposition.sortKeys_sorts
  texts := published c

/-! ## The hydrators -/

theorem query_calm (ks : List Built) (h : History Float) (q : AttachProof.Query Float) : RunnerProof.answered (ks.map (query c h)) q = true := RunnerComposition.answered_calm (fun _ m _ _ => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp m
  rfl) q

theorem query_stays (ks : List Built) (h : History Float) (q : AttachProof.Query Float) : RunnerProof.asked (ks.map (query c h)) q = q := by
  show (((ks.map (query c h)).map HydrationProof.QueryComp.toDelivery).filter (·.enable q)).foldl _ q = q
  have same : ∀ d ∈ ((ks.map (query c h)).map HydrationProof.QueryComp.toDelivery).filter (·.enable q), ∀ a b, d.update a b = a := by
    intro d m a b
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp mx
    rfl
  generalize ((ks.map (query c h)).map HydrationProof.QueryComp.toDelivery).filter (·.enable q) = ds at same ⊢
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons]
    have one : (match d.run q with | some r => d.update q r | none => q) = q := by
      split
      · exact same d (List.mem_cons_self ..) _ _
      · rfl
    refine Eq.trans ?_ (ih fun d m => same d (List.mem_cons_of_mem _ m))
    exact congrArg (List.foldl _ · ds) one

/-! ## No call looks back -/

section
variable {α : Type}
theorem early_answer (r : Res Float V) (read : V → Option α) : Steady (EarlySelectionProof.answer r read : FiveProof.Run Float α) := by
  intro h
  cases r with
  | ok v s =>
    cases e : read v with
    | some a => exact (EarlySelectionProof.answer_ok e s h).trans (EarlySelectionProof.answer_ok e s []).symm
    | none => simp only [EarlySelectionProof.answer, e]
  | _ => rfl

theorem late_answer (r : Res Float V) (read : V → Option α) : Steady (LateSelectionProof.answer r read : FiveProof.Run Float α) := by
  intro h
  cases r with
  | ok v s =>
    cases e : read v with
    | some a => exact (LateSelectionProof.answer_ok e s h).trans (LateSelectionProof.answer_ok e s []).symm
    | none => simp only [LateSelectionProof.answer, e]
  | _ => rfl
end

theorem steady_filterRun (k : Built) (q : AttachProof.Query Float) (cs : List V) (stage : String) : Steady ((whole c).parts.filterRun k q cs stage) := by
  show Steady ((earlyLeaves c.outer.fm passing (partitionLeaves passing world (LateSelectionProof.lateLeaves c.outer.fm c.late.picker (fun _ => meters) (rest c)))).filterRun k q cs stage)
  cases e : earlyFilter c.outer.fm k.type with
  | some f =>
    intro h
    simp only [earlyLeaves, e]
    exact early_answer (f.filter [.val me, .val q.enc, .val (.list cs)] []) EarlySelectionProof.pairOf h
  | none =>
    rw [early_run_none e]
    cases r : readOf k.type with
    | some x =>
      intro h
      simp only [partitionLeaves, withRun, partitionRun, r]
      rfl
    | none =>
      rw [partition_run_none r]
      cases l : lateFilter c.outer.fm c.late.picker k.type with
      | some f =>
        intro h
        rw [LateSelectionProof.late_filterRun _ _ l, LateSelectionProof.late_filterRun _ _ l]
        exact late_answer _ _ h
      | none =>
        rw [late_run_none l]
        exact fun _ => rfl

theorem steady_filterOn (k : Built) (q : AttachProof.Query Float) : Steady ((whole c).parts.filterOn k q) := by
  show Steady ((earlyLeaves c.outer.fm passing (partitionLeaves passing world (LateSelectionProof.lateLeaves c.outer.fm c.late.picker (fun _ => meters) (rest c)))).filterOn k q)
  cases e : earlyFilter c.outer.fm k.type with
  | some f =>
    simp only [earlyLeaves, e]
    exact early_answer _ _
  | none =>
    rw [early_on_none e, partition_on]
    cases l : lateFilter c.outer.fm c.late.picker k.type with
    | some f =>
      rw [LateSelectionProof.late_filterOn _ _ l]
      exact late_answer _ _
    | none =>
      rw [late_on_none l]
      exact fun _ => rfl

section
variable {X : FiveProof.Outer Float} {b : OutcomeProof.Built} {L : Components Float} {k : Built}

theorem steady_scorerOn {q : AttachProof.Query Float} (l : Steady (L.scorerOn k q)) : Steady ((X.live b (fun _ => {}) L).scorerOn k q) := by
  intro h
  simp only [FiveProof.Outer.live]
  cases X.part b k.type with
  | none => exact l h
  | some x => obtain ⟨v, s⟩ := x; rfl

theorem steady_scorerRun {q : AttachProof.Query Float} {cs : List V} (l : Steady (L.scorerRun k q cs)) : Steady ((X.live b (fun _ => {}) L).scorerRun k q cs) := by
  intro h
  simp only [FiveProof.Outer.live]
  cases X.part b k.type with
  | none => exact l h
  | some x => obtain ⟨v, s⟩ := x; rfl

theorem steady_scorerApply {cs : List V} {rs : List (Option V)} (l : Steady (L.scorerApply k cs rs)) : Steady ((X.live b (fun _ => {}) L).scorerApply k cs rs) := by
  intro h
  simp only [FiveProof.Outer.live]
  cases X.part b k.type with
  | none => exact l h
  | some x => obtain ⟨v, s⟩ := x; rfl

theorem steady_selectorRun {q : AttachProof.Query Float} {cs : List V} (l : Steady (L.selectorRun k q cs)) : Steady ((X.live b (fun _ => {}) L).selectorRun k q cs) := by
  intro h
  simp only [FiveProof.Outer.live]
  split
  · rfl
  · exact l h
end

/-- What `Outer.live` has under the scorers and the selector: the 27 filters, and `rest`. -/
abbrev under : Components Float := stack c.outer.fm passing passing world c.late.picker (fun _ => meters) (rest c)

theorem whole_scorerOn (k : Built) (q : AttachProof.Query Float) : Steady ((whole c).parts.scorerOn k q) :=
  steady_scorerOn (X := c.outer) (b := ⟨false, false⟩) (L := under c) (k := k) (q := q) fun _ => rfl
theorem whole_scorerRun (k : Built) (q : AttachProof.Query Float) (cs : List V) : Steady ((whole c).parts.scorerRun k q cs) :=
  steady_scorerRun (X := c.outer) (b := ⟨false, false⟩) (L := under c) (k := k) (q := q) (cs := cs) fun _ => rfl
theorem whole_scorerApply (k : Built) (cs : List V) (rs : List (Option V)) : Steady ((whole c).parts.scorerApply k cs rs) :=
  steady_scorerApply (X := c.outer) (b := ⟨false, false⟩) (L := under c) (k := k) (cs := cs) (rs := rs) fun _ => rfl
theorem whole_selectorRun (k : Built) (q : AttachProof.Query Float) (cs : List V) : Steady ((whole c).parts.selectorRun k q cs) :=
  steady_selectorRun (X := c.outer) (b := ⟨false, false⟩) (L := under c) (k := k) (q := q) (cs := cs) fun _ => rfl

theorem returns_known {Q C : Type} {a b : Bool} (e : a = b) : StageRunner.Returns (Pure.pure a : StageProof.M Q C Built Bool) b := by
  subst e
  exact .pure _

/-! ## It can be replayed -/

/-- Each filter, scorer and source is on for the full query exactly when it is on for a live request without cached posts. -/
def agreeing : Bool :=
  (phoenix.sources.all fun k => decide (on c k c.query = isOn k)) &&
  ((phoenix.filters ++ phoenix.postFilters).all fun k => decide (valueOf ((whole c).parts.filterOn k c.query) = some (isOn k))) &&
  phoenix.scorers.all fun k => decide (valueOf ((whole c).parts.scorerOn k c.query) = some (isOn k))

/-- **What is left to check for a case are two computations.** They call the parsed texts on its posts. -/
theorem whole_replays {p : Script} (s : agreeing c = true) (w : walk (whole c) p = true) : Replays (whole c) p := by
  obtain ⟨s, scorers⟩ := (Bool.and_eq_true _ _).mp s
  obtain ⟨sources, filters⟩ := (Bool.and_eq_true _ _).mp s
  exact {
    sound := whole_sound c
    first := fun h => ⟨[], WiringProof.ends_ok (h := h) rfl (query_calm c phoenix.query h _) (query_stays c phoenix.query h _)⟩
    second := fun h => ⟨[], WiringProof.ends_ok (h := h) rfl (query_calm c phoenix.dependent h _) (query_stays c phoenix.dependent h _)⟩
    sourceOn := fun k m => returns_known (of_decide_eq_true (List.all_eq_true.mp sources k m))
    filterOn := fun k m => (steady_filterOn c k _).returns (of_decide_eq_true (List.all_eq_true.mp filters k m))
    scorerOn := fun k m => (whole_scorerOn c k _).returns (of_decide_eq_true (List.all_eq_true.mp scorers k m))
    selectorOn := returns_known (full_selector c c.query)
    join := fun _ _ => rfl
    hydrate := fun _ _ => rfl
    hydratePost := fun _ _ => rfl
    filterRun := fun k cs stage => steady_filterRun c k _ cs stage
    scorerRun := fun k cs => whole_scorerRun c k _ cs
    scorerApply := whole_scorerApply c
    selectorRun := fun cs => whole_selectorRun c phoenix.selector _ cs
    telemetry := fun _ => .pure _
    spawn := fun _ => .pure _
    walks := w }
end
end PhoenixWitnessProof
