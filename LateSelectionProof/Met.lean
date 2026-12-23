import LateSelectionProof.Examples
import TopKSelection

/-! The assumptions of `in_request` hold for the made-up requests, and the kernel runs them through the whole parsed pipeline. -/
namespace LateSelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History queryFields wanted Fits)
open WiringProof (Built phoenix Conditioned)
open HydrationProof.Fields HydrationProof.Published

/-! ## The components -/

section
variable (c : Case)

/-- One source, the visibility hydrator, the selector and the late filters with their parsed `enable` are on. The five scorers ask their parsed `enable`. -/
def on (k : Built) (q : AttachProof.Query Float) : Bool := match c.outer.part ⟨false, false⟩ k.type with
  | some (v, s) => (match s.enable [v, q.enc] {} with | .ok (.bool b) _ => b | _ => false)
  | none => match lateFilter c.outer.fm c.picker k.type with
    | some f => (match f.on [.val me, .val q.enc] [] with | .ok (.bool b) _ => b | _ => false)
    | none => k.type = "ThunderSource" || k.type = "TopKScoreSelector" || k.type = "VFCandidateHydrator"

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

def live : Components Float := c.outer.live ⟨false, false⟩ (fun _ => {}) (lateLeaves c.outer.fm c.picker (fun _ => meters) (others c))
def fetches : StageProof.Fetches (AttachProof.Query Float) V Built where
  sources := pure []
  sourceOn k q := pure (on c k q)
  join vs := pure (vs.map fun _ => some (c.rows.map fun r => r.whole.enc))
def query (_ : History Float) (k : Built) : HydrationProof.QueryComp (AttachProof.Query Float) := { enable := on c k, hydrate := fun q => some (.ok q), update := fun q _ => q }

/-- `VFCandidateHydrator::update` with what the service said about the post: the three assignments of its text. -/
def Case.verdict (c : Case) (v : V) : V := match c.rows.find? (·.id = idOf v), v with
  | some r, .struct n fs => .struct n (overlay (r.found.take 2) fs)
  | _, v => v
def part (_ : History Float) (k : Built) : Hydration.Part (AttachProof.Query Float) V :=
  .one { enable := on c k, hydrate := fun _ cs => some (cs.map .ok), update := fun v _ => if k.type = "VFCandidateHydrator" then c.verdict v else v }
abbrev crew := phoenix.crew (query c) (part c) (fun _ => { unstable := RunnerComposition.sortKeys }) fun _ => false

theorem conditioned : Conditioned (on c) (live c) (fetches c) (query c) (part c) where
  filterOn k q := by
    intro h b t e
    unfold live at e
    rw [live_filterOn] at e
    cases p : lateFilter c.outer.fm c.picker k.type with
    | none =>
      simp only [lateLeaves, p] at e
      injection e with e; exact e.symm
    | some f =>
      rw [late_filterOn _ _ p] at e
      have no : c.outer.part ⟨false, false⟩ k.type = none := by
        unfold lateFilter at p
        unfold Outer.part
        split at p <;> simp_all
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

/-- The parsed `execute_stages` on the request of the case. -/
def ran_ := StageProof.run (RunnerProof.composed (phoenix.leaves (fun _ _ => true) (live c)) (phoenix.fetches (fetches c)) (crew c)) StageProof.Src.executeStages [.self, .query c.query] []
/-- The posts that the pipeline's result has, and those that its filters removed. -/
def through : Option (List Nat × List Nat) := match ran_ c with
  | .ok (.struct _ fs, _) _ => match assoc "selected_candidates" fs, assoc "filtered_candidates" fs with
    | some (.cands a), some (.cands b) => some (a.map idOf, b.map idOf)
    | _, _ => none
  | _ => none
end

/-! ## The assumptions -/

section
variable (c : Case)

theorem overlay_other {x : String} {new : List (String × V)} (h : ∀ p ∈ new, p.1 ≠ x) (fs : List (String × V)) : assoc x (overlay new fs) = assoc x fs := by
  have miss : assoc x new = none := by
    induction new with
    | nil => rfl
    | cons p new ih =>
      obtain ⟨n, v⟩ := p
      simp only [assoc]
      rw [ite_eq_right (h (n, v) (by simp)), ih fun q m => h q (by simp [m])]
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨n, v⟩ := p
    simp only [overlay, assoc]
    by_cases e : n = x
    · rw [ite_eq_left e, ite_eq_left e, e, miss]; rfl
    · rw [ite_eq_right e, ite_eq_right e, ih]
/-- `VFCandidateHydrator::update` may leave any values in these three fields. -/
theorem vf_may {r r' : Rec (Option V)} (h : ∀ x, x ∉ ["visibility_action", "visibility_reason", "drop_ancillary_posts"] → r' x = r x) : UpdateMay vfUpdate r r' := by
  have u : UpdateMay vfUpdate r (fun x => if x = "drop_ancillary_posts" then r' "drop_ancillary_posts" else if x = "visibility_reason" then r' "visibility_reason" else
      if x = "visibility_action" then r' "visibility_action" else r x) :=
    .blk (.seq (.semi (.set ..)) (.seq (.semi (.set ..)) (.seq (.semi (.set ..)) (.stop _ _))))
  have e : (fun x => if x = "drop_ancillary_posts" then r' "drop_ancillary_posts" else if x = "visibility_reason" then r' "visibility_reason" else
      if x = "visibility_action" then r' "visibility_action" else r x) = r' := by
    funext x
    split
    · rename_i e; rw [e]
    · split
      · rename_i e; rw [e]
      · split
        · rename_i e; rw [e]
        · rename_i a b c; exact (h x (by simp [a, b, c])).symm
  rwa [e] at u

/-- The visibility hydrator writes what its text may write, and all other late hydrators are off. -/
theorem published (h : History Float) (q : AttachProof.Query Float) : Published (on c · q) (part c h) := by
  intro k m o
  have off : (phoenix.post.all fun k => k.type = "VFCandidateHydrator" || (k.type != "ThunderSource" && k.type != "TopKScoreSelector" &&
      !["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"].contains k.type &&
      !["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"].contains k.type)) = true := by decide +kernel
  have key := List.all_eq_true.mp off k m
  by_cases e : k.type = "VFCandidateHydrator"
  · refine ⟨vfUpdate, ?_, ?_⟩
    · rw [e]; simp [lateWriters, writesOf, part]
    · intro v x
      simp only [e, ite_true]
      refine vf_may fun x no => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      unfold Case.verdict
      split
      · exact overlay_other (by simp [Row.found, Ne.symm no.1, Ne.symm no.2.2]) _
      · rfl
  · exfalso
    simp [e] at key
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := key
    have n1 : c.outer.part ⟨false, false⟩ k.type = none := by unfold Outer.part; split <;> simp_all
    have n2 : lateFilter c.outer.fm c.picker k.type = none := by unfold lateFilter; split <;> simp_all
    simp [on, n1, n2, k1, k2, e] at o

def dials : AttachProof.Dials Float := ⟨0, false, false, true, [], 0, .str "Experiment3Fou", c.carousel, 1, 0⟩
def later : FiveProof.Later Float := ⟨false, 0.2, 64, false, false, false, false, false, c.extras⟩
def switches : ColdProof.Switches Float := { ColdStartSelection.published c.outer.A.core.cold.fm with enabled := false }
def knobs : OutcomeProof.Knobs Float := ⟨false, false, false, 0, 0.2, .str "Experiment1", .str ""⟩

theorem fits (n : c.rows.length < 999) (x : c.extras < 2 ^ 32) : Fits c.outer c.query (dials c) (later c) c.seen (fun _ => 0) (c.rows.map Row.whole).length where
  reads := by constructor <;> rfl
  later := by constructor <;> rfl
  seen := rfl
  float := SelectorOrder.f64_laws _
  total := TopKSelection.total64 _
  stable := plain_stable
  unstable := PageProof.kernel_contracts.2.1
  nth := PageProof.kernel_contracts.2.2
  blank := rfl
  fuel := by rw [List.length_map]; exact n
  size := by rw [List.length_map]; omega
  count m h := TopKSelection.count64 _ (by simp only [later] at h; omega)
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

theorem asks (n : c.position < 2 ^ 32) : Asks (queryFields c.query) c.query.req.base.params (wanted c.query (dials c) (later c) c.seen) c.noVideos c.tuning none where
  wants := FiveProof.wants (k := dials c) (l := later c) (by constructor <;> rfl) (by constructor <;> rfl) rfl
  noVideos := rfl
  cell := rfl
  takeFromFeed := rfl
  position := rfl
  highRisk := rfl
  mediumRisk := rfl
  authorDedupe := rfl
  levels := rfl
  embeddingDedupe := rfl
  threshold := rfl
  small := ⟨n, show 3 < 2 ^ 32 by decide⟩
theorem picks : Picks c.picker (queryFields c.query) c.tuning fun ps _ => ps.filter fun p => c.picks.contains p.id where
  value := rfl
  select a b s := by
    show Res.ok (Val.list ((a.map Late.enc).filter _)) s = _
    rw [List.filter_map]
    congr 3
    refine List.filter_congr fun p _ => ?_
    have e : idOf p.enc = p.id := by
      unfold idOf
      rw [Late.field, late_id]
      exact Int.toNat_natCast _
    simp only [Function.comp_apply, e]

end

/-! ## Whole requests -/

/-- **The parsed `execute_stages` runs all of it on one request**: the source, the visibility hydrator, the selection, the filters and the cut. The visibility filter drops
1 of `reply`. In `silent` the post without a score takes the place of the one with a negative score. -/
theorem small_requests : through silent = some ([2, 3], [1]) ∧ through reply = some ([2], [1]) ∧ through (shadow true) = some ([3], [1, 2]) ∧
    through (shadow false) = some ([1, 3], []) := by decide +kernel
end LateSelectionProof.Examples
