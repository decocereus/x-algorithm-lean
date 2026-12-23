import PhoenixSelectionProof.Cases

/-! Every condition of `in_request` holds for the made-up requests, so its conclusion does, if the run finishes. -/
namespace PhoenixSelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History Fits Selected queryFields wanted chosen rivals)
open WiringProof (Built phoenix Conditioned)
open EarlySelectionProof (earlyFilter Settled Typed Replies dropName oonName retweetName)
open LateSelectionProof (Late Rules Asks Picks Published lateFilter lateWriters)
open LateSelectionProof.Examples (V idOf blank meters Readable no_part no_late readable_verdict updateAll_all encode selected_from plain_stable)

/-! ## Which components are on -/

def scorerNames : List String := ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]
/-- Everything that can be on in these requests. -/
def known : List String := scorerNames ++ (lateNames ++ running)
theorem scorers_apart : ∀ t ∈ scorerNames, t ∉ lateNames ∧ t ∉ earlyNames := by decide +kernel

section
variable (c : Case)

theorem on_is {k : Built} (a : k.type ∉ scorerNames) (b : k.type ∉ lateNames) (q : AttachProof.Query Float) : on c k q = running.contains k.type := by
  unfold on
  rw [no_part c.late a]
  dsimp only
  rw [no_late c.late b]
theorem on_early {k : Built} (m : k.type ∈ earlyNames) (q : AttachProof.Query Float) : on c k q = true :=
  (on_is c (fun s => (scorers_apart _ s).2 m) (fun l => names_apart.2 _ l m) q).trans (List.contains_iff_mem.mpr (List.mem_append_left _ m))
theorem on_off {k : Built} (n : (!known.contains k.type) = true) (q : AttachProof.Query Float) : on c k q = false := by
  have out : k.type ∉ known := by simpa using n
  rw [on_is c (fun s => out (List.mem_append_left _ s)) (fun l => out (List.mem_append_right _ (List.mem_append_left _ l))) q]
  have quiet : k.type ∉ running := fun m => out (List.mem_append_right _ (List.mem_append_right _ m))
  simpa using quiet

theorem off {ks : List Built} (h : (ks.all fun k => !known.contains k.type) = true) (q : AttachProof.Query Float) : ∀ k ∈ ks, on c k q = false :=
  fun k m => on_off c (List.all_eq_true.mp h k m) q
theorem empty {ks : List Built} (h : (ks.all fun k => !known.contains k.type) = true) (q : AttachProof.Query Float) : ks.filter (on c · q) = [] :=
  List.filter_eq_nil_iff.mpr fun k m => by simp [off c h q k m]

theorem selector_on (q : AttachProof.Query Float) : on c phoenix.selector q = true := by
  rw [on_is c (by decide +kernel) (by decide +kernel) q]
  decide +kernel
theorem one_source (q : AttachProof.Query Float) : (phoenix.sources.filter (on c · q)).length = 1 := by
  have apart : ∀ k ∈ phoenix.sources, k.type ∉ scorerNames ∧ k.type ∉ lateNames := by decide +kernel
  rw [List.filter_congr fun k m => on_is c (apart k m).1 (apart k m).2 q]
  decide +kernel

/-! ## The answers of the filters to `enable` -/

theorem early_known {fm : FloatModel Float} {t : String} {f : EarlySelectionProof.Parsed Float} (h : earlyFilter fm t = some f) :
    f.on = EarlySelectionProof.alwaysFn fm ∧ t ∈ earlyNames := by
  have three : dropName ∈ earlyNames ∧ oonName ∈ earlyNames ∧ retweetName ∈ earlyNames := by decide +kernel
  unfold earlyFilter at h
  split at h
  · rename_i e; cases h; exact ⟨rfl, by rw [e]; exact three.1⟩
  · split at h
    · rename_i e; cases h; exact ⟨rfl, by rw [e]; exact three.2.1⟩
    · split at h
      · rename_i e; cases h; exact ⟨rfl, by rw [e]; exact three.2.2⟩
      · cases h

theorem conditioned : Conditioned (on c) (live c) (fetches c) (query c) (part c) where
  filterOn k q := by
    intro h b t e
    unfold live at e
    rw [LateSelectionProof.live_filterOn, stack_late] at e
    cases p : lateFilter c.outer.fm c.late.picker k.type with
    | some f =>
      rw [LateSelectionProof.late_filterOn _ _ p] at e
      have no : c.outer.part ⟨false, false⟩ k.type = none := no_part c.late fun s => (scorers_apart _ s).1 (late_name p)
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
        obtain ⟨a, m⟩ := early_known p'
        simp only [EarlySelectionProof.earlyLeaves, p'] at e
        have run : f.on [.val me, .val q.enc] [] = .ok (.bool true) [] := by
          rw [a]; exact EarlySelectionProof.always_run c.outer.fm (queryFields q) []
        rw [run] at e
        have e := (EarlySelectionProof.answer_ok (v := (.bool true : V)) (a := true) (read := FiveProof.boolOf) rfl [] h).symm.trans e
        injection e with e _
        exact e.symm.trans (on_early c m q).symm
      | none =>
        rw [early_on_none p', partition_on] at e
        have e : (StageProof.Out.ok (on c k q) [] : StageProof.Out (AttachProof.Query Float) V Built Bool) = .ok b t := e
        injection e with e _
        exact e.symm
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

/-! ## The late hydrators -/

/-- The visibility hydrator writes what its text may write, as `LateSelectionProof.Examples.published` says, and the other eleven are off. -/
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
  · rw [on_off c n q] at o
    cases o

/-! ## The posts and the switches -/

def dials : AttachProof.Dials Float := LateSelectionProof.Examples.dials c.late
def later : FiveProof.Later Float := LateSelectionProof.Examples.later c.late
def switches : ColdProof.Switches Float := LateSelectionProof.Examples.switches c.late
abbrev knobs : OutcomeProof.Knobs Float := LateSelectionProof.Examples.knobs

theorem fits (n : c.rows.length < 999) : Fits c.outer c.query (dials c) (later c) [] (fun _ => 0) (c.rows.map Row.whole).length where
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
  count m h := by
    have h : m ≤ 50 + 30 := h
    exact TopKSelection.count64 _ (by omega)
  carousel := ⟨rfl, fun _ _ => rfl⟩

theorem ranks : AttachProof.RankSetting c.outer.A c.query ((c.rows.map Row.whole).map Whole.full) (switches c) knobs where
  laws := (ColdStartSelection.calm64 _ _).laws
  cold := by constructor <;> first | rfl | simp [ColdStartSelection.published, switches, LateSelectionProof.Examples.switches]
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
theorem Row.typed (r : Row) : r.kind.In r.rest := by constructor <;> rfl
theorem typed : ∀ w ∈ c.rows.map Row.whole, Typed w := by
  intro w m
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp m
  exact ⟨r.kind, r.typed⟩
theorem replies : Replies c.query.req.base.params false false := ⟨rfl, rfl⟩

theorem asks : Asks (queryFields c.query) c.query.req.base.params (wanted c.query (dials c) (later c) []) false c.late.tuning none where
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
  small := ⟨show 6 < 2 ^ 32 by decide, show 3 < 2 ^ 32 by decide⟩

theorem id_enc (p : Late Float) : idOf p.enc = p.id := by
  unfold idOf
  rw [LateSelectionProof.Late.field, LateSelectionProof.late_id]
  exact Int.toNat_natCast _
/-- `select_videos` of these requests picks no post, and with the carousel off it is not asked. -/
abbrev noPick : List (Late Float) → List (Late Float) → List (Late Float) := fun ps _ => ps.filter fun p => c.late.picks.contains p.id
theorem picks : Picks c.late.picker (queryFields c.query) c.late.tuning fun ps _ => ps.filter fun p => c.late.picks.contains p.id where
  value := rfl
  select a b s := by
    show Res.ok (Val.list ((a.map Late.enc).filter _)) s = _
    rw [List.filter_map]
    congr 3
    refine List.filter_congr fun p _ => ?_
    simp only [Function.comp_apply, id_enc]

/-! ## What arrives -/

/-- **What the hydrators left is the list of the case**, and the query is its query. -/
theorem hydrated_is {t : History Float} {q₂ : AttachProof.Query Float} {hydrated : List V}
    (a : EarlySelectionProof.Hydrated (on c) (fetches c) (query c) (part c) c.query [] t q₂ hydrated) : q₂ = c.query ∧ hydrated = (c.rows.map Row.whole).map Whole.enc := by
  obtain ⟨q₁, rs, ⟨_, -, e1⟩, ⟨_, -, e2⟩, s, ⟨_, lost, -, e3⟩⟩ := a
  rw [empty c (ks := phoenix.query) (by decide +kernel) c.query] at e1
  rw [empty c (ks := phoenix.dependent) (by decide +kernel) q₁] at e2
  have e1 : q₁ = c.query := e1
  have e2 : q₂ = q₁ := e2
  refine ⟨e2.trans e1, ?_⟩
  have s := s.pure
  have fetched : rs.flatMap (·.getD []) = (c.rows.map Row.whole).map Whole.enc := by
    have o := one_source c q₂
    generalize phoenix.sources.filter (on c · q₂) = ss at o s
    match ss, o with
    | [k], _ => rw [s]; simp
  rw [e3, fetched]
  unfold Delivery.runHydrators
  rw [List.filter_eq_nil_iff.mpr fun x m => ?_]
  · rfl
  · obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp m
    have lt' : i < phoenix.hydrators.length := by simpa [RunnerProof.disable] using lt
    have o := off c (ks := phoenix.hydrators) (by decide +kernel) q₂ _ (List.getElem_mem lt')
    intro x
    simp only [RunnerProof.disable, List.getElem_mapIdx, List.getElem_map] at x
    have x : (on c phoenix.hydrators[i] q₂ && !lost i) = true := x
    rw [o] at x; cases x

/-! ## The posts after the late hydrators -/

theorem readable_row (r : Row) {w : Whole Float} (h : w.post.post.rest = r.rest) : Readable w.enc := by
  refine ⟨{ fields := FiveProof.Whole.fields w
            facts := { tweet_id := w.post.id, retweeted_tweet_id := w.post.post.retweeted_tweet_id, score := w.post.score, extra := w.more.extra, sources := w.more.sources }
            has := ?_ }, rfl⟩
  constructor <;> first
    | (intro a h; cases h)
    | exact FiveProof.whole.id_ w
    | exact FiveProof.whole.repost_ w
    | exact FiveProof.whole.score_ w
    | simp [FiveProof.Whole.fields, h, Row.rest, blank, AttachProof.Post.fields, AttachProof.Post.extra, FiveProof.More.fields, assoc, optV]

theorem actions_ok : ∀ r ∈ c.late.rows, ∀ a, r.action = some a → a ∈ actions := by
  intro r m a e
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp (show r ∈ c.rows.map Row.late from m)
  have e : (if x.hide then some "Action::Drop" else none) = some a := e
  split at e
  · cases e
    decide
  · cases e

theorem hydrated_readable (h : History Float) (ks : List Built) (q : AttachProof.Query Float) {cs : List V} (g : ∀ v ∈ cs, Readable v) :
    ∀ v ∈ Delivery.runHydrators (ks.map fun k => (part c h k).comp.toDelivery) q cs, Readable v := by
  unfold Delivery.runHydrators
  suffices ∀ (l : List (Delivery.Hydrator (AttachProof.Query Float) V)), (∀ d ∈ l, ∃ k, d = (part c h k).comp.toDelivery) → ∀ acc : List V, (∀ v ∈ acc, Readable v) →
      ∀ v ∈ l.foldl (fun acc d => d.apply q acc (d.fetch q cs)) acc, Readable v by
    refine this _ (fun d m => ?_) cs g
    obtain ⟨k, -, e⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    exact ⟨k, e.symm⟩
  intro l
  induction l with
  | nil => exact fun _ _ a => a
  | cons d l ih =>
    intro m acc a
    refine ih (fun d n => m d (by simp [n])) _ ?_
    obtain ⟨k, rfl⟩ := m d (by simp)
    unfold part
    have up : ∀ v x : V, Readable v → Readable ((fun v (_ : V) => if k.type = "VFCandidateHydrator" then c.late.verdict v else v) v x) := by
      intro v x g; dsimp only; split
      · exact readable_verdict c.late (actions_ok c) g
      · exact g
    generalize (fun v (_ : V) => if k.type = "VFCandidateHydrator" then c.late.verdict v else v) = upd at up
    simp only [HydrationProof.Comp.toDelivery, Hydration.Part.comp, HydrationProof.Hyd.comp]
    split
    · split
      · split
        · exact updateAll_all up _ _ a
        · exact a
      · exact a
    · exact a

/-! ## The theorem on these requests -/

theorem through_ok {r : List Nat × List Nat} (h : through c = some r) : ∃ v outs t, ran_ c = .ok (v, outs) t := by
  unfold through at h
  split at h
  · exact ⟨_, _, _, by assumption⟩
  · cases h
/-- `through` shows the two lists of the response. -/
theorem through_is {v outs t} (done : ran_ c = .ok (v, outs) t) {r : Delivery.Result (AttachProof.Query Float) V} (e : v = StageProof.ResponseV r) :
    through c = some (r.selected.map idOf, r.filtered.map idOf) := by
  unfold through
  rw [done]
  subst e
  rfl

/-- The rules of the late filters for this request. -/
abbrev Case.rules : Rules Float := LateSelectionProof.rules c.late.picker (queryFields c.query) (wanted c.query (dials c) (later c) []) false c.late.tuning (noPick c)

/-- **All conditions of `in_request` hold for these requests.** If the run finishes with `r`, then there are posts `ws` that the early filters kept, an order of them and late posts `hs` as `Answered`
says, and the ids of the response are those that the run gave. -/
theorem holds (n : c.rows.length < 999) {r : List Nat × List Nat} (h : through c = some r) :
    ∃ (ws final order : List (Whole Float)) (hs : List (Late Float)), Settled (c.rows.map Row.whole) ws ∧ Selected c.outer c.rules.request final order ∧
      Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧ (c.rules.result c.outer.fm hs).map Late.id = r.1 := by
  obtain ⟨v, outs, t, done⟩ := through_ok c h
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, steps, -, all⟩ :=
    in_request (X := c.outer) (b := ⟨false, false⟩) (past := fun _ => {}) (wrap := passing) (inner := passing) (w := world c) (P := c.late.picker) (meters := fun _ => meters)
      (L := others c) (conditioned c) (selector_on c) (sorts c) (published c) done
  obtain ⟨rfl, e⟩ := hydrated_is c steps.arrived
  obtain ⟨ws, first, second, third, final, order, -, settled, pass, -, chose, eq, more⟩ :=
    all (c.rows.map Row.whole) false false (dials c) (later c) [] (fun _ => 0) (switches c) knobs false e (typed c) (replies c) (fits c n) (ranks c) rfl (new c)
  obtain ⟨m, -, wrote⟩ := steps.hydrators
  have readable : ∀ v ∈ post, Readable v := by
    rw [wrote, eq]
    refine hydrated_readable c _ _ _ fun v mv => ?_
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mv
    obtain ⟨u, mu, eu⟩ := selected_from chose.rivals w mw
    have mp : u.post.post ∈ final.map fun w => w.post.post := List.mem_map.mpr ⟨u, mu, rfl⟩
    rw [pass.posts_stay.1] at mp
    obtain ⟨x, mx, ex⟩ := List.mem_map.mp mp
    obtain ⟨x₀, m₀, -, same⟩ := settled.source mx
    obtain ⟨row, -, er⟩ := List.mem_map.mp m₀
    refine readable_row row ?_
    have ex : x.post.post = u.post.post := ex
    rw [eu, ← ex, same, ← er]
    rfl
  obtain ⟨hs, read⟩ := encode readable
  obtain ⟨answered, -, response⟩ := more hs false c.late.tuning none (noPick c) c.rules read (asks c) (picks c) rfl
  refine ⟨ws, final, order, hs, settled, chose, answered, ?_⟩
  have shown := Option.some.inj ((through_is c done response).symm.trans h)
  have shown : ((c.rules.result c.outer.fm hs).map Late.enc).map idOf = r.1 := congrArg Prod.fst shown
  rw [List.map_map] at shown
  exact (List.map_congr_left fun p _ => (id_enc p).symm).trans shown
end
end PhoenixSelectionProof.Examples
