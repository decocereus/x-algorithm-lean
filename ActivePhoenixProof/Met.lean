import ActivePhoenixProof.Cases

/-!
Every condition of `PhoenixSelection.request_to_response` holds for the requests of `Cases.lean`, with the scorers on, so its conclusion does, if the run finishes.

The steps are those of `PhoenixSelectionProof/Met.lean`. None of them asks whether a scorer is on, and none takes a score or an order as given.
-/
namespace ActivePhoenixProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer Components History Fits Passed Selected queryFields wanted)
open WiringProof (Built phoenix Conditioned)
open EarlySelectionProof (earlyFilter Settled Typed Replies dropName oonName retweetName)
open LateSelectionProof (Late Rules Picker Asks Picks Published lateFilter lateWriters)
open LateSelectionProof.Examples (V idOf blank meters Readable readable_verdict updateAll_all encode selected_from plain_stable)
open PhoenixSelectionProof (earlyNames lateNames names_apart late_name stack_late late_on_none early_on_none partition_on base Steps Answered)

/-! ## Which components are on -/

def scorerNames : List String := ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]
/-- Everything that can be on in these requests. -/
def known : List String := scorerNames ++ (lateNames ++ running)
theorem scorers_apart : ∀ t ∈ scorerNames, t ∉ lateNames ∧ t ∉ earlyNames := by decide +kernel

/-- No other type is one of the five scorers. -/
theorem no_part (X : Outer Float) {t : String} (n : t ∉ scorerNames) : X.part ⟨false, false⟩ t = none := by
  have h : t ∉ ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"] := n
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold Outer.part
  split <;> simp_all
/-- No other type is one of the five late filters. -/
theorem no_late (fm : FloatModel Float) (P : Picker Float) {t : String} (n : t ∉ lateNames) : lateFilter fm P t = none := by
  have h : t ∉ ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"] := n
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold lateFilter
  split <;> simp_all

section
variable (c : Case)

theorem on_is {k : Built} (a : k.type ∉ scorerNames) (b : k.type ∉ lateNames) (q : AttachProof.Query Float) : on c k q = running.contains k.type := by
  unfold on
  rw [no_part c.outer a]
  dsimp only
  rw [no_late c.outer.fm c.late.picker b]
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

/-! ## The answers to `enable` -/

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
      have no : c.outer.part ⟨false, false⟩ k.type = none := no_part c.outer fun s => (scorers_apart _ s).1 (late_name p)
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
/-- The cold start is off, which is not the published value. Its sort does not run in the kernel. -/
def switches : ColdProof.Switches Float := { ColdStartSelection.published c.outer.A.core.cold.fm with enabled := false }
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
/-- **No post has a score, a prediction or a `prediction_request_id` when it arrives.** -/
theorem unscored : ∀ w ∈ c.rows.map Row.whole, w.post.score = none ∧ w.post.weighted = none ∧ w.post.marks.scores.videoOpen = none ∧ w.post.marks.request = none := by
  intro w m
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp m
  exact ⟨rfl, rfl, rfl, rfl⟩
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
            facts := { tweet_id := w.post.id, retweeted_tweet_id := w.post.post.retweeted_tweet_id, ancestors := r.ancestors, score := w.post.score, extra := w.more.extra, sources := w.more.sources }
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

/-- A report comes from a run that finished, and its calls are from the history of that run. -/
theorem report_run {r : Report} (h : report c = some r) : ∃ v outs t, ran_ c = .ok (v, outs) t ∧ turns t = r.calls := by
  unfold report at h
  split at h
  · rename_i e
    split at h
    · injection h with h
      subst h
      exact ⟨_, _, _, e, rfl⟩
    · cases h
  · cases h
/-- What the report shows of a response. -/
theorem report_is {v outs t} (done : ran_ c = .ok (v, outs) t) {r : Delivery.Result (AttachProof.Query Float) V} (e : v = StageProof.ResponseV r) :
    report c = some ⟨turns t, r.selected.map see, r.filtered.map idOf⟩ := by
  unfold report
  rw [done]
  subst e
  rfl

/-- The rules of the late filters for this request. -/
abbrev Case.rules : Rules Float := LateSelectionProof.rules c.late.picker (queryFields c.query) (wanted c.query (dials c) (later c) []) false c.late.tuning (noPick c)

/-- **What `request_to_response` says about the run behind a report.** `ActivePhoenix.conditions_hold` explains the statement. -/
theorem holds (n : c.rows.length < 999) {r : Report} (h : report c = some r) :
    ∃ v outs t, ran_ c = .ok (v, outs) t ∧ turns t = r.calls ∧
      ∃ (hydrated kept removed scored : List V) (sel : List V × List V) (post : List V) (gone : List V × List V),
        Steps (live c) (on c) (fetches c) (query c) (part c) c.query [] t c.query hydrated kept removed scored sel post gone ∧
        ∃ (ws : List (Whole Float)) (first second : List (AttachProof.Post Float)) (third final order : List (Whole Float)) (hs : List (Late Float)),
          hydrated = (c.rows.map Row.whole).map Whole.enc ∧ kept = ws.map Whole.enc ∧ scored = final.map Whole.enc ∧
          Settled (c.rows.map Row.whole) ws ∧ Passed c.outer c.query (dials c) (later c) (switches c) c.rankerOn ws first second third final ∧
          Selected c.outer c.rules.request final order ∧ Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧
          (c.rules.result c.outer.fm hs).map (fun p => see p.enc) = r.response ∧ (c.rules.result c.outer.fm hs).map Late.id = r.ids.1 := by
  obtain ⟨v, outs, t, done, calls⟩ := report_run c h
  refine ⟨v, outs, t, done, calls, ?_⟩
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, steps, -, all⟩ :=
    PhoenixSelectionProof.in_request (X := c.outer) (b := ⟨false, false⟩) (past := fun _ => {}) (wrap := passing) (inner := passing) (w := world) (P := c.late.picker)
      (meters := fun _ => meters) (L := others c) (conditioned c) (selector_on c) (sorts c) (published c) done
  obtain ⟨rfl, e⟩ := hydrated_is c steps.arrived
  obtain ⟨ws, first, second, third, final, order, left, settled, pass, out, chose, eq, more⟩ :=
    all (c.rows.map Row.whole) false false (dials c) (later c) [] (fun _ => 0) (switches c) knobs c.rankerOn e (typed c) (replies c) (fits c n) (ranks c) rfl (new c)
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
  have shown := Option.some.inj ((report_is c done response).symm.trans h)
  have posts : (c.rules.result c.outer.fm hs).map (fun p => see p.enc) = r.response := by
    have x : ((c.rules.result c.outer.fm hs).map Late.enc).map see = r.response := congrArg Report.response shown
    rw [List.map_map] at x
    exact x
  refine ⟨hydrated, kept, removed, scored, sel, post, gone, steps, ws, first, second, third, final, order, hs, e, left, out, settled, pass, chose, answered, posts, ?_⟩
  have x : ((c.rules.result c.outer.fm hs).map fun p => see p.enc).map Seen.id = r.ids.1 := congrArg (List.map Seen.id) posts
  rw [List.map_map] at x
  exact (List.map_congr_left fun p _ => (id_enc p).symm).trans x
end
end ActivePhoenixProof.Examples
