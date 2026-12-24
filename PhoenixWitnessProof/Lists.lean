import PhoenixWitnessProof.Request

/-!
What `PhoenixSelection` says of a finished run of the full side.

`Full.Arrived` and `Full.After` are what `in_request` asks of the posts. They hold for every case with fewer than 999 posts. The steps are those of `ActivePhoenixProof/Met.lean`, for the conditions of
`Request.lean`.
-/
namespace PhoenixWitnessProof
open Bridge
open FiveProof (Whole History Passed Selected queryFields wanted)
open WiringProof (Built phoenix)
open EarlySelectionProof (Settled)
open LateSelectionProof (Late)
open LateSelectionProof.Examples (V Readable readable_verdict updateAll_all encode selected_from)
open PhoenixSelectionProof (lateNames Answered)
open ActivePhoenixProof.Examples (Case Row scorerNames dials later switches knobs fits ranks new typed replies asks picks readable_row actions_ok noPick)
open PhoenixToFeedProof (Full Ordinary ordinary tweetOf tweet_late selectedIn)

section
variable (c : Case)

/-! ## What arrives -/

theorem reply_rows (ks : List Built) (q : AttachProof.Query Float) : ((ks.map (StageProof.sourceCall q)).map (reply c)).flatMap (·.getD []) =
    ks.flatMap fun k => if k.type = "PopularPostsSource" then rowsV c else [] := by
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg ((if k.type = "PopularPostsSource" then rowsV c else []) ++ ·) ih

theorem one_source (q : AttachProof.Query Float) : ((phoenix.sources.filter (on c · q)).filter fun k => decide (k.type = "PopularPostsSource")).length = 1 := by
  have apart : ∀ k ∈ phoenix.sources, k.type ∉ scorerNames ∧ k.type ∉ lateNames := by decide +kernel
  rw [List.filter_congr fun k m => on_listed (c := c) (apart k m).1 (apart k m).2 q]
  decide +kernel

/-- **What the hydrators left is the list of the case**, and the query is its query. -/
theorem hydrated_is {t : History Float} {q₂ : AttachProof.Query Float} {hydrated : List V}
    (a : EarlySelectionProof.Hydrated (on c) (sources c) (query c) (part c) c.query [] t q₂ hydrated) : q₂ = c.query ∧ hydrated = (c.rows.map Row.whole).map Whole.enc := by
  obtain ⟨q₁, rs, ⟨_, -, e1⟩, ⟨_, -, e2⟩, s, ⟨_, lost, -, e3⟩⟩ := a
  rw [empty c (ks := phoenix.query) (by decide +kernel) c.query] at e1
  rw [empty c (ks := phoenix.dependent) (by decide +kernel) q₁] at e2
  have e1 : q₁ = c.query := e1
  have e2 : q₂ = q₁ := e2
  refine ⟨e2.trans e1, ?_⟩
  have s : rs = ((phoenix.sources.filter (on c · q₂)).map (StageProof.sourceCall q₂)).map (reply c) := s.pure
  have fetched : rs.flatMap (·.getD []) = (c.rows.map Row.whole).map Whole.enc := by
    rw [s, reply_rows]
    exact only_popular _ (one_source c q₂) _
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

/-- After the late hydrators each post still has the fields that the late filters read. -/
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

/-! ## One finished run -/

/-- **What the texts did in one finished run of the full side**, and what follows for the ids of its response. `ws` passed the 22 filters, `final` left the scorers, `order` is the order of the selection, and
`hs` were selected. No condition on the posts is left open. -/
def Explained (ids : List Nat) : Prop :=
  ∃ (ws : List (Whole Float)) (first second : List (AttachProof.Post Float)) (third final order : List (Whole Float)) (hs : List (Late Float)),
    Settled (c.rows.map Row.whole) ws ∧ Passed c.outer c.query (dials c) (later c) (switches c) c.rankerOn ws first second third final ∧ Selected c.outer c.rules.request final order ∧
    Answered c.outer.fm c.rules (fun _ => 0) (c.rows.map Row.whole) ws final order hs ∧ Ordinary c.outer.fm c.rules (c.rows.map Row.whole) ws order hs ids

theorem explained (n : c.rows.length < 999) {r₀ : Delivery.Result (AttachProof.Query Float) V} {t₀ : History Float} (ran : (whole c).run = .ok (StageProof.ResponseV r₀, []) t₀)
    {ids : List Nat} (same : r₀.selected.map tweetOf = ids.map some) : Explained c ids := by
  have o := whole_sound c
  obtain ⟨q₂, hydrated, kept, removed, scored, sel, post, gone, retrieved, filtered, steps, -, all⟩ := PhoenixSelectionProof.in_request o.on o.selects o.sorts o.texts ran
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
  have shown : r₀.selected = (c.rules.result c.outer.fm hs).map Late.enc := congrArg selectedIn response
  have those : ids = (c.rules.result c.outer.fm hs).map Late.id := by
    have x : ((c.rules.result c.outer.fm hs).map Late.id).map some = ids.map some := by
      rw [← same, shown, List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => (tweet_late p).symm
    exact ((List.map_inj_right (f := some) fun _ _ e => Option.some.inj e).mp x).symm
  refine ⟨ws, first, second, third, final, order, hs, settled, pass, chose, answered, ordinary answered ?_ fun i => ?_⟩
  · exact Nat.le_of_eq (by rw [those, List.length_map])
  · exact Nat.le_of_eq (by rw [those])
end
end PhoenixWitnessProof
