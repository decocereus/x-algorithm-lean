import LateSelectionProof.Met

/-!
`in_request` is about something: for the made-up requests every one of its conditions holds, also those on the posts that arrive in the middle.
-/
namespace LateSelectionProof.Examples
open Bridge SelectorProof
open FiveProof (Whole Outer History Passed Selected Arrives queryFields wanted whole chosen rest copies rivals)
open WiringProof (Built phoenix)
variable (c : Case)

/-! ## What arrives at the scorers -/

theorem no_part {t : String} (h : t ∉ ["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"]) :
    c.outer.part ⟨false, false⟩ t = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold Outer.part
  split <;> simp_all
theorem no_late {t : String} (h : t ∉ ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"]) :
    lateFilter c.outer.fm c.picker t = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold lateFilter
  split <;> simp_all
def plainType (t : String) : Bool := !["PhoenixScorer", "ImmersiveVideoScorer", "VMRanker", "PageDecodeRerankScorer", "PageRlExplorationScorer"].contains t &&
  !["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter", "VideoCarouselFilter"].contains t
theorem on_plain {k : Built} (h : plainType k.type = true) (q : AttachProof.Query Float) :
    on c k q = (k.type = "ThunderSource" || k.type = "TopKScoreSelector" || k.type = "VFCandidateHydrator" : Bool) := by
  simp only [plainType, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  unfold on
  rw [no_part c h.1]
  dsimp only
  rw [no_late c h.2]
theorem selector_on (q : AttachProof.Query Float) : on c phoenix.selector q = true := by
  rw [on_plain c (by decide +kernel) q]
  decide +kernel

def silentType (t : String) : Bool := plainType t && !(t = "ThunderSource" || t = "TopKScoreSelector" || t = "VFCandidateHydrator" : Bool)
theorem off {ks : List Built} (h : (ks.all fun k => silentType k.type) = true) (q : AttachProof.Query Float) : ∀ k ∈ ks, on c k q = false := by
  intro k m
  have := List.all_eq_true.mp h k m
  unfold silentType at this
  rw [Bool.and_eq_true] at this
  rw [on_plain c this.1]
  simpa using this.2
theorem empty {ks : List Built} (h : (ks.all fun k => silentType k.type) = true) (q : AttachProof.Query Float) : ks.filter (on c · q) = [] :=
  List.filter_eq_nil_iff.mpr fun k m => by simp [off c h q k m]
theorem one_source (q : AttachProof.Query Float) : (phoenix.sources.filter (on c · q)).length = 1 := by
  have all : (phoenix.sources.all fun k => plainType k.type) = true := by decide +kernel
  rw [List.filter_congr fun k m => on_plain c (List.all_eq_true.mp all k m) q]
  decide +kernel

/-- The scorers get the posts and the query of the case. -/
theorem arrives {t : History Float} {q₂ : AttachProof.Query Float} {kept : List V} (a : Arrives (on c) (live c) (fetches c) (query c) (part c) c.query [] t q₂ kept) :
    q₂ = c.query ∧ kept = (c.rows.map Row.whole).map Whole.enc := by
  obtain ⟨q₁, rs, hydrated, dropped, ⟨_, -, e1⟩, ⟨_, -, e2⟩, s, ⟨_, lost, -, e3⟩, f⟩ := a
  rw [empty c (by decide +kernel)] at e1 e2 f
  have e1 : q₁ = c.query := e1
  have e2 : q₂ = q₁ := e2
  refine ⟨e2.trans e1, ?_⟩
  have f := f.pure
  have s := s.pure
  have fetched : rs.flatMap (·.getD []) = (c.rows.map Row.whole).map Whole.enc := by
    have o := one_source c q₂
    generalize phoenix.sources.filter (on c · q₂) = ss at o s
    match ss, o with
    | [k], _ => rw [s]; simp
  rw [fetched] at e3
  have e3 : hydrated = (c.rows.map Row.whole).map Whole.enc := by
    rw [e3]; unfold Delivery.runHydrators
    rw [List.filter_eq_nil_iff.mpr fun x m => ?_]
    · rfl
    · obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp m
      have lt' : i < phoenix.hydrators.length := by simpa [RunnerProof.disable] using lt
      have o := off c (ks := phoenix.hydrators) (by decide +kernel) q₂ _ (List.getElem_mem lt')
      intro x
      simp only [RunnerProof.disable, List.getElem_mapIdx, List.getElem_map] at x
      have x : (on c phoenix.hydrators[i] q₂ && !lost i) = true := x
      rw [o] at x; cases x
  exact (congrArg Prod.fst f).trans e3

/-! ## The posts after the hydrators have the facts -/

/-- A post that the late filters can read. -/
def Readable (v : V) : Prop := ∃ p : Late Float, v = p.enc

/-- Before the hydrators. -/
theorem readable_whole {w : Whole Float} {l : List Nat} (h : w.post.post.rest = ("ancestors", .list (l.map u64)) :: blank) : Readable w.enc := by
  refine ⟨{ fields := FiveProof.Whole.fields w
            facts := { tweet_id := w.post.id, retweeted_tweet_id := w.post.post.retweeted_tweet_id, ancestors := l, score := w.post.score, extra := w.more.extra, sources := w.more.sources }
            has := ?_ }, rfl⟩
  constructor <;> first
    | (intro a h; cases h)
    | exact whole.id_ w
    | exact whole.repost_ w
    | exact whole.score_ w
    | simp [FiveProof.Whole.fields, h, blank, AttachProof.Post.fields, AttachProof.Post.extra, FiveProof.More.fields, assoc, optV]

theorem overlay_hit {x : String} {v : V} {new fs : List (String × V)} (n : assoc x new = some v) (h : (assoc x fs).isSome = true) : assoc x (overlay new fs) = some v := by
  induction fs with
  | nil => cases h
  | cons p fs ih =>
    obtain ⟨m, u⟩ := p
    simp only [overlay, assoc] at h ⊢
    by_cases e : m = x
    · rw [ite_eq_left e, e, n]; rfl
    · rw [ite_eq_right e] at h ⊢; exact ih h

/-- And after the visibility hydrator. -/
theorem readable_verdict (ok : ∀ r ∈ c.rows, ∀ a, r.action = some a → a ∈ actions) {v : V} (h : Readable v) : Readable (c.verdict v) := by
  obtain ⟨p, rfl⟩ := h
  unfold Case.verdict
  cases f : c.rows.find? (·.id = idOf p.enc) with
  | none => exact ⟨p, rfl⟩
  | some r =>
    have k1 : ∀ x, x ≠ "visibility_action" → x ≠ "drop_ancillary_posts" → assoc x (overlay (r.found.take 2) p.fields) = assoc x p.fields := fun x a b =>
      overlay_other (by simp [Row.found, Ne.symm a, Ne.symm b]) _
    have h := p.has
    refine ⟨{ fields := overlay (r.found.take 2) p.fields
              facts := { p.facts with drop_ancillary_posts := r.ancillary
                                      visibility_action := r.action.map fun a => (a, if a = "Action::Drop" then [.str "reason"] else []) }
              has := ?_ }, rfl⟩
    exact {
      id := (k1 _ (by decide) (by decide)).trans h.id
      repost := (k1 _ (by decide) (by decide)).trans h.repost
      ancestors := (k1 _ (by decide) (by decide)).trans h.ancestors
      score := (k1 _ (by decide) (by decide)).trans h.score
      action := by
        refine overlay_hit (v := optV (fun a => .ctor a (if a = "Action::Drop" then [.str "reason"] else [])) r.action) rfl (by rw [h.action]; rfl) |>.trans ?_
        cases r.action <;> rfl
      ancillary := overlay_hit (v := optV boolV r.ancillary) rfl (by rw [h.ancillary]; rfl)
      video := (k1 _ (by decide) (by decide)).trans h.video
      extra := (k1 _ (by decide) (by decide)).trans h.extra
      sources := (k1 _ (by decide) (by decide)).trans h.sources
      verdict := (k1 _ (by decide) (by decide)).trans h.verdict
      labels := (k1 _ (by decide) (by decide)).trans h.labels
      media := (k1 _ (by decide) (by decide)).trans h.media
      hashes := (k1 _ (by decide) (by decide)).trans h.hashes
      known := by
        intro a m
        obtain ⟨n, e, rfl⟩ := Option.map_eq_some_iff.mp m
        refine ⟨ok r (List.mem_of_find?_eq_some f) n e, ?_⟩
        by_cases d : n = "Action::Drop" <;> simp [d] }

theorem updateAll_all {C : Type} {G : C → Prop} {upd : C → C → C} (h : ∀ c x, G c → G (upd c x)) : ∀ (cs : List C) (rs : List (Option C)),
    (∀ c ∈ cs, G c) → ∀ c ∈ Delivery.updateAll upd cs rs, G c
  | [], rs, g => by cases rs <;> exact g
  | c :: cs, [], g => g
  | c :: cs, r :: rs, g => by
    intro x m
    simp only [Delivery.updateAll, List.mem_cons] at m
    rcases m with rfl | m
    · cases r
      · exact g _ (by simp)
      · exact h _ _ (g _ (by simp))
    · exact updateAll_all h cs rs (fun c m => g c (by simp [m])) x m

theorem hydrated_readable (ok : ∀ r ∈ c.rows, ∀ a, r.action = some a → a ∈ actions) (h : History Float) (ks : List Built) (q : AttachProof.Query Float) {cs : List V}
    (g : ∀ v ∈ cs, Readable v) : ∀ v ∈ Delivery.runHydrators (ks.map fun k => (part c h k).comp.toDelivery) q cs, Readable v := by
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
    have up : ∀ v x : V, Readable v → Readable ((fun v (_ : V) => if k.type = "VFCandidateHydrator" then c.verdict v else v) v x) := by
      intro v x g; dsimp only; split
      · exact readable_verdict c ok g
      · exact g
    generalize (fun v (_ : V) => if k.type = "VFCandidateHydrator" then c.verdict v else v) = upd at up
    simp only [HydrationProof.Comp.toDelivery, Hydration.Part.comp, HydrationProof.Hyd.comp]
    split
    · split
      · split
        · exact updateAll_all up _ _ a
        · exact a
      · exact a
    · exact a

theorem encode : ∀ {vs : List V}, (∀ v ∈ vs, Readable v) → ∃ hs : List (Late Float), vs = hs.map Late.enc
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨p, rfl⟩ := h v (by simp)
    obtain ⟨hs, rfl⟩ := encode (vs := vs) fun v m => h v (List.mem_cons_of_mem _ m)
    exact ⟨p :: hs, rfl⟩

/-- Every selected post is a post of the list, perhaps with another score or flag. -/
theorem selected_from {r : TopKProof.Request Float} {fm : FloatModel Float} {carousel : Whole Float → Float} {final order : List (Whole Float)}
    (perm : order.Perm (rivals whole r final)) : ∀ w ∈ (chosen whole r fm carousel order final).1, ∃ u ∈ final, w.post.post = u.post.post := by
  have front : ∀ w ∈ order, ∃ u ∈ final, w.post.post = u.post.post := fun w m => ⟨w, (List.mem_filter.mp (perm.mem_iff.mp m)).1, rfl⟩
  intro w m
  rcases List.mem_append.mp m with m | m
  · exact front w (List.mem_of_mem_take m)
  · unfold copies at m
    split at m
    · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp m
      have mu := (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take mu))).1
      rcases List.mem_append.mp mu with mu | mu
      · exact front u (List.mem_of_mem_drop mu)
      · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mu
        exact ⟨x, (List.mem_filter.mp mx).1, rfl⟩
    · cases m

theorem sorts : (crew c).Sorts := fun _ => RunnerComposition.sortKeys_sorts

/-! ## The theorem on the made-up requests -/

/-- **All conditions of `in_request` hold for a made-up request**, so its conclusion does. `hs` exists: the hydrators of the example leave posts with the facts. -/
theorem holds (n : c.rows.length < 999) (x : c.extras < 2 ^ 32) (pos : c.position < 2 ^ 32) (ok : ∀ r ∈ c.rows, ∀ a, r.action = some a → a ∈ actions)
    {v outs t} (done : ran_ c = .ok (v, outs) t) :
    ∃ (final order : List (Whole Float)) (hs : List (Late Float)), Selected c.outer (wanted c.query (dials c) (later c) c.seen) final order ∧
      let sel := chosen whole (wanted c.query (dials c) (later c) c.seen) c.outer.fm (fun _ => 0) order final
      let R := rules c.picker (queryFields c.query) (wanted c.query (dials c) (later c) c.seen) c.noVideos c.tuning fun ps _ => ps.filter fun p => c.picks.contains p.id
      final.map Whole.id = c.rows.map Row.id ∧ hs.map Late.brief = sel.1.map Whole.brief ∧ ∃ retrieved filtered, v = StageProof.ResponseV {
        query := c.query, retrieved, filtered, selected := (R.result c.outer.fm hs).map Late.enc,
        nonSelected := sel.2.map Whole.enc ++ ((R.after c.outer.fm hs).1.drop 35).map Late.enc } := by
  obtain ⟨q₂, kept, a, up⟩ := in_request (conditioned c) (selector_on c) (sorts c) (published c) done
  obtain ⟨rfl, e⟩ := arrives c a
  obtain ⟨first, second, third, final, order, pass, chose, m, post, -, m2, all⟩ :=
    up _ (dials c) (later c) c.seen (fun _ => 0) (switches c) knobs false e (fits c n x) (ranks c) rfl (new c)
  have stay := pass.posts_stay
  have readable : ∀ v ∈ post, Readable v := by
    rw [m2]
    refine hydrated_readable c ok _ _ _ fun v mv => ?_
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mv
    obtain ⟨u, mu, eu⟩ := selected_from chose.rivals w mw
    have mp : u.post.post ∈ (c.rows.map Row.whole).map (·.post.post) := stay.1 ▸ List.mem_map_of_mem mu
    rw [List.map_map] at mp
    obtain ⟨r, -, er⟩ := List.mem_map.mp mp
    exact readable_whole (l := r.ancestors) (by rw [eu, ← er]; rfl)
  obtain ⟨hs, eh⟩ := encode readable
  obtain ⟨b, r⟩ := all hs c.noVideos c.tuning none _ eh (asks c pos) (picks c)
  exact ⟨final, order, hs, chose, by rw [stay.2.1, List.map_map]; rfl, b, r⟩

theorem through_ok {c : Case} {r : List Nat × List Nat} (h : through c = some r) : ∃ v outs t, ran_ c = .ok (v, outs) t := by
  unfold through at h
  split at h
  · exact ⟨_, _, _, by assumption⟩
  · cases h
/-- **There is a run that `in_request` speaks about**, and `holds` says what it gives. -/
theorem runs_to_the_end : ∀ c ∈ [silent, reply, shadow true, shadow false], (∃ v outs t, ran_ c = .ok (v, outs) t) ∧ c.rows.length < 999 ∧ c.extras < 2 ^ 32 ∧ c.position < 2 ^ 32 ∧
    ∀ r ∈ c.rows, ∀ a, r.action = some a → a ∈ actions := by
  intro c m
  obtain ⟨h1, h2, h3, h4⟩ := small_requests
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨through_ok h1, by decide, by decide, by decide, by decide⟩
  · exact ⟨through_ok h2, by decide, by decide, by decide, by decide⟩
  · exact ⟨through_ok h3, by decide, by decide, by decide, by decide⟩
  · exact ⟨through_ok h4, by decide, by decide, by decide, by decide⟩
end LateSelectionProof.Examples
