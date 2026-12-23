import FiveProof.Stages

/-! What the five scorers and the selector can do to one list of posts, whatever the outside answers. -/
namespace FiveProof
open Bridge SelectorProof
open OutcomeProof (Fn M Past Built Ensures Returns)
open AttachProof (Services Dials Reads PhoenixLeaves ImmersiveLeaves RankLeaves RankSetting Kept postsV)
open PageProof (Clean scores)
variable {F : Type}

/-! ## The five scorers -/

/-- **How `final` came from `ws`.** `first` is what Phoenix's scorer left, `second` the immersive scorer, `third` `VMRanker` and `final` the last two.
Each line is what one parsed text did with the list that the line before it gives, for this one request `q`. -/
structure Passed (X : Outer F) (q : AttachProof.Query F) (k : Dials F) (l : Later F) (s : ColdProof.Switches F) (on : Bool) (ws : List (Whole F))
    (first second : List (AttachProof.Post F)) (third final : List (Whole F)) : Prop where
  phoenix : PhoenixLeaves X.A q k (ws.map Whole.full) first
  immersive : ImmersiveLeaves X.A q k first second
  /-- `on` is `EnableRanking`. -/
  ranker : if on then RankLeaves X.A s q second (third.map Whole.full) else third.map Whole.full = second
  paged : Paged whole X.page (knobs q k l) third final
  /-- The first three scorers leave the fields alone that only the later texts read. -/
  more : third.map (·.more) = ws.map (·.more)
  posts : third.map (·.post.post) = ws.map (·.post.post)

section
variable {X : Outer F} {q : AttachProof.Query F} {k : Dials F} {l : Later F} {ids : List Nat} {carousel : Whole F → F} {s : ColdProof.Switches F}
  {kn : OutcomeProof.Knobs F} {on : Bool} {ws : List (Whole F)}

/-- What the first three leave, as whole posts. -/
theorem first_three (b : Built) (R : RankSetting X.A q (ws.map Whole.full) s kn) (new : ∀ w ∈ ws, w.post.marks.attached = none) :
    Ensures (AttachProof.pairM X.A q k (ws.map Whole.full) >>= fun ps => ranked X.A b q on (postsV ps)) fun v => ∃ (first second : List (AttachProof.Post F)) (third : List (Whole F)), v = .list (third.map Whole.enc) ∧
      PhoenixLeaves X.A q k (ws.map Whole.full) first ∧ ImmersiveLeaves X.A q k first second ∧
      (if on then RankLeaves X.A s q second (third.map Whole.full) else third.map Whole.full = second) ∧
      third.map (·.more) = ws.map (·.more) ∧ third.map (·.post.post) = ws.map (·.post.post) := by
  have e := AttachProof.three_leaves X.A (k := k) (on := on) b R (by
    intro p m; obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m; exact new w mw)
  refine Ensures.mono (e : Ensures (AttachProof.pairM X.A q k (ws.map Whole.full) >>= fun ps => ranked X.A b q on (postsV ps)) _) fun v ⟨first, second, out, ev, h, g, r⟩ => ?_
  have K := (h.kept.trans g.kept).eq_map (·.post) fun _ _ s => s.post
  have posts : out.map (·.post) = (ws.map Whole.full).map (·.post) := by
    cases on
    · have r : out = second := r
      rw [r]; exact K
    · exact (RankLeaves.keeps (A := X.A) (s := s) (by exact r)).1.trans K
  obtain ⟨third, rfl, m, i⟩ := regain ws out posts
  exact ⟨first, second, third, by rw [ev]; simp only [postsV, List.map_map]; rfl, h, g, r, m, i⟩

/-- **All five scorers of one request, for every answer from outside.** The parsed loop may panic or wait forever, and is never `stuck`. If it returns,
it is a list of posts that came from `ws` as `Passed` says. -/
theorem five_scorers (b : Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none) :
    Ensures (X.stage5 b q ws) fun v => ∃ (first second : List (AttachProof.Post F)) (third final : List (Whole F)), v = .list (final.map Whole.enc) ∧ Passed X q k l s on ws first second third final := by
  rw [loop_five X b S.reads S.later sw ws, ← bind_assoc]
  refine (first_three (k := k) (on := on) b R new).bind fun v ⟨first, second, third, ev, h, g, r, m, i⟩ => ?_
  subst ev
  have n3 : third.length = ws.length := by simpa using congrArg List.length m
  refine Ensures.bind (P := fun v => ∃ mid : List (Whole F), v = .list (mid.map Whole.enc) ∧ mid.length = third.length ∧
      (if k.decode then whole.Same third mid ∧ (whole.views mid).map (·.prob) = (whole.views third).map (·.prob) ∧
        ∃ by_, PageProof.Dealt X.fm (whole.views third) (whole.views mid) by_ (PageProof.decodeOrder by_ (PageProof.slots (whole.views third))) else mid = third))
    (fun t => ?_) fun v ⟨mid, ev, n4, d⟩ => ?_
  · rcases turn_decode S third n3 t with ⟨_, e⟩ | ⟨mid, e, d⟩
    · rw [e]; trivial
    · rw [e]
      refine ⟨mid, rfl, ?_, d⟩
      cases hk : k.decode <;> rw [hk] at d
      · have d : mid = third := d; rw [d]
      · exact (And.left d).1
  · subst ev
    refine Ensures.bind (P := fun v => ∃ final : List (Whole F), v = .list (final.map Whole.enc) ∧ (if l.explore then whole.Same mid final ∧
        ∃ by_, PageProof.Dealt X.fm (whole.views mid) (whole.views final) by_ (X.page.exploredOrder (knobs q k l) (whole.views mid) by_) ∧
          (whole.views final).map (·.prob) = X.page.exploredProbs (knobs q k l) (whole.views mid) by_ else final = mid)) (fun t => ?_) fun v ⟨final, ev, x⟩ => ?_
    · rcases turn_explore S mid (n4.trans n3) t with ⟨_, e⟩ | ⟨final, e, x⟩
      · rw [e]; trivial
      · rw [e]; exact ⟨final, rfl, x⟩
    · subst ev
      refine .pure ?_
      exact ⟨first, second, third, final, rfl, h, g, r, ⟨mid, d, x⟩, m, i⟩

theorem Passed.same {first second : List (AttachProof.Post F)} {third final : List (Whole F)} (h : Passed X q k l s on ws first second third final) :
    whole.Same third final := h.paged.same
theorem Passed.length {first second : List (AttachProof.Post F)} {third final : List (Whole F)} (h : Passed X q k l s on ws first second third final) :
    final.length = ws.length := h.same.1.trans (by simpa using congrArg List.length h.more)

/-! ## With the selector -/

/-- **How `Selector::run` got its result.** `order` is the order of the rivals for the 50 places. -/
structure Selected (X : Outer F) (r : TopKProof.Request F) (final order : List (Whole F)) : Prop where
  rivals : order.Perm (rivals whole r final)
  /-- If no rival has a NaN score, they are in the order of their scores, and equal ones as in the list. -/
  sorted : (∀ c ∈ FiveProof.rivals whole r final, X.fm.nan (TopKProof.scoreOf X.fm (whole.post c)) = false) → order = byScore whole X.fm r final

/-- **One request through the five scorers and into the selection, for every answer from outside.** The parsed selector gets the very value that
the parsed loop returned. If the request comes back, `v` is the `SelectResult`, and it was made from `ws` step by step as `Passed` and
`Selected` say. Nothing is assumed about the list that one stage hands to the next. -/
theorem one_request (b : Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none) :
    Ensures (X.request b q ws) fun v => ∃ (first second : List (AttachProof.Post F)) (third final order : List (Whole F)), Passed X q k l s on ws first second third final ∧
      Selected X (wanted q k l ids) final order ∧ v = resultOf whole (chosen whole (wanted q k l ids) X.fm carousel order final) := by
  refine (five_scorers b S R sw new).bind fun v ⟨first, second, third, final, ev, P⟩ => ?_
  subst ev
  intro t
  obtain ⟨order, p, o, h⟩ := selector_run S final P.length t
  rcases h with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e]; trivial
  · rw [e]; exact ⟨first, second, third, final, order, P, ⟨p, o⟩, rfl⟩

/-- **When a request comes back.** Everyone who is asked answers, which may be with an error, and no metric panics. Then the first three scorers come
back with some posts `third`. If no score there is a NaN, and the statistics of the selector work, the request comes back, and the `SelectResult` was
made from these same posts `third`. -/
theorem comes_back (b : Built) (S : Fits X q k l ids carousel ws.length) (R : RankSetting X.A q (ws.map Whole.full) s kn)
    (sw : assoc "EnableRanking" q.req.base.params = some (.bool on)) (new : ∀ w ∈ ws, w.post.marks.attached = none)
    (A : X.A.Answers) (A' : X.A.core.Answers) (quiet : X.page.Quiet) (records : ∀ n a b, X.records n a b = some ()) (t : Past F) :
    ∃ (third : List (Whole F)) (t' : Past F), AttachProof.threeM X.A b q k on (ws.map Whole.full) t = .ok (.list (third.map Whole.enc)) t' ∧
      (Clean X.fm (third.map (·.post.score)) → ∃ v t' first second final order, X.request b q ws t = .ok v t' ∧ Passed X q k l s on ws first second third final ∧
        Selected X (wanted q k l ids) final order ∧ v = resultOf whole (chosen whole (wanted q k l ids) X.fm carousel order final)) := by
  have ret := AttachProof.three_returns X.A (k := k) (on := on) b R (by
    intro p m; obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m; exact new w mw) A A' t
  obtain ⟨v, t', e, -⟩ := ret
  have e : (AttachProof.pairM X.A q k (ws.map Whole.full) >>= fun ps => ranked X.A b q on (postsV ps)) t = .ok v t' := e
  obtain ⟨first, second, third, rfl, l1, l2, l3, m, same⟩ := AttachProof.ends_ok (first_three (k := k) (on := on) b R new) e
  have n3 : third.length = ws.length := by simpa using congrArg List.length m
  refine ⟨third, t', e, fun c => ?_⟩
  have c : Clean X.fm (scores (whole.views third)) := by rw [← whole.scores_eq]; exact c
  obtain ⟨mid, e1, d⟩ := (turn_decode S third n3 t').resolve_left fun h => h.1 ⟨c, quiet⟩
  have d0 := d
  have dm : mid.length = third.length ∧ (scores (whole.views mid)).Perm (scores (whole.views third)) := by
    cases hk : k.decode <;> rw [hk] at d
    · have d : mid = third := d; rw [d]; exact ⟨rfl, .refl _⟩
    · obtain ⟨s, -, _, d⟩ := d; exact ⟨s.1, d.multiset⟩
  obtain ⟨final, e2, x⟩ := (turn_explore S mid (dm.1.trans n3) t').resolve_left fun h => h.1 ⟨PageProof.clean_perm dm.2 c, quiet⟩
  have x0 := x
  have fm : final.length = mid.length ∧ (scores (whole.views final)).Perm (scores (whole.views mid)) := by
    cases hk : l.explore <;> rw [hk] at x
    · have x : final = mid := x; rw [x]; exact ⟨rfl, .refl _⟩
    · obtain ⟨s, _, d, -⟩ := x; exact ⟨s.1, d.multiset⟩
  have cf : Clean X.fm (scores (whole.views final)) := PageProof.clean_perm (fm.2.trans dm.2) c
  have loop : X.stage5 b q ws t = .ok (.list (final.map Whole.enc)) t' := by
    rw [loop_five X b S.reads S.later sw ws, ← bind_assoc, OutcomeProof.M.bind_eq, e]
    show (turn k.decode _ _ _ >>= _) t' = _
    rw [OutcomeProof.M.bind_eq, e1]
    show (turn l.explore _ _ _ >>= _) t' = _
    rw [OutcomeProof.M.bind_eq, e2]; rfl
  obtain ⟨order, perm, sorted, h⟩ := selector_run S final (fm.1.trans (dm.1.trans n3)) t'
  have none_ : ∀ w ∈ FiveProof.rivals whole (wanted q k l ids) final, X.fm.nan (TopKProof.scoreOf X.fm (whole.post w)) = false := by
    intro w mw
    exact cf _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mp mw).1))
  rcases h with ⟨h, -⟩ | ⟨-, y⟩
  · rcases h with ⟨w, mw, n⟩ | h
    · rw [none_ w mw] at n; cases n
    · rw [records] at h; cases h
  · refine ⟨_, t', first, second, final, order, by unfold Outer.request; rw [OutcomeProof.M.bind_eq, loop]; exact y,
      ⟨l1, l2, l3, ⟨mid, d0, x0⟩, m, same⟩, ⟨perm, sorted⟩, rfl⟩
end
end FiveProof
