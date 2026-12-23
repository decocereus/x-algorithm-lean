import RequestPathProof.Pool

/-!
The ranker's `compute` on the message that the home mixer sends.

`ScoringInputs` proves it on an encoding with fewer fields. The steps are the same, because the text reads only a few fields itself and gives the message to
`scoring_context` and `candidate_inputs`. `Ranker.lean` and `Context.lean` run those two on the message.
-/
namespace RequestPathProof
open ScoringInputs ScoringInputs.Src
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV)
open ForYou.Scoring (Arith Libm Cand)
open Bridge.Machine (Reads toC toS toW Totals)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}
local notation "body" => computeOrFallback

/-- `ScoringInputs.listed_eq` for a message `V` that is given by what the texts read in it, with the same proof. -/
theorem listed_eq (h : Reads fm m) (H : Host α) {V : Val α} {rf : List (String × Val α)} (er : V = .struct "RankRequest" rf) {t : List (String × Val α)} {x : Bool} (c : ForYou.Scoring.Ctx α)
    (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hr : ReqHas rf r) (e2 : contextFn fm H.clock [V, paramsV t] = .ok (ctxV c, [none, none]))
    (e4 : candidateFn fm [V, paramsV t, W.enc] = .ok (candsV (r.candidates.map fun c => ForYou.Scoring.candInput (toW W) x c.2), [none, none, none]))
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none])) (hl : r.candidates.length < 2 ^ 32)
    (cs : List (Cand α)) (hcs : cs = prepared W x (if on then some H.rules else none) r)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = cs ∨ (some l = H.debias ∧ cached W cs = false) → H.scores [W.enc, ctxV c, candsV l] = .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    ∃ s : Env α, s.drop (s.length - 4) = [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val V)] ∧
      (stmts (entryCtx fm H) listed [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val V)] =
        .ok (.ctor "Ok" [outputV hv (finish W r score head cs H.debias)]) s ∨
      stmts (entryCtx fm H) listed [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val V)] =
        .ret (.ctor "Ok" [outputV hv (finish W r score head cs H.debias)]) s) := by
  obtain ⟨wf, ew, hW⟩ : ∃ wf, W.enc = .struct "ValueModelWeights" wf ∧ WeightsHas wf W :=
    ⟨_, rfl, by simp [Bridge.Weights.fields, sir, boolV], by simp [Bridge.Weights.fields, sir, boolV],
      by simp [Bridge.Weights.fields, sir], by simp [Bridge.Weights.fields, sir]⟩
  rw [er] at e2 e4 ⊢
  rw [ew] at hw e4 hs hh
  unfold listed
  rw [let_step _ _ _ _ _ _ _ rfl (s0 H rf D on fm t), let_step _ _ _ _ _ _ _ rfl (s1 H D on hr hw),
    let_step _ _ _ _ _ _ _ rfl (s2 H D on c e2), seq_step _ _ _ _ _ _ _ rfl (s3 H D on c hW),
    mut_step _ _ _ _ _ _ _ rfl (s4 H D on c _ e4)]
  generalize h0 : (r.candidates.map fun c => ForYou.Scoring.candInput (toW W) x c.2) = c0
  have l0 : c0.length < 2 ^ 32 := by rw [← h0]; simpa using hl
  obtain ⟨_, e5⟩ := s5 H D on c h hW c0 l0 (t := t) (rf := rf)
  rw [seq_step _ _ _ _ _ _ _ rfl e5]
  generalize h1 : (if Arith.beq W.future_time_5m ForYou.Scoring.zero then c0 else ForYou.Scoring.setFutureCentered c0) = c1
  have l1 : c1.length < 2 ^ 32 := by rw [← h1]; split <;> simpa [ForYou.Scoring.setFutureCentered] using l0
  obtain ⟨_, e6⟩ := s6 H D on c h hW c1 (t := t) (rf := rf)
  rw [seq_step _ _ _ _ _ _ _ rfl e6]
  generalize h2 : (if Arith.beq W.user_video_continuation ForYou.Scoring.zero then c1 else ForYou.Scoring.setUserVideoContinuation c1) = c2
  have l2 : c2.length < 2 ^ 32 := by rw [← h2]; split <;> simpa [ForYou.Scoring.setUserVideoContinuation] using l1
  obtain ⟨_, e7⟩ := s7 H D on c h c2 (by omega) (t := t) (rf := rf) (wf := wf)
  rw [seq_step _ _ _ _ _ _ _ rfl e7]
  have e : (if on then c2.map (ForYou.Scoring.setBonus H.rules) else c2) = cs := by
    rw [hcs, ← h2, ← h1, ← h0]
    simp only [prepared, ForYou.Scoring.vmInputs, List.map_map]
    cases on <;> rfl
  rw [e]
  clear e e5 e6 e7 h0 h1 h2 l0 l1 l2
  obtain ⟨_, e9⟩ := s9 H D on c cs (scoreV (score cs)) (t := t) (rf := rf) (wf := wf) (fm := fm)
  rw [let_step _ _ _ _ _ _ _ rfl (s8 H D on c cs _ (hs cs (.inl rfl))), seq_step _ _ _ _ _ _ _ rfl e9,
    let_step _ _ _ _ _ _ _ rfl (s10 H D on c hW cs _), let_step _ _ _ _ _ _ _ rfl (s11 H D on c cs _ _),
    seq_step _ _ _ _ _ _ _ rfl (s12 H D on c cs _ _)]
  unfold finish
  generalize hk : cached W cs = k at hs
  by_cases q : (k && !r.include_top_heads) = true
  · have q' := q
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at q'
    obtain ⟨rfl, q2⟩ := q'
    rw [ret_step _ _ _ _ _ _ _ rfl (s13_ret H D on c hv hr cs (score cs) q2), ite_eq_left q]
    refine ⟨_, ?_, .inr rfl⟩; rfl
  · have q1 : (k && !r.include_top_heads) = false := by simpa using q
    rw [seq_step _ _ _ _ _ _ _ rfl (s13_go H D on c hr cs _ k q1), ite_eq_right q,
      let_step _ _ _ _ _ _ _ rfl (s14 H D on c cs _ k), let_step _ _ _ _ _ _ _ rfl (s15 H D on c cs _ k),
      let_step _ _ _ _ _ _ _ rfl (s16 H D on c hv hr cs _ k head hh)]
    by_cases z : k = true ∨ H.debias = none
    · have z' : (k || H.debias.isNone) = true := by simpa using z
      rw [ret_step _ _ _ _ _ _ _ rfl (s17_ret H D on c hv cs (score cs) k _ z)]
      simp only [z', ite_true]
      refine ⟨_, ?_, .inr rfl⟩; rfl
    · have z' : (k || H.debias.isNone) = false := by cases k <;> cases hd : H.debias <;> simp [hd] at z ⊢
      obtain ⟨k0, d⟩ : k = false ∧ H.debias.isSome := by cases k <;> cases hd : H.debias <;> simp [hd] at z ⊢
      subst k0
      obtain ⟨l, hd⟩ := Option.isSome_iff_exists.mp d
      have hs' := hs (H.debias.getD cs) (.inr ⟨by rw [hd]; rfl, rfl⟩)
      rw [seq_step _ _ _ _ _ _ _ rfl (s17_go H D on c cs _ _ d), let_step _ _ _ _ _ _ _ rfl (s18 H D on c cs _ _ _ false hs'),
        last_step _ _ _ rfl, s19 H D on c hv cs _ _ false _]
      simp only [z', ite_false, Bool.false_eq_true]
      refine ⟨_, ?_, .inl rfl⟩; rfl

/-- `ScoringInputs.try_eq` for such a message. -/
theorem try_eq (h : Reads fm m) (H : Host α) {V : Val α} {rf : List (String × Val α)} (er : V = .struct "RankRequest" rf) {t : List (String × Val α)} {x : Bool} (c : ForYou.Scoring.Ctx α)
    (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hr : ReqHas rf r) (e2 : contextFn fm H.clock [V, paramsV t] = .ok (ctxV c, [none, none]))
    (e4 : candidateFn fm [V, paramsV t, W.enc] = .ok (candsV (r.candidates.map fun c => ForYou.Scoring.candInput (toW W) x c.2), [none, none, none]))
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none])) (hl : r.candidates.length < 2 ^ 32)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = prepared W x (if on then some H.rules else none) r ∨
        (some l = H.debias ∧ cached W (prepared W x (if on then some H.rules else none) r) = false) →
      H.scores [W.enc, ctxV c, candsV l] =
        .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    tryFn fm H [V, .some (paramsV t), rulesV on, D] = .ok (.ctor "Ok"
      [outputV hv (finish W r score head (prepared W x (if on then some H.rules else none) r) H.debias)], [none, none, none, none]) := by
  obtain ⟨s, d, e⟩ := listed_eq h H er c r W D on hv hr e2 e4 hw hl _ rfl score head hs hh
  have shape : ∃ n ps rt, computeOrFallback = .fn n ps rt (.blk listed) ∧ strict false (.blk listed) = true ∧
      frame ps [V, .some (paramsV t), rulesV on, D] = some [("req", .val V), ("params", .val (.some (paramsV t))),
        ("author_rules", .val (rulesV on)), ("debias", .val D)] ∧
      finals ps [("req", .val V), ("params", .val (.some (paramsV t))),
        ("author_rules", .val (rulesV on)), ("debias", .val D)] = some [none, none, none, none] :=
    ⟨_, _, _, rfl, by decide +kernel, rfl, rfl⟩
  obtain ⟨n, ps, rt, e0, e1, e2, e3⟩ := shape
  unfold tryFn
  rw [e0]
  have nm : ∀ a, named "Self" (.ctor "Ok" [a] : Val α) = .ctor "Ok" [a] := fun _ => rfl
  rw [← nm]
  refine call_ok (s := [("debias", .val D), ("author_rules", .val (rulesV on)), ("params", .val (.some (paramsV t))), ("req", .val V)])
    e1 e2 ?_ e3
  rcases e with e | e
  · left; simp only [eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e, Res.pop]
    exact congrArg _ d
  · right; simp only [eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, e, Res.pop]
    exact congrArg _ d


/-- `compute` on such a message. -/
theorem entry_message (h : Reads fm m) (H : Host α) {V : Val α} {rf : List (String × Val α)} (er : V = .struct "RankRequest" rf) {t : List (String × Val α)} {x : Bool}
    (c : ForYou.Scoring.Ctx α) (r : Req α) (W : Bridge.Weights α) (D : Val α) (on : Bool) (hv : List (String × α × α) → Val α)
    (hr : ReqHas rf r) (e2 : contextFn fm H.clock [V, paramsV t] = .ok (ctxV c, [none, none]))
    (e4 : candidateFn fm [V, paramsV t, W.enc] = .ok (candsV (r.candidates.map fun c => ForYou.Scoring.candInput (toW W) x c.2), [none, none, none]))
    (hw : H.weights [paramsV t, u64 r.viewer_id] = .ok (W.enc, [none, none])) (hl : r.candidates.length < 2 ^ 32)
    (score : List (Cand α) → ForYou.Scoring.Out α) (head : Cand α → List (String × α × α))
    (hs : ∀ l, l = prepared W x (if on then some H.rules else none) r ∨
        (some l = H.debias ∧ cached W (prepared W x (if on then some H.rules else none) r) = false) →
      H.scores [W.enc, ctxV c, candsV l] = .ok (scoreV (score l), [none, none, none]))
    (hh : ∀ c, H.heads [W.enc, candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none])) :
    computeFn fm H [V, .some (paramsV t), rulesV on, .bool true, D] = .ok (.some
      (outputV hv (finish W r score head (prepared W x (if on then some H.rules else none) r) H.debias)), [none, none, none, none, none]) :=
  compute_on fm _ _ _ _ _ hv _ (try_eq h H er c r W D on hv hr e2 e4 hw hl score head hs hh)

section
open LocalValueProof
open Bridge (Inputs UnitOrdered plainCtx)
open Bridge.Machine hiding baseM
/-- **The parsed `compute` of the ranker on the message itself.** `LocalValue.ranker_source` with the same proof, for the message in place of the short encoding. -/
theorem stage_read (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (q : Request α) (is : List (Item α)) (hr : q.req.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool q.allHeads] = .ok (hv (head c), [none, none, none]))
    (hid : q.viewerId < 2 ^ 64) (hnow : 0 ≤ q.req.now H.clock ∧ q.req.now H.clock < 2 ^ 63) (hl : q.rows.length < 2 ^ 32) (o : α)
    (hc : (if q.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p) = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ∃ v : ForYou.Scoring.VmOut α, ScoringInputs.computeFn fm H [q.seen, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
        .ok (.some (ScoringInputs.outputV hv v), [none, none, none, none, none]) ∧
      v.toOut = rankerOut m K (ctxS o) x (if on then some H.rules else none) is ∧ v.debiased = false := by
  have e2 := context_read R ht q H.clock hid hnow
  have e4 := inputs_read R ht q (rankW fm K) (by omega)
  rw [hc] at e2
  have hr' : ReqHas _ q.req := ⟨show Bridge.assoc "viewer_id" (match q.enc with | .struct _ fs => fs | _ => []) = _ from by simp [Request.enc, Request.req, sir],
    by simp [Request.enc, Request.req, sir], by simp [Request.enc, Request.req, sir]⟩
  generalize hR : q.req = r at *
  have hl : r.candidates.length < 2 ^ 32 := by rw [← hR]; simpa [Request.req] using hl
  have hall : q.allHeads = r.include_all_heads := by rw [← hR]; rfl
  rw [hall] at hh
  have prep : ScoringInputs.prepared (rankW fm K) x (if on then some H.rules else none) r = farInputs K x (if on then some H.rules else none) is := by
    unfold ScoringInputs.prepared farInputs; rw [rank_reads R, hr]
  have w : H.weights [ScoringInputs.paramsV t, u64 r.viewer_id] = .ok ((rankW fm K).enc, [none, none]) := by
    rw [hw]; unfold rankerWeights ScoringInputs.linked ScoringInputs.paramsV
    rw [weights_from_params_run S off]; rfl
  have e4 : candidateFn fm [q.seen, paramsV t, (rankW fm K).enc] = .ok (candsV (r.candidates.map fun c =>
      ForYou.Scoring.candInput (toW (rankW fm K)) x c.2), [none, none, none]) := by rw [e4, ← hR]; simp only [Request.req, candsV, List.map_map]; rfl
  have run := entry_message R H (V := q.seen) rfl (ctxS o) r (rankW fm K) D on hv hr' e2 e4 w hl
    (fun l => ForYou.Scoring.valueScores m (rankS K) (ctxS o) l) head (by
      intro l h
      have hl : l = farInputs K x (if on then some H.rules else none) is := by
        rcases h with h | ⟨h, -⟩
        · rw [h, prep]
        · rw [hd] at h; cases h
      subst hl
      generalize hf : farInputs K x (if on then some H.rules else none) is = far at sorts ⊢
      have back : (far.map ScoringInputs.ofC).map toC = far := by rw [List.map_map]; exact (List.map_congr_left fun c _ => ScoringInputs.toC_ofC c).trans (List.map_id'' (fun _ => rfl) far)
      have each := far_each K x (if on then some H.rules else none) is
      rw [hf] at each
      have text := scores_run R T h01 (rankW fm K) o (far.map ScoringInputs.ofC) pre div
        (by
          rw [back]
          have : (far.map ScoringInputs.ofC).map (baseM m (rankW fm K)) = far.map fun c =>
              ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K) := by
            rw [List.map_map]; refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp, baseM, weightM, ScoringInputs.toC_ofC, rank_reads R]; rfl
          rw [this]; exact sorts)
        (by
          intro c hc k hk
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          rw [each] at hc'
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
          exact hlift i hi k hk)
        (by
          have : (far.map ScoringInputs.ofC).map (·.author_id) = is.map (·.post.author_id) := by rw [each, List.map_map, List.map_map]; rfl
          rw [this]; exact hn)
      rw [back, rank_reads R] at text
      rw [hs]
      unfold rankerScores ScoringInputs.linked
      have e1 : ScoringInputs.candsV far = .list ((far.map ScoringInputs.ofC).map Inputs.enc) := by
        unfold ScoringInputs.candsV; rw [List.map_map]; rfl
      have e2 : ScoringInputs.ctxV (ctxS o) = plainCtx o := rfl
      rw [e1, e2, text]; rfl) hh
  rw [prep, hd] at run
  refine ⟨_, run, ?_, ?_⟩
  · unfold ScoringInputs.finish; simp only [Option.isNone_none, Bool.or_true, ite_true]
    generalize (ScoringInputs.cached (rankW fm K) (farInputs K x _ is) && !r.include_top_heads) = z; cases z <;> rfl
  · unfold ScoringInputs.finish; simp only [Option.isNone_none, Bool.or_true, ite_true]
    generalize (ScoringInputs.cached (rankW fm K) (farInputs K x _ is) && !r.include_top_heads) = z; cases z <;> rfl
end

end RequestPathProof
