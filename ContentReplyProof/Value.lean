import ContentReplyProof.Rows

/-!
The value model is the parsed one: `Setting` for a server that computes the scores itself.

`Setting` takes the answer of the value model as given. Here it is derived, for a server without debias, under the conditions of `LocalValue.ranker_source` on the numbers.
-/
namespace ContentReplyProof
open Bridge (Val FloatModel assoc optV)

section
open RequestPathProof (context_read inputs_read entry_message plainContext)
open ScoringInputs
open LocalValueProof
open ReplyPathProof (outOf)
open Bridge (Val FloatModel u64 u32V i32V i64V usz optV boolV Inputs UnitOrdered plainCtx)
open ForYou.Scoring (Arith Libm Cand)
open Bridge.Machine hiding baseM
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- The parsed `compute` on the message: `RequestPathProof.stage_read` with the reported heads, with the same proof. -/
theorem compute_message (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (q : Wire α) (is : List (Item α)) (hr : q.req.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool q.allHeads] = .ok (hv (head c), [none, none, none]))
    (hid : q.viewerId < 2 ^ 64) (hnow : 0 ≤ q.req.now H.clock ∧ q.req.now H.clock < 2 ^ 63) (hl : q.rows.length < 2 ^ 32) (o : α)
    (hc : (if q.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p) = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ScoringInputs.computeFn fm H [q.seen, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
      .ok (.some (ScoringInputs.outputV hv (outOf m K (ctxS o) x (if on then some H.rules else none) is q.topHeads head)), [none, none, none, none, none]) := by
  have e2 := context_read R ht q H.clock hid hnow
  have e4 := inputs_read R ht q (rankW fm K) (by omega)
  rw [hc] at e2
  have hr' : ReqHas _ q.req := ⟨show Bridge.assoc "viewer_id" (match q.enc with | .struct _ fs => fs | _ => []) = _ from by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir],
    by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir], by simp [RequestPathProof.Request.enc, RequestPathProof.Request.req, sir]⟩
  generalize hR : q.req = r at *
  have hl : r.candidates.length < 2 ^ 32 := by rw [← hR]; simpa [RequestPathProof.Request.req] using hl
  have hall : q.allHeads = r.include_all_heads := by rw [← hR]; rfl
  rw [hall] at hh
  have prep : ScoringInputs.prepared (rankW fm K) x (if on then some H.rules else none) r = farInputs K x (if on then some H.rules else none) is := by
    unfold ScoringInputs.prepared farInputs; rw [rank_reads R, hr]
  have w : H.weights [ScoringInputs.paramsV t, u64 r.viewer_id] = .ok ((rankW fm K).enc, [none, none]) := by
    rw [hw]; unfold rankerWeights ScoringInputs.linked ScoringInputs.paramsV
    rw [weights_from_params_run S off]; rfl
  have e4 : candidateFn fm [q.seen, paramsV t, (rankW fm K).enc] = .ok (candsV (r.candidates.map fun c =>
      ForYou.Scoring.candInput (toW (rankW fm K)) x c.2), [none, none, none]) := by rw [e4, ← hR]; simp only [RequestPathProof.Request.req, candsV, List.map_map]; rfl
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
  rw [run]
  have ht : q.topHeads = r.include_top_heads := by rw [← hR]; rfl
  rw [ht]
  unfold ScoringInputs.finish outOf; simp only [Option.isNone_none, Bool.or_true, ite_true, Option.getD_none]
  generalize ScoringInputs.cached (rankW fm K) (farInputs K x _ is) = z
  cases z <;> cases r.include_top_heads <;> rfl
end

open Bridge (UnitOrdered)
open Bridge.Machine (Reads Totals ctxS SortableOn)
open ReplyPathProof (Outside Server Switches Has dppOn headsV outOf Even)
open RequestPathProof (plainContext)
open LocalValueProof (Item Knobs Full rows rankS rankW rankerWeights rankerScores farInputs far_each ranker_lengths)
open ForYou.Scoring (Arith Libm VmOut Cand)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-- **A server with the parsed value model, for one message.** `is` are the posts with the scores that were sent, `K` are the weights, `w` is the weight for posts from out of network, and `x` is the
switch that clears the predictions of marked posts. -/
structure Values (fm : FloatModel α) (m : Libm α) (O : Outside α) (H : ScoringInputs.Host α) (v : Server α) (r : Wire α) (K : Knobs α) (k : Switches α) (w : α) (x : Bool)
    (is : List (Item α)) (head : Cand α → List (String × α × α)) : Prop where
  link : O.compute = ScoringInputs.computeFn fm H
  weights : H.weights = rankerWeights fm
  scores : H.scores = rankerScores fm
  debias : H.debias = none
  heads : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool r.allHeads] = .ok (headsV (head c), [none, none, none])
  config : v.config = true
  no_dpp : (v.dpp.isSome && dppOn (some k) r.topicRequest) = false
  full : Full (tableFor O r) K
  has : Has (tableFor O r) k
  context : ∃ p, ScoringInputs.Table (tableFor O r) p x ∧ (if r.topicRequest then { effective_oon_weight := p.topic_oon } else plainContext p) = ctxS w
  demotion : k.demotion = false
  critic : Idle fm k
  dedup : k.dedup = true
  sigma : fm.le K.sigma (fm.lit 0 1) = true
  /-- The message is about these posts. -/
  pool : r.req.candidates.map (·.2) = rows K is
  viewer : r.viewerId < 2 ^ 64
  now : 0 ≤ r.req.now H.clock ∧ r.req.now H.clock < 2 ^ 63
  size : r.rows.length < 2 ^ 32
  pre : K.raw.multiplier_pre_offset = false
  diversity : K.raw.enable_author_diversity = true
  authors : ∀ a, (is.map (·.post.author_id)).count a < 128
  lifts : ∀ i ∈ is, ∀ n, i.lift = some n → n < 2 ^ 32
  /-- The sorts of the value model get no NaN. -/
  sorts : let far := farInputs K x (some H.rules) is
    SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))

/-- What the value model gives for a message. -/
def valued (m : Libm α) (K : Knobs α) (w : α) (x : Bool) (rules : Nat → α) (is : List (Item α)) (head : Cand α → List (String × α × α)) (r : Wire α) : VmOut α :=
  outOf m K (ctxS w) x (some rules) is r.topHeads head

/-- **`Setting` holds with the parsed value model.** Its answer is no assumption then. -/
theorem values_set (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) {O : Outside α} {H : ScoringInputs.Host α} {v : Server α} {r : Wire α} {K : Knobs α} {k : Switches α} {w : α}
    {x : Bool} {is : List (Item α)} {head : Cand α → List (String × α × α)} (V : Values fm m O H v r K k w x is head) (D : Val α) :
    Setting fm O v r D k (some (valued m K w x H.rules is head r)) where
  config := V.config
  no_dpp := V.no_dpp
  has := V.has
  demotion := V.demotion
  critic := V.critic
  dedup := V.dedup
  model := by
    obtain ⟨p, tab, ctx⟩ := V.context
    have run := compute_message R T h01 H V.weights V.scores V.debias V.full V.sigma tab r is V.pool D true headsV head V.heads V.viewer V.now V.size w ctx V.pre V.diversity V.authors V.lifts V.sorts
    rw [V.link]; exact run
  even := by
    have n : is.length = r.rows.length := by have := congrArg List.length V.pool; simpa [rows, RequestPathProof.Request.req] using this.symm
    obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS w) x (some H.rules) is
    refine ⟨?_, ?_, ?_⟩
    · intro v e; cases e; exact l1.trans n
    · intro v e; cases e; exact l2.trans n
    · intro v h e eh; cases e
      show h.length = _
      have eh : (if r.topHeads then some ((farInputs K x (some H.rules) is).map head) else none) = some h := eh
      split at eh
      · cases eh; rw [List.length_map, far_each, List.length_map]; exact n
      · cases eh
  few := by have := V.size; omega

end ContentReplyProof
