import ReplyPathProof.Results
import LocalValue

/-!
The parsed `rank`, joined to the parsed `compute` of `ScoringInputs.lean`, to the pool of `LocalValue.lean` and to the scorer stage of
`RankerOutcome.lean`.
-/
namespace ReplyPathProof
open Bridge Bridge.Machine
open LocalValueProof
open ScoringInputs (Ans Fn Req Sent)
open OutcomeProof (Row)
open ForYou.Scoring (Arith Libm VmOut)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

/-! ## 1. The parsed `compute` -/

/-- `value_model::compute` is the parsed one. It is given the request without the three fields that only `rank` reads. -/
def linkCompute (fm : FloatModel α) (H : ScoringInputs.Host α) : Fn α := fun vs => match vs with
  | req :: rest => ScoringInputs.computeFn fm H (narrow req :: rest)
  | [] => .stuck "compute"

/-- Without parameters there is no value model, asked for or not. -/
theorem computes_none {O : Outside α} {H : ScoringInputs.Host α} (h : O.compute = linkCompute fm H) (v : Server α) (q : Call α) (D : Val α) (w : Bool) :
    Computes O v q D none w none := by
  unfold Computes; rw [h]
  show ScoringInputs.computeFn fm H [narrow q.enc, .none, ScoringInputs.rulesV v.config, .bool w, D] = _
  rw [narrow_enc]
  cases w with
  | false => exact ScoringInputs.compute_off fm _ _ _ _ _
  | true => exact ScoringInputs.entry_missing fm H q.core D v.config

/-- The value model's answer for a pool. -/
def outOf (m : Libm α) (K : Knobs α) (ctx : ForYou.Scoring.Ctx α) (x : Bool) (rules : Option (Nat → α)) (is : List (Item α)) (withHeads : Bool)
    (head : ForYou.Scoring.Cand α → List (String × α × α)) : VmOut α :=
  ⟨rankerOut m K ctx x rules is, false, if withHeads then some ((farInputs K x rules is).map head) else none⟩

/-- `LocalValue.ranker_source` with the reported heads. The proof is the one of `LocalValueProof.ranker_run`. -/
theorem ranker_full (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (H : ScoringInputs.Host α) (hw : H.weights = rankerWeights fm)
    (hs : H.scores = rankerScores fm) (hd : H.debias = none) {t : List (String × Val α)} {K : Knobs α} (S : Full t K)
    (off : fm.le K.sigma (fm.lit 0 1) = true) {p : ForYou.Scoring.CtxParams α} {x : Bool} (ht : ScoringInputs.Table t p x)
    (r : ScoringInputs.Req α) (is : List (Item α)) (hr : r.candidates.map (·.2) = rows K is) (D : Val α) (on : Bool)
    (hv : List (String × α × α) → Val α) (head : ForYou.Scoring.Cand α → List (String × α × α))
    (hh : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool r.include_all_heads] = .ok (hv (head c), [none, none, none]))
    (hid : r.viewer_id < 2 ^ 64) (hnow : 0 ≤ r.now H.clock ∧ r.now H.clock < 2 ^ 63) (hl : r.candidates.length < 2 ^ 32) (o : α)
    (hc : ForYou.Scoring.scoringContext p r.topic r.viewer_id (r.now H.clock) r.following = ctxS o)
    (pre : K.raw.multiplier_pre_offset = false) (div : K.raw.enable_author_diversity = true)
    (hn : ∀ a, (is.map (·.post.author_id)).count a < 128) (hlift : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32)
    (sorts : let far := farInputs K x (if on then some H.rules else none) is
      SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))) :
    ScoringInputs.computeFn fm H [ScoringInputs.reqV r, .some (ScoringInputs.paramsV t), ScoringInputs.rulesV on, .bool true, D] =
      .ok (.some (ScoringInputs.outputV hv (outOf m K (ctxS o) x (if on then some H.rules else none) is r.include_top_heads head)), [none, none, none, none, none]) := by
  have prep : ScoringInputs.prepared (rankW fm K) x (if on then some H.rules else none) r = farInputs K x (if on then some H.rules else none) is := by
    unfold ScoringInputs.prepared farInputs; rw [rank_reads R, hr]
  have w : H.weights [ScoringInputs.paramsV t, u64 r.viewer_id] = .ok ((rankW fm K).enc, [none, none]) := by
    rw [hw]; unfold rankerWeights ScoringInputs.linked ScoringInputs.paramsV
    rw [weights_from_params_run S off]; rfl
  have run := ScoringInputs.entry_run R H ht r (rankW fm K) D on hv w hid hnow hl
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
          have : (far.map ScoringInputs.ofC).map (LocalValueProof.baseM m (rankW fm K)) = far.map fun c =>
              ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K) := by
            rw [List.map_map]; refine List.map_congr_left fun c _ => ?_
            simp only [Function.comp, LocalValueProof.baseM, LocalValueProof.weightM, ScoringInputs.toC_ofC, rank_reads R]; rfl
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
      rw [hs, hc]
      unfold rankerScores ScoringInputs.linked
      have e1 : ScoringInputs.candsV far = .list ((far.map ScoringInputs.ofC).map Inputs.enc) := by
        unfold ScoringInputs.candsV; rw [List.map_map]; rfl
      have e2 : ScoringInputs.ctxV (ctxS o) = plainCtx o := rfl
      rw [e1, e2, text]; rfl) hh
  rw [prep, hd] at run
  rw [run]
  unfold ScoringInputs.finish outOf; simp only [Option.isNone_none, Bool.or_true, ite_true, Option.getD_none]
  generalize ScoringInputs.cached (rankW fm K) (farInputs K x _ is) = z
  cases z <;> cases r.include_top_heads <;> rfl

/-! ## 2. The server without a config, which is the release default -/

/-- The rows that copy the scores of the request. A post that came without a score gets `0.0`. -/
def copies (fm : FloatModel α) (cs : List (Sent α)) : List (Row α) := cs.map fun c => ⟨c.2.tweet_id, c.2.score.getD (fm.lit 0 1), none, []⟩

theorem copies_eq (fm : FloatModel α) (cs : List (Sent α)) : rowsOf none cs (filled fm (before none cs)) = copies fm cs := by
  refine List.ext_getElem? fun i => ?_
  rw [row_at]
  simp only [filled, before, copies, List.getElem?_map]
  cases cs[i]? <;> rfl

/-- **No config and no DPP: `rank` copies.** One row for each post, in order, with the score that was sent, no weighted score and no heads. -/
theorem no_config {O : Outside α} {H : ScoringInputs.Host α} (link : O.compute = linkCompute fm H) {v : Server α} (c : v.config = false) (d : v.dpp = none)
    (q : Call α) (D : Val α) : rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((copies fm q.core.candidates).map Row.enc)], [none, none]) := by
  have r : resolved O v q = none := by simp [resolved, c]
  rw [plain_run fm O v q D (k := none) (by rw [r]; trivial) (by simp [usesDpp, d]) (vm := none) (by rw [r]; exact computes_none link v q D _)]
  have l : (filled fm (before none q.core.candidates)).length = q.core.candidates.length := by simp [filled, before]
  simp only [plain, chain_none, reply, l, Nat.min_self, (Even.none _).covers, ite_true, copies_eq, told]

/-! ## 3. The server with a config -/

/-- A config, no DPP, no debias, and stages that leave the value model's scores alone. The conditions on numbers are those of
`LocalValue.ranker_source`. -/
structure Values (fm : FloatModel α) (m : Libm α) (O : Outside α) (H : ScoringInputs.Host α) (v : Server α) (q : Call α) (D : Val α) (K : Knobs α) (k : Switches α)
    (o : α) (x : Bool) (is : List (Item α)) (head : ForYou.Scoring.Cand α → List (String × α × α)) : Prop where
  link : O.compute = linkCompute fm H
  weights : H.weights = rankerWeights fm
  scores : H.scores = rankerScores fm
  debias : H.debias = none
  config : v.config = true
  table : ∃ t p, resolved O v q = some t ∧ Full t K ∧ Has t k ∧ ScoringInputs.Table t p x ∧
    ForYou.Scoring.scoringContext p q.core.topic q.core.viewer_id (q.core.now H.clock) q.core.following = ctxS o
  asked : wants q (some k) = true
  no_dpp : usesDpp v q (some k) = false
  sigma : fm.le K.sigma (fm.lit 0 1) = true
  /-- The request is about this pool. -/
  pool : q.core.candidates.map (·.2) = rows K is
  heads : ∀ c, H.heads [(rankW fm K).enc, ScoringInputs.candV c, .bool q.core.include_all_heads] = .ok (headsV (head c), [none, none, none])
  viewer : q.core.viewer_id < 2 ^ 64
  now : 0 ≤ q.core.now H.clock ∧ q.core.now H.clock < 2 ^ 63
  size : q.core.candidates.length < 2 ^ 32
  pre : K.raw.multiplier_pre_offset = false
  diversity : K.raw.enable_author_diversity = true
  authors : ∀ a, (is.map (·.post.author_id)).count a < 128
  lifts : ∀ i ∈ is, ∀ k, i.lift = some k → k < 2 ^ 32
  sorts : let far := farInputs K x (some H.rules) is
    SortableOn fm (ForYou.Scoring.coldStart far (far.map fun c => ForYou.Scoring.addBonus (ForYou.Scoring.baseWeighted m (rankS K) c) c.author_exploration_bonus (rankS K)))
  /-- Demotion, content dedup and the critic change nothing. `chain_quiet` and `chain_dedup` give this. -/
  still : chain fm O (some k) ((rankerOut m K (ctxS o) x (some H.rules) is).scores.map some) = .ok ((rankerOut m K (ctxS o) x (some H.rules) is).scores.map some)

/-- The rows of the value model: the final score, the weighted score, and the heads if the request asks for them. -/
def scoredRows (out : VmOut α) (cs : List (Sent α)) : List (Row α) := rowsOf (some out) cs out.scores

/-- **With a config: `rank` answers with the value-model stage of this pool**, one row for each post in order. -/
theorem with_config (R : Bridge.Machine.Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) {O : Outside α} {H : ScoringInputs.Host α} {v : Server α} {q : Call α} {D : Val α}
    {K : Knobs α} {k : Switches α} {o : α} {x : Bool} {is : List (Item α)} {head : ForYou.Scoring.Cand α → List (String × α × α)} (V : Values fm m O H v q D K k o x is head) :
    let out := outOf m K (ctxS o) x (some H.rules) is q.core.include_top_heads head
    rankFn fm O [q.enc, v.enc D] = .ok (.ctor "Ok" [.list ((scoredRows out q.core.candidates).map Row.enc)], [none, none]) ∧
      OneEach q.core.candidates (scoredRows out q.core.candidates) := by
  intro out
  obtain ⟨t, p, rt, full, has, tab, ctx⟩ := V.table
  have run := ranker_full R T h01 H V.weights V.scores V.debias full V.sigma tab q.core is V.pool D true headsV head V.heads V.viewer V.now V.size o ctx V.pre V.diversity
    V.authors V.lifts V.sorts
  have c : Computes O v q D (some t) (wants q (some k)) (some out) := by
    unfold Computes; rw [V.link, V.config, V.asked]; exact run
  have n : is.length = q.core.candidates.length := by have := congrArg List.length V.pool; simpa [rows] using this.symm
  obtain ⟨l1, l2⟩ := ranker_lengths m K (ctxS o) x (some H.rules) is
  have E : Even (some out) q.core.candidates.length := by
    refine ⟨?_, ?_, ?_⟩
    · intro v e; cases e; exact l1.trans n
    · intro v e; cases e; exact l2.trans n
    · intro v h e eh; cases e
      show h.length = _
      have eh : (if q.core.include_top_heads then some ((farInputs K x (some H.rules) is).map head) else none) = some h := eh
      split at eh
      · cases eh; rw [List.length_map, far_each, List.length_map]; exact n
      · cases eh
  have f : ∀ l : List α, filled fm (l.map some) = l := fun l => by
    unfold filled; rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id' l)
  have le : q.core.candidates.length ≤ out.scores.length := by rw [show out.scores.length = _ from l1.trans n]; exact Nat.le_refl _
  refine ⟨?_, (one_each _ _ _).mpr le⟩
  rw [plain_run fm O v q D (k := some k) (by rw [rt]; exact has) V.no_dpp (vm := some out) (by rw [rt]; exact c)]
  have st : chain fm O (some k) (before (some out) q.core.candidates) = .ok (out.scores.map some) := V.still
  have cov : Covers (some out) (min q.core.candidates.length out.scores.length) := by rw [Nat.min_eq_left le]; exact E.covers
  simp only [plain, st, f, reply, cov, ite_true, told]; rfl

end ReplyPathProof
