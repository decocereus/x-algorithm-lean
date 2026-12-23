import MachineBridge

/-!
`fuse_heads` in both modes, and `compute_value_scores` in both modes, run from their text.

`Bridge/Fusion.lean` and `MachineBridge.lean` do this for the additive mode, where the multiplicative branch is any function.
Here that branch is the parsed `multiplicative_score`, with the parsed `skip_score`, `engage_sum` and `time_factor`.
-/
namespace LocalValueProof
open Bridge Bridge.Src Bridge.Machine
open ForYou (Scoring.Arith Scoring.Libm)
open ForYou.Scoring (Arith Libm)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α] {fm : FloatModel α} {m : Libm α}

def skipFn (fm : FloatModel α) := callFn { fm, consts := vmConsts fm } "Self" skipScore
def engageFn (fm : FloatModel α) := callFn { fm, fns := [("weighted_terms", termsFn fm)] } "Self" engageSum
def timeFn (fm : FloatModel α) := callFn { fm, fns := [("apply", applyFn fm)] } "Self" timeFactor
/-- The parsed `multiplicative_score`. -/
def multFn (fm : FloatModel α) := callFn { fm, fns := [("engage_sum", engageFn fm), ("offset_score", offsetFn fm),
  ("skip_score", skipFn fm), ("time_factor", timeFn fm)] } "Self" multiplicativeScore

theorem skip_run (R : Reads fm m) (w : Weights α) (c : Inputs α) (s : Env α) :
    skipFn fm [.val w.enc, .val c.enc] s = .ok (.flt (ForYou.Scoring.skipScore m (toW w) (toC c))) s := by
  have e1 : fm.lit 10 1 = ForYou.Scoring.one := by rw [R.lit, R.one]
  have e0 : fm.lit 0 1 = ForYou.Scoring.zero := by rw [R.lit, R.zero]
  have hs : (toC c).phoenix_scores.not_dwelled_score = c.phoenix_scores.not_dwelled_score := rfl
  unfold ForYou.Scoring.skipScore
  rw [hs]
  cases h : c.phoenix_scores.not_dwelled_score with
  | none => simp [skipFn, rust, skipScore, h, e1]
  | some p =>
    have w1 : (toW w).not_dwelled_power_exponent = w.not_dwelled_power_exponent := rfl
    have w2 : (toW w).not_dwelled_power_offset = w.not_dwelled_power_offset := rfl
    simp only [w1, w2]
    cases h1 : (Arith.fin p : Bool) <;> cases h2 : (Arith.beq w.not_dwelled_power_exponent ForYou.Scoring.zero : Bool) <;>
      simp [skipFn, rust, skipScore, h, e1, e0, R.finite, R.eq, h1, h2, vmConsts, R.lit, R.add, R.max, R.powf,
        ForYou.Scoring.minPowerOffset, ForYou.Scoring.minSkipBase]

theorem time_run (R : Reads fm m) (w : Weights α) (c : Inputs α) (s : Env α) :
    timeFn fm [.val w.enc, .val c.enc] s = .ok (.flt (ForYou.Scoring.timeFactor (toW w) (toC c))) s := by
  have e1 : fm.lit 10 1 = ForYou.Scoring.one := by rw [R.lit, R.one]
  have e0 : fm.lit 0 1 = ForYou.Scoring.zero := by rw [R.lit, R.zero]
  simp [timeFn, rust, timeFactor, term, e1, e0, R.add, R.mul, R.max]
  rfl

theorem engage_run (R : Reads fm m) (h01 : UnitOrdered fm) (w : Weights α) (c : Inputs α) (s : Env α) :
    engageFn fm [.val w.enc, .val c.enc] s = .ok (.flt (ForYou.Scoring.engageSum (toW w) (toC c))) s := by
  simp [engageFn, rust, engageSum, terms_eq fm h01]
  rw [splitF_eq _ pairV (fun t => t.1 != "dwell_time" && t.1 != "not_dwelled")]
  · simp only [Res.lazy, bind_ok]
    simp [rust, -List.map_map]
    rw [mapF_eq _ pairV (·.2) .flt]
    · simp only [Res.lazy, bind_ok]
      have e : ForYou.Scoring.engageSum (toW w) (toC c) =
          ((((terms fm w c).filter fun t => t.1 != "dwell_time" && t.1 != "not_dwelled").map (·.2)).foldl fm.add fm.sum0) := by
        rw [terms_reads R, R.add, R.sum0]; rfl
      rw [e]
      obtain ⟨x, xs, h⟩ : ∃ x xs, ((terms fm w c).filter fun t => t.1 != "dwell_time" && t.1 != "not_dwelled").map (·.2) = x :: xs := by
        simp [terms]
      rw [h]
      simp only [List.map_cons]
      simp [rust, asFlts_map]
    · intro x _; simp [rust, pairV]
  · intro x _
    by_cases a : x.1 = "dwell_time" <;> by_cases b : x.1 = "not_dwelled" <;> simp [rust, pairV, a, b]

/-- The parsed `multiplicative_score`. -/
theorem mult_run (R : Reads fm m) (h01 : UnitOrdered fm) (w : Weights α) (c : Inputs α) (s : Env α) :
    multFn fm [.val w.enc, .val c.enc] s = .ok (.flt (ForYou.Scoring.multiplicativeScore m (toW w) (toC c))) s := by
  have e0 : fm.lit 0 1 = ForYou.Scoring.zero := by rw [R.lit, R.zero]
  have hb : (toW w).engage_bias = w.engage_bias := rfl
  unfold ForYou.Scoring.multiplicativeScore
  simp only [hb]
  cases h : (Arith.lt (Arith.add (ForYou.Scoring.engageSum (toW w) (toC c)) w.engage_bias) ForYou.Scoring.zero : Bool) <;>
    simp [multFn, rust, multiplicativeScore, engage_run R h01, skip_run R, time_run R, offset_reads R, R.add, R.lt, R.mul, e0, h]

/-- **`fuse_heads` in both modes** is `Scoring.fuseHeads`, for any arithmetic. -/
theorem fuse_run (R : Reads fm m) (h01 : UnitOrdered fm) (w : Weights α) (c : Inputs α) (s : Env α) :
    fuseFn fm (multFn fm) [.val w.enc, .val c.enc] s = .ok (.flt (ForYou.Scoring.fuseHeads m (toW w) (toC c))) s := by
  have hw : (toW w).multiplicative = w.multiplicative := rfl
  cases h : w.multiplicative with
  | false =>
    rw [fuseFn_eq fm h01 _ w c h s, offset_reads R, raw_reads R]
    simp only [ForYou.Scoring.fuseHeads, hw, h]; rfl
  | true => simp [fuseFn, fuseCtx, rust, fuseHeads, h, boolV, mult_run R h01, ForYou.Scoring.fuseHeads, hw]

/-! ## The whole scorer in either mode -/

/-- Without class factors in the query there is no class score, in either mode. -/
theorem class_run (w : Weights α) (o : α) (c : Inputs α) (x : α) (s : Env α) :
    classFn fm [.val w.enc, .val (ctxV o .none .none), .val c.enc, .val (.flt x)] s = .ok .none s := by
  cases hw : w.multiplicative with
  | false => exact class_eq fm w o c x hw s
  | true => simp [classFn, rust, classFactorScore, ctxV, hw, boolV]

/-- The weighted score that the parsed code uses: the cached one in additive mode. -/
def weightM (m : Libm α) (w : Weights α) (c : Inputs α) : α := ForYou.Scoring.baseWeighted m (toW w) (toC c)
def baseM (m : Libm α) (w : Weights α) (c : Inputs α) : α := ForYou.Scoring.addBonus (weightM m w c) c.author_exploration_bonus (toW w)

/-- `MachineBridge.adjusted_on` for both modes. The proof is that one, with `fuse_run` in place of the additive `fuseFn_eq`. -/
theorem adjusted_run (R : Reads fm m) (h01 : UnitOrdered fm) (w : Weights α) (o : α) (cs : List (Inputs α)) (f : Fun α) (b : Bool)
    (adj : List α) (hs : SortableOn fm adj) (s : Env α) (hp : w.multiplier_pre_offset = false) (he : w.enable_author_diversity = true)
    (hf : f [.list ((cs.map (baseM m w)).map .flt)] s = .ok (.list (adj.map .flt)) s)
    (hl : adj.length = cs.length) (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    callFn (scoresCtx fm (multFn fm)) "Self" scoresWithAdjustment
      [.val w.enc, .val (plainCtx o), .val (.list (cs.map Inputs.enc)), .fn b f] s =
    .ok (.struct "ValueScores"
      [("weighted", .list ((cs.map (weightM m w)).map .flt)),
       ("scores", .list ((adj.zip cs).zipIdx.map fun x => .flt (finalF fm w o cs adj x.2 x.1.2 x.1.1)))]) s := by
  simp [scoresCtx, rust, scoresWithAdjustment]
  rw [mapF_eq _ Inputs.enc (weightM m w) .flt]
  · simp only [Res.lazy, bind_ok]
    rw [ite_eq_right (by simp [Weights.enc, plainCtx, ctxV])]
    simp [rust, hp, -List.map_map]
    rw [zip_enc, mapF_eq _ (fun x : α × Inputs α => Val.tup [.flt x.1, x.2.enc])
      (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) .flt]
    · simp only [Res.lazy, bind_ok]
      have hz : ((cs.map (weightM m w)).zip cs).map
          (fun x => withBonus fm w x.1 x.2.author_exploration_bonus) = cs.map (baseM m w) := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [baseM, bonus_reads R]
      rw [hz]
      have hm := fun s => multipliers_on fm w o .none .none cs adj hs hl hn he s
      have hd : (cs.zipIdx.map fun x =>
          mulV (diversityF fm w (rankIn (cs.map (·.author_id)) (scoreOrder fm adj) x.2))
            (if oonSpec w x.1 then o else fm.lit 10 1)) = (pairsM fm w o cs adj).map pairM := by
        simp [pairsM, pairM]
      simp only [hd, show ctxV o .none .none = plainCtx o from rfl] at hm
      simp [rust, hf, hm, -List.map_map]
      rw [zip_enc Val.flt pairM, List.zipWith_map, zip_enc (fun p : α × (α × α) => Val.tup [.flt p.1, pairM p.2]) Inputs.enc,
        mapF_eq _ (fun x : (α × (α × α)) × Inputs α => Val.tup [.tup [.flt x.1.1, pairM x.1.2], x.2.enc])
        (fun x => fm.mul (fm.mul x.1.1 x.1.2.1) x.1.2.2) .flt]
      · simp only [Res.lazy, bind_ok]
        simp [rust, -List.map_map]
        refine ⟨by simp, ?_⟩
        apply List.ext_getElem (by simp [pairsM])
        intro i h1 h2
        simp [pairsM, finalF]
      · intro x _
        have hc := fun s => class_run (fm := fm) w o x.2 x.1.1 s
        simp only [show ctxV o .none .none = plainCtx o from rfl] at hc
        simp [rust, hc]
    · intro x _
      simp [rust, bonus_eq]
  · intro c _
    have fr := fun s => fuse_run R h01 w c s
    have e1 : (toC c).weighted_score = c.weighted_score := rfl
    have e2 : (toW w).multiplicative = w.multiplicative := rfl
    cases h : c.weighted_score <;> cases hw : w.multiplicative <;>
      simp [rust, h, hw, boolV, fr, weightM, ForYou.Scoring.baseWeighted, e1, e2]

/-- Without class factors the adjusted score is two products, in either mode. -/
theorem post_run (w : Weights α) (o : α) (c : Inputs α) (s d n : α) :
    ForYou.Scoring.postOffset (toW w) (ctxS o) s (toC c) ⟨d, n⟩ = Arith.mul (Arith.mul s d) n := by
  simp only [ForYou.Scoring.postOffset, ForYou.Scoring.classFactorScore, ctxS]
  cases (toW w).multiplicative <;> cases (toC c).in_network with
  | none => rfl
  | some b => cases b <;> rfl

/-- **The parsed `compute_value_scores` is `Scoring.valueScores` in both modes**, for any arithmetic, with multipliers after the
offset, author diversity on and no class factors. `MachineBridge.scores_reads` is this for the additive mode. -/
theorem scores_run (R : Reads fm m) (T : Totals fm) (h01 : UnitOrdered fm) (w : Weights α) (o : α) (cs : List (Inputs α))
    (hp : w.multiplier_pre_offset = false) (he : w.enable_author_diversity = true)
    (hs : SortableOn fm (ForYou.Scoring.coldStart (cs.map toC) (cs.map (baseM m w))))
    (hr : ∀ c ∈ cs, ∀ r, c.cold_start_lift_to_rank = .some r → r < 2 ^ 32) (hn : ∀ a, (cs.map (·.author_id)).count a < 128) :
    run (scoresFnCtx fm (multFn fm)) computeValueScores [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
      .some (outV (ForYou.Scoring.valueScores m (toW w) (ctxS o) (cs.map toC))) := by
  generalize ha : ForYou.Scoring.coldStart (cs.map toC) (cs.map (baseM m w)) = adj at hs
  have hl : adj.length = cs.length := by rw [← ha, ForYou.Scoring.cold_start_length]; simp
  have form : run (scoresFnCtx fm (multFn fm)) computeValueScores [w.enc, plainCtx o, .list (cs.map Inputs.enc)] =
      .some (.struct "ValueScores" [("weighted", .list ((cs.map (weightM m w)).map .flt)),
        ("scores", .list ((adj.zip cs).zipIdx.map fun x => .flt (finalF fm w o cs adj x.2 x.1.2 x.1.1)))]) := by
    have h := fun f b s hf => adjusted_run R h01 w o cs f b adj hs s hp he hf hl hn
    simp [run, scoresFnCtx, rust, computeValueScores]
    rw [adjustedFn, h]
    · simp [rust]
    · have hc := fun s => cold_on R T (cs.map (baseM m w)) cs (by simp) hr s
      rw [ha] at hc
      simp [rust, hc, -List.map_map]
  rw [form]
  have e1 : (toW w).multiplier_pre_offset = false := hp
  have e3 : (toW w).enable_author_diversity = true := he
  have e4 : List.zipWith (fun s (c : ForYou.Scoring.Cand α) => ForYou.Scoring.addBonus s c.author_exploration_bonus (toW w))
      ((cs.map toC).map (ForYou.Scoring.baseWeighted m (toW w))) (cs.map toC) = cs.map (baseM m w) := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp [baseM, weightM, toC]
  have e5 : (cs.map toC).map (·.author_id) = cs.map (·.author_id) := by rw [List.map_map]; rfl
  have e6 : (cs.map toC).map (ForYou.Scoring.baseWeighted m (toW w)) = cs.map (weightM m w) := by rw [List.map_map]; rfl
  simp only [ForYou.Scoring.valueScores, ForYou.Scoring.valueScoresWith, e1, Bool.false_eq_true, ite_false, e4, ha, outV]
  rw [e6]
  congr 6
  rw [ForYou.Scoring.multipliers, e3]
  simp only [ite_true, e5, counts_reads R _ _ (show adj.length = (cs.map (·.author_id)).length by simpa using hl)]
  apply List.ext_getElem (by simp [ForYou.Scoring.zip3, hl])
  intro i h1 h2
  have hi : i < cs.length := by simpa [hl] using h1
  simp only [ForYou.Scoring.zip3, List.getElem_map, List.getElem_zipWith, List.getElem_zip,
    List.getElem_zipIdx, List.getElem_range, post_run w o _, Nat.zero_add]
  simp only [finalF, R.mul, diversity_reads R, oon_reads, R.lit, R.one]
  rfl

end LocalValueProof
