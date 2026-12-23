import LocalValueProof.Compare

/-!
From raw sums to weighted scores, and from weighted scores to final scores.

A **weighted score** is the offset sum of one post. The **final score** of the ranker is that, lifted by cold start and multiplied by an
author factor and a network factor. The final score of the home mixer is only lifted.
-/
namespace LocalValueProof
open ForYou.Scoring ForYou.Scoring.Arith
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

/-! ## 1. Weighted scores that the ranker computes itself -/

theorem fuse_gap_additive (m : Libm Rat) (K : Knobs Rat) (h : (homeS K).multiplicative = false) (x bigV : Bool) (c : Post' Rat)
    (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat) (l : Option Nat) (b : Rat) :
    fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) =
      offsetScore (weightedScore (homeS K) (localInput (homeS K) bigV c) + gap K x bigV c P u f) (homeS K) := by
  rw [fuse_additive m _ _ (by rw [← same_mode]; exact h), raw_gap K x bigV, same_offset]

/-- **In additive mode the two weighted scores are equal exactly when the gap is zero**, and ordered as the gap is. -/
theorem fuse_order (m : Libm Rat) (K : Knobs Rat) (h : (homeS K).multiplicative = false) (hw : Healthy (homeS K)) (x bigV : Bool) (c : Post' Rat)
    (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat) (l : Option Nat) (b : Rat) :
    let far := fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b)
    let near := fuseHeads m (homeS K) (localInput (homeS K) bigV c)
    (far = near ↔ gap K x bigV c P u f = 0) ∧ (near < far ↔ 0 < gap K x bigV c P u f) := by
  intro far near
  have e1 : far = _ := fuse_gap_additive m K h x bigV c P u f o s l b
  have e2 : near = _ := fuse_additive m _ _ h
  have a := offset_le_iff _ hw (weightedScore (homeS K) (localInput (homeS K) bigV c) + gap K x bigV c P u f) (weightedScore (homeS K) (localInput (homeS K) bigV c))
  have b := offset_le_iff _ hw (weightedScore (homeS K) (localInput (homeS K) bigV c)) (weightedScore (homeS K) (localInput (homeS K) bigV c) + gap K x bigV c P u f)
  rw [← e1, ← e2] at a b
  constructor <;> constructor <;> intro h <;> grind

theorem heads_direct (K : Knobs Rat) (x bigV : Bool) (c : Post' Rat) (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat)
    (l : Option Nat) (b : Rat) (m : Libm Rat) :
    skipScore m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = skipScore m (homeS K) (localInput (homeS K) bigV c) ∧
    timeFactor (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = timeFactor (homeS K) (localInput (homeS K) bigV c) ∧
    engageSum (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = engageSum (homeS K) (localInput (homeS K) bigV c) + gap K x bigV c P u f := by
  have hr : (remote (rankS K) x (sent o s l P c) u f b).phoenix_scores = _ := heads_kept x P c.phoenix_scores
  refine ⟨?_, ?_, ?_⟩
  · unfold skipScore; rw [hr]; rfl
  · unfold timeFactor; rw [hr]; rfl
  · have g := raw_gap K x bigV c P u f o s l b
    rw [weighted_split, weighted_split, hr] at g
    have k1 : (rankS K).cont_dwell_time = (homeS K).cont_dwell_time := rfl
    have k2 : (rankS K).not_dwelled = (homeS K).not_dwelled := rfl
    have k3 : (localInput (homeS K) bigV c).phoenix_scores = c.phoenix_scores := rfl
    rw [k1, k2, k3] at g
    simp only at g
    grind

/-- **In multiplicative mode** the same gap is added to the engagement sum. The skip factor and the time factor are equal. -/
theorem fuse_gap_multiplicative (m : Libm Rat) (K : Knobs Rat) (h : (homeS K).multiplicative = true) (x bigV : Bool) (c : Post' Rat)
    (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat) (l : Option Nat) (b : Rat) :
    let near := localInput (homeS K) bigV c
    let engage := engageSum (homeS K) near + gap K x bigV c P u f + (homeS K).engage_bias
    fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) =
      offsetScore (if engage < 0 then engage else skipScore m (homeS K) near * engage * timeFactor (homeS K) near) (homeS K) := by
  intro near engage
  obtain ⟨e1, e2, e3⟩ := heads_direct K x bigV c P u f o s l b m
  have hb : (rankS K).engage_bias = (homeS K).engage_bias := rfl
  have hm : (rankS K).multiplicative = true := h
  simp only [fuseHeads, hm, ite_true, multiplicativeScore, e1, e2, e3, hb, same_offset]
  simp only [rat_add, rat_lt, rat_zero, rat_mul, decide_eq_true_eq]
  by_cases n : engage < 0
  · simp only [engage, near] at n ⊢; rw [ite_eq_left n, ite_eq_left n]
  · simp only [engage, near] at n ⊢; rw [ite_eq_right n, ite_eq_right n]

/-! ## 2. A pool -/

variable {α : Type} [Arith α]

/-- One post of the pool, with what the request adds: the local final score, the lift and the payload. -/
structure Item (α : Type) where
  post : Post' α
  score : α
  lift : Option Nat := none
  payload : Option (Payload α) := none

/-- The request row. `RequestShape::new` omits the cached weighted score exactly in multiplicative mode. -/
def Item.row (K : Knobs α) (i : Item α) : RankCand α := sent (homeS K).multiplicative i.score i.lift i.payload i.post
def rows (K : Knobs α) (is : List (Item α)) : List (RankCand α) := is.map (Item.row K)

/-- The local weighted scores. -/
def localScores (m : Libm α) (K : Knobs α) (bigV : Bool) (is : List (Item α)) : List α :=
  is.map fun i => localWeighted m (homeS K) bigV i.post
/-- **The local final scores**: weighted, then lifted by the recorded lift. `LocalValue.lean` shows that the author cold start does this. -/
def localFinal (m : Libm α) (K : Knobs α) (bigV : Bool) (is : List (Item α)) : List α :=
  coldStart (rows K is |>.map (candInput (rankS K) false)) (localScores m K bigV is)

/-- The ranker's inputs and its value-model stage. -/
def farInputs (K : Knobs α) (x : Bool) (rules : Option (Nat → α)) (is : List (Item α)) : List (Cand α) := vmInputs (rankS K) x rules (rows K is)
def rankerOut (m : Libm α) (K : Knobs α) (ctx : Ctx α) (x : Bool) (rules : Option (Nat → α)) (is : List (Item α)) : Out α :=
  valueScores m (rankS K) ctx (farInputs K x rules is)

theorem cold_start_lifts (cs ds : List (Cand α)) (s : List α) (h : cs.map (·.cold_start_lift_to_rank) = ds.map (·.cold_start_lift_to_rank)) :
    coldStart cs s = coldStart ds s := by
  have : firstLift cs = firstLift ds := by rw [ForYou.ScoreBounds.firstLift_map, ForYou.ScoreBounds.firstLift_map, h]
  unfold coldStart; rw [this]

/-- The weighted score of a post is the same number on both sides if both use a cached one, or if `Agree` holds. -/
def SameWeighted (K : Knobs α) (x bigV : Bool) (is : List (Item α)) (i : Item α) : Prop :=
  ((homeS K).multiplicative = false ∧ i.post.weighted_score.isSome = true) ∨
  Agree K x bigV i.post i.payload (poolVideo (rankS K) x (rows K is)) (poolFuture (rankS K) x (rows K is) (i.row K))

/-- What `inputs_each` gives for the rows of the request. -/
theorem far_each (K : Knobs α) (x : Bool) (rules : Option (Nat → α)) (is : List (Item α)) : farInputs K x rules is =
    is.map fun i => remote (rankS K) x (i.row K) (poolVideo (rankS K) x (rows K is)) (poolFuture (rankS K) x (rows K is) (i.row K)) (poolBonus rules (i.row K)) := by
  rw [farInputs, inputs_each]; simp only [rows, List.map_map]; rfl

/-- **Equal weighted scores**, in any arithmetic. -/
theorem weighted_same (m : Libm α) (K : Knobs α) (x bigV : Bool) (rules : Option (Nat → α)) (is : List (Item α))
    (h : ∀ i ∈ is, SameWeighted K x bigV is i) : (farInputs K x rules is).map (baseWeighted m (rankS K)) = localScores m K bigV is := by
  rw [far_each, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp]
  generalize hu : poolVideo (rankS K) x (rows K is) = u
  generalize hf : poolFuture (rankS K) x (rows K is) (i.row K) = f
  generalize poolBonus rules (i.row K) = b
  have cachedE : (remote (rankS K) x (i.row K) u f b).weighted_score = if (homeS K).multiplicative then none else i.post.weighted_score := rfl
  have modeE : (rankS K).multiplicative = (homeS K).multiplicative := rfl
  unfold baseWeighted localWeighted
  rw [cachedE, modeE]
  rcases h i hi with ⟨h1, h3⟩ | a
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
    rw [h1, hs]; rfl
  · rw [hu, hf] at a
    have e : fuseHeads m (rankS K) (remote (rankS K) x (i.row K) u f b) = fuseHeads m (homeS K) (localInput (homeS K) bigV i.post) :=
      agree_fuse a m _ i.score i.lift b
    rw [e]
    cases (homeS K).multiplicative <;> cases i.post.weighted_score <;> rfl

/-! ## 3. Final scores -/

/-- **The exact relation of the final scores.** If the weighted scores are the same numbers and no bonus is given, the ranker takes the local
final scores and multiplies each by its two factors. Nothing else differs. This holds in any arithmetic in which `0 == 0`. -/
theorem final_same (m : Libm α) (K : Knobs α) (ctx : Ctx α) (x bigV : Bool) (is : List (Item α)) (z : beq (zero : α) zero = true)
    (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i) :
    rankerOut m K ctx x none is =
      ⟨localScores m K bigV is, zip3 (postOffset (rankS K) ctx) (localFinal m K bigV is) (farInputs K x none is)
        (multipliers m (rankS K) ctx (farInputs K x none is) (localFinal m K bigV is))⟩ := by
  have w := weighted_same m K x bigV none is h
  have b : List.zipWith (fun s (c : Cand α) => addBonus s c.author_exploration_bonus (rankS K)) (localScores m K bigV is) (farInputs K x none is) =
      localScores m K bigV is := by
    rw [far_each]
    apply List.ext_getElem (by simp [localScores])
    intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, addBonus, remote, poolBonus, z, ite_true]
  have l : coldStart (farInputs K x none is) (localScores m K bigV is) = localFinal m K bigV is := by
    unfold localFinal
    refine cold_start_lifts _ _ _ ?_
    rw [far_each]; simp only [rows, List.map_map]; rfl
  have o : (rankS K).multiplier_pre_offset = false := off
  simp only [rankerOut, valueScores, valueScoresWith, w, o, Bool.false_eq_true, ite_false, b, l]

/-- The ranker's two factors for each post. The author factor depends on the order of the local final scores. -/
def factors (m : Libm α) (K : Knobs α) (ctx : Ctx α) (x bigV : Bool) (is : List (Item α)) : List (Multiplier α) :=
  multipliers m (rankS K) ctx (farInputs K x none is) (localFinal m K bigV is)

theorem no_class (w : Weights α) (o s : α) (c : Cand α) (mu : Multiplier α) : postOffset w { effective_oon_weight := o } s c mu = mu.app s := by
  unfold postOffset classFactorScore
  cases w.multiplicative <;> cases c.in_network with
  | none => rfl
  | some b => cases b <;> rfl

/-- One post: the ranker's final score is the local one times the author factor times the network factor. -/
theorem final_at (m : Libm α) (K : Knobs α) (o : α) (x bigV : Bool) (is : List (Item α)) (z : beq (zero : α) zero = true)
    (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i) {i : Nat} {f : α} {mu : Multiplier α}
    (hf : (localFinal m K bigV is)[i]? = some f) (hm : (factors m K { effective_oon_weight := o } x bigV is)[i]? = some mu) :
    (rankerOut m K { effective_oon_weight := o } x none is).scores[i]? = some (f ⊠ mu.author_diversity ⊠ mu.oon) := by
  rw [final_same m K _ x bigV is z off h]
  have n : i < (farInputs K x none is).length := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    simp only [factors, multipliers, List.length_zipWith] at this; omega
  simp only [zip3, List.getElem?_zipWith, List.getElem?_zip_eq_some, hf]
  rw [List.getElem?_eq_getElem (by simp only [List.length_zip]; have := (List.getElem?_eq_some_iff.mp hm).1; simp only [factors] at this; omega)]
  simp only [List.getElem_zip, no_class, Multiplier.app]
  have := (List.getElem?_eq_some_iff.mp hm).2
  simp only [factors] at this
  rw [this]

/-! ## 4. What the factors can do to an order, in exact arithmetic -/

theorem factor_range (m : Libm Rat) (hm : IntPow m) (K : Knobs Rat) (o : Rat) (ho : 0 ≤ o ∧ o ≤ 1) (d0 : 0 ≤ K.raw.author_diversity_decay)
    (d1 : K.raw.author_diversity_decay ≤ 1) (f1 : K.raw.author_diversity_floor ≤ 1) (x bigV : Bool) (is : List (Item Rat)) {mu : Multiplier Rat}
    (h : mu ∈ factors m K { effective_oon_weight := o } x bigV is) :
    (K.raw.author_diversity_floor ≤ mu.author_diversity ∧ mu.author_diversity ≤ 1) ∧ (o ≤ mu.oon ∧ mu.oon ≤ 1) := by
  unfold factors multipliers at h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zipWith] at e
  subst e
  have each : ∀ d ∈ (if (rankS K).enable_author_diversity = true then
      (authorPoolCounts ((farInputs K x none is).map (·.author_id)) (localFinal m K bigV is)).map
        (diversityMultiplier m (rankS K).author_diversity_decay (rankS K).author_diversity_floor)
      else (farInputs K x none is).map fun _ => one), K.raw.author_diversity_floor ≤ d ∧ d ≤ 1 := by
    intro d hd
    split at hd
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
      exact diversity_range m hm _ _ d0 d1 f1 _
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
      have e : (one : Rat) = 1 := rat_one
      rw [e]; exact ⟨f1, by decide⟩
  refine ⟨each _ (List.getElem_mem _), ?_⟩
  have e : (one : Rat) = 1 := rat_one
  simp only [e]
  split
  · exact ⟨by grind, ho.2⟩
  · exact ⟨ho.2, by decide⟩

/-- **A large enough local lead survives.** If one local final score is at least `1 / (floor * o)` times another, the ranker never puts
it lower. At the published values that ratio is `16 / 3`. -/
theorem lead_survives (m : Libm Rat) (hm : IntPow m) (K : Knobs Rat) (o : Rat) (ho : 0 ≤ o ∧ o ≤ 1) (d0 : 0 ≤ K.raw.author_diversity_decay)
    (d1 : K.raw.author_diversity_decay ≤ 1) (f0 : 0 ≤ K.raw.author_diversity_floor) (f1 : K.raw.author_diversity_floor ≤ 1) (x bigV : Bool)
    (is : List (Item Rat)) (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i) {i j : Nat} {a b a' b' : Rat}
    (ha : (localFinal m K bigV is)[i]? = some a) (hb : (localFinal m K bigV is)[j]? = some b) (nn : 0 ≤ b)
    (lead : b ≤ K.raw.author_diversity_floor * o * a)
    (ha' : (rankerOut m K { effective_oon_weight := o } x none is).scores[i]? = some a')
    (hb' : (rankerOut m K { effective_oon_weight := o } x none is).scores[j]? = some b') (a0 : 0 ≤ a) : b' ≤ a' := by
  have z : beq (zero : Rat) zero = true := by decide +kernel
  have len : ∀ {k : Nat} {y : Rat}, (rankerOut m K { effective_oon_weight := o } x none is).scores[k]? = some y →
      ∃ mu, (factors m K { effective_oon_weight := o } x bigV is)[k]? = some mu := by
    intro k y hy
    have := (List.getElem?_eq_some_iff.mp hy).1
    rw [final_same m K _ x bigV is z off h] at this
    simp only [zip3, List.length_zipWith, List.length_zip] at this
    exact ⟨_, List.getElem?_eq_getElem (by unfold factors; omega)⟩
  obtain ⟨p, hp⟩ := len ha'
  obtain ⟨q, hq⟩ := len hb'
  rw [final_at m K o x bigV is z off h ha hp] at ha'
  rw [final_at m K o x bigV is z off h hb hq] at hb'
  cases ha'; cases hb'
  have rp := factor_range m hm K o ho d0 d1 f1 x bigV is (List.mem_of_getElem? hp)
  have rq := factor_range m hm K o ho d0 d1 f1 x bigV is (List.mem_of_getElem? hq)
  simp only [rat_mul]
  have p0 : 0 ≤ p.author_diversity := by grind
  have q0 : 0 ≤ q.author_diversity := by grind
  have s1 := mul_le_left rq.1.2 nn
  have s2 := mul_le_left rq.2.2 (Rat.mul_nonneg nn q0)
  have s3 := mul_le_left rp.1.1 a0
  have s4 := Rat.mul_le_mul_of_nonneg_right s3 ho.1
  have s5 := mul_le_left rp.2.1 (Rat.mul_nonneg a0 p0)
  grind

/-- **And it stays strictly ahead** if the lead is of a positive score, the network factor is positive, and the author factor never reaches
its floor, which in exact arithmetic it does not. At a local score of zero both final scores are zero, and the posts tie. -/
theorem lead_strict (m : Libm Rat) (hm : IntPow m) (K : Knobs Rat) (o : Rat) (ho : 0 < o ∧ o ≤ 1) (d0 : 0 < K.raw.author_diversity_decay)
    (d1 : K.raw.author_diversity_decay ≤ 1) (f0 : 0 ≤ K.raw.author_diversity_floor) (f1 : K.raw.author_diversity_floor < 1) (x bigV : Bool)
    (is : List (Item Rat)) (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i) {i j : Nat} {a b a' b' : Rat}
    (ha : (localFinal m K bigV is)[i]? = some a) (hb : (localFinal m K bigV is)[j]? = some b) (nn : 0 ≤ b)
    (lead : b ≤ K.raw.author_diversity_floor * o * a)
    (ha' : (rankerOut m K { effective_oon_weight := o } x none is).scores[i]? = some a')
    (hb' : (rankerOut m K { effective_oon_weight := o } x none is).scores[j]? = some b') (a0 : 0 < a) : b' < a' := by
  have z : beq (zero : Rat) zero = true := by decide +kernel
  have len : ∀ {k : Nat} {y : Rat}, (rankerOut m K { effective_oon_weight := o } x none is).scores[k]? = some y →
      ∃ mu, (factors m K { effective_oon_weight := o } x bigV is)[k]? = some mu := by
    intro k y hy
    have := (List.getElem?_eq_some_iff.mp hy).1
    rw [final_same m K _ x bigV is z off h] at this
    simp only [zip3, List.length_zipWith, List.length_zip] at this
    exact ⟨_, List.getElem?_eq_getElem (by unfold factors; omega)⟩
  obtain ⟨p, hp⟩ := len ha'
  obtain ⟨q, hq⟩ := len hb'
  rw [final_at m K o x bigV is z off h ha hp] at ha'
  rw [final_at m K o x bigV is z off h hb hq] at hb'
  cases ha'; cases hb'
  have ho' : 0 ≤ o ∧ o ≤ 1 := ⟨by grind, ho.2⟩
  have rp := factor_range m hm K o ho' (by grind) d1 (by grind) x bigV is (List.mem_of_getElem? hp)
  have rq := factor_range m hm K o ho' (by grind) d1 (by grind) x bigV is (List.mem_of_getElem? hq)
  have above : K.raw.author_diversity_floor < p.author_diversity := by
    have hmem := List.mem_of_getElem? hp
    unfold factors multipliers at hmem
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_zipWith] at e
    subst e
    have each : ∀ d ∈ (if (rankS K).enable_author_diversity = true then
        (authorPoolCounts ((farInputs K x none is).map (·.author_id)) (localFinal m K bigV is)).map
          (diversityMultiplier m (rankS K).author_diversity_decay (rankS K).author_diversity_floor)
        else (farInputs K x none is).map fun _ => one), K.raw.author_diversity_floor < d := by
      intro d hd
      split at hd
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
        rw [diversity_closed m hm]
        have w := Rat.mul_pos (show 0 < 1 - K.raw.author_diversity_floor by grind) (Rat.pow_pos (n := k) d0)
        show K.raw.author_diversity_floor < (1 - K.raw.author_diversity_floor) * K.raw.author_diversity_decay ^ k + K.raw.author_diversity_floor
        grind
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
        have e : (one : Rat) = 1 := rat_one
        rw [e]; exact f1
    exact each _ (List.getElem_mem _)
  simp only [rat_mul]
  have p0 : 0 ≤ p.author_diversity := by grind
  have q0 : 0 ≤ q.author_diversity := by grind
  have s1 := mul_le_left rq.1.2 nn
  have s2 := mul_le_left rq.2.2 (Rat.mul_nonneg nn q0)
  have s3 : a * K.raw.author_diversity_floor < a * p.author_diversity := (Rat.mul_lt_mul_left a0).mpr above
  have s4 : a * K.raw.author_diversity_floor * o < a * p.author_diversity * o := (Rat.mul_lt_mul_right ho.1).mpr s3
  have s5 := mul_le_left rp.2.1 (Rat.mul_nonneg (show 0 ≤ a by grind) p0)
  grind

/-- **Equal factors keep the order.** -/
theorem same_factors_keep_order (a b d n : Rat) (hd : 0 < d) (hn : 0 < n) : a * d * n < b * d * n ↔ a < b := by
  rw [Rat.mul_lt_mul_right hn, Rat.mul_lt_mul_right hd]

/-- If no author repeats, every post is its author's first. -/
theorem counts_fresh (authors : List Nat) (scores : List Rat) (hl : authors.length = scores.length) (hn : authors.Nodup) {k : Nat}
    (h : k ∈ authorPoolCounts authors scores) : k = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have li : i < scores.length := by simpa [authorPoolCounts, hl] using hi
  have c := pool_count authors scores hl i li
  rw [List.getElem?_eq_getElem hi] at c
  rw [Option.some.inj c, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  have ne : p.2 ≠ i := by
    have := List.all_takeWhile (l := descOrder scores) (p := (·.2 != i))
    rw [List.all_eq_true] at this
    simpa using this p hp
  have mem : p ∈ descOrder scores := (List.takeWhile_sublist _).mem hp
  have lp : p.2 < scores.length := by
    have := (desc_perm scores).mem_iff.mp mem
    have := (List.mem_zipIdx_iff_getElem?.mp this)
    exact (List.getElem?_eq_some_iff.mp this).1
  rw [List.getElem?_eq_getElem (hl ▸ lp), List.getElem?_eq_getElem (hl ▸ li)]
  simp only [Option.getD_some, beq_iff_eq]
  intro e
  exact ne ((List.Nodup.getElem_inj hn).mp e)

/-- **When the two final scores are equal**: no author repeats and no post is discounted. -/
theorem final_equal (m : Libm Rat) (hm : IntPow m) (K : Knobs Rat) (o : Rat) (x bigV : Bool) (is : List (Item Rat))
    (off : K.raw.multiplier_pre_offset = false) (h : ∀ i ∈ is, SameWeighted K x bigV is i)
    (once : K.raw.enable_author_diversity = false ∨ (is.map (·.post.author_id)).Nodup)
    (inside : o = 1 ∨ ∀ i ∈ is, i.post.in_network = some true ∧
      (K.raw.oon_rescore_in_network_replies_retweets = false ∨ i.post.in_reply_to = none ∧ i.post.retweeted = none)) :
    (rankerOut m K { effective_oon_weight := o } x none is).scores = localFinal m K bigV is := by
  have z : beq (zero : Rat) zero = true := by decide +kernel
  have one' : (one : Rat) = 1 := rat_one
  have lf : (farInputs K x none is).length = is.length := by rw [far_each]; simp
  have ll : (localFinal m K bigV is).length = is.length := by simp [localFinal, cold_start_length, localScores]
  have authors : (farInputs K x none is).map (·.author_id) = is.map (·.post.author_id) := by rw [far_each, List.map_map]; rfl
  have unit : ∀ mu ∈ factors m K { effective_oon_weight := o } x bigV is, mu.author_diversity = 1 ∧ mu.oon = 1 := by
    intro mu h
    unfold factors multipliers at h
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zipWith] at e
    subst e
    have each : ∀ d ∈ (if (rankS K).enable_author_diversity = true then
        (authorPoolCounts ((farInputs K x none is).map (·.author_id)) (localFinal m K bigV is)).map
          (diversityMultiplier m (rankS K).author_diversity_decay (rankS K).author_diversity_floor)
        else (farInputs K x none is).map fun _ => one), d = 1 := by
      intro d hd
      rcases once with e | n
      · have e' : (rankS K).enable_author_diversity = false := e
        rw [e'] at hd
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
        exact one'
      · split at hd
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
          rw [authors] at hk
          rw [counts_fresh _ _ (by simp [ll]) n hk]
          exact diversity_first m hm _ _
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
          exact one'
    refine ⟨each _ (List.getElem_mem _), ?_⟩
    simp only [one']
    rcases inside with rfl | q
    · split <;> rfl
    · have li : i < is.length := by simp only [List.length_zipWith] at hi; omega
      obtain ⟨n1, n2⟩ := q is[i] (List.getElem_mem li)
      have no : oonApplies (rankS K) (farInputs K x none is)[i] = false := by
        simp only [far_each, List.getElem_map]
        have a1 : ∀ u f b, (remote (rankS K) x (is[i].row K) u f b).in_network = some (is[i].post.in_network.getD false) := fun _ _ _ => rfl
        have a2 : ∀ u f b, (remote (rankS K) x (is[i].row K) u f b).is_reply = is[i].post.in_reply_to.isSome := fun _ _ _ => rfl
        have a3 : ∀ u f b, (remote (rankS K) x (is[i].row K) u f b).is_retweet = is[i].post.retweeted.isSome := fun _ _ _ => rfl
        have a4 : (rankS K).oon_rescore_in_network_replies_retweets = K.raw.oon_rescore_in_network_replies_retweets := rfl
        simp only [oonApplies, a1, a2, a3, a4, n1, Option.getD_some]
        rcases n2 with e | ⟨e1, e2⟩
        · rw [e]; rfl
        · rw [e1, e2]; simp
      rw [no]; rfl
  refine List.ext_getElem? fun i => ?_
  by_cases li : i < is.length
  · have lm : i < (factors m K { effective_oon_weight := o } x bigV is).length := by
      unfold factors multipliers
      simp only [List.length_zipWith, lf]
      split <;> simp [authorPoolCounts, lf, li]
    have gm := List.getElem?_eq_getElem lm
    have gf := List.getElem?_eq_getElem (show i < (localFinal m K bigV is).length by omega)
    rw [final_at m K o x bigV is z off h gf gm, gf]
    obtain ⟨u1, u2⟩ := unit _ (List.getElem_mem lm)
    rw [u1, u2]
    simp [Rat.mul_one]
  · rw [List.getElem?_eq_none (l := localFinal m K bigV is) (by omega), List.getElem?_eq_none]
    rw [final_same m K _ x bigV is z off h]
    simp only [zip3, List.length_zipWith, List.length_zip]; omega

end LocalValueProof
