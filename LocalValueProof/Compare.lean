import LocalValueProof.Local

/-!
The two value scorers at equal parameters, compared in the terms of `Scoring.lean`. `LocalValueProof/Local.lean` and
`LocalValue.lean` tie these terms to the texts.

Two kinds of statement are kept apart. Those over any `Arith` need no law of arithmetic and hold bit for bit in `f64`. Those over
`Rat` are about exact numbers.
-/
namespace LocalValueProof
open ForYou.Scoring ForYou.Scoring.Arith
open Bridge.Machine (toW Reads)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

variable {α : Type} [Arith α]

/-! ## 1. Weights -/

/-- The weights of `weights_for`. -/
def homeS (K : Knobs α) : Weights α := localWeights (toW K.raw) K.mode K.exponent K.offset K.bias
/-- The weights of `weights_from_params`. -/
def rankS (K : Knobs α) : Weights α := setMultiplicative (toW K.raw) K.mode K.exponent K.offset K.bias

theorem home_reads {fm : Bridge.FloatModel α} {m : Libm α} (R : Reads fm m) (K : Knobs α) : toW (homeW fm K) = homeS K := by
  simp only [homeW, homeS, localWeights, setMultiplicative, Bridge.withMode, unset, fixed, toW, R.lit, R.zero, R.one, R.finite, R.max]
  rfl
theorem rank_reads {fm : Bridge.FloatModel α} {m : Libm α} (R : Reads fm m) (K : Knobs α) : toW (rankW fm K) = rankS K := by
  simp only [rankW, rankS, setMultiplicative, Bridge.withMode, unset, toW, R.lit, R.zero, R.finite, R.max]
  rfl

theorem same_mode (K : Knobs α) : (homeS K).multiplicative = (rankS K).multiplicative := rfl
/-- **The offset is the same function on both sides.** The ten fields that differ are not in its two sums. -/
theorem same_offset (K : Knobs α) (x : α) : offsetScore x (homeS K) = offsetScore x (rankS K) := rfl

/-! ## 2. Inputs -/

/-- A post as the ranker gets it: `toRank` with a payload. -/
def sent (omit' : Bool) (s : α) (l : Option Nat) (P : Option (Payload α)) (c : Post' α) : RankCand α := { toRank omit' s l c with payload := P }

/-- The ranker's input for one post. `u` and `f` are the two numbers that it takes from the whole pool. -/
def remote (w : Weights α) (x : Bool) (r : RankCand α) (u f : Option α) (b : α) : Cand α :=
  { candInput w x r with user_video_continuation_secs := u, future_time_5m_centered_secs := f, author_exploration_bonus := b }

/-- The user's mean video time, if its weight is on. -/
def poolVideo (w : Weights α) (x : Bool) (rs : List (RankCand α)) : Option α :=
  if beq w.user_video_continuation zero then none else userSecs (rs.map (candInput w x))
/-- The session time of a post less the mean of the pool, if its weight is on. -/
def poolFuture (w : Weights α) (x : Bool) (rs : List (RankCand α)) (r : RankCand α) : Option α :=
  if beq w.future_time_5m zero then none else
    match futureSecs (candInput w x r), futureMean (rs.map (candInput w x)) with
    | some a, some b => some (a ⊟ b)
    | _, _ => none
def poolBonus (rules : Option (Nat → α)) (r : RankCand α) : α :=
  match rules with
  | none => zero
  | some g => if fin (g r.author_id) then g r.author_id else zero

theorem userSecs_future (cs : List (Cand α)) : userSecs (setFutureCentered cs) = userSecs cs := by
  unfold userSecs setFutureCentered
  simp only [List.filterMap_map]
  rfl

/-- The ranker's inputs, post by post. -/
theorem inputs_each (w : Weights α) (x : Bool) (rules : Option (Nat → α)) (rs : List (RankCand α)) :
    vmInputs w x rules rs = rs.map fun r => remote w x r (poolVideo w x rs) (poolFuture w x rs r) (poolBonus rules r) := by
  have e (cs : List (Cand α)) : setUserVideoContinuation (setFutureCentered cs) = (setFutureCentered cs).map fun c =>
      { c with user_video_continuation_secs := userSecs cs } := by
    unfold setUserVideoContinuation; simp only [userSecs_future]
  unfold vmInputs poolVideo poolFuture poolBonus remote
  cases a : (beq w.future_time_5m zero : Bool) <;> cases b : (beq w.user_video_continuation zero : Bool) <;> cases rules <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, e] <;>
    (try simp only [setUserVideoContinuation, setFutureCentered, List.map_map]) <;> rfl

/-! ## 3. When the weighted scores are the same number -/

/-- **Conditions under which the two sides compute the same weighted score**, without any law of arithmetic. Each field is about one term
of the sum that the two sides treat differently. It holds if the weight is zero, and on `f64` also if the post has no such prediction. -/
structure Agree (K : Knobs α) (x bigViewer : Bool) (c : Post' α) (P : Option (Payload α)) (u f : Option α) : Prop where
  /-- The four weights that `weights_for` sets to zero make no difference for this post. -/
  video : apply (product c.phoenix_scores.video_open_score c.phoenix_scores.home_video_continuation_secs) K.raw.video_continuation =
    apply (product c.phoenix_scores.video_open_score c.phoenix_scores.home_video_continuation_secs) zero
  user : apply (product c.phoenix_scores.video_open_score u) K.raw.user_video_continuation = apply none zero
  profile : apply (product c.phoenix_scores.profile_click_score c.phoenix_scores.home_profile_visit_secs) K.raw.profile_visit_secs =
    apply (product c.phoenix_scores.profile_click_score c.phoenix_scores.home_profile_visit_secs) zero
  future : (if fin (apply f K.raw.future_time_5m) then apply f K.raw.future_time_5m else zero) =
    if fin (apply (none : Option α) zero) then apply none zero else zero
  /-- `post_unexplored` counts for posts out of network only in the ranker. -/
  unexplored : K.raw.post_unexplored_include_out_of_network = false ∨ c.in_network = some true ∨
    apply c.phoenix_scores.post_unexplored_score K.raw.post_unexplored = apply c.phoenix_scores.post_unexplored_score zero
  /-- The gate on large viewers is only in the home mixer. -/
  viewer : bigViewer = false ∨ c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms) = false ∨ K.raw.vqv = zero
  /-- So is the duration check of quoted videos. -/
  quoted : K.raw.enable_quoted_vqv_duration_check = false ∨ c.quoted_video_duration_ms.any (· > K.raw.min_video_duration_ms) = true ∨
    K.raw.quoted_vqv = zero
  /-- Ineligible heads are cleared only in the ranker. -/
  heads : x = false ∨ excludeHeads P c.phoenix_scores = c.phoenix_scores

theorem agree_terms {K : Knobs α} {x bigV : Bool} {c : Post' α} {P : Option (Payload α)} {u f : Option α} (h : Agree K x bigV c P u f)
    (o : Bool) (s : α) (l : Option Nat) (b : α) :
    weightedTerms (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = weightedTerms (homeS K) (localInput (homeS K) bigV c) := by
  obtain ⟨h1, h2, h3, h4, h7, h8, h9, h10⟩ := h
  have e10 : (if x = true then excludeHeads P c.phoenix_scores else c.phoenix_scores) = c.phoenix_scores := by
    rcases h10 with rfl | h <;> simp [*]
  have c1 : (remote (rankS K) x (sent o s l P c) u f b).phoenix_scores = c.phoenix_scores := e10
  have c0 : (localInput (homeS K) bigV c).phoenix_scores = c.phoenix_scores := rfl
  have c2 : (if (remote (rankS K) x (sent o s l P c) u f b).vqv_eligible = true then (rankS K).vqv else zero) =
      if (localInput (homeS K) bigV c).vqv_eligible = true then (homeS K).vqv else zero := by
    show (if c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms) = true then K.raw.vqv else zero) =
      if (!bigV && c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms)) = true then K.raw.vqv else zero
    rcases h8 with h | h | h <;> simp [h]
  have c3 : (if (remote (rankS K) x (sent o s l P c) u f b).quoted_vqv_eligible = true then (rankS K).quoted_vqv else zero) =
      if (localInput (homeS K) bigV c).quoted_vqv_eligible = true then (homeS K).quoted_vqv else zero := by
    show (if true = true then K.raw.quoted_vqv else zero) =
      if (!K.raw.enable_quoted_vqv_duration_check || c.quoted_video_duration_ms.any (· > K.raw.min_video_duration_ms)) = true then K.raw.quoted_vqv else zero
    rcases h9 with h | h | h <;> simp [h]
  have c4 : apply c.phoenix_scores.post_unexplored_score (unexploredWeight (rankS K) (remote (rankS K) x (sent o s l P c) u f b)) =
      apply c.phoenix_scores.post_unexplored_score (unexploredWeight (homeS K) (localInput (homeS K) bigV c)) := by
    have g : ∀ (p : Option α) (w : α) (i : Bool) (n : Option Bool), (i = false ∨ n = some true ∨ apply p w = apply p zero) →
        apply p (if i || some (n.getD false) == some true then w else zero) = apply p (if false || n == some true then w else zero) := by
      intro p w i n h
      rcases h with rfl | rfl | h
      · cases n <;> simp
      · simp
      · cases i <;> cases n with
        | none => simp [h]
        | some b => cases b <;> simp [h]
    exact g _ _ _ _ h7
  have c5 : completionOf (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = completionOf (homeS K) (localInput (homeS K) bigV c) := by
    unfold completionOf; rw [c1]; rfl
  have c6 : futureTerm (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = futureTerm (homeS K) (localInput (homeS K) bigV c) := h4
  have d1 : apply (product c.phoenix_scores.video_open_score c.phoenix_scores.home_video_continuation_secs) (rankS K).video_continuation =
      apply (product c.phoenix_scores.video_open_score c.phoenix_scores.home_video_continuation_secs) (homeS K).video_continuation := h1
  have d2 : apply (product c.phoenix_scores.video_open_score (remote (rankS K) x (sent o s l P c) u f b).user_video_continuation_secs) (rankS K).user_video_continuation =
      apply (product c.phoenix_scores.video_open_score (localInput (homeS K) bigV c).user_video_continuation_secs) (homeS K).user_video_continuation := by
    have n : product c.phoenix_scores.video_open_score none = none := by cases c.phoenix_scores.video_open_score <;> rfl
    show _ = apply (product c.phoenix_scores.video_open_score none) zero
    rw [n]; exact h2
  have d3 : apply (product c.phoenix_scores.profile_click_score c.phoenix_scores.home_profile_visit_secs) (rankS K).profile_visit_secs =
      apply (product c.phoenix_scores.profile_click_score c.phoenix_scores.home_profile_visit_secs) (homeS K).profile_visit_secs := h3
  unfold weightedTerms
  simp only [c0, c1, c2, c3, c4, c5, c6, d1, d2, d3]
  rfl

theorem agree_fuse {K : Knobs α} {x bigV : Bool} {c : Post' α} {P : Option (Payload α)} {u f : Option α} (h : Agree K x bigV c P u f)
    (m : Libm α) (o : Bool) (s : α) (l : Option Nat) (b : α) :
    fuseHeads m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = fuseHeads m (homeS K) (localInput (homeS K) bigV c) := by
  have t := agree_terms h o s l b
  have e : (remote (rankS K) x (sent o s l P c) u f b).phoenix_scores = c.phoenix_scores := by
    have : (if x = true then excludeHeads P c.phoenix_scores else c.phoenix_scores) = c.phoenix_scores := by
      rcases h.heads with rfl | h <;> simp [*]
    exact this
  have k : skipScore m (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = skipScore m (homeS K) (localInput (homeS K) bigV c) := by
    unfold skipScore; rw [e]; rfl
  have d : timeFactor (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = timeFactor (homeS K) (localInput (homeS K) bigV c) := by
    unfold timeFactor; rw [e]; rfl
  simp only [fuseHeads, multiplicativeScore, engageSum, weightedScore, t, k, d]
  rfl

/-! ## 4. The exact difference otherwise -/

/-- What the ranker clears from an ineligible post. -/
def cleared (K : Knobs Rat) (x : Bool) (c : Post' Rat) (P : Option (Payload Rat)) : Rat :=
  let p := c.phoenix_scores
  (if x && P.any (·.reply_ineligible) then p.reply_score.getD 0 * replyWeightFor (homeS K) (localInput (homeS K) false c) else 0) +
  (if x && P.any (·.share_ineligible) then p.share_score.getD 0 * K.raw.share + p.share_via_dm_score.getD 0 * K.raw.share_via_dm +
    p.share_via_copy_link_score.getD 0 * K.raw.share_via_copy_link else 0) +
  (if x && P.any (·.click_ineligible) then p.click_score.getD 0 * K.raw.click +
    p.click_dwell_time.getD 0 * K.raw.cont_click_dwell_time else 0)

/-- What a large viewer, or a quoted video that is too short or unknown, loses only in the home mixer. -/
def gated (K : Knobs Rat) (bigV : Bool) (c : Post' Rat) : Rat :=
  (if bigV && c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms) then c.phoenix_scores.vqv_score.getD 0 * K.raw.vqv else 0) +
  (if K.raw.enable_quoted_vqv_duration_check && !c.quoted_video_duration_ms.any (· > K.raw.min_video_duration_ms)
    then c.phoenix_scores.quoted_vqv_score.getD 0 * K.raw.quoted_vqv else 0)

/-- What only the ranker counts. -/
def ranked (K : Knobs Rat) (c : Post' Rat) (u f : Option Rat) : Rat :=
  let p := c.phoenix_scores
  p.video_open_score.getD 0 * p.home_video_continuation_secs.getD 0 * K.raw.video_continuation *
    (1 + K.raw.completion * completionOf (homeS K) (localInput (homeS K) false c)) +
  p.video_open_score.getD 0 * u.getD 0 * K.raw.user_video_continuation +
  p.profile_click_score.getD 0 * p.home_profile_visit_secs.getD 0 * K.raw.profile_visit_secs +
  f.getD 0 * K.raw.future_time_5m +
  (if K.raw.post_unexplored_include_out_of_network && c.in_network != some true then p.post_unexplored_score.getD 0 * K.raw.post_unexplored else 0)

/-- **The whole difference of the raw sums**: what only the ranker counts, plus what only the home mixer gates off, less what only the
ranker clears. -/
def gap (K : Knobs Rat) (x bigV : Bool) (c : Post' Rat) (P : Option (Payload Rat)) (u f : Option Rat) : Rat :=
  ranked K c u f + gated K bigV c - cleared K x c P

theorem heads_kept (x : Bool) (P : Option (Payload Rat)) (s : Scores Rat) :
    (if x = true then excludeHeads P s else s) = { s with
      reply_score := if x && P.any (·.reply_ineligible) then none else s.reply_score
      share_score := if x && P.any (·.share_ineligible) then none else s.share_score
      share_via_dm_score := if x && P.any (·.share_ineligible) then none else s.share_via_dm_score
      share_via_copy_link_score := if x && P.any (·.share_ineligible) then none else s.share_via_copy_link_score
      click_score := if x && P.any (·.click_ineligible) then none else s.click_score
      click_dwell_time := if x && P.any (·.click_ineligible) then none else s.click_dwell_time } := by
  cases x <;> cases P with
  | none => rfl
  | some p => obtain ⟨a, b, d⟩ := p; first | rfl | (cases a <;> cases b <;> cases d <;> rfl)

theorem raw_gap (K : Knobs Rat) (x bigV : Bool) (c : Post' Rat) (P : Option (Payload Rat)) (u f : Option Rat) (o : Bool) (s : Rat)
    (l : Option Nat) (b : Rat) :
    weightedScore (rankS K) (remote (rankS K) x (sent o s l P c) u f b) =
      weightedScore (homeS K) (localInput (homeS K) bigV c) + gap K x bigV c P u f := by
  have hh := heads_kept x P c.phoenix_scores
  generalize hA : (x && P.any (·.reply_ineligible)) = A at hh
  generalize hB : (x && P.any (·.share_ineligible)) = B at hh
  generalize hC : (x && P.any (·.click_ineligible)) = C at hh
  have r1 : replyWeightFor (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = replyWeightFor (homeS K) (localInput (homeS K) false c) := rfl
  have r2 : dwellWeightFor (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = dwellWeightFor (homeS K) (localInput (homeS K) false c) := rfl
  have r3 : replyWeightFor (homeS K) (localInput (homeS K) bigV c) = replyWeightFor (homeS K) (localInput (homeS K) false c) := rfl
  have r3' : dwellWeightFor (homeS K) (localInput (homeS K) bigV c) = dwellWeightFor (homeS K) (localInput (homeS K) false c) := rfl
  have hr : (remote (rankS K) x (sent o s l P c) u f b).phoenix_scores = _ := hh
  have r4 : completionOf (rankS K) (remote (rankS K) x (sent o s l P c) u f b) = completionOf (homeS K) (localInput (homeS K) false c) := by
    unfold completionOf; rw [hr]; rfl
  have r5 : ∀ p, p * unexploredWeight (rankS K) (remote (rankS K) x (sent o s l P c) u f b) =
      p * unexploredWeight (homeS K) (localInput (homeS K) bigV c) +
        if K.raw.post_unexplored_include_out_of_network && c.in_network != some true then p * K.raw.post_unexplored else 0 := by
    have g : ∀ (p w : Rat) (i : Bool) (n : Option Bool), p * (if i || some (n.getD false) == some true then w else 0) =
        p * (if false || n == some true then w else 0) + if i && n != some true then p * w else 0 := by
      intro p w i n; cases i <;> cases n with
      | none => simp [Rat.add_zero, Rat.zero_add]
      | some b => cases b <;> simp [Rat.add_zero, Rat.zero_add]
    have z : (zero : Rat) = 0 := rat_zero
    intro p
    have := g p K.raw.post_unexplored K.raw.post_unexplored_include_out_of_network c.in_network
    rw [← z] at this; rw [← z]; exact this
  have g1 : ∀ (p w : Rat) (v : Bool), p * (if v then w else 0) = p * (if !bigV && v then w else 0) + if bigV && v then p * w else 0 := by
    intro p w v; cases bigV <;> cases v <;> simp [Rat.add_zero, Rat.zero_add]
  have g2 : ∀ (p w : Rat) (e q : Bool), p * w = p * (if !e || q then w else 0) + if e && !q then p * w else 0 := by
    intro p w e q; cases e <;> cases q <;> simp [Rat.add_zero, Rat.zero_add]
  have g3 : ∀ (d : Bool) (p : Option Rat) (w : Rat), (if d = true then none else p).getD 0 * w = p.getD 0 * w - if d then p.getD 0 * w else 0 := by
    intro d p w; cases d <;> simp <;> grind
  have g4 : ∀ (d : Bool) (p q r : Rat), (if d then p + q + r else 0) = (if d then p else 0) + (if d then q else 0) + if d then r else 0 := by
    intro d p q r; cases d <;> simp [Rat.add_zero]
  have g5 : ∀ (d : Bool) (p q : Rat), (if d then p + q else 0) = (if d then p else 0) + if d then q else 0 := by
    intro d p q; cases d <;> simp [Rat.add_zero]
  rw [weighted_closed, weighted_closed]
  simp only [r1, r2, r3, r3', r4, r5, hr, g3, gap, ranked, gated, cleared, hA, hB, hC, g4, g5]
  have v1 : (remote (rankS K) x (sent o s l P c) u f b).vqv_eligible = c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms) := rfl
  have v2 : (localInput (homeS K) bigV c).vqv_eligible = (!bigV && c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms)) := rfl
  have q1 : (remote (rankS K) x (sent o s l P c) u f b).quoted_vqv_eligible = true := rfl
  have q2 : (localInput (homeS K) bigV c).quoted_vqv_eligible =
      (!K.raw.enable_quoted_vqv_duration_check || c.quoted_video_duration_ms.any (· > K.raw.min_video_duration_ms)) := rfl
  have h1 := g1 (c.phoenix_scores.vqv_score.getD 0) K.raw.vqv (c.min_video_duration_ms.any (· > K.raw.min_video_duration_ms))
  have h2 := g2 (c.phoenix_scores.quoted_vqv_score.getD 0) K.raw.quoted_vqv K.raw.enable_quoted_vqv_duration_check
    (c.quoted_video_duration_ms.any (· > K.raw.min_video_duration_ms))
  simp only [v1, v2, q1, q2, ite_true]
  simp only [remote, candInput, sent, toRank, localInput, homeS, rankS, localWeights, setMultiplicative, toW, rat_zero, Rat.mul_zero, Rat.zero_mul]
  rw [h1, h2]
  grind

end LocalValueProof
