import Std

/-!
Models of the published media-model code at xai-org/x-algorithm
706805eb64838b32149655d53aad106794f71122: calibration, the CLIP embedding path, the combined
adult-media classifier, the model proxy, and the rules that turn media scores into labels.

Definitions are transcribed from the cited lines. Floats become exact rationals. Trained weights,
library functions, clocks and service replies are parameters. The theorems are about these models.
checks/MediaModels.py compares them with the source. notes/MediaModels.md lists what is not covered.
-/
namespace MediaModels
set_option maxHeartbeats 1000000

/-! ## Arithmetic -/

theorem inv_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; simp
  · have := Rat.inv_pos.mpr (show 0 < a by grind); grind

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (inv_nonneg hb)

theorem div_mul_self {a b : Rat} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

theorem le_div {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [Rat.div_def]
  have := Rat.mul_le_mul_of_nonneg_right h (inv_nonneg (Rat.le_of_lt hc))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one] at this

theorem div_le {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  rw [Rat.div_def]
  have := Rat.mul_le_mul_of_nonneg_right h (inv_nonneg (Rat.le_of_lt hc))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one] at this

theorem div_mono {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind

/-- One CSV row: the model's prediction, and whether `label == 1`. -/
structure Sample where
  pred : Rat
  pos : Bool
  deriving DecidableEq, Repr

/-! ## adult-content/calibration.py: metrics at a threshold (12-35) -/

def cell (d : List Sample) (t : Rat) (truth guess : Bool) : Nat :=
  d.countP fun s => s.pos == truth && decide (t ≤ s.pred) == guess

/-- Whether the value `b` occurs among the true or predicted classes. -/
def seen (d : List Sample) (t : Rat) (b : Bool) : Bool :=
  d.any fun s => s.pos == b || decide (t ≤ s.pred) == b

/-- `a / (a + b)`, or 1 when both counts are zero. -/
def ratio (a b : Nat) : Rat := if a + b = 0 then 1 else (a : Rat) / ((a + b : Nat) : Rat)

structure Row where
  threshold : Rat
  precisionAt : Rat
  recallAt : Rat
  fprAt : Rat
  deriving DecidableEq, Repr

/-- `confusion_matrix` has one row and column per class that occurs. With one class it is 1 by 1,
so reading `cm[1][0]` raises. -/
def atThreshold (d : List Sample) (t : Rat) : Option Row :=
  if seen d t true && seen d t false then
    let tn := cell d t false false; let fn := cell d t true false
    let tp := cell d t true true; let fp := cell d t false true
    some ⟨t, ratio tp fp, ratio tp fn, ratio fp tn⟩
  else none

def positives (d : List Sample) : Nat := d.countP (·.pos)
def negatives (d : List Sample) : Nat := d.countP (!·.pos)

theorem cells_partition (d : List Sample) (t : Rat) :
    cell d t true true + cell d t true false = positives d ∧
    cell d t false true + cell d t false false = negatives d ∧
    positives d + negatives d = d.length := by
  induction d with
  | nil => simp [cell, positives, negatives]
  | cons s d ih =>
    simp only [cell, positives, negatives, List.countP_cons, List.length_cons] at ih ⊢
    rcases s with ⟨p, _ | _⟩ <;> by_cases h : t ≤ p <;> simp only [h, decide_true, decide_false, Bool.and_self,
      Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, beq_self_eq_true, ite_true, ite_false,
      Bool.false_eq_true, show (true == false) = false from rfl, show (false == true) = false from rfl] <;> omega

theorem ratio_range (a b : Nat) : 0 ≤ ratio a b ∧ ratio a b ≤ 1 := by
  unfold ratio; split
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · have hp : (0 : Rat) < ((a + b : Nat) : Rat) := by exact_mod_cast (by omega : 0 < a + b)
    exact ⟨div_nonneg Rat.natCast_nonneg (Rat.le_of_lt hp),
      div_le hp (by rw [Rat.one_mul]; exact_mod_cast (by omega : a ≤ a + b))⟩

theorem metrics_in_range (d : List Sample) (t : Rat) (r : Row) (h : atThreshold d t = some r) :
    r.threshold = t ∧ 0 ≤ r.precisionAt ∧ r.precisionAt ≤ 1 ∧ 0 ≤ r.recallAt ∧ r.recallAt ≤ 1 ∧
    0 ≤ r.fprAt ∧ r.fprAt ≤ 1 := by
  unfold atThreshold at h; split at h
  · cases h
    exact ⟨rfl, (ratio_range ..).1, (ratio_range ..).2, (ratio_range ..).1, (ratio_range ..).2,
      (ratio_range ..).1, (ratio_range ..).2⟩
  · cases h

theorem cell_antitone (d : List Sample) (b : Bool) {t u : Rat} (h : t ≤ u) :
    cell d u b true ≤ cell d t b true := by
  apply List.countP_mono_left
  intro s _ hs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs ⊢
  exact ⟨hs.1, by grind⟩

theorem ratio_mono {a b c e : Nat} (h : a + b = c + e) (hac : a ≤ c) : ratio a b ≤ ratio c e := by
  unfold ratio; rw [h]; split
  · exact Rat.le_refl
  · exact div_mono Rat.natCast_nonneg (by exact_mod_cast hac)

/-- Raising the threshold never raises recall or the false positive rate. -/
theorem recall_fpr_antitone (d : List Sample) {t u : Rat} (h : t ≤ u) (r s : Row)
    (hr : atThreshold d t = some r) (hs : atThreshold d u = some s) :
    s.recallAt ≤ r.recallAt ∧ s.fprAt ≤ r.fprAt := by
  unfold atThreshold at hr hs
  split at hr <;> split at hs <;> cases hr <;> cases hs
  have ht := cells_partition d t; have hu := cells_partition d u
  exact ⟨ratio_mono (by omega) (cell_antitone d true h), ratio_mono (by omega) (cell_antitone d false h)⟩

/-- Precision has no such order: a higher threshold can have lower precision. -/
theorem precision_can_fall :
    let d : List Sample := [⟨1/10, false⟩, ⟨1/2, true⟩, ⟨9/10, false⟩]
    (atThreshold d (1/2)).map (·.precisionAt) = some (1/2) ∧
    (atThreshold d (9/10)).map (·.precisionAt) = some 0 := by decide +kernel

theorem atThreshold_isSome (d : List Sample) (t : Rat) :
    (atThreshold d t).isSome = (seen d t true && seen d t false) := by
  unfold atThreshold; split <;> simp_all

/-- If some threshold admits every row and another admits none, the table exists only when the
data has both classes. With both classes every threshold works. -/
theorem metrics_need_both_classes (d : List Sample) (lo hi : Rat)
    (hl : ∀ s ∈ d, lo ≤ s.pred) (hh : ∀ s ∈ d, s.pred < hi) :
    ((atThreshold d lo).isSome ∧ (atThreshold d hi).isSome) ↔
      (∃ s ∈ d, s.pos = true) ∧ (∃ s ∈ d, s.pos = false) := by
  simp only [atThreshold_isSome, seen, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨_, s, hs, h⟩, ⟨u, hu, k⟩, _⟩
    exact ⟨⟨u, hu, k.resolve_right (by have := hh u hu; grind)⟩,
      ⟨s, hs, h.resolve_right (by have := hl s hs; grind)⟩⟩
  · rintro ⟨⟨s, hs, h⟩, u, hu, k⟩
    exact ⟨⟨⟨s, hs, .inl h⟩, u, hu, .inl k⟩, ⟨s, hs, .inl h⟩, u, hu, .inl k⟩

theorem both_classes_suffice (d : List Sample) (t : Rat)
    (hp : ∃ s ∈ d, s.pos = true) (hn : ∃ s ∈ d, s.pos = false) : (atThreshold d t).isSome := by
  obtain ⟨s, hs, h⟩ := hp; obtain ⟨u, hu, k⟩ := hn
  simp only [atThreshold_isSome, seen, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨s, hs, .inl h⟩, u, hu, .inl k⟩

/-! ## adult-content/calibration.py: empirical positive rate (38-58) -/

def maxOf : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl max x)
def minOf : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl min x)

theorem foldl_max (xs : List Rat) (x : Rat) :
    xs.foldl max x ∈ x :: xs ∧ ∀ y ∈ x :: xs, y ≤ xs.foldl max x := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    have ⟨h1, h2⟩ := ih (max x a)
    simp only [List.foldl_cons, List.mem_cons] at h1 h2 ⊢
    have hm := h2 _ (.inl rfl)
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · rw [h]; rcases Std.max_eq_or (a := x) (b := a) with k | k <;> simp [k]
      · exact .inr (.inr h)
    · rintro y (rfl | rfl | h)
      · grind
      · grind
      · exact h2 y (.inr h)

theorem foldl_min (xs : List Rat) (x : Rat) :
    xs.foldl min x ∈ x :: xs ∧ ∀ y ∈ x :: xs, xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    have ⟨h1, h2⟩ := ih (min x a)
    simp only [List.foldl_cons, List.mem_cons] at h1 h2 ⊢
    have hm := h2 _ (.inl rfl)
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · rw [h]; rcases Std.min_eq_or (a := x) (b := a) with k | k <;> simp [k]
      · exact .inr (.inr h)
    · rintro y (rfl | rfl | h)
      · grind
      · grind
      · exact h2 y (.inr h)

theorem maxOf_some {l : List Rat} {m : Rat} (h : maxOf l = some m) : m ∈ l ∧ ∀ y ∈ l, y ≤ m := by
  cases l with
  | nil => cases h
  | cons x xs => cases h; exact foldl_max xs x

theorem minOf_some {l : List Rat} {m : Rat} (h : minOf l = some m) : m ∈ l ∧ ∀ y ∈ l, m ≤ y := by
  cases l with
  | nil => cases h
  | cons x xs => cases h; exact foldl_min xs x

/-- `none` where Python's `max` or `min` of an empty sequence raises. -/
def getInterval (score : Rat) (ts : List Rat) : Option (Rat × Rat) :=
  match maxOf (ts.filter (· < score)), minOf (ts.filter (score < ·)) with
  | some a, some b => some (a, b)
  | _, _ => none

/-- `.size` of a data frame counts cells, so both counts carry the number of columns. -/
def posRatioCells (cols : Nat) (lo hi : Rat) (d : List Sample) : Rat :=
  let w := d.filter fun s => decide (lo ≤ s.pred) && decide (s.pred < hi)
  let total := w.length * cols
  let pos := (w.filter (·.pos)).length * cols
  if total = 0 then hi else (pos : Rat) / (total : Rat)

def posRatio (lo hi : Rat) (d : List Sample) : Rat := posRatioCells 1 lo hi d

/-- Counting cells instead of rows does not change the ratio. -/
theorem cells_cancel (cols : Nat) (hc : 0 < cols) (lo hi : Rat) (d : List Sample) :
    posRatioCells cols lo hi d = posRatio lo hi d := by
  simp only [posRatio, posRatioCells, Nat.mul_one]
  generalize (d.filter _).length = n
  generalize (List.filter _ _).length = p
  by_cases h : n = 0
  · simp [h]
  · have h1 : n * cols ≠ 0 := Nat.mul_ne_zero h (by omega)
    simp only [h, h1, ite_false]
    have hn : (n : Rat) ≠ 0 := by exact_mod_cast h
    have hk : (cols : Rat) ≠ 0 := by exact_mod_cast (by omega : cols ≠ 0)
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    have := Rat.mul_inv_cancel (cols : Rat) hk
    grind

/-- `pos_ratio_for_score`. -/
def target (d : List Sample) (ts : List Rat) (score : Rat) : Option Rat :=
  (getInterval score ts).map fun (a, b) => posRatio a b d

theorem getInterval_some {score a b : Rat} {ts : List Rat} (h : getInterval score ts = some (a, b)) :
    a ∈ ts ∧ b ∈ ts ∧ a < score ∧ score < b ∧ ∀ t ∈ ts, a < t → t < b → t = score := by
  unfold getInterval at h
  split at h
  · rename_i x y hx hy; cases h
    have ⟨h1, h2⟩ := maxOf_some hx; have ⟨h3, h4⟩ := minOf_some hy
    simp only [List.mem_filter, decide_eq_true_eq] at h1 h2 h3 h4
    refine ⟨h1.1, h3.1, h1.2, h3.2, fun t ht hat htb => ?_⟩
    have k1 := h2 t; have k2 := h4 t; grind
  · cases h

theorem getInterval_isSome (score : Rat) (ts : List Rat) :
    (getInterval score ts).isSome ↔ (∃ t ∈ ts, t < score) ∧ ∃ t ∈ ts, score < t := by
  have key (p : Rat → Bool) : ts.filter p ≠ [] ↔ ∃ t ∈ ts, p t = true := by
    rw [ne_eq, List.filter_eq_nil_iff]
    constructor
    · intro h; exact Classical.byContradiction fun k => h fun t ht hp => k ⟨t, ht, hp⟩
    · rintro ⟨t, ht, hp⟩ h; exact h t ht hp
  have h1 := key (· < score); have h2 := key (score < ·)
  simp only [decide_eq_true_eq] at h1 h2
  rw [← h1, ← h2]; unfold getInterval
  cases ts.filter (· < score) <;> cases ts.filter (score < ·) <;> simp [maxOf, minOf]

/-- A row's own score is inside its window. So the `total == 0` branch is never used when
fitting, and the target is a true positive rate in [0, 1]. -/
theorem target_is_rate (d : List Sample) (ts : List Rat) (s : Sample) (hs : s ∈ d) (y : Rat)
    (h : target d ts s.pred = some y) :
    ∃ a b, getInterval s.pred ts = some (a, b) ∧
      (let w := d.filter fun s => decide (a ≤ s.pred) && decide (s.pred < b)
       0 < w.length ∧ y = ((w.filter (·.pos)).length : Rat) / (w.length : Rat)) ∧ 0 ≤ y ∧ y ≤ 1 := by
  unfold target at h
  cases hi : getInterval s.pred ts with
  | none => simp [hi] at h
  | some p =>
    obtain ⟨a, b⟩ := p
    have ⟨_, _, ha, hb, _⟩ := getInterval_some hi
    have hw : s ∈ d.filter (fun s => decide (a ≤ s.pred) && decide (s.pred < b)) := by
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs, by grind, hb⟩
    have hpos := List.length_pos_of_mem hw
    have hy : y = posRatio a b d := by simpa [hi] using h.symm
    have hne : ¬ (d.filter fun s => decide (a ≤ s.pred) && decide (s.pred < b)).length = 0 := by omega
    simp only [posRatio, posRatioCells, Nat.mul_one, hne, ite_false] at hy
    have hp : (0 : Rat) < ((d.filter fun s => decide (a ≤ s.pred) && decide (s.pred < b)).length : Rat) := by
      exact_mod_cast hpos
    refine ⟨a, b, rfl, ⟨hpos, hy⟩, ?_, ?_⟩
    · rw [hy]; exact div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    · rw [hy]; refine div_le hp ?_
      rw [Rat.one_mul]; exact_mod_cast List.length_filter_le ..

/-- A score that equals a threshold is averaged over the bins on both sides of it. -/
theorem score_on_threshold_uses_two_bins :
    let ts : List Rat := [0, 1/4, 1/2, 3/4, 1]
    getInterval (1/2) ts = some (1/4, 3/4) ∧ getInterval (3/5) ts = some (1/2, 3/4) := by decide +kernel

/-! ## Isotonic regression: pool adjacent violators

`IsotonicRegression.fit` minimises the weighted squared error over nondecreasing fits. The
algorithm below is that standard method. The library is not part of the release. -/

abbrev Pts := List (Rat × Rat)
def wsum (b : Pts) : Rat := (b.map (·.1)).sum
def ysum (b : Pts) : Rat := (b.map fun p => p.1 * p.2).sum
def mean (b : Pts) : Rat := ysum b / wsum b

/-- `st` holds finished blocks, last block first. -/
def pool : List Pts → Pts → List Pts
  | [], b => [b]
  | a :: st, b => if mean b ≤ mean a then pool st (a ++ b) else b :: a :: st

def pava (pts : Pts) : List Pts := (pts.foldl (fun st p => pool st [p]) []).reverse
def fitted (bs : List Pts) : List Rat := bs.flatMap fun b => b.map fun _ => mean b

/-- Weighted sum of `y - m` over a list. -/
def dev (m : Rat) (b : Pts) : Rat := (b.map fun p => p.1 * (p.2 - m)).sum

theorem dev_eq (m : Rat) (b : Pts) : dev m b = ysum b - m * wsum b := by
  induction b with
  | nil => simp [dev, ysum, wsum]; grind
  | cons p b ih => simp only [dev, ysum, wsum, List.map_cons, List.sum_cons] at ih ⊢; grind

theorem dev_append (m : Rat) (a b : Pts) : dev m (a ++ b) = dev m a + dev m b := by
  simp [dev, List.map_append, List.sum_append]

theorem wsum_append (a b : Pts) : wsum (a ++ b) = wsum a + wsum b := by
  simp [wsum, List.map_append, List.sum_append]
theorem ysum_append (a b : Pts) : ysum (a ++ b) = ysum a + ysum b := by
  simp [ysum, List.map_append, List.sum_append]

def Pos (b : Pts) : Prop := ∀ p ∈ b, 0 < p.1

theorem wsum_nonneg {b : Pts} (h : Pos b) : 0 ≤ wsum b := by
  induction b with
  | nil => simp [wsum]
  | cons p b ih =>
    have h1 := h p (by simp); have h2 := ih fun q hq => h q (by simp [hq])
    simp only [wsum, List.map_cons, List.sum_cons] at h2 ⊢; grind

theorem wsum_pos {b : Pts} (h : Pos b) (hb : b ≠ []) : 0 < wsum b := by
  cases b with
  | nil => exact absurd rfl hb
  | cons p b =>
    have h1 := h p (by simp); have h2 := wsum_nonneg (b := b) fun q hq => h q (by simp [hq])
    simp only [wsum, List.map_cons, List.sum_cons] at h2 ⊢; grind

/-- Every prefix averages at least the block mean. -/
structure Pooled (b : Pts) : Prop where
  ne : b ≠ []
  pos : Pos b
  prefixes : ∀ l r, b = l ++ r → 0 ≤ dev (mean b) l

theorem mean_mul {b : Pts} (h : 0 < wsum b) : mean b * wsum b = ysum b := div_mul_self (by grind)
theorem dev_mean {b : Pts} (h : 0 < wsum b) : dev (mean b) b = 0 := by
  rw [dev_eq, mean_mul h]; grind

theorem merged_mean {a b : Pts} (ha : 0 < wsum a) (hb : 0 < wsum b) (h : mean b ≤ mean a) :
    mean b ≤ mean (a ++ b) ∧ mean (a ++ b) ≤ mean a := by
  have h1 := mean_mul ha; have h2 := mean_mul hb
  have h3 : 0 < wsum a + wsum b := by grind
  unfold mean at *
  rw [ysum_append, wsum_append]
  have k1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ha)
  have k2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
  exact ⟨le_div h3 (by grind), div_le h3 (by grind)⟩

theorem dev_shift (m n : Rat) (b : Pts) : dev n b = dev m b + (m - n) * wsum b := by
  rw [dev_eq, dev_eq]; grind

theorem Pooled.append {a b : Pts} (ha : Pooled a) (hb : Pooled b) (h : mean b ≤ mean a) :
    Pooled (a ++ b) := by
  have wa := wsum_pos ha.pos ha.ne; have wb := wsum_pos hb.pos hb.ne
  have hpos : Pos (a ++ b) := fun p hp => (List.mem_append.mp hp).elim (ha.pos p) (hb.pos p)
  have ⟨m1, m2⟩ := merged_mean wa wb h
  have wab : 0 < wsum (a ++ b) := by rw [wsum_append]; grind
  refine ⟨by simp [ha.ne], hpos, fun l r he => ?_⟩
  rcases List.append_eq_append_iff.mp he with ⟨c, rfl, hc⟩ | ⟨c, hc, rfl⟩
  · -- the prefix covers `a` and a prefix `c` of `b`
    have hr : Pos r := fun p hp => hb.pos p (by rw [hc]; simp [hp])
    have h0 := hb.prefixes c r hc
    have total := dev_mean wab
    rw [dev_append] at total
    have hs := dev_shift (mean b) (mean (a ++ b)) c
    have hsb := dev_shift (mean b) (mean (a ++ b)) b
    rw [dev_mean wb] at hsb
    rw [dev_append]
    have hw : wsum b = wsum c + wsum r := by rw [hc, wsum_append]
    have := Rat.mul_nonneg (show 0 ≤ mean (a ++ b) - mean b by grind) (wsum_nonneg hr)
    rw [hw] at hsb
    grind
  · have hl : Pos l := fun p hp => ha.pos p (by rw [hc]; simp [hp])
    have h0 := ha.prefixes l c hc
    have hs := dev_shift (mean a) (mean (a ++ b)) l
    have := Rat.mul_nonneg (show 0 ≤ mean a - mean (a ++ b) by grind) (wsum_nonneg hl)
    grind

/-- Stack invariant: blocks are pooled, means strictly fall going down, and the points are kept. -/
structure Good (st : List Pts) (pts : Pts) : Prop where
  pooled : ∀ b ∈ st, Pooled b
  order : st.Pairwise fun a b => mean b < mean a
  keep : st.reverse.flatten = pts

theorem pool_good (st : List Pts) (b : Pts) (pts : Pts) (h : Good st pts) (hb : Pooled b) :
    Good (pool st b) (pts ++ b) := by
  induction st generalizing b pts with
  | nil =>
    have : pts = [] := by simpa using h.keep.symm
    subst this; exact ⟨by simpa [pool] using hb, by simp [pool], by simp [pool]⟩
  | cons a st ih =>
    have ha := h.pooled a (by simp)
    have hst : Good st st.reverse.flatten :=
      ⟨fun c hc => h.pooled c (by simp [hc]), (List.pairwise_cons.mp h.order).2, rfl⟩
    have hk : pts = st.reverse.flatten ++ a := by simpa using h.keep.symm
    unfold pool; split
    · rename_i hle
      have := ih (a ++ b) _ hst (ha.append hb hle)
      rw [hk, List.append_assoc]; exact this
    · rename_i hlt
      refine ⟨?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · exact hb
        · exact h.pooled c hc
      · refine List.pairwise_cons.mpr ⟨fun c hc => ?_, h.order⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · grind
        · have := (List.pairwise_cons.mp h.order).1 c hc; grind
      · simp [hk]

theorem single_pooled (p : Rat × Rat) (h : 0 < p.1) : Pooled [p] := by
  refine ⟨by simp, by simpa [Pos] using h, fun l r he => ?_⟩
  have hw : 0 < wsum [p] := wsum_pos (by simpa [Pos] using h) (by simp)
  cases l with
  | nil => simp [dev]
  | cons q l =>
    have : l = [] ∧ q = p := by simp at he; exact ⟨he.2.1, he.1.symm⟩
    rw [this.1, this.2, dev_mean hw]; exact Rat.le_refl

theorem foldl_good (pts st : _) (acc : Pts) (h : Good st acc) (hp : Pos pts) :
    Good (pts.foldl (fun st p => pool st [p]) st) (acc ++ pts) := by
  induction pts generalizing st acc with
  | nil => simpa using h
  | cons p pts ih =>
    have := ih _ _ (pool_good st [p] acc h (single_pooled p (hp p (by simp)))) fun q hq => hp q (by simp [hq])
    simpa using this

theorem pava_good (pts : Pts) (h : Pos pts) : Good (pava pts).reverse pts := by
  have := foldl_good pts [] [] ⟨by simp, by simp, rfl⟩ h
  simpa [pava] using this

theorem fitted_length (bs : List Pts) : (fitted bs).length = bs.flatten.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [fitted, List.flatMap_cons]

/-- The fit has one value per point and never decreases. -/
theorem isotonic_monotone (pts : Pts) (h : Pos pts) :
    (fitted (pava pts)).length = pts.length ∧ (fitted (pava pts)).Pairwise (· ≤ ·) := by
  have g := pava_good pts h
  have hk : (pava pts).flatten = pts := by simpa using g.keep
  refine ⟨by rw [fitted_length, hk], ?_⟩
  have ho : (pava pts).Pairwise fun a b => mean a < mean b := by
    have := List.pairwise_reverse.mp g.order; simpa using this
  unfold fitted
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ => ?_, ho.imp fun {a b} hab x hx y hy => ?_⟩
  · rw [List.pairwise_map]; exact List.Pairwise.imp (fun _ => Rat.le_refl) (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; grind

/-- Weighted squared error of a list of fitted values. -/
def err : Pts → List Rat → Rat
  | (w, y) :: ps, z :: zs => w * ((y - z) * (y - z)) + err ps zs
  | _, _ => 0

def cross (m : Rat) : Pts → List Rat → Rat
  | (w, y) :: ps, z :: zs => w * (y - m) * z + cross m ps zs
  | _, _ => 0

/-- Summation by parts: nonnegative prefix sums against a nondecreasing list. -/
theorem cross_bound (m : Rat) (b : Pts) (zs : List Rat) (c z0 : Rat) (hlen : zs.length = b.length)
    (hz : (z0 :: zs).Pairwise (· ≤ ·)) (hp : ∀ l r, b = l ++ r → 0 ≤ c + dev m l) (ht : c + dev m b = 0) :
    c * z0 + cross m b zs ≤ 0 := by
  induction b generalizing zs c z0 with
  | nil =>
    have : c = 0 := by simpa [dev, Rat.add_zero] using ht
    subst this; simp only [cross]; grind
  | cons p b ih =>
    obtain ⟨w, y⟩ := p
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      have hle := (List.pairwise_cons.mp hz).1 z (by simp)
      have hc : 0 ≤ c := by simpa [dev, Rat.add_zero] using hp [] _ rfl
      have step := ih zs (c + w * (y - m)) z (by simpa using hlen) (List.pairwise_cons.mp hz).2
        (fun l r he => by
          have := hp ((w, y) :: l) r (by simp [he])
          simp only [dev, List.map_cons, List.sum_cons] at this ⊢; grind)
        (by simp only [dev, List.map_cons, List.sum_cons] at ht ⊢; grind)
      have := Rat.mul_nonneg hc (show 0 ≤ z - z0 by grind)
      simp only [cross]; grind

def spread (m : Rat) : Pts → List Rat → Rat
  | (w, _) :: ps, z :: zs => w * ((z - m) * (z - m)) + spread m ps zs
  | _, _ => 0

theorem spread_nonneg (m : Rat) (b : Pts) (zs : List Rat) (h : Pos b) : 0 ≤ spread m b zs := by
  induction b generalizing zs with
  | nil => simp [spread]
  | cons p b ih =>
    cases zs with
    | nil => simp [spread]
    | cons z zs =>
      have h1 := Rat.mul_nonneg (Rat.le_of_lt (h p (by simp))) (sq_nonneg (z - m))
      have h2 := ih zs fun q hq => h q (by simp [hq])
      simp only [spread]; grind

theorem err_expand (m : Rat) (b : Pts) (zs : List Rat) (hlen : zs.length = b.length) :
    err b zs = err b (b.map fun _ => m) + spread m b zs - 2 * cross m b zs + 2 * m * dev m b := by
  induction b generalizing zs with
  | nil => simp [err, spread, cross, dev]; grind
  | cons p b ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      have := ih zs (by simpa using hlen)
      simp only [err, spread, cross, dev, List.map_cons, List.sum_cons] at this ⊢; grind

/-- Inside one pooled block, the mean beats every nondecreasing alternative. -/
theorem block_optimal (b : Pts) (h : Pooled b) (zs : List Rat) (hlen : zs.length = b.length)
    (hz : zs.Pairwise (· ≤ ·)) : err b (b.map fun _ => mean b) ≤ err b zs := by
  have d0 := dev_mean (wsum_pos h.pos h.ne)
  have hs := spread_nonneg (mean b) b zs h.pos
  have he := err_expand (mean b) b zs hlen
  have hc : cross (mean b) b zs ≤ 0 := by
    cases zs with
    | nil => cases b <;> simp [cross]
    | cons z zs =>
      have := cross_bound (mean b) b (z :: zs) 0 z hlen
        (List.pairwise_cons.mpr ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Rat.le_refl
          · exact (List.pairwise_cons.mp hz).1 x hx, hz⟩)
        (fun l r he => by have := h.prefixes l r he; grind) (by grind)
      grind
  rw [d0] at he; grind

theorem err_append (a b : Pts) (za zb : List Rat) (h : za.length = a.length) :
    err (a ++ b) (za ++ zb) = err a za + err b zb := by
  induction a generalizing za with
  | nil => simp at h; subst h; simp [err, Rat.zero_add]
  | cons p a ih =>
    cases za with
    | nil => simp at h
    | cons z za => have := ih za (by simpa using h); simp only [List.cons_append, err]; grind

theorem blocks_optimal (bs : List Pts) (h : ∀ b ∈ bs, Pooled b) (zs : List Rat)
    (hlen : zs.length = bs.flatten.length) (hz : zs.Pairwise (· ≤ ·)) :
    err bs.flatten (fitted bs) ≤ err bs.flatten zs := by
  induction bs generalizing zs with
  | nil => simp [fitted, err]
  | cons b bs ih =>
    have hsplit := (List.take_append_drop b.length zs).symm
    have hl : (zs.take b.length).length = b.length := by
      simp only [List.flatten_cons, List.length_append] at hlen; rw [List.length_take]; omega
    have h1 := block_optimal b (h b (by simp)) _ hl (hz.sublist (List.take_sublist ..))
    have h2 := ih (fun c hc => h c (by simp [hc])) (zs.drop b.length)
      (by simp only [List.flatten_cons, List.length_append] at hlen; rw [List.length_drop]; omega)
      (hz.sublist (List.drop_sublist ..))
    rw [hsplit, List.flatten_cons, err_append _ _ _ _ hl,
      show fitted (b :: bs) = (b.map fun _ => mean b) ++ fitted bs from rfl,
      err_append _ _ _ _ (by simp)]
    grind

/-- Pool adjacent violators returns a least squares isotonic fit. -/
theorem isotonic_optimal (pts : Pts) (h : Pos pts) (zs : List Rat) (hlen : zs.length = pts.length)
    (hz : zs.Pairwise (· ≤ ·)) : err pts (fitted (pava pts)) ≤ err pts zs := by
  have g := pava_good pts h
  have hk : (pava pts).flatten = pts := by simpa using g.keep
  have := blocks_optimal (pava pts) (fun b hb => g.pooled b (by simpa using hb)) zs (by rw [hk]; exact hlen) hz
  rwa [hk] at this

theorem mean_range {b : Pts} (h : Pos b) (hb : b ≠ []) (hy : ∀ p ∈ b, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    0 ≤ mean b ∧ mean b ≤ 1 := by
  have hw := wsum_pos h hb
  have key : 0 ≤ ysum b ∧ ysum b ≤ wsum b := by
    clear hw hb
    induction b with
    | nil => simp [ysum, wsum]
    | cons p b ih =>
      have ⟨h1, h2⟩ := ih (fun q hq => h q (by simp [hq])) fun q hq => hy q (by simp [hq])
      have ⟨h3, h4⟩ := hy p (by simp); have h5 := h p (by simp)
      have k1 := Rat.mul_nonneg (Rat.le_of_lt h5) h3
      have k2 := Rat.mul_nonneg (Rat.le_of_lt h5) (show 0 ≤ 1 - p.2 by grind)
      simp only [ysum, wsum, List.map_cons, List.sum_cons] at h1 h2 ⊢; constructor <;> grind
  exact ⟨div_nonneg key.1 (Rat.le_of_lt hw), div_le hw (by grind)⟩

/-- Targets in [0, 1] give fitted values in [0, 1], so `y_min=0, y_max=1` never changes the fit. -/
theorem isotonic_range (pts : Pts) (h : Pos pts) (hy : ∀ p ∈ pts, 0 ≤ p.2 ∧ p.2 ≤ 1) :
    ∀ z ∈ fitted (pava pts), 0 ≤ z ∧ z ≤ 1 := by
  have g := pava_good pts h
  have hk : (pava pts).flatten = pts := by simpa using g.keep
  intro z hz
  obtain ⟨b, hb, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
  have p := g.pooled b (by simpa using hb)
  exact mean_range p.pos p.ne fun q hq => hy q (by rw [← hk]; exact List.mem_flatten.mpr ⟨b, hb, hq⟩)

/-! ## adult-content/calibration.py: fitting and the output table (61-97) -/

/-- Prediction between fitted points is linear, and constant outside them (`out_of_bounds="clip"`). -/
def interp (x0 y0 : Rat) : List (Rat × Rat) → Rat → Rat
  | [], _ => y0
  | (x1, y1) :: r, q =>
    if q ≤ x0 then y0
    else if q < x1 then y0 + (q - x0) / (x1 - x0) * (y1 - y0)
    else interp x1 y1 r q

/-- Knots with strictly increasing `x` and nondecreasing `y`. -/
def Knots (x0 y0 : Rat) : List (Rat × Rat) → Prop
  | [] => True
  | (x1, y1) :: r => x0 < x1 ∧ y0 ≤ y1 ∧ Knots x1 y1 r

theorem interp_left (x0 y0 q : Rat) (r) (h : q ≤ x0) : interp x0 y0 r q = y0 := by
  cases r with
  | nil => rfl
  | cons p r => simp [interp, h]

theorem segment_bounds {x0 x1 y0 y1 q : Rat} (hx : x0 < x1) (hy : y0 ≤ y1) (h0 : x0 ≤ q) (h1 : q ≤ x1) :
    y0 ≤ y0 + (q - x0) / (x1 - x0) * (y1 - y0) ∧ y0 + (q - x0) / (x1 - x0) * (y1 - y0) ≤ y1 := by
  have hd : 0 < x1 - x0 := by grind
  have a := div_nonneg (show 0 ≤ q - x0 by grind) (Rat.le_of_lt hd)
  have b : (q - x0) / (x1 - x0) ≤ 1 := div_le hd (by grind)
  have k1 := Rat.mul_nonneg a (show 0 ≤ y1 - y0 by grind)
  have k2 := Rat.mul_nonneg (show 0 ≤ 1 - (q - x0) / (x1 - x0) by grind) (show 0 ≤ y1 - y0 by grind)
  constructor <;> grind

theorem interp_ge (x0 y0 : Rat) (r) (h : Knots x0 y0 r) (q : Rat) : y0 ≤ interp x0 y0 r q := by
  induction r generalizing x0 y0 with
  | nil => exact Rat.le_refl
  | cons p r ih =>
    obtain ⟨x1, y1⟩ := p; obtain ⟨hx, hy, hk⟩ := h
    simp only [interp]; split
    · exact Rat.le_refl
    · split
      · exact (segment_bounds hx hy (by grind) (by grind)).1
      · have := ih x1 y1 hk; grind

/-- Calibrated probability never falls as the raw score rises. -/
theorem interp_mono (x0 y0 : Rat) (r) (h : Knots x0 y0 r) {p q : Rat} (hpq : p ≤ q) :
    interp x0 y0 r p ≤ interp x0 y0 r q := by
  induction r generalizing x0 y0 with
  | nil => exact Rat.le_refl
  | cons k r ih =>
    obtain ⟨x1, y1⟩ := k
    by_cases h0 : p ≤ x0
    · rw [interp_left _ _ _ _ h0]; exact interp_ge _ _ _ h _
    · obtain ⟨hx, hy, hk⟩ := h
      have h0' : ¬ q ≤ x0 := by grind
      simp only [interp, h0, h0', ite_false]
      by_cases h1 : q < x1
      · have h1' : p < x1 := by grind
        simp only [h1, h1', ite_true]
        have m := div_mono (c := x1 - x0) (by grind) (show p - x0 ≤ q - x0 by grind)
        have := Rat.mul_le_mul_of_nonneg_right m (show 0 ≤ y1 - y0 by grind)
        grind
      · simp only [h1, ite_false]; split
        · have a := (segment_bounds hx hy (show x0 ≤ p by grind) (by grind)).2
          have b := interp_ge x1 y1 r hk q; grind
        · exact ih x1 y1 hk

theorem interp_range (x0 y0 : Rat) (r) (h : Knots x0 y0 r) (h0 : 0 ≤ y0) (h1 : y0 ≤ 1)
    (hr : ∀ p ∈ r, p.2 ≤ 1) (q : Rat) : 0 ≤ interp x0 y0 r q ∧ interp x0 y0 r q ≤ 1 := by
  refine ⟨by have := interp_ge x0 y0 r h q; grind, ?_⟩
  induction r generalizing x0 y0 with
  | nil => exact h1
  | cons p r ih =>
    obtain ⟨x1, y1⟩ := p; obtain ⟨hx, hy, hk⟩ := h
    have hy1 : y1 ≤ 1 := hr (x1, y1) (by simp)
    simp only [interp]; split
    · exact h1
    · split
      · have := (segment_bounds hx hy (show x0 ≤ q by grind) (by grind)).2; grind
      · exact ih x1 y1 hk (by grind) hy1 fun p hp => hr p (by simp [hp])

/-- Sorted distinct values. The library averages rows that share a score, and here such rows also
share a target. -/
def insertU (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertU x ys
def distinct (l : List Rat) : List Rat := l.foldr insertU []

theorem mem_insertU (x z : Rat) (l : List Rat) : z ∈ insertU x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertU]
  | cons y ys ih =>
    simp only [insertU]; split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, ih]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem insertU_sorted (x : Rat) (l : List Rat) (h : l.Pairwise (· < ·)) :
    (insertU x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertU]
  | cons y ys ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    simp only [insertU]; split
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · assumption
      · have := h1 z hz; grind
    · split
      · exact h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih h2⟩
        rcases (mem_insertU x z ys).mp hz with rfl | hz
        · grind
        · exact h1 z hz

theorem distinct_sorted (l : List Rat) : (distinct l).Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact insertU_sorted x _ ih
theorem mem_distinct (l : List Rat) (z : Rat) : z ∈ distinct l ↔ z ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons x l ih => simp only [distinct, List.foldr_cons, List.mem_cons] at ih ⊢; rw [mem_insertU, ih]

/-- One weighted point per distinct score. `none` if any score has no interval. -/
def points (d : List Sample) (ts : List Rat) : Option Pts :=
  (distinct (d.map (·.pred))).mapM fun x =>
    (target d ts x).map fun y => (((d.countP (·.pred == x) : Nat) : Rat), y)

/-- `calibrate_scores`. `none` where the source raises. -/
def calibrate (d : List Sample) (ts : List Rat) : Option (List (Row × Rat)) := do
  let pts ← points d ts
  let rows ← ts.mapM (atThreshold d)
  match distinct (d.map (·.pred)), fitted (pava pts) with
  | x0 :: xs, y0 :: ys => some (rows.zip (ts.map (interp x0 y0 (xs.zip ys))))
  | _, _ => none

theorem mapM_some {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) :
    r.length = l.length ∧ ∀ (i : Nat) (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i] := by
  induction l generalizing r with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, bs, hbs, h⟩ := h; cases h
    have ⟨h1, h2⟩ := ih hbs
    refine ⟨by simp [h1], fun i hi hr => ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using h2 i (by simpa using hi) (by simpa using hr)

theorem mapM_isSome (f : α → Option β) (l : List α) :
    (l.mapM f).isSome ↔ ∀ a ∈ l, (f a).isSome := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, List.mem_cons, forall_eq_or_imp, ← ih]
    cases f a <;> cases l.mapM f <;> simp

theorem mapM_mem {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) {b : β} (hb : b ∈ r) :
    ∃ a ∈ l, f a = some b := by
  have ⟨h1, h2⟩ := mapM_some h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ⟨l[i]'(by omega), List.getElem_mem _, h2 i (by omega) hi⟩

theorem points_ok (d : List Sample) (ts : List Rat) (pts : Pts) (h : points d ts = some pts) :
    pts.length = (distinct (d.map (·.pred))).length ∧ Pos pts ∧ ∀ p ∈ pts, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  refine ⟨(mapM_some h).1, ?_, ?_⟩ <;> intro p hp <;> obtain ⟨x, hx, he⟩ := mapM_mem h hp <;>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((mem_distinct _ _).mp hx) <;>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
  · have : 0 < d.countP (·.pred == s.pred) := List.countP_pos_iff.mpr ⟨s, hs, by simp⟩
    show (0 : Rat) < ((d.countP (·.pred == s.pred) : Nat) : Rat)
    exact_mod_cast this
  · obtain ⟨_, _, _, _, h0, h1⟩ := target_is_rate d ts s hs y hy; exact ⟨h0, h1⟩

theorem knots_of_sorted (x0 y0 : Rat) (xs ys : List Rat) (hx : (x0 :: xs).Pairwise (· < ·))
    (hy : (y0 :: ys).Pairwise (· ≤ ·)) : Knots x0 y0 (xs.zip ys) := by
  induction xs generalizing x0 y0 ys with
  | nil => trivial
  | cons x xs ih =>
    cases ys with
    | nil => trivial
    | cons y ys =>
      have ⟨a, b⟩ := List.pairwise_cons.mp hx; have ⟨c, e⟩ := List.pairwise_cons.mp hy
      exact ⟨a x (by simp), c y (by simp), ih x y ys b e⟩

/-- The finished table: one row per threshold, each with its own metrics. Over increasing
thresholds, calibrated probability never falls and recall and false positive rate never rise. -/
theorem calibrate_table (d : List Sample) (ts : List Rat) (out : List (Row × Rat))
    (h : calibrate d ts = some out) (hts : ts.Pairwise (· ≤ ·)) :
    out.map (·.1.threshold) = ts ∧
    (∀ p ∈ out, atThreshold d p.1.threshold = some p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
    out.Pairwise fun a b => a.2 ≤ b.2 ∧ b.1.recallAt ≤ a.1.recallAt ∧ b.1.fprAt ≤ a.1.fprAt := by
  simp only [calibrate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨pts, hp, rows, hr, h⟩ := h
  have ⟨hl, hpos, hy⟩ := points_ok d ts pts hp
  split at h
  · rename_i x0 xs y0 ys hx hf
    cases h
    have hk : Knots x0 y0 (xs.zip ys) :=
      knots_of_sorted x0 y0 xs ys (hx ▸ distinct_sorted _) (hf ▸ (isotonic_monotone pts hpos).2)
    have hrg := isotonic_range pts hpos hy
    rw [hf] at hrg
    have hbound := interp_range x0 y0 _ hk (hrg y0 (by simp)).1 (hrg y0 (by simp)).2
      fun p hp => (hrg p.2 (by simp [(List.of_mem_zip hp).2])).2
    have ⟨rl, rg⟩ := mapM_some hr
    have hth : ∀ (i : Nat) (hi : i < rows.length), rows[i].threshold = ts[i]'(by omega) := fun i hi =>
      (metrics_in_range d _ _ (rg i (by omega) hi)).1
    refine ⟨?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [rl]
      · intro i h1 h2; simp [hth]
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zip, List.length_map] at hi
      simp only [List.getElem_zip, List.getElem_map]
      rw [hth i (by omega)]
      exact ⟨rg i (by omega) (by omega), hbound _⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_zip, List.length_map] at hi hj
      simp only [List.getElem_zip, List.getElem_map]
      have hle := List.pairwise_iff_getElem.mp hts i j (by omega) (by omega) hij
      exact ⟨interp_mono _ _ _ hk hle,
        recall_fpr_antitone d hle _ _ (rg i (by omega) (by omega)) (rg j (by omega) (by omega))⟩
  · cases h

/-- When the table exists. With thresholds that span the scores, the run succeeds exactly when
there is at least one row of each class and every score lies strictly inside the threshold range. -/
theorem calibrate_succeeds_iff (d : List Sample) (ts : List Rat) (lo hi : Rat) (hlo : lo ∈ ts) (hhi : hi ∈ ts)
    (hall : ∀ t ∈ ts, lo ≤ t ∧ t ≤ hi) :
    (calibrate d ts).isSome ↔
      (∃ s ∈ d, s.pos = true) ∧ (∃ s ∈ d, s.pos = false) ∧ ∀ s ∈ d, lo < s.pred ∧ s.pred < hi := by
  have hpt : (points d ts).isSome ↔ ∀ s ∈ d, lo < s.pred ∧ s.pred < hi := by
    unfold points; rw [mapM_isSome]
    constructor
    · intro h s hs
      have := h s.pred ((mem_distinct _ _).mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))
      simp only [target, Option.isSome_map] at this
      obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := (getInterval_isSome _ _).mp this
      have := (hall a ha).1; have := (hall b hb).2; grind
    · intro h x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((mem_distinct _ _).mp hx)
      simp only [target, Option.isSome_map]
      exact (getInterval_isSome _ _).mpr ⟨⟨lo, hlo, (h s hs).1⟩, hi, hhi, (h s hs).2⟩
  constructor
  · intro h
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
    simp only [calibrate, Option.bind_eq_bind, Option.bind_eq_some_iff] at hout
    obtain ⟨pts, hp, rows, hr, _⟩ := hout
    have hin := hpt.mp (by simp [hp])
    have hrows := (mapM_isSome _ _).mp (by simp [hr] : (ts.mapM (atThreshold d)).isSome)
    have := (metrics_need_both_classes d lo hi (fun s hs => Rat.le_of_lt (hin s hs).1)
      fun s hs => (hin s hs).2).mp ⟨hrows lo hlo, hrows hi hhi⟩
    exact ⟨this.1, this.2, hin⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨pts, hp⟩ := Option.isSome_iff_exists.mp (hpt.mpr h3)
    obtain ⟨rows, hr⟩ := Option.isSome_iff_exists.mp
      ((mapM_isSome (atThreshold d) ts).mpr fun t _ => both_classes_suffice d t h1 h2)
    have ⟨hl, hpos, _⟩ := points_ok d ts pts hp
    have hlen := (isotonic_monotone pts hpos).1
    obtain ⟨s, hs, _⟩ := h1
    have hm := (mem_distinct (d.map (·.pred)) s.pred).mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
    simp only [calibrate, hp, hr, Option.bind_eq_bind, Option.bind_some]
    cases hx : distinct (d.map (·.pred)) with
    | nil => simp [hx] at hm
    | cons x xs =>
      cases hf : fitted (pava pts) with
      | nil => rw [hx] at hl; rw [hf] at hlen; simp at hl hlen; omega
      | cons y ys => simp

/-! ## clip: embeddings and similarity (model_utils.py:4-11, model.py:225-243) -/

def dot : List Rat → List Rat → Rat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- `n` is the Euclidean norm of `x`. Square roots are not computed here, so the norm is given by
its defining property. -/
structure IsNorm (x : List Rat) (n : Rat) : Prop where
  nonneg : 0 ≤ n
  sq : n * n = dot x x

def scale (c : Rat) (x : List Rat) : List Rat := x.map (c * ·)
/-- `x / x.norm(dim=-1, keepdim=True)`. -/
def normalize (n : Rat) (x : List Rat) : List Rat := x.map (· / n)

theorem normalize_eq (n : Rat) (x : List Rat) : normalize n x = scale n⁻¹ x := by
  simp only [normalize, scale]; congr 1; funext a; rw [Rat.div_def]; grind

theorem dot_scale (c e : Rat) (x y : List Rat) : dot (scale c x) (scale e y) = c * e * dot x y := by
  induction x generalizing y with
  | nil => simp [scale, dot]
  | cons a x ih => cases y with
    | nil => simp [scale, dot]
    | cons b y => have := ih y; simp only [scale, List.map_cons, dot] at this ⊢; grind

theorem dot_comm (x y : List Rat) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y with
    | nil => rfl
    | cons b y => simp only [dot]; rw [ih]; grind

theorem dot_self_nonneg (x : List Rat) : 0 ≤ dot x x := by
  induction x with
  | nil => exact Rat.le_refl
  | cons a x ih => have := sq_nonneg a; simp only [dot]; grind

/-- `a·y - b·x`, entry by entry, used for Cauchy–Schwarz. -/
theorem combo_nonneg (a b : Rat) (x y : List Rat) (h : x.length = y.length) :
    0 ≤ a * a * dot y y - 2 * a * b * dot x y + b * b * dot x x := by
  induction x generalizing y with
  | nil => cases y with
    | nil => simp only [dot]; grind
    | cons => simp at h
  | cons p x ih => cases y with
    | nil => simp at h
    | cons q y =>
      have := ih y (by simpa using h); have := sq_nonneg (a * q - b * p)
      simp only [dot]; grind

theorem sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b ∧ -b ≤ a := by
  constructor
  · refine Classical.byContradiction fun k => ?_
    have := Rat.mul_pos (show 0 < a - b by grind) (show 0 < a + b by grind); grind
  · refine Classical.byContradiction fun k => ?_
    have := Rat.mul_pos (show 0 < -a - b by grind) (show 0 < b - a by grind); grind

theorem cauchy_schwarz (x y : List Rat) (n m : Rat) (h : x.length = y.length) (hx : IsNorm x n)
    (hy : IsNorm y m) (hn : 0 < n) (hm : 0 < m) : dot x y ≤ n * m ∧ -(n * m) ≤ dot x y := by
  have hp := Rat.mul_pos hn hm
  have k (s : Rat) (hs : s = 1 ∨ s = -1) : 0 ≤ n * m - s * dot x y := by
    have := combo_nonneg n (s * m) x y h
    rw [← hx.sq, ← hy.sq] at this
    have e : n * n * (m * m) - 2 * n * (s * m) * dot x y + s * m * (s * m) * (n * n)
        = 2 * (n * m) * (n * m - s * dot x y) := by rcases hs with rfl | rfl <;> grind
    rw [e] at this
    refine Classical.byContradiction fun c => ?_
    have := Rat.mul_pos hp (show 0 < -(n * m - s * dot x y) by grind); grind
  have := k 1 (.inl rfl); have := k (-1) (.inr rfl); constructor <;> grind

/-- A normalised nonzero embedding has norm 1. -/
theorem normalize_unit (x : List Rat) (n : Rat) (h : IsNorm x n) (hn : 0 < n) :
    IsNorm (normalize n x) 1 := by
  refine ⟨by decide, ?_⟩
  rw [normalize_eq, dot_scale, ← h.sq]
  have := Rat.mul_inv_cancel n (by grind); grind

/-- `get_logits` normalises twice. The second time changes nothing. -/
theorem normalize_twice (x : List Rat) (n m : Rat) (h : IsNorm x n) (hn : 0 < n)
    (hm : IsNorm (normalize n x) m) : normalize m (normalize n x) = normalize n x := by
  have h1 := (normalize_unit x n h hn).sq
  have h2 := hm.sq; have h3 := hm.nonneg
  have : m = 1 := by
    have a := sq_le (show (0 : Rat) ≤ 1 by decide) (show m * m ≤ 1 * 1 by grind)
    have b := sq_le h3 (show 1 * 1 ≤ m * m by grind); grind
  subst this; simp only [normalize, List.map_map]; congr 1; funext a
  simp only [Function.comp, Rat.div_def]; rw [show (1 : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]

/-- Only direction matters: rescaling an embedding leaves its normalised form unchanged. -/
theorem normalize_scale (x : List Rat) (c n : Rat) (hc : 0 < c) :
    normalize (c * n) (scale c x) = normalize n x := by
  rw [normalize_eq, normalize_eq]; simp only [scale, List.map_map]; congr 1; funext a
  have := Rat.mul_inv_cancel c (by grind)
  simp only [Function.comp, Rat.inv_mul_rev]; grind

/-- `logit_scale * x1 @ x2.t()`. `e` is the exponential of the learned parameter. -/
def imageLogits (e : Rat) (xs ys : List (List Rat)) : List (List Rat) :=
  xs.map fun x => ys.map fun y => min e 100 * dot x y
def textLogits (e : Rat) (xs ys : List (List Rat)) : List (List Rat) :=
  ys.map fun y => xs.map fun x => min e 100 * dot x y

/-- Each logit is a cosine times the clamped scale, so its size is at most 100. -/
theorem logit_bound (e : Rat) (he : 0 < e) (x y : List Rat) (hl : x.length = y.length)
    (hx : IsNorm x 1) (hy : IsNorm y 1) :
    min e 100 * dot x y ≤ min e 100 ∧ -(min e 100) ≤ min e 100 * dot x y ∧ min e 100 ≤ 100 := by
  have ⟨a, b⟩ := cauchy_schwarz x y 1 1 hl hx hy (by decide) (by decide)
  have hs : 0 < min e 100 ∧ min e 100 ≤ 100 := by constructor <;> grind
  have k1 := Rat.mul_nonneg (Rat.le_of_lt hs.1) (show 0 ≤ 1 - dot x y by grind)
  have k2 := Rat.mul_nonneg (Rat.le_of_lt hs.1) (show 0 ≤ 1 + dot x y by grind)
  refine ⟨?_, ?_, hs.2⟩ <;> grind

/-- An embedding scores highest against itself. -/
theorem self_similarity_max (x y : List Rat) (hl : x.length = y.length) (hx : IsNorm x 1) (hy : IsNorm y 1) :
    dot x y ≤ dot x x := by
  have := (cauchy_schwarz x y 1 1 hl hx hy (by decide) (by decide)).1; have := hx.sq; grind

/-- The training loss for abstract cross entropy: `(CE(image) + CE(text)) / 2`. -/
def clipLoss (ce : List (List Rat) → Rat) (e : Rat) (xs ys : List (List Rat)) : Rat :=
  (ce (imageLogits e xs ys) + ce (textLogits e xs ys)) / 2

/-- Images and texts play symmetric roles in the logits and the loss. -/
theorem clip_symmetric (ce) (e : Rat) (xs ys : List (List Rat)) :
    textLogits e xs ys = imageLogits e ys xs ∧ clipLoss ce e xs ys = clipLoss ce e ys xs := by
  have h (xs ys : List (List Rat)) : textLogits e xs ys = imageLogits e ys xs := by
    simp only [textLogits, imageLogits]; congr 1; funext y; congr 1; funext x; rw [dot_comm]
  refine ⟨h xs ys, ?_⟩
  simp only [clipLoss, h]; grind

/-! ## clip/modules.py: activation and normalisation layers -/

/-- `GeLU.forward`, with `tanh` and `sqrt(2/pi)` as parameters. -/
def gelu (tanh : Rat → Rat) (c x : Rat) : Rat :=
  5/10 * x * (1 + tanh (c * (x + 44715/1000000 * (x * x * x))))

theorem gelu_reflect (tanh : Rat → Rat) (hodd : ∀ a, tanh (-a) = -tanh a) (c x : Rat) :
    gelu tanh c x - gelu tanh c (-x) = x := by
  unfold gelu
  rw [show c * (-x + 44715/1000000 * (-x * -x * -x)) = -(c * (x + 44715/1000000 * (x * x * x))) by grind, hodd]
  grind

theorem gelu_bounds (tanh : Rat → Rat) (h : ∀ a, -1 ≤ tanh a ∧ tanh a ≤ 1) (c x : Rat) :
    (0 ≤ x → 0 ≤ gelu tanh c x ∧ gelu tanh c x ≤ x) ∧ (x ≤ 0 → x ≤ gelu tanh c x ∧ gelu tanh c x ≤ 0) := by
  unfold gelu
  have ⟨a, b⟩ := h (c * (x + 44715/1000000 * (x * x * x)))
  generalize tanh _ = t at *
  constructor <;> intro hx
  · have := Rat.mul_nonneg hx (show 0 ≤ 1 + t by grind); have := Rat.mul_nonneg hx (show 0 ≤ 1 - t by grind)
    constructor <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ 1 + t by grind)
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ 1 - t by grind)
    constructor <;> grind

def average (x : List Rat) : Rat := x.sum / (x.length : Rat)
/-- `LayerNorm.forward` before the learned `a_2` and `b_2`. `std` is given. -/
def layerNorm (std eps : Rat) (x : List Rat) : List Rat := x.map fun a => (a - average x) / (std + eps)

theorem sum_affine (x : List Rat) (m k : Rat) :
    (x.map fun a => (a - m) / k).sum = (x.sum - (x.length : Rat) * m) / k := by
  induction x with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Rat.div_def]; grind
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih]; simp only [List.sum_cons, Rat.div_def, List.length_cons, Rat.natCast_add]; grind

/-- The normalised layer output has mean zero for any spread. -/
theorem layerNorm_centered (std eps : Rat) (x : List Rat) (hx : x ≠ []) : (layerNorm std eps x).sum = 0 := by
  unfold layerNorm; rw [sum_affine]
  have hn : ((x.length : Nat) : Rat) ≠ 0 := by
    have := List.length_pos_iff.mpr hx; exact_mod_cast (by omega : x.length ≠ 0)
  have := div_mul_self (a := x.sum) hn
  unfold average
  rw [show x.sum - (x.length : Rat) * (x.sum / x.length) = 0 by grind]; simp [Rat.div_def]

/-- Adding a constant to every input changes nothing, since the spread is unchanged. -/
theorem layerNorm_shift (std eps c : Rat) (x : List Rat) (hx : x ≠ []) :
    layerNorm std eps (x.map (· + c)) = layerNorm std eps x := by
  have hn : ((x.length : Nat) : Rat) ≠ 0 := by
    have := List.length_pos_iff.mpr hx; exact_mod_cast (by omega : x.length ≠ 0)
  have hs : (x.map (· + c)).sum = x.sum + (x.length : Rat) * c := by
    clear hx hn
    induction x with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil]; grind
    | cons a x ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add]; grind
  have ha : average (x.map (· + c)) = average x + c := by
    unfold average; rw [hs, List.length_map]
    have := Rat.mul_inv_cancel _ hn; simp only [Rat.div_def]; grind
  simp only [layerNorm, List.map_map, ha]; congr 1; funext a; simp only [Function.comp]; congr 1; grind

/-! ## clip/training.py: running loss and checkpoints -/

/-- `train_utils.get_avg`. -/
def getAvg (prev x : Rat) (n : Nat) : Rat := (prev * n + x) / (n + 1)
def running (acc : Rat) (n : Nat) : List Rat → Rat
  | [] => acc
  | x :: xs => running (getAvg acc x n) (n + 1) xs

theorem running_from (xs : List Rat) (acc : Rat) (n : Nat) :
    running acc n xs * ((n + xs.length : Nat) : Rat) = acc * n + xs.sum := by
  induction xs generalizing acc n with
  | nil => simp only [running, List.length_nil, List.sum_nil, Nat.add_zero]; grind
  | cons x xs ih =>
    have hn : ((n : Rat) + 1) ≠ 0 := by have := Rat.natCast_nonneg (a := n); grind
    have h := ih (getAvg acc x n) (n + 1)
    have e : getAvg acc x n * ((n : Rat) + 1) = acc * n + x := div_mul_self hn
    simp only [running, List.length_cons, List.sum_cons]
    rw [show n + (xs.length + 1) = n + 1 + xs.length by omega, h, Rat.natCast_add]
    grind

/-- `running_loss` is the exact mean of all batch losses so far. -/
theorem running_is_mean (xs : List Rat) (h : xs ≠ []) : running 0 0 xs = xs.sum / (xs.length : Rat) := by
  have := running_from xs 0 0
  have hn : ((xs.length : Nat) : Rat) ≠ 0 := by
    have := List.length_pos_iff.mpr h; exact_mod_cast (by omega : xs.length ≠ 0)
  rw [Nat.zero_add] at this
  rw [show xs.sum = running 0 0 xs * (xs.length : Rat) by grind, Rat.div_def, Rat.mul_assoc,
    Rat.mul_inv_cancel _ hn, Rat.mul_one]

/-- `take(num_training_steps + 1)` gives steps `0 … n`. A checkpoint is written before that step's
optimizer update, so it holds as many updates as its step number. -/
def checkpoints (n interval : Nat) : List Nat :=
  (List.range (n + 1)).filter fun step => step % interval == 0 || step == n

/-- The last checkpoint is step `n`, with exactly `num_training_steps` updates. One more update
runs after it and is not saved. -/
theorem last_checkpoint (n interval : Nat) :
    (checkpoints n interval).getLast? = some n ∧ (List.range (n + 1)).length = n + 1 := by
  simp [checkpoints, List.range_succ, List.filter_append]

/-! ## clip/utils/data_utils.py: image preparation (56-105, 235-284) -/

/-- `tf.math.round`: nearest integer, ties to even. -/
def roundEven (q : Rat) : Int :=
  let f := q.floor
  let r := q - f
  if r < 1/2 then f else if 1/2 < r then f + 1 else if f % 2 = 0 then f else f + 1

theorem roundEven_int (z : Int) : roundEven z = z := by
  simp only [roundEven, Rat.floor_intCast]
  rw [ite_eq_left (by rw [show (z : Rat) - z = 0 by grind]; decide +kernel)]

theorem roundEven_near (q : Rat) : (roundEven q : Rat) ≤ q + 1/2 ∧ q - 1/2 ≤ (roundEven q : Rat) := by
  have h1 := Rat.floor_le q; have h2 := Rat.lt_floor_add_one q
  simp only [roundEven]
  have e : ((q.floor + 1 : Int) : Rat) = (q.floor : Rat) + 1 := by simp [Rat.intCast_add]
  split
  · constructor <;> grind
  · split
    · rw [e]; constructor <;> grind
    · split
      · constructor <;> grind
      · rw [e]; constructor <;> grind

/-- Output size of `aspect_preserving_resize`. -/
def resized (h w s : Nat) : Int × Int :=
  let f : Rat := if h > w then (s : Rat) / w else (s : Rat) / h
  (max (roundEven (h * f)) s, max (roundEven (w * f)) s)

theorem scale_self (n s : Nat) (hn : 0 < n) : (n : Rat) * ((s : Rat) / n) = s := by
  have : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have := div_mul_self (a := (s : Rat)) this; grind

/-- The shorter side becomes exactly `s` and the other at least `s`. So the central `s` by `s`
crop always fits, whatever the image shape. -/
theorem resize_fits (h w s : Nat) (hh : 0 < h) (hw : 0 < w) :
    let r := resized h w s
    (s : Int) ≤ r.1 ∧ (s : Int) ≤ r.2 ∧ (w < h → r.2 = s) ∧ (h ≤ w → r.1 = s) := by
  have hz (n : Nat) : roundEven (n : Rat) = (n : Int) := by
    have := roundEven_int (n : Int); rwa [Rat.intCast_natCast] at this
  simp only [resized]
  refine ⟨by omega, by omega, fun k => ?_, fun k => ?_⟩
  · rw [ite_eq_left (by omega), scale_self w s hw, hz]; omega
  · rw [ite_eq_right (by omega), scale_self h s hh, hz]; omega

structure Stats where
  means : List Rat
  stdevs : List Rat
def pretrained : Stats := ⟨[48145466/10^8, 4578275/10^7, 40821073/10^8], [26862954/10^8, 26130258/10^8, 27577711/10^8]⟩
def twitter : Stats :=
  ⟨[5233059176252566/10^16, 4864276130294983/10^16, 4649590681783273/10^16],
   [3215334269073608/10^16, 3114275303605159/10^16, 3149949567754017/10^16]⟩
/-- One channel of `(image - means) / stdevs`. -/
def normPixel (s : Stats) (c : Nat) (px : Rat) : Rat := (px - s.means.getD c 0) / s.stdevs.getD c 1

/-- The Keras path normalises with `TWITTER_*` and the serving export passes `PRETRAINED_*`. In each
channel the two agree on at most one pixel value, and never on black or white. -/
theorem export_paths_differ (c : Nat) (hc : c < 3) (px qx : Rat)
    (hp : normPixel twitter c px = normPixel pretrained c px)
    (hq : normPixel twitter c qx = normPixel pretrained c qx) : px = qx ∧ px ≠ 0 ∧ px ≠ 1 := by
  match c, hc with
  | 0, _ | 1, _ | 2, _ =>
    simp [normPixel, twitter, pretrained, Rat.div_def] at hp hq
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## clip/utils/data_utils.py: writing shards (188-232) -/

/-- Loop state: records waiting, and files written as (shard number, records). -/
def shardStep (per total : Nat) (st : List α × List (Nat × List α)) (p : α × Nat) :
    List α × List (Nat × List α) :=
  let buf := st.1 ++ [p.1]
  if (p.2 + 1) % per = 0 ∨ p.2 + 1 = total then ([], st.2 ++ [(p.2 / per + 1, buf)]) else (buf, st.2)
def shards (per total : Nat) (xs : List α) : List (Nat × List α) :=
  (xs.zipIdx.foldl (shardStep per total) ([], [])).2

theorem mod_wrap (i per : Nat) (h : i % per + 1 = per) : (i + 1) % per = 0 := by
  have hd := Nat.div_add_mod i per
  rw [show i + 1 = per * (i / per) + per by omega]; simp

theorem mod_step (i per : Nat) (hp : 0 < per) : i % per + 1 = per ∨ (i + 1) % per = i % per + 1 := by
  by_cases h : i % per + 1 = per
  · exact .inl h
  · right
    have hd := Nat.div_add_mod i per; have hl := Nat.mod_lt i hp
    calc (i + 1) % per = (i % per + 1 + per * (i / per)) % per := by congr 1; omega
      _ = i % per + 1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem shard_loop (per total : Nat) (hp : 0 < per) (xs : List α) (i : Nat)
    (buf : List α) (out : List (Nat × List α)) (ht : i + xs.length = total)
    (hb : buf.length = i % per) (hk : ∀ f ∈ out, f.1 * per ≤ i) (ho : (out.map (·.1)).Pairwise (· < ·))
    (hs : ∀ f ∈ out, 0 < f.2.length ∧ f.2.length ≤ per) :
    let r := (xs.zipIdx i).foldl (shardStep per total) (buf, out)
    r.1 ++ [] = (if xs = [] then buf else []) ∧
    (r.2.flatMap (·.2)) ++ r.1 = (out.flatMap (·.2)) ++ buf ++ xs ∧
    (r.2.map (·.1)).Pairwise (· < ·) ∧ ∀ f ∈ r.2, 0 < f.2.length ∧ f.2.length ≤ per := by
  induction xs generalizing i buf out with
  | nil => exact ⟨by simp, by simp, ho, hs⟩
  | cons x xs ih =>
    simp only [List.length_cons] at ht
    simp only [List.zipIdx_cons, List.foldl_cons]
    have hlt := Nat.mod_lt i hp
    have hdm := Nat.div_add_mod i per
    have hbl : (buf ++ [x]).length = i % per + 1 := by simp [hb]
    by_cases hc : (i + 1) % per = 0 ∨ i + 1 = total
    · have key := ih (i + 1) [] (out ++ [(i / per + 1, buf ++ [x])]) (by omega)
      by_cases he : i + 1 = total
      · have : xs = [] := List.length_eq_zero_iff.mp (by omega)
        subst this
        simp only [shardStep, hc, ite_true, List.zipIdx_nil, List.foldl_nil]
        refine ⟨by simp, by simp, ?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]
          refine List.pairwise_append.mpr ⟨ho, by simp, ?_⟩
          intro a ha b hb'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
          simp at hb'; subst hb'
          have := hk f hf; have := (Nat.le_div_iff_mul_le hp).mpr this; omega
        · intro f hf; rcases List.mem_append.mp hf with hf | hf
          · exact hs f hf
          · simp at hf; subst hf; simp only [hbl]; omega
      · have hm : (i + 1) % per = 0 := hc.resolve_right he
        have hi : i % per + 1 = per := (mod_step i per hp).resolve_right (by omega)
        have hmul : (i / per + 1) * per = i + 1 := by
          rw [Nat.add_mul, Nat.mul_comm]; omega
        have r := key (by simp [hm]) (by
            intro f hf; rcases List.mem_append.mp hf with hf | hf
            · have := hk f hf; omega
            · simp at hf; subst hf; simp only [hmul]; omega) (by
            simp only [List.map_append, List.map_cons, List.map_nil]
            refine List.pairwise_append.mpr ⟨ho, by simp, ?_⟩
            intro a ha b hb'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
            simp at hb'; subst hb'
            have := hk f hf; have := (Nat.le_div_iff_mul_le hp).mpr this; omega) (by
            intro f hf; rcases List.mem_append.mp hf with hf | hf
            · exact hs f hf
            · simp at hf; subst hf; simp only [hbl]; omega)
        simp only [shardStep, hc, ite_true]
        refine ⟨by simpa using r.1, ?_, r.2.2⟩
        rw [r.2.1]; simp [List.flatMap_append]
    · have hm : ¬ (i + 1) % per = 0 := fun h => hc (.inl h)
      have hi : (i + 1) % per = i % per + 1 := (mod_step i per hp).resolve_left fun h => hm (mod_wrap i per h)
      have hne : xs ≠ [] := fun h => hc (.inr (by subst h; simpa using ht))
      have r := ih (i + 1) (buf ++ [x]) out (by omega) (by rw [hbl, hi]) (fun f hf => by have := hk f hf; omega) ho hs
      simp only [shardStep, hc, ite_false]
      refine ⟨by simpa [hne] using r.1, ?_, r.2.2⟩
      rw [r.2.1]; simp

/-- With the true count, every record is written once and in order, each file has a different
number, and no file is empty or over the limit. -/
theorem shards_complete (per : Nat) (hp : 0 < per) (xs : List α) :
    (shards per xs.length xs).flatMap (·.2) = xs ∧
    ((shards per xs.length xs).map (·.1)).Pairwise (· < ·) ∧
    ∀ f ∈ shards per xs.length xs, 0 < f.2.length ∧ f.2.length ≤ per := by
  have h := shard_loop per xs.length hp xs 0 [] [] (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [List.append_nil] at h
  refine ⟨?_, h.2.2⟩
  have h1 : (xs.zipIdx.foldl (shardStep per xs.length) ([], [])).1 = [] := by rw [h.1]; simp
  have := h.2.1; rw [h1] at this; simpa [shards] using this

/-- A count below the true one writes the same file number twice, so the later write replaces the
earlier one. -/
theorem wrong_count_reuses_a_file :
    shards 5 3 [1, 2, 3, 4, 5] = [(1, [1, 2, 3]), (1, [4, 5])] := by decide

/-! ## create_gcs_language_image_dataset.ipynb: row ranges -/

/-- `for ridx in range(lo, hi, step)`, reading rows `ridx … min(ridx + step - 1, hi)`. -/
def rowRead (lo hi step r : Nat) : Bool :=
  (List.range ((hi - lo + step - 1) / step)).any fun k =>
    decide (lo + k * step ≤ r) && decide (r ≤ min (lo + k * step + step - 1) hi)

/-- Which rows are read. Only the last row can be missed, when a new range would start on it. -/
theorem row_read_iff (lo hi step r : Nat) (hs : 0 < step) (hlh : lo < hi) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    rowRead lo hi step r = true ↔ ¬ (r = hi ∧ (hi - lo) % step = 0) := by
  have hcount (k : Nat) : k < (hi - lo + step - 1) / step ↔ k * step < hi - lo := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hs, Nat.add_mul]; omega
  simp only [rowRead, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hcount]
  have hd := Nat.div_add_mod (r - lo) step; have hm := Nat.mod_lt (r - lo) hs
  have hc : step * ((r - lo) / step) = (r - lo) / step * step := Nat.mul_comm ..
  constructor
  · rintro ⟨k, hk, ha, hb⟩ ⟨rfl, hz⟩
    have he := Nat.div_add_mod (r - lo) step
    have h3 : k < (r - lo) / step := by
      have : k * step < (r - lo) / step * step := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have := Nat.mul_le_mul_right step (show k + 1 ≤ (r - lo) / step by omega)
    rw [Nat.add_mul] at this; omega
  · intro h
    refine ⟨(r - lo) / step, ?_, by omega, by omega⟩
    by_cases hr : r = hi
    · subst hr
      have : (r - lo) % step ≠ 0 := fun hz => h ⟨rfl, hz⟩
      omega
    · omega

/-- The published range 1 to 10,000 in steps of 5,000 reads every row. -/
theorem published_rows_all_read (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 10000) : rowRead 1 10000 5000 r = true :=
  (row_read_iff 1 10000 5000 r (by decide) (by decide) h1 h2).mpr (by omega)

/-! ## clip/utils/data_utils.py: caption cleaning (44-53) -/

def isBreak (c : Char) : Bool := c == '\n' || c == '\t' || c == '\r'
/-- `\s` in RE2. -/
def isSpace (c : Char) : Bool := isBreak c || c == ' ' || c == '\x0c'
/-- What `tf.strings.strip` removes. It also covers the vertical tab. -/
def isStrip (c : Char) : Bool := isSpace c || c == '\x0b'

def startsLink : List Char → Bool
  | 'h' :: 't' :: 't' :: 'p' :: c :: _ => !isSpace c
  | _ => false

/-- Replace each match of `\n|\t|\r|\r\n|http\S+` by nothing. `link` holds inside a match. -/
def removeLinks : Bool → List Char → List Char
  | _, [] => []
  | link, c :: cs =>
    if link && !isSpace c then removeLinks true cs
    else if isBreak c then removeLinks false cs
    else if startsLink (c :: cs) then removeLinks true cs
    else c :: removeLinks false cs

def strip (l : List Char) : List Char :=
  ((l.dropWhile isStrip).reverse.dropWhile isStrip).reverse

/-- Replace each run of `\s+` by one space. -/
def collapse : Bool → List Char → List Char
  | _, [] => []
  | prev, c :: cs =>
    if isSpace c then (if prev then collapse true cs else ' ' :: collapse true cs)
    else c :: collapse false cs

def cleanText (l : List Char) : List Char := collapse false (strip (removeLinks false l))

/-- No whitespace other than single spaces. -/
def tidy : Bool → List Char → Bool
  | _, [] => true
  | prev, c :: cs => if isSpace c then !prev && c == ' ' && tidy true cs else tidy false cs

theorem collapse_tidy (p : Bool) (l : List Char) : tidy p (collapse p l) = true := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih =>
    cases h : isSpace c <;> cases p <;>
      simp [collapse, tidy, h, ih, show isSpace ' ' = true from by decide]

theorem collapse_head (l : List Char) (h : ∀ c ∈ l.head?, isSpace c = false) :
    (collapse false l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons c l => simp [collapse, h c (by simp)]

theorem collapse_last (p : Bool) (l : List Char) (c : Char) (hc : isSpace c = false)
    (h : l.getLast? = some c) : (collapse p l).getLast? = some c := by
  induction l generalizing p with
  | nil => simp at h
  | cons d l ih =>
    cases l with
    | nil => simp at h; subst h; simp [collapse, hc]
    | cons e l =>
      have key (q : Bool) := ih q (by simpa [List.getLast?_cons_cons] using h)
      have ext (a : Char) (q : Bool) : (a :: collapse q (e :: l)).getLast? = some c := by
        rw [List.getLast?_cons, key q]; rfl
      rw [collapse]; split
      · split
        · exact key _
        · exact ext _ _
      · exact ext _ _

theorem strip_ends (l : List Char) :
    (∀ c ∈ (strip l).head?, isStrip c = false) ∧ ∀ c ∈ (strip l).getLast?, isStrip c = false := by
  have hw (m : List Char) : ∀ c ∈ (m.dropWhile isStrip).head?, isStrip c = false := by
    intro c hc
    have := List.head?_dropWhile_not isStrip m
    simp only [Option.mem_def] at hc; rw [hc] at this; simpa using this
  have hlast : ∀ c ∈ (strip l).getLast?, isStrip c = false := by
    simp only [strip, List.getLast?_reverse]; exact hw _
  refine ⟨fun c hc => ?_, hlast⟩
  -- the stripped list is a prefix of `l.dropWhile`, so it starts with the same character
  have hp : strip l <+: l.dropWhile isStrip := by
    have := List.dropWhile_suffix (l := (l.dropWhile isStrip).reverse) isStrip
    simpa [strip] using List.reverse_prefix.mpr this
  obtain ⟨t, ht⟩ := hp
  refine hw l c ?_
  rw [← ht]
  cases hs : strip l with
  | nil => simp [hs] at hc
  | cons a m => simpa [hs] using hc

/-- Cleaned captions have no line breaks or tabs, no double spaces, and no space at either end. -/
theorem cleanText_tidy (l : List Char) :
    tidy false (cleanText l) = true ∧ (cleanText l).head? ≠ some ' ' ∧ (cleanText l).getLast? ≠ some ' ' := by
  have weak {c : Char} (h : isStrip c = false) : isSpace c = false := by
    simp only [isStrip, Bool.or_eq_false_iff] at h; exact h.1
  have ⟨h1, h2⟩ := strip_ends (removeLinks false l)
  refine ⟨collapse_tidy .., ?_, ?_⟩
  · unfold cleanText; rw [collapse_head _ fun c hc => weak (h1 c hc)]
    intro h; have := weak (h1 ' ' h); revert this; decide
  · unfold cleanText
    cases hs : (strip (removeLinks false l)).getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp hs]; simp [collapse]
    | some c =>
      have hc := weak (h2 c hs)
      rw [collapse_last _ _ c hc hs]
      intro h; cases h; revert hc; decide

/-- Line breaks are deleted, not turned into spaces, so the words around them are joined. That can
also build a new link, which stays in the caption. -/
theorem breaks_join_words :
    cleanText "good\nmorning".toList = "goodmorning".toList ∧
    cleanText "see http://a.b/c  now".toList = "see now".toList ∧
    cleanText "ht\ntp://a.b".toList = "http://a.b".toList ∧
    cleanText (cleanText "ht\ntp://a.b".toList) = [] := by decide +kernel

/-! ## pnsfwmedia/model_experimental.py: combining media and account scores (44-133) -/

structure Account where
  agatha : Option Rat
  text : Option Rat
  consumer : Option Rat
  followers : Nat
  deriving DecidableEq

/-- `extract_feature(…, default_value=-1.0)`. -/
def filled (s : Option Rat) : Rat := s.getD (-1)
def missing (x : Rat) : Rat := if x = -1 then 1 else 0

/-- `_get_final_feature_tensor` for one row. `log` is the natural logarithm. -/
def finalFeatures (log : Rat → Rat) (clip : List Rat) (a : Account) : List Rat :=
  let g := filled a.agatha; let t := filled a.text; let c := filled a.consumer
  clip ++ [g, t, log ((a.followers : Rat) + 10), c, missing g, missing t, missing c]

theorem final_width (log) (clip : List Rat) (a : Account) :
    (finalFeatures log clip a).length = clip.length + 7 := by simp [finalFeatures]

/-- For any real score other than the sentinel, the flag is 1 exactly when the score is absent. -/
theorem missing_iff (s : Option Rat) (h : ∀ x ∈ s, x ≠ -1) :
    (missing (filled s) = 1 ↔ s = none) ∧ (missing (filled s) = 0 ↔ s ≠ none) := by
  cases s with
  | none => simp [missing, filled]
  | some x => have := h x rfl; simp [missing, filled, this]

/-- The combined vector loses nothing: equal vectors mean equal media and account inputs. -/
theorem final_injective (log : Rat → Rat) (hlog : ∀ x y, 0 < x → 0 < y → log x = log y → x = y)
    (u v : List Rat) (hl : u.length = v.length) (a b : Account)
    (ha : ∀ s ∈ [a.agatha, a.text, a.consumer, b.agatha, b.text, b.consumer], ∀ x ∈ s, x ≠ -1)
    (h : finalFeatures log u a = finalFeatures log v b) : u = v ∧ a = b := by
  have key (s t : Option Rat) (hs : ∀ x ∈ s, x ≠ -1) (ht : ∀ x ∈ t, x ≠ -1) (e : filled s = filled t) :
      s = t := by
    cases s <;> cases t <;> simp [filled] at e ⊢ <;> simp_all
  have ⟨h1, h2⟩ := List.append_inj h hl
  simp only [List.cons.injEq] at h2
  obtain ⟨g, t, f, c, _⟩ := h2
  refine ⟨h1, ?_⟩
  have hf : a.followers = b.followers := by
    have h0 := Rat.natCast_nonneg (a := a.followers); have h0' := Rat.natCast_nonneg (a := b.followers)
    have := hlog _ _ (by grind) (by grind) f
    exact_mod_cast (show (a.followers : Rat) = b.followers by grind)
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only [Account.mk.injEq]
  exact ⟨key _ _ (ha _ (by simp)) (ha _ (by simp)) g, key _ _ (ha _ (by simp)) (ha _ (by simp)) t,
    key _ _ (ha _ (by simp)) (ha _ (by simp)) c, hf⟩

/-- The logarithm's argument is at least 10, so it is defined for an account with no followers. -/
theorem log_argument (n : Nat) : 10 ≤ (n : Rat) + 10 := by
  have := Rat.natCast_nonneg (a := n); grind

def weighted : List Rat → List Rat → Rat
  | w :: ws, x :: xs => w * x + weighted ws xs
  | _, _ => 0
def relu (x : Rat) : Rat := max x 0
/-- One dense unit: weights and bias. -/
abbrev Dense := List Rat × Rat
def unit (d : Dense) (x : List Rat) : Rat := weighted d.1 x + d.2
/-- Per feature mean, scale and offset at inference. -/
def batchNorm : List (Rat × Rat × Rat) → List Rat → List Rat
  | (m, g, o) :: ps, x :: xs => ((x - m) * g + o) :: batchNorm ps xs
  | _, _ => []

/-- `call` up to the last sigmoid. All weights are parameters. -/
def logit (norm : List (Rat × Rat × Rat)) (hidden : List Dense) (out : Dense) (x : List Rat) : Rat :=
  unit out (hidden.map fun d => relu (unit d (batchNorm norm x)))

/-- For any trained weights and an increasing sigmoid, a cut on the score is a cut on the logit, and
scores rank media exactly as logits do. The same holds for the `adult-content` classifier. -/
theorem score_cut_is_logit_cut (σ : Rat → Rat) (hσ : ∀ a b, a < b → σ a < σ b) (z w : Rat) :
    (σ w ≤ σ z ↔ w ≤ z) := by
  constructor
  · intro h; refine Classical.byContradiction fun k => ?_
    have := hσ z w (by grind); grind
  · intro h; by_cases e : w = z
    · subst e; exact Rat.le_refl
    · have := hσ w z (by grind); grind

theorem weighted_mono (ws xs ys : List Rat) (hw : ∀ w ∈ ws, 0 ≤ w) (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) (hi : i < xs.length) (hj : i < ys.length), xs[i] ≤ ys[i]) : weighted ws xs ≤ weighted ws ys := by
  induction ws generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp [weighted]
  | cons w ws ih =>
    cases xs with
    | nil => cases ys with
      | nil => exact Rat.le_refl
      | cons => simp at hl
    | cons x xs => cases ys with
      | nil => simp at hl
      | cons y ys =>
        have h0 := h 0 (by simp) (by simp)
        have h1 := ih xs ys (fun v hv => hw v (by simp [hv])) (by simpa using hl)
          fun i hi hj => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        have := Rat.mul_nonneg (hw w (by simp)) (show 0 ≤ y - x by simp at h0; grind)
        simp only [weighted]; grind

/-- The last layer cannot reverse a hidden unit whose weight is nonnegative. Nothing in the source
constrains the sign, so a higher account score need not raise the output. -/
theorem logit_mono_in_hidden (out : Dense) (u v : List Rat) (hw : ∀ w ∈ out.1, 0 ≤ w) (hl : u.length = v.length)
    (h : ∀ (i : Nat) (hi : i < u.length) (hj : i < v.length), u[i] ≤ v[i]) : unit out u ≤ unit out v := by
  have := weighted_mono out.1 u v hw hl h; unfold unit; grind

theorem sign_is_free :
    logit [(0, 1, 0)] [([1], 0)] ([-1], 0) [1] < logit [(0, 1, 0)] [([1], 0)] ([-1], 0) [0] := by decide +kernel

/-- `preprocess_embedding_example` in adult-content/dataset_utils.py: a scalar label is positive
only when it equals the positive class, so every other class is negative. -/
def trainingLabel (labels : List Int) (positive : Int) : Nat := if labels.any (· == positive) then 1 else 0
theorem trainingLabel_scalar (l p : Int) : trainingLabel [l] p = 1 ↔ l = p := by
  simp [trainingLabel]

/-! ## media-model-proxy: models and categories -/

/-- `MediaModel` in annotate.thrift, without the reserved slots. -/
inductive Model
  | xxNsfw | fingerprinting | categoryClassification | hatefulSymbolRecognition | xxNsfwV2
  | fingerprintingV2 | violenceAndGore | categoryClassificationEmbeddings
  deriving DecidableEq, Repr

/-- The categories that the proxy names. Every other category is `other`. -/
inductive Category
  | tweetImage | tweetVideo | tweetGif | dmGif | avatarImage | bannerImage | periscopeVideo
  | other (n : Nat)
  deriving DecidableEq, Repr

/-- `MediaCategoryUtil.isGif`, `isVideo` and `isImage`. That library is not in the release, so the
three tests are parameters. They are asked in this order. -/
structure Kinds where
  gif : Category → Bool
  video : Category → Bool
  image : Category → Bool

/-- `translateModelSupportedMediaCategory`. -/
def translateCategory (k : Kinds) (supported : List Category) (c : Category) : Option Category :=
  if supported.contains c then some c
  else if k.gif c then some .tweetGif
  else if k.video c then some .tweetVideo
  else if k.image c then some .tweetImage
  else none

def nsfwSupported : List Category := [.tweetImage, .tweetVideo, .periscopeVideo, .tweetGif]
def violenceSupported : List Category := [.avatarImage, .bannerImage, .tweetImage, .tweetVideo, .tweetGif]

/-- For any category and any library behaviour, a translated category is one the model declares. -/
theorem translate_supported (k : Kinds) (s : List Category) (hi : .tweetImage ∈ s) (hv : .tweetVideo ∈ s)
    (hg : .tweetGif ∈ s) (c d : Category) (h : translateCategory k s c = some d) : d ∈ s := by
  unfold translateCategory at h
  split at h
  · rename_i hs; cases h; simpa using hs
  · split at h
    · cases h; exact hg
    · split at h
      · cases h; exact hv
      · split at h <;> cases h; exact hi

theorem translate_idempotent (k : Kinds) (s : List Category) (hi : .tweetImage ∈ s) (hv : .tweetVideo ∈ s)
    (hg : .tweetGif ∈ s) (c d : Category) (h : translateCategory k s c = some d) :
    translateCategory k s d = some d := by
  have := translate_supported k s hi hv hg c d h; simp [translateCategory, this]

/-! ## media-model-proxy: requests to a model -/

/-- Parts of the request that the descriptors decide. `media` is the feature that holds the bytes. -/
structure Request where
  media : String
  mediaType : Option Category
  deriving DecidableEq, Repr

inductive Error
  | unknownModel | categoryRequired | categoryUnsupported | noMedia | mediaNotFound | fatal
  deriving DecidableEq, Repr

/-- `features` of the seven registered descriptors. The registry has no entry for `XX_NSFW_V2`. -/
def features (k : Kinds) (c : Option Category) : Model → Except Error Request
  | .xxNsfw => match c with
    | none => .error .categoryRequired
    | some c => match translateCategory k nsfwSupported c with
      | none => .error .categoryUnsupported
      | some d => .ok ⟨"media", some d⟩
  | .violenceAndGore => .ok ⟨"violence_and_gore.image", c.bind (translateCategory k violenceSupported)⟩
  | .categoryClassification => .ok ⟨"magicpony.category_classification.image", none⟩
  | .categoryClassificationEmbeddings => .ok ⟨"media.data", none⟩
  | .fingerprinting | .fingerprintingV2 => .ok ⟨"magicpony.media_fingerprinting.image", none⟩
  | .hatefulSymbolRecognition => .ok ⟨"magicpony.hateful_symbol_recognition.image", none⟩
  | .xxNsfwV2 => .error .unknownModel

def registered : List Model :=
  [.categoryClassification, .categoryClassificationEmbeddings, .fingerprinting, .fingerprintingV2,
   .hatefulSymbolRecognition, .violenceAndGore, .xxNsfw]

/-- Exactly which requests a descriptor refuses. -/
theorem features_error_iff (k : Kinds) (c : Option Category) (m : Model) :
    (∃ e, features k c m = .error e) ↔
      m ∉ registered ∨ (m = .xxNsfw ∧ c.bind (translateCategory k nsfwSupported) = none) := by
  cases m <;> cases c <;> simp [features, registered] <;> split <;> simp_all

/-- Neither of the two models that use a category can receive one it does not declare. The
violence model is still called when the category is missing or unknown, without that feature. -/
theorem category_sent_is_supported (k : Kinds) (c : Option Category) (r : Request) (d : Category) :
    (features k c .xxNsfw = .ok r → ∃ d, r.mediaType = some d ∧ d ∈ nsfwSupported) ∧
    (features k c .violenceAndGore = .ok r → r.mediaType = some d → d ∈ violenceSupported) := by
  constructor
  · cases c with
    | none => simp [features]
    | some c =>
      simp only [features]; split
      · simp
      · rename_i d h; intro hr; cases hr
        exact ⟨d, rfl, translate_supported k _ (by simp [nsfwSupported]) (by simp [nsfwSupported])
          (by simp [nsfwSupported]) c d h⟩
  · intro h hd; cases h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp hd
    exact translate_supported k _ (by simp [violenceSupported]) (by simp [violenceSupported])
      (by simp [violenceSupported]) c d h

/-! ## media-model-proxy: ModelsService.getPrediction (38-120) -/

inductive Failure | noBrokers | prediction (greyscale : Bool) | nonFatal | fatal
  deriving DecidableEq, Repr

structure Client (Resp : Type) where
  available : Bool
  predict : Request → Except Failure Resp

/-- `unavailableCategories`: the exact category blocks the model unless its feature is on. -/
def modelAvailable (blocked : List (Category × Bool)) (c : Option Category) : Bool :=
  (c.toList.flatMap fun c => (blocked.filter (·.1 == c)).map (·.2)).all id

/-- `filterException`: only fatal errors are kept, and `get` then rethrows them. -/
def dropped : Except Failure Resp → Bool
  | .error .fatal => false
  | .error _ => true
  | .ok _ => false

def collect : List (Except Failure Resp) → Except Error (List Resp)
  | [] => .ok []
  | .ok r :: l => (collect l).map (r :: ·)
  | .error _ :: _ => .error .fatal

structure Proxy (Resp : Type) where
  kinds : Kinds
  clients : Model → List (Client Resp)
  blocked : Model → List (Category × Bool)

def getPrediction (p : Proxy Resp) (c : Option Category) (m : Model) : Except Error (List Resp) := do
  let req ← features p.kinds c m
  let live := if modelAvailable (p.blocked m) c then (p.clients m).filter (·.available) else []
  collect ((live.map (·.predict req)).filter (!dropped ·))

def okOnly : List (Except Failure Resp) → List Resp :=
  List.filterMap fun | .ok r => some r | .error _ => none

theorem collect_filtered (l : List (Except Failure Resp)) (h : ∀ x ∈ l, x ≠ .error .fatal) :
    collect (l.filter (!dropped ·)) = .ok (okOnly l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := ih fun y hy => h y (by simp [hy])
    match x, h x (by simp) with
    | .ok r, _ => rw [List.filter_cons_of_pos (by rfl)]; simp only [collect]; rw [this]; rfl
    | .error .noBrokers, _ | .error (.prediction _), _ | .error .nonFatal, _ =>
      rw [List.filter_cons_of_neg (by simp [dropped]), this]; rfl
    | .error .fatal, h => exact absurd rfl h

/-- Without fatal errors, the answer is the successful responses of the available clients, in
order. Every other failure is dropped without a trace in the result. -/
theorem prediction_is_successes (p : Proxy Resp) (c : Option Category) (m : Model) (req : Request)
    (hf : features p.kinds c m = .ok req) (ha : modelAvailable (p.blocked m) c = true)
    (h : ∀ cl ∈ p.clients m, cl.predict req ≠ .error .fatal) :
    getPrediction p c m = .ok (okOnly (((p.clients m).filter (·.available)).map (·.predict req))) := by
  simp only [getPrediction, hf, ha, ite_true, bind, Except.bind]
  apply collect_filtered
  intro x hx
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hx
  exact h cl (List.mem_filter.mp hcl).1

theorem okOnly_length (l : List (Except Failure Resp)) : (okOnly l).length ≤ l.length :=
  List.length_filterMap_le ..

/-- There are never more answers than clients. Each published descriptor builds one client. -/
theorem at_most_one_answer_per_client (p : Proxy Resp) (c : Option Category) (m : Model) (req : Request)
    (hf : features p.kinds c m = .ok req) (ha : modelAvailable (p.blocked m) c = true)
    (h : ∀ cl ∈ p.clients m, cl.predict req ≠ .error .fatal) :
    ∃ out, getPrediction p c m = .ok out ∧ out.length ≤ (p.clients m).length := by
  refine ⟨_, prediction_is_successes p c m req hf ha h, Nat.le_trans (okOnly_length _) ?_⟩
  rw [List.length_map]; exact List.length_filter_le ..

/-- An empty answer does not say why. Switching the model off, blocking the category and failing
every call all give the same result. -/
theorem empty_is_ambiguous (p : Proxy Resp) (c : Option Category) (m : Model) (req : Request)
    (hf : features p.kinds c m = .ok req)
    (h : modelAvailable (p.blocked m) c = false ∨ (∀ cl ∈ p.clients m, cl.available = false) ∨
      ∀ cl ∈ p.clients m, ∃ f, f ≠ .fatal ∧ cl.predict req = .error f) :
    getPrediction p c m = .ok [] := by
  rcases h with h | h | h
  · simp [getPrediction, hf, h, bind, Except.bind, collect]
  · have : (p.clients m).filter (·.available) = [] := by simpa [List.filter_eq_nil_iff] using h
    simp [getPrediction, hf, this, bind, Except.bind, collect]
  · by_cases ha : modelAvailable (p.blocked m) c = true
    · rw [prediction_is_successes p c m req hf ha fun cl hcl he => by
        obtain ⟨f, hn, hp⟩ := h cl hcl; rw [hp] at he; cases he; exact hn rfl]
      congr 1
      simp only [okOnly, List.filterMap_eq_nil_iff, List.mem_map, List.mem_filter]
      rintro _ ⟨cl, ⟨hcl, _⟩, rfl⟩
      obtain ⟨f, _, hp⟩ := h cl hcl; rw [hp]
    · simp [getPrediction, hf, ha, bind, Except.bind, collect]

/-- The service turns a greyscale failure into a `MEDIA_NOT_SUPPORTED` bad request, and the filter
then removes it. The caller sees the same answer as for any other prediction failure. -/
theorem greyscale_error_not_returned (p : Proxy Resp) (c : Option Category) (m : Model) (req : Request)
    (cl : Client Resp) (hf : features p.kinds c m = .ok req) (hc : p.clients m = [cl])
    (h : cl.predict req = .error (.prediction true)) : getPrediction p c m = .ok [] :=
  empty_is_ambiguous p c m req hf (.inr (.inr fun cl' h' => by
    rw [hc, List.mem_singleton] at h'; subst h'; exact ⟨_, by simp, h⟩))

/-- Only the listed categories can be blocked. A request without a category is never blocked. -/
theorem category_gate (on : Bool) (c : Option Category) :
    modelAvailable [(.tweetGif, on), (.dmGif, on)] c =
      (on || !(c == some .tweetGif || c == some .dmGif)) := by
  cases on <;> cases c with
  | none => rfl
  | some c => cases c <;> simp [modelAvailable]

/-! ## media-model-proxy: ProxyController.getAnnotations (33-93) -/

inductive Lookup | bytes | missing | error (e : Error) deriving DecidableEq

/-- Inline bytes win over the path. A request with neither is rejected. -/
def mediaSource (inline : Bool) (path : Option Lookup) : Except Error Unit :=
  if inline then .ok () else match path with
  | none => .error .noMedia
  | some .bytes => .ok ()
  | some .missing => .error .mediaNotFound
  | some (.error e) => .error e

def predictAll (p : Proxy Resp) (c : Option Category) : List Model → Except Error (List (Model × List Resp))
  | [] => .ok []
  | m :: ms => do
    let r ← getPrediction p c m
    let rs ← predictAll p c ms
    return (m, r) :: rs

def getAnnotations (p : Proxy Resp) (inline : Bool) (path : Option Lookup) (c : Option Category)
    (models : List Model) : Except Error (List (Model × List Resp)) := do
  mediaSource inline path
  predictAll p c models

/-- A successful response answers every requested model once, each with that model's own result. -/
theorem annotations_complete (p : Proxy Resp) (c : Option Category) (ms : List Model)
    (out : List (Model × List Resp)) (h : predictAll p c ms = .ok out) :
    out.map (·.1) = ms ∧ ∀ e ∈ out, getPrediction p c e.1 = .ok e.2 := by
  induction ms generalizing out with
  | nil => cases h; simp
  | cons m ms ih =>
    simp only [predictAll, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr; split at h
      · cases h
      · rename_i rs hrs; cases h
        have ⟨h1, h2⟩ := ih rs hrs
        refine ⟨by simp [h1], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hr
        · exact h2 e he

/-- One refused model fails the whole request, whatever the other models return. -/
theorem one_refusal_fails_all (p : Proxy Resp) (c : Option Category) (ms : List Model) (m : Model)
    (hm : m ∈ ms) (e : Error) (h : getPrediction p c m = .error e) :
    ∃ e, predictAll p c ms = .error e := by
  match hp : predictAll p c ms with
  | .error e => exact ⟨e, rfl⟩
  | .ok out =>
    have ⟨h1, h2⟩ := annotations_complete p c ms out hp
    rw [← h1] at hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have := h2 x hx; rw [h] at this; cases this

/-- So asking for the NSFW model without a category fails even if every other model succeeds. -/
theorem nsfw_without_category_fails (p : Proxy Resp) (ms : List Model) (h : .xxNsfw ∈ ms) :
    ∃ e, predictAll p none ms = .error e :=
  one_refusal_fails_all p none ms _ h .categoryRequired (by simp [getPrediction, features, bind, Except.bind])

/-- A response means that the bytes were available, inline or from the store. When they are inline,
the path is ignored, even if its lookup would fail. -/
theorem answer_needs_media (p : Proxy Resp) (inline : Bool) (path : Option Lookup) (c : Option Category)
    (ms : List Model) (out : List (Model × List Resp)) :
    getAnnotations p inline path c ms = .ok out ↔
      (inline = true ∨ path = some .bytes) ∧ predictAll p c ms = .ok out := by
  cases inline <;> rcases path with _ | (_ | _ | e) <;>
    simp [getAnnotations, mediaSource, bind, Except.bind]

/-! ## media-model-proxy: SwitchingModelClient -/

structure Call where
  toB : Bool
  dark : Bool
  deriving DecidableEq, Repr

/-- Calls made, in order. The last one supplies the answer and the availability. -/
def switchCalls (alt dark : Bool) : List Call :=
  (if dark then [⟨!alt, true⟩] else []) ++ [⟨alt, false⟩]

theorem switch_calls (alt dark : Bool) :
    (switchCalls alt dark).filter (!·.dark) = [⟨alt, false⟩] ∧
    (switchCalls alt dark).getLast? = some ⟨alt, false⟩ ∧
    (switchCalls alt dark).countP (·.dark) = dark.toNat ∧
    ((switchCalls alt dark).map (·.toB)).Nodup := by
  cases alt <;> cases dark <;> decide

/-! ## media-model-proxy: startup validation and logging -/

/-- `validate` for one record, and the staging check over all returned records. -/
def recordValid (required present : List String) : Bool := required.all present.contains
def startupValid (required : List String) (records : List (List String)) : Bool :=
  records.all (recordValid required)

theorem startup_valid_iff (required : List String) (records : List (List String)) :
    startupValid required records = true ↔ ∀ r ∈ records, ∀ l ∈ required, l ∈ r := by
  simp [startupValid, recordValid]

/-- A model whose every call failed returns no records, so the staging check passes it. -/
theorem failed_model_passes_startup (p : Proxy (List String)) (required : List String) (c : Option Category)
    (m : Model) (req : Request) (hf : features p.kinds c m = .ok req)
    (h : ∀ cl ∈ p.clients m, ∃ f, f ≠ .fatal ∧ cl.predict req = .error f) :
    ∃ records, getPrediction p c m = .ok records ∧ startupValid required records = true :=
  ⟨[], empty_is_ambiguous p c m req hf (.inr (.inr h)), rfl⟩

/-- `shouldScribeResponse`. -/
def logged (user : Option Nat) (listed : Nat → Bool) (sampled : Bool) : Bool := user.all listed || sampled
/-- `forall` over a missing user is true, so a request without a user id is always logged. -/
theorem logged_iff (user : Option Nat) (listed : Nat → Bool) (sampled : Bool) :
    logged user listed sampled = true ↔ sampled = true ∨ user = none ∨ ∃ u, user = some u ∧ listed u = true := by
  cases user <;> cases sampled <;> simp [logged]

def nsfwLabels : List String :=
  ["nsfw.default.probability", "nsfw.default.score", "nsfw.default.precision", "nsfw.default.recall",
   "nsfw.default.fpr"]
def fingerprintLabels : List String := ["pixel_variance", "embedding"]

/-! ## Scores to features (FeaturesOfMediaUpdate.java:47-130) -/

inductive Level | highPrecision | nearPerfect | highRecall | otherLevel deriving DecidableEq, Repr

/-- An `ImageTag`. The label is already lowercased. A bucket may lack a description. -/
structure Tag where
  label : String
  probability : Rat
  precisionV : Option Rat := none
  recallV : Option Rat := none
  buckets : List (Option Level × Rat) := []

/-- What the published NSFW rules read. -/
structure Scores where
  category : Option String
  precisionNewNsfw : Option Rat
  recallNewNsfw : Option Rat
  deriving DecidableEq

/-- Only an `xxnsfw` tag writes the `NewNsfw` features. -/
def tagScores (category : String) (t : Tag) : Scores :=
  if t.label = "xxnsfw" then ⟨some category, t.precisionV, t.recallV⟩ else ⟨some category, none, none⟩

/-- Bucket flags of the older tags. Each level needs `probability > threshold`, strictly. -/
def flag (l : Level) (t : Tag) : Bool := t.buckets.any fun b => decide (b.1 = some l) && decide (b.2 < t.probability)

def flagStep (p : Rat) (acc : Bool × Bool × Bool) (b : Option Level × Rat) : Bool × Bool × Bool :=
  match b.1 with
  | none => acc
  | some l =>
    if l = .highPrecision ∧ b.2 < p then (true, acc.2)
    else if l = .nearPerfect ∧ b.2 < p then (acc.1, true, acc.2.2)
    else if l = .highRecall ∧ b.2 < p then (acc.1, acc.2.1, true)
    else acc

theorem flagLoop_from (p : Rat) (bs : List (Option Level × Rat)) (a b c : Bool) :
    bs.foldl (flagStep p) (a, b, c) =
      (a || bs.any (fun b => decide (b.1 = some .highPrecision) && decide (b.2 < p)),
       b || bs.any (fun b => decide (b.1 = some .nearPerfect) && decide (b.2 < p)),
       c || bs.any (fun b => decide (b.1 = some .highRecall) && decide (b.2 < p))) := by
  induction bs generalizing a b c with
  | nil => simp
  | cons x bs ih =>
    obtain ⟨l, t⟩ := x
    simp only [List.foldl_cons, List.any_cons]
    rcases l with _ | l
    · simp [flagStep, ih]
    · by_cases h : t < p <;> cases l <;> simp [flagStep, h, ih]

/-- The source loop sets each flag exactly when some bucket of that level is exceeded. -/
theorem bucket_loop (t : Tag) :
    t.buckets.foldl (flagStep t.probability) (false, false, false) =
      (flag .highPrecision t, flag .nearPerfect t, flag .highRecall t) := by
  rw [flagLoop_from]; simp [flag]

/-- A higher probability never clears a bucket flag. -/
theorem flag_mono (l : Level) (t : Tag) (p : Rat) (h : t.probability ≤ p) (hf : flag l t = true) :
    flag l { t with probability := p } = true := by
  simp only [flag, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  obtain ⟨b, hb, h1, h2⟩ := hf; exact ⟨b, hb, h1, by grind⟩

/-! ## Features to labels (botmaker-rules, new model thresholds) -/

def isHighPrecision (s : Scores) : Bool := s.precisionNewNsfw.any fun p => decide (95/100 ≤ p)
def isNearPerfect (s : Scores) : Bool := s.precisionNewNsfw.any fun p => decide (999/1000 ≤ p)
def recallLimit (category : String) : Rat := if category = "TWEET_VIDEO" then 6/10 else 8568428/10000000
def isHighRecall (s : Scores) : Bool :=
  s.category.any fun c => s.recallNewNsfw.any fun r =>
    (decide (c ≠ "TWEET_VIDEO") && decide (r ≤ 8568428/10000000)) ||
    (decide (c = "TWEET_VIDEO") && decide (r ≤ 6/10))

theorem high_recall_iff (s : Scores) :
    isHighRecall s = true ↔ ∃ c r, s.category = some c ∧ s.recallNewNsfw = some r ∧ r ≤ recallLimit c := by
  obtain ⟨c, p, r⟩ := s
  cases c <;> cases r <;> simp [isHighRecall, recallLimit]
  rename_i c r; by_cases h : c = "TWEET_VIDEO" <;> simp [h]

/-- The two precision labels are nested. -/
theorem near_perfect_is_high_precision (s : Scores) (h : isNearPerfect s = true) :
    isHighPrecision s = true := by
  obtain ⟨c, p, r⟩ := s
  cases p with
  | none => cases h
  | some p => simp only [isNearPerfect, isHighPrecision, Option.any_some, decide_eq_true_eq] at h ⊢; grind

/-- A missing value never sets a flag, and tags other than `xxnsfw` set none of the three. -/
theorem other_tags_set_nothing (category : String) (t : Tag) (h : t.label ≠ "xxnsfw") :
    isHighPrecision (tagScores category t) = false ∧ isNearPerfect (tagScores category t) = false ∧
    isHighRecall (tagScores category t) = false := by
  simp [tagScores, h, isHighPrecision, isNearPerfect, isHighRecall]

/-- Videos need a lower recall, so a stricter score cut, than every other category. -/
theorem video_recall_stricter (c : String) (r : Rat) (h : r ≤ recallLimit "TWEET_VIDEO") : r ≤ recallLimit c := by
  unfold recallLimit at *; split <;> simp at h <;> grind

/-- Bot 22418. Labels "3" and "4" come from an upstream service. -/
def tweetMediaLabels (label : String) (score : Option Rat) : List String :=
  (if label = "3" ∧ score.any (fun s => decide (99/100 < s)) then ["NSFW_NEAR_PERFECT"] else []) ++
  (if label = "3" then ["NSFW_HIGH_PRECISION"] else []) ++
  (if label = "4" then ["NSFW_HIGH_RECALL"] else [])

theorem tweet_media_labels (label : String) (score : Option Rat) :
    ("NSFW_NEAR_PERFECT" ∈ tweetMediaLabels label score → "NSFW_HIGH_PRECISION" ∈ tweetMediaLabels label score) ∧
    ("NSFW_HIGH_PRECISION" ∈ tweetMediaLabels label score ↔ label = "3") ∧
    ("NSFW_HIGH_RECALL" ∈ tweetMediaLabels label score ↔ label = "4") ∧
    (tweetMediaLabels label score = [] ↔ label ≠ "3" ∧ label ≠ "4") := by
  unfold tweetMediaLabels
  by_cases h3 : label = "3"
  · subst h3; cases score.any (fun s => decide (99/100 < s)) <;> simp
  · by_cases h4 : label = "4" <;> simp [h3, h4]

/-- Bot 24493 on `GROK_GENERATED_IMAGE`. -/
def grokImageLabel (s : Scores) : Option String :=
  if s.category = some "GROK_GENERATED_IMAGE" ∧ isHighPrecision s then
    if isNearPerfect s then some "NearPerfectNsfw"
    else if isHighPrecision s then some "HighPrecisionNsfw" else none
  else none

/-- Once its condition holds, the rule always writes exactly one label. -/
theorem grok_image_label (s : Scores) :
    (grokImageLabel s).isSome = (decide (s.category = some "GROK_GENERATED_IMAGE") && isHighPrecision s) := by
  unfold grokImageLabel
  by_cases h : s.category = some "GROK_GENERATED_IMAGE" <;> cases h1 : isHighPrecision s <;>
    cases h2 : isNearPerfect s <;> simp_all

/-! ## Card images (bot 7429) -/

inductive CardAction | write | delete | nothing deriving DecidableEq, Repr

/-- `created` and `now` are in seconds. `none` if the rule's condition fails. -/
def cardAction (s : Scores) (verdict : String) (created now : Int) : Option CardAction :=
  if s.category = some "CARD_IMAGE" ∧ isNearPerfect s then
    if isNearPerfect s ∧ verdict ≠ "NSFW_CARD_IMAGE" ∧ verdict ≠ "BAD" then some .write
    else if verdict = "NSFW_CARD_IMAGE" ∧ !isHighRecall s ∧ !isHighPrecision s then
      if created - now > 60 * 60 * 1000 then some .delete else some .nothing
    else some .nothing
  else none

/-- The rule can add the verdict but never removes it. Its removal branch needs a score that is
not high precision, and the rule only runs on near-perfect scores. -/
theorem card_never_deletes (s : Scores) (v : String) (created now : Int) :
    cardAction s v created now ≠ some .delete := by
  unfold cardAction; split
  · rename_i h
    have := near_perfect_is_high_precision s (by simpa using h.2)
    split
    · simp
    · split
      · rename_i k; simp [this] at k
      · simp
  · simp

/-- The age test has a second problem. It subtracts the clock from the creation time, so it is
false for every verdict that already exists. -/
theorem card_age_test_false (created now : Int) (h : created ≤ now) : ¬ created - now > 60 * 60 * 1000 := by
  omega

/-! ## Violence and gore (bot 20616) -/

inductive Cut | above (t : Rat) | atLeast (t : Rat) deriving DecidableEq, Repr
def Cut.pass : Cut → Rat → Bool
  | .above t, x => decide (t < x)
  | .atLeast t, x => decide (t ≤ x)

/-- Post images are cut on calibrated precision, the other three on the raw score. -/
def violenceCut (category : String) : Option Cut :=
  if category = "TWEET_IMAGE" then some (.above (6/10))
  else if category = "TWEET_VIDEO" then some (.atLeast (95/100))
  else if category = "AVATAR_IMAGE" ∨ category = "BANNER_IMAGE" then some (.atLeast (85/100))
  else none

/-- One annotation: whether its three ids match, and the value the category reads. -/
structure Note where
  matching : Bool
  value : Rat

/-- `CacheGet("20616_vg_score", …)` keeps the first value for the whole event, so every matching
annotation is compared using the first matching one. -/
def violenceLoop (cut : Cut) : Option Rat → List Note → Bool
  | _, [] => false
  | cache, n :: ns =>
    if n.matching then
      let v := cache.getD n.value
      cut.pass v || violenceLoop cut (some v) ns
    else violenceLoop cut cache ns

def violenceFires (category : String) (notes : List Note) : Bool :=
  match violenceCut category with
  | none => false
  | some cut => violenceLoop cut none notes

theorem violenceLoop_cached (cut : Cut) (v : Rat) (ns : List Note) :
    violenceLoop cut (some v) ns = (ns.any (·.matching) && cut.pass v) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => cases h : n.matching <;> cases k : cut.pass v <;> simp [violenceLoop, h, ih, k]

/-- The rule depends only on the first matching annotation. -/
theorem violence_uses_first (category : String) (notes : List Note) :
    violenceFires category notes =
      ((violenceCut category).any fun cut => (notes.find? (·.matching)).any fun n => cut.pass n.value) := by
  unfold violenceFires; cases violenceCut category with
  | none => rfl
  | some cut =>
    simp only [Option.any_some]
    induction notes with
    | nil => rfl
    | cons n ns ih =>
      cases h : n.matching
      · simp [violenceLoop, h, ih]
      · simp only [violenceLoop, h, ite_true, Option.getD_none, violenceLoop_cached, List.find?_cons, Option.any_some]
        cases cut.pass n.value <;> simp

/-- So when an event carries several scored media entries, a later one above the cut is missed if
the first is below it. -/
theorem later_score_ignored :
    violenceFires "TWEET_IMAGE" [⟨true, 1/10⟩, ⟨true, 9/10⟩] = false ∧
    violenceFires "TWEET_IMAGE" [⟨true, 9/10⟩, ⟨true, 1/10⟩] = true := by decide +kernel

/-- With at most one matching annotation the cache changes nothing. -/
theorem single_annotation_agrees (category : String) (cut : Cut) (n : Note) (hc : violenceCut category = some cut)
    (hm : n.matching = true) : violenceFires category [n] = cut.pass n.value := by
  simp [violence_uses_first, hc, hm]

/-- GIFs, which the violence model accepts, have no cut in this rule. -/
theorem gif_has_no_violence_cut (notes : List Note) : violenceFires "TWEET_GIF" notes = false := by
  simp [violenceFires, violenceCut]

inductive ViolenceOutcome | review | label | nothing deriving DecidableEq, Repr
/-- The action once the condition holds. Profile images are only ever sent for review. -/
def violenceAction (category : String) (hasPost trusted : Bool) : ViolenceOutcome :=
  if category = "AVATAR_IMAGE" ∨ category = "BANNER_IMAGE" then .review
  else if hasPost then if trusted then .review else .label
  else .nothing
theorem violence_label_iff (category : String) (hasPost trusted : Bool) :
    violenceAction category hasPost trusted = .label ↔
      category ≠ "AVATAR_IMAGE" ∧ category ≠ "BANNER_IMAGE" ∧ hasPost = true ∧ trusted = false := by
  unfold violenceAction
  by_cases a : category = "AVATAR_IMAGE" <;> by_cases b : category = "BANNER_IMAGE" <;>
    cases hasPost <;> cases trusted <;> simp [a, b]

/-! ## From the calibration table to a label

The served model returns precision and recall with its score. The table lookup that produces them is
not in the release. These results assume that a score reads the row of its threshold. -/

def rowScores (category : String) (r : Row) : Scores := ⟨some category, some r.precisionAt, some r.recallAt⟩

/-- High recall is a true cut: if the row of one threshold gets the label, so does the row of any
higher one. -/
theorem high_recall_is_a_cut (d : List Sample) (ts : List Rat) (out : List (Row × Rat)) (category : String)
    (h : calibrate d ts = some out) (hts : ts.Pairwise (· ≤ ·)) :
    out.Pairwise fun a b =>
      isHighRecall (rowScores category a.1) = true → isHighRecall (rowScores category b.1) = true := by
  refine (calibrate_table d ts out h hts).2.2.imp fun {a b} hab ha => ?_
  obtain ⟨c, r, hc, hr, hle⟩ := (high_recall_iff _).mp ha
  cases hc; cases hr
  exact (high_recall_iff _).mpr ⟨category, _, rfl, rfl, by have := hab.2.1; grind⟩

/-- High precision is not. Here threshold 1/2 has precision 19/20 and the higher 4/5 has precision 0,
so a higher score loses the label. -/
theorem high_precision_is_not_a_cut :
    let d : List Sample := [⟨1/10, false⟩, ⟨9/10, false⟩] ++ List.replicate 19 ⟨1/2, true⟩
    let label (t : Rat) := (atThreshold d t).map fun r => isHighPrecision (rowScores "TWEET_IMAGE" r)
    label (1/2) = some true ∧ label (4/5) = some false := by decide +kernel

end MediaModels
