import PythonSource.CalibrationFit

/-! `calibration.py`: the finished table, and its agreement with `MediaModels.calibrate`. -/
namespace PythonBridge.Calibration
open MediaModels (Sample Row seen cell atThreshold ratio)
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (L : Lib) (n : Nat)
theorem g_fit : look (ctx L) n "fit_isotonic_regression" none = .ok (.glob "fit_isotonic_regression") := look_val _ _ rfl
theorem d_scores : fnOf (ctx L) "calibrate_scores" =
    some (reduced% ((fnOf (ctx default) "calibrate_scores").getD default)) := rfl

def columns : List String := ["thresholds_adult", "precision_at_thresholds_adult",
  "recall_at_thresholds_adult", "false_positive_rate_at_thresholds_adult"]
theorem p_frame (rs : List Row) : apply (ctx L) (n+1) (.lib ["DataFrame", "pandas"]) [.list (rs.map rowV)]
    [("columns", .list [.str "thresholds_adult", .str "precision_at_thresholds_adult",
      .str "recall_at_thresholds_adult", .str "false_positive_rate_at_thresholds_adult"])] =
    .ok (.frame columns (rs.map row)) := by
  show frameOf _ _ = _
  unfold frameOf
  simp only [items_list, ok_bind]
  rw [mapM_ok (g := fun | .str s => s | _ => "") (xs := [Val.str "thresholds_adult", _, _, _]) (h := ?_), ok_bind,
    List.mapM_map, mapM_ok (g := row) (h := ?_), ok_bind]
  · show (if (rs.map row).all (fun r => r.length == 4) = true then _ else _) = _
    rw [ite_eq_left (by simp [row])]; rfl
  · intros; rfl
  · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl

/-- The finished table: a row of metrics for each threshold, and its calibrated probability. -/
def report (rs : List Row) (ps : List Rat) : Val :=
  .frame (columns ++ ["probability_at_thresholds_adult"]) (List.zipWith (fun r p => row r ++ [.q p]) rs ps)
theorem store_probability (env x) (rs : List Row) (ps : List Rat) (h : ps.length = rs.length) (i) :
    get x env = some (.frame columns (rs.map row)) →
    store env (.sub (.name x) i) (col ps) (.str "probability_at_thresholds_adult") = .ok ((x, report rs ps) :: env) := by
  intro g
  simp only [store, g, col, show storable (.vec (ps.map E.q)) = true from rfl]
  show (if (ps.map E.q).length = (rs.map row).length then _ else _) = _
  rw [ite_eq_left (by simp [h])]
  simp only [report, List.zipWith_map]

/-- `calibrate_scores`. `isotonic` stands for scikit-learn and has to give one value per threshold. -/
theorem calibrate_scores (d : List (Rat × Rat)) (ts : List Rat)
    (hlen : ∀ xs ys, (L.isotonic xs ys ts).length = ts.length) :
    apply (ctx L) (n+150) (.glob "calibrate_scores") [table d, col ts] [] =
    match (if d = [] then none else (sorted (d.map (·.1))).mapM (MediaModels.target (samples d) ts)) with
    | none => exc "ValueError"
    | some ys => match ts.mapM (atThreshold (samples d)) with
      | none => exc "IndexError"
      | some rs => .ok (report rs (L.isotonic (sorted (d.map (·.1))) ys ts)) := by
  have h1 : apply (ctx L) (n+145) (.cls "Metrics") [table d, col ts] [] = _ := metrics_init L (n+115) d ts
  have h2 : apply (ctx L) (n+144) (.glob "fit_isotonic_regression") [table d, col ts] [] = _ :=
    fit_isotonic_regression L (n+14) d ts
  have h3 (hd : d ≠ []) : apply (ctx L) (n+142) (.bound (metrics d ts) "at_all_thresholds") [] [] = _ :=
    at_all_thresholds L (n+82) d hd ts
  have h4 (m xs ys) : apply (ctx L) (m+1) (.bound (fit xs ys) "predict") [col ts] [] = .ok (col (L.isotonic xs ys ts)) := by
    show (match E.rats (xs.map .q), E.rats (ys.map .q), E.rats (ts.map .q) with
      | some xs, some ys, some ts => (.ok (.vec ((L.isotonic xs ys ts).map .q)) : M Val)
      | _, _, _ => stuck) = _
    simp only [rats_q]; rfl
  have a1 : attrV (ctx L) (metrics d ts) "thresholds" = .ok (col ts) := rfl
  have a2 : attrV (ctx L) (metrics d ts) "at_all_thresholds" = .ok (.bound (metrics d ts) "at_all_thresholds") := rfl
  have a3 (xs ys) : attrV (ctx L) (fit xs ys) "predict" = .ok (.bound (fit xs ys) "predict") := rfl
  have lm (n x) : look (ctx L) n x (some (metrics d ts)) = .ok (metrics d ts) := rfl
  have sm : storable (metrics d ts) = true := rfl
  rw [apply_def _ _ (d_scores L)]
  py_run [g_metrics, g_fit, h1, h2, lm, sm]
  cases e0 : (if d = [] then none else (sorted (d.map (·.1))).mapM (MediaModels.target (samples d) ts)) with
  | none => py_run []
  | some ys =>
    have hd : d ≠ [] := fun h => by rw [ite_eq_left h] at e0; cases e0
    have h3 := h3 hd
    py_run [a1, a2, a3, h3, h4, lm, sm, look_fit, st_fit]
    cases e : ts.mapM (atThreshold (samples d)) with
    | none => py_run []
    | some rs =>
      have len := (MediaModels.mapM_some e).1
      have sp (env i) (h) := store_probability env "res_df" rs (L.isotonic (sorted (d.map (·.1))) ys ts)
        (by rw [hlen, len]) i h
      have lr (n x ps) : look (ctx L) n x (some (report rs ps)) = .ok (report rs ps) := rfl
      have sr (ps) : storable (report rs ps) = true := rfl
      py_run [g_pd, p_frame, List.isEmpty, Option.isNone, Bool.and_self, sp, lr, sr]

section Isotonic
open MediaModels

/-- Least squares over nondecreasing fits, as `IsotonicRegression` does it: rows with equal scores are
averaged and weighted by their number, adjacent violators are pooled, results are clipped to [0, 1],
and predictions are interpolated. This is a model of scikit-learn, not a proof about it. -/
def groups (xs ys : List Rat) : Pts := (distinct xs).map fun x =>
  let zs := (xs.zip ys).filter (·.1 == x)
  ((zs.length : Rat), (zs.map (·.2)).sum / (zs.length : Rat))
def isotonicModel (xs ys ts : List Rat) : List Rat :=
  match distinct xs, (fitted (pava (groups xs ys))).map (fun y => max 0 (min 1 y)) with
  | x0 :: xs, y0 :: ys => ts.map (interp x0 y0 (xs.zip ys))
  | _, _ => ts.map fun _ => 0

theorem isotonicModel_length (xs ys ts : List Rat) : (isotonicModel xs ys ts).length = ts.length := by
  unfold isotonicModel; split <;> simp

theorem sorted_ext : (a b : List Rat) → a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := (h y).mpr (by simp); simp at this
  | x :: a, [], _, _, h => by have := (h x).mp (by simp); simp at this
  | x :: a, y :: b, ha, hb, h => by
    have ⟨a1, a2⟩ := List.pairwise_cons.mp ha; have ⟨b1, b2⟩ := List.pairwise_cons.mp hb
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with r | r
      · exact r
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with s | s
        · exact s.symm
        · have := a1 y s; have := b1 x r; grind
    subst e
    rw [sorted_ext a b a2 b2 fun z => ?_]
    have := h z
    simp only [List.mem_cons] at this
    constructor
    · intro hz
      rcases this.mp (.inr hz) with r | r
      · have := a1 z hz; grind
      · exact r
    · intro hz
      rcases this.mpr (.inr hz) with r | r
      · have := b1 z hz; grind
      · exact r

theorem sorted_perm (xs : List Rat) : (sorted xs).Perm xs := List.mergeSort_perm ..
theorem distinct_perm (xs : List Rat) : distinct (sorted xs) = distinct xs :=
  sorted_ext _ _ (distinct_sorted _) (distinct_sorted _) fun x => by
    rw [mem_distinct, mem_distinct, (sorted_perm xs).mem_iff]

theorem mapM_all {f : α → Option β} (g : α → β) (l : List α) (h : ∀ x ∈ l, f x = some (g x)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h a (by simp), ih fun x hx => h x (by simp [hx])]; rfl

theorem sum_const (c : Rat) (l : List α) : (l.map fun _ => c).sum = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Rat.natCast_add]; grind

/-- Averaging rows with equal scores gives the model's points, since such rows share a target. -/
theorem groups_points (d : List Sample) (ts ys : List Rat)
    (h : (sorted (d.map (·.pred))).mapM (target d ts) = some ys) :
    points d ts = some (groups (sorted (d.map (·.pred))) ys) := by
  have ys' : ys = (sorted (d.map (·.pred))).map fun x => (target d ts x).getD 0 := by
    have ⟨h1, h2⟩ := mapM_some h
    refine List.ext_getElem (by simp [h1]) fun i hi hj => ?_
    rw [List.getElem_map, h2 i (by simpa using hj) hi]; rfl
  unfold points groups
  rw [distinct_perm]
  refine mapM_all _ _ fun x hx => ?_
  have hm : x ∈ sorted (d.map (·.pred)) := (sorted_perm _).mem_iff.mpr ((mem_distinct _ _).mp hx)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((mapM_isSome (target d ts) _).mp (by rw [h]; rfl) x hm)
  rw [ys', ← List.map_prod_left_eq_zip]
  have hz : ((sorted (d.map (·.pred))).map fun x => (x, (target d ts x).getD 0)).filter (·.1 == x) =
      ((sorted (d.map (·.pred))).filter (· == x)).map fun _ => (x, y) := by
    rw [List.filter_map]
    refine List.map_congr_left fun z hz => ?_
    have := (List.mem_filter.mp hz).2
    simp only [Function.comp, beq_iff_eq] at this
    subst this; rw [hy]; rfl
  have hn : (((sorted (d.map (·.pred))).filter (· == x)).length) = d.countP (·.pred == x) := by
    rw [← List.countP_eq_length_filter, (sorted_perm _).countP_eq, List.countP_map]; rfl
  have hpos : (0 : Nat) < d.countP (·.pred == x) := by
    rw [← hn]; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp⟩)
  rw [hy]
  simp only [hz, List.map_map, Function.comp_def, sum_const, List.length_map, hn, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, true_and]
  have : ((d.countP (·.pred == x) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : d.countP (·.pred == x) ≠ 0)
  rw [Rat.div_def]; have := Rat.mul_inv_cancel _ this; grind

/-- Clipping to [0, 1] changes nothing here, because every target is a rate. -/
theorem clip_idle (d : List Sample) (ts : List Rat) (pts : Pts) (h : points d ts = some pts) :
    (fitted (pava pts)).map (fun y => max 0 (min 1 y)) = fitted (pava pts) := by
  have ⟨_, h1, h2⟩ := points_ok d ts pts h
  have r := isotonic_range pts h1 h2
  exact (List.map_congr_left fun y hy => by have := r y hy; grind).trans (List.map_id _)
end Isotonic

/-- The result of `MediaModels.calibrate` as the table that the source builds. -/
def tableOf (out : List (Row × Rat)) : Val :=
  .frame (columns ++ ["probability_at_thresholds_adult"]) (out.map fun p => row p.1 ++ [.q p.2])

/-- `calibrate_scores` returns the table of the model, and raises exactly where the model has none. -/
theorem calibrate_scores_model (d : List (Rat × Rat)) (ts : List Rat) (hL : L.isotonic = isotonicModel) :
    Agrees (apply (ctx L) (n+150) (.glob "calibrate_scores") [table d, col ts] [])
      ((MediaModels.calibrate (samples d) ts).map tableOf) := by
  rw [calibrate_scores L n d ts (by rw [hL]; exact fun xs ys => isotonicModel_length xs ys ts)]
  have preds : (samples d).map (·.pred) = d.map (·.1) := by simp [samples, Function.comp_def]
  by_cases hd : d = []
  · subst hd
    have : MediaModels.calibrate (samples []) ts = none := by
      simp only [MediaModels.calibrate, MediaModels.points, samples, List.map_nil, MediaModels.distinct, List.foldr_nil,
        List.mapM_nil]
      cases ts.mapM (atThreshold []) <;> rfl
    rw [this]; exact ⟨"ValueError", rfl⟩
  simp only [hd, ite_false]
  cases h : (sorted (d.map (·.1))).mapM (MediaModels.target (samples d) ts) with
  | none =>
    have : MediaModels.points (samples d) ts = none := by
      rw [← Option.not_isSome_iff_eq_none]
      intro k
      have k := (MediaModels.mapM_isSome _ _).mp k
      have := (MediaModels.mapM_isSome (MediaModels.target (samples d) ts) (sorted (d.map (·.1)))).mpr fun x hx => by
        have := k x ((MediaModels.mem_distinct _ _).mpr (by rw [preds]; exact (sorted_perm _).mem_iff.mp hx))
        simpa using this
      rw [h] at this; cases this
    simp only [MediaModels.calibrate, this]
    exact ⟨"ValueError", rfl⟩
  | some ys =>
    have pts := groups_points (samples d) ts ys (by rw [preds]; exact h)
    rw [preds] at pts
    simp only [MediaModels.calibrate, pts, preds, Option.bind_eq_bind, Option.bind_some]
    cases hr : ts.mapM (atThreshold (samples d)) with
    | none => exact ⟨"IndexError", rfl⟩
    | some rs =>
      have clip := clip_idle _ _ _ pts
      have len : (MediaModels.fitted (MediaModels.pava (groups (sorted (d.map (·.1))) ys))).length =
          (MediaModels.distinct (d.map (·.1))).length := by
        have := MediaModels.points_ok _ _ _ pts
        rw [(MediaModels.isotonic_monotone _ this.2.1).1, this.1, preds]
      have ne : MediaModels.distinct (d.map (·.1)) ≠ [] := by
        intro e; cases d with
        | nil => exact hd rfl
        | cons r d => have := (MediaModels.mem_distinct ((r :: d).map (·.1)) r.1).mpr (by simp); rw [e] at this; cases this
      simp only [hL, isotonicModel, distinct_perm, clip, Option.bind_some]
      cases hx : MediaModels.distinct (d.map (·.1)) with
      | nil => exact absurd hx ne
      | cons x0 xs =>
        cases hy : MediaModels.fitted (MediaModels.pava (groups (sorted (d.map (·.1))) ys)) with
        | nil => rw [hx, hy] at len; cases len
        | cons y0 ys =>
          simp only [Agrees, Option.map_some, report, tableOf, List.zip_eq_zipWith, List.map_zipWith]
end PythonBridge.Calibration
