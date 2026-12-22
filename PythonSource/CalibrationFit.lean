import PythonSource.CalibrationParts

/-! `calibration.py`: metrics at each threshold, and fitting. -/
namespace PythonBridge.Calibration
open MediaModels (Sample Row seen cell atThreshold ratio)
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (L : Lib) (n : Nat)

theorem cm_columns (d : List (Rat × Rat)) (hd : d ≠ []) (t : Rat) :
    apply (ctx L) (n+1) (.lib ["confusion_matrix", "metrics", "sklearn"])
      [.vec (d.map fun r => .b (decide (r.2 = 1))), .vec (d.map fun r => .b (decide (t ≤ r.1)))] [] =
    .ok (.grid (([false, true].filter (seen (samples d) t)).map fun x =>
      ([false, true].filter (seen (samples d) t)).map fun y => .q (cell (samples d) t x y : Nat))) :=
  confusion_cells d hd _ _ (fun r => ⟨r.1, decide (r.2 = 1)⟩) t (fun _ => rfl) (fun _ => rfl)

def row (r : Row) : List E := [.q r.threshold, .q r.precisionAt, .q r.recallAt, .q r.fprAt]
def rowV (r : Row) : Val := .list ((row r).map .e)

theorem attr_obj {C : Ctx} (k fs f) : attrV C (.obj k fs) f = match get f fs with
    | some v => .ok v
    | .none => if (methodOf C k f).isSome || k == "IsotonicRegression" && methods.contains f then
        .ok (.bound (.obj k fs) f) else stuck := rfl
@[py] theorem look_grid' (x v) : look (ctx L) n x (some (.grid v)) = .ok (.grid v) := rfl

/-- `Metrics.at_threshold`. With one class the confusion matrix is too small and the read raises. -/
theorem at_threshold (d : List (Rat × Rat)) (hd : d ≠ []) (ts : List Rat) (t : Rat) :
    apply (ctx L) (n+40) (.bound (metrics d ts) "at_threshold") [.e (.q t)] [] =
    match atThreshold (samples d) t with
    | some r => .ok (rowV r)
    | none => exc "IndexError" := by
  have cm (m) := cm_columns L m d hd t
  have z (a b : Nat) : ((a : Rat) + (b : Rat) = ((0 : Nat) : Rat)) ↔ a + b = 0 := by
    rw [← Rat.natCast_add, Rat.natCast_inj]
  have z' (a b : Nat) : ((a : Rat) + (b : Rat) = 0) ↔ a + b = 0 := z a b
  have rate (a b : Nat) : (if decide (a + b = 0) = true then (Except.ok (Val.e (.q ((1 : Nat) : Rat))) : M Val)
      else .ok (.e (if a + b = 0 then .bad else .q ((a : Rat) / ((a : Rat) + (b : Rat)))))) =
      .ok (.e (.q (ratio a b))) := by
    unfold ratio
    by_cases h : a + b = 0
    · simp only [h, decide_true, ite_true]; rfl
    · simp only [h, decide_false, ite_false, Rat.natCast_add, Bool.false_eq_true]
  rw [metrics, apply_method _ _ (m_at L)]
  unfold atThreshold
  cases h1 : seen (samples d) t true <;> cases h2 : seen (samples d) t false
  all_goals
    simp only [h1, h2, List.filter, List.map_cons, List.map_nil] at cm
    py_run [attr_obj, col_pred, vec_e, g_cm, cm, z, z', rate, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Bool.and_true, Bool.and_false, Bool.true_and]
  rfl

/-- `Metrics.at_all_thresholds`. -/
theorem at_all_thresholds (d : List (Rat × Rat)) (hd : d ≠ []) (ts : List Rat) :
    apply (ctx L) (n+60) (.bound (metrics d ts) "at_all_thresholds") [] [] =
    match ts.mapM (atThreshold (samples d)) with
    | some rs => .ok (.list (rs.map rowV))
    | none => exc "IndexError" := by
  have h (t : Rat) : apply (ctx L) (n+54) (.bound (metrics d ts) "at_threshold") [.e (.q t)] [] = _ := at_threshold L (n+14) d hd ts t
  have ts' : attrV (ctx L) (metrics d ts) "thresholds" = .ok (col ts) := rfl
  have at' : attrV (ctx L) (metrics d ts) "at_threshold" = .ok (.bound (metrics d ts) "at_threshold") := rfl
  have lm (n x) : look (ctx L) n x (some (metrics d ts)) = .ok (metrics d ts) := rfl
  have sm : storable (metrics d ts) = true := rfl
  have ic : items (col ts) = .ok (ts.map (Val.e ∘ E.q)) := by simp only [col, items_vec, List.map_map]
  conv => lhs; rw [metrics, apply_method _ _ (m_all L), ← metrics]
  py_run [ts', at', lm, sm, ic]
  rw [mapM_e "IndexError" _ (atThreshold (samples d)) rowV (fun t => by
    py_run [h]; cases atThreshold (samples d) t <;> rfl)]
  cases ts.mapM (atThreshold (samples d)) with
  | none => py_run []
  | some rs => py_run [noIter_map rowV rs fun _ => rfl]

/-! ## Fitting and the finished table -/

theorem g_score : look (ctx L) n "pos_ratio_for_score" none = .ok (.glob "pos_ratio_for_score") := look_val _ _ rfl
theorem g_iso : look (ctx L) n "IsotonicRegression" none = .ok (.lib ["IsotonicRegression", "isotonic", "sklearn"]) :=
  look_val _ _ rfl
theorem d_fit : fnOf (ctx L) "fit_isotonic_regression" =
    some (reduced% ((fnOf (ctx default) "fit_isotonic_regression").getD default)) := rfl

/-- `np.sort`. -/
def sorted (xs : List Rat) : List Rat := xs.mergeSort fun a b => decide (a ≤ b)
theorem p_sort (xs : List Rat) : apply (ctx L) (n+1) (.lib ["sort", "numpy"]) [col xs] [] = .ok (col (sorted xs)) := by
  show (match E.rats (xs.map .q) with
    | some rs => (.ok (.vec ((rs.mergeSort fun a b => decide (a ≤ b)).map .q)) : M Val)
    | .none => stuck) = _
  rw [rats_q]; rfl
theorem p_array (xs : List Rat) : apply (ctx L) (n+1) (.lib ["array", "numpy"]) [.list (xs.map fun x => .e (.q x))] [] =
    .ok (col xs) := by
  show ((xs.map fun x => Val.e (.q x)).mapM (fun | .e x => (.ok x : M E) | _ => stuck) >>= fun r => (.ok (.vec r) : M Val)) = _
  rw [List.mapM_map, mapM_ok E.q]; rfl
  intros; rfl
theorem p_numpy (xs : List Rat) : apply (ctx L) (n+1) (.bound (col xs) "to_numpy") [] [] = .ok (col xs) := rfl
theorem a_numpy (xs : List Rat) : attrV (ctx L) (col xs) "to_numpy" = .ok (.bound (col xs) "to_numpy") := rfl

/-- What `fit` keeps: the scores and their targets. -/
def fit (xs ys : List Rat) : Val := .obj "IsotonicRegression" [("X", col xs), ("y", col ys)]
theorem look_fit (x xs ys) : look (ctx L) n x (some (fit xs ys)) = .ok (fit xs ys) := rfl
theorem st_fit (xs ys) : storable (fit xs ys) = true := rfl
theorem p_iso : apply (ctx L) (n+1) (.lib ["IsotonicRegression", "isotonic", "sklearn"]) []
    [("y_min", .e (.q ((0 : Nat) : Rat))), ("y_max", .e (.q ((1 : Nat) : Rat))), ("increasing", .e (.b true)),
     ("out_of_bounds", .str "clip")] = .ok (.obj "IsotonicRegression" []) := rfl
theorem a_fit : attrV (ctx L) (.obj "IsotonicRegression" []) "fit" = .ok (.bound (.obj "IsotonicRegression" []) "fit") := rfl
theorem p_fit (xs ys : List Rat) (h : ys.length = xs.length) :
    apply (ctx L) (n+1) (.bound (.obj "IsotonicRegression" []) "fit") [col xs, col ys] [] =
    if xs = [] then exc "ValueError" else .ok (fit xs ys) := by
  show (if (xs.map E.q).length ≠ (ys.map E.q).length || (xs.map E.q).isEmpty then exc "ValueError"
    else .ok (fit xs ys)) = _
  cases xs <;> simp [h]

/-- `fit_isotonic_regression`: sorted scores with their targets, or `ValueError` when a score has no
interval or there are no rows. -/
theorem fit_isotonic_regression (d : List (Rat × Rat)) (ts : List Rat) :
    apply (ctx L) (n+130) (.glob "fit_isotonic_regression") [table d, col ts] [] =
    match (if d = [] then none else (sorted (d.map (·.1))).mapM (MediaModels.target (samples d) ts)) with
    | some ys => .ok (fit (sorted (d.map (·.1))) ys)
    | none => exc "ValueError" := by
  have cp : index (table d) (.str "pred") = .ok (col (d.map (·.1))) := by
    rw [col_pred]; simp only [col, List.map_map]; rfl
  have h (s : Rat) : apply (ctx L) (n+122) (.glob "pos_ratio_for_score") [.e (.q s), table d, col ts] [] = _ :=
    pos_ratio_for_score L (n+22) s d ts
  have ic (ts) : items (col ts) = .ok (ts.map (Val.e ∘ E.q)) := by simp only [col, items_vec, List.map_map]
  rw [apply_def _ _ (d_fit L)]
  py_run [cp, a_numpy, p_numpy, g_np, p_sort, g_score, ic]
  rw [mapM_e "ValueError" _ (MediaModels.target (samples d) ts) (fun x => .e (.q x)) (fun t => by
    py_run [h]; cases MediaModels.target (samples d) ts t <;> rfl)]
  have empty : sorted (d.map (·.1)) = [] ↔ d = [] := by
    rw [← List.length_eq_zero_iff, sorted, List.length_mergeSort, List.length_map, List.length_eq_zero_iff]
  cases e : (sorted (d.map (·.1))).mapM (MediaModels.target (samples d) ts) with
  | none => by_cases hd : d = [] <;> py_run [hd]
  | some ys =>
    have len := (MediaModels.mapM_some e).1
    py_run [noIter_map (fun x : Rat => Val.e (.q x)) ys fun _ => rfl, g_np, p_array, g_iso, p_iso, a_fit,
      Option.isNone, List.isEmpty, Bool.and_self]
    rw [p_fit L _ _ _ len]
    by_cases hd : d = []
    · simp only [empty.mpr hd]; py_run [hd]
    · py_run [hd, empty, look_fit, st_fit]

end PythonBridge.Calibration
