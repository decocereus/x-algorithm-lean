import PythonSource.Calibration

/-! `calibration.py`: tables, metrics and fitting. -/
namespace PythonBridge.Calibration
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
open MediaModels (Sample Row seen cell)
variable (L : Lib) (n : Nat)
/-- `pos_ratio_at_threshold`. The source divides numbers of cells, two for each row. -/
theorem pos_ratio_at_threshold (lo hi : Rat) (d : List (Rat × Rat)) :
    apply (ctx L) (n+60) (.glob "pos_ratio_at_threshold") [.e (.q lo), .e (.q hi), table d] [] =
    .ok (.e (.q (MediaModels.posRatio lo hi (samples d)))) := by
  have two (k : Nat) : ((k * 2 : Nat) : Rat) = ((0 : Nat) : Rat) ↔ k = 0 := by
    rw [Rat.natCast_inj]; omega
  have two' (k : Nat) : ((k * 2 : Nat) : Rat) = 0 ↔ k = 0 := two k
  rw [apply_def _ _ (d_ratio L), ← MediaModels.cells_cancel 2 (by decide)]
  py_run [col_pred, col_label, rows_where, size, vec_e, vec_map2, two, two']
  simp only [MediaModels.posRatioCells, filter_samples, samples, List.filter_map, List.length_map, Nat.mul_eq_zero]
  by_cases h : (d.filter fun r => decide (lo ≤ r.1) && decide (r.1 < hi)).length = 0
  · simp only [h, decide_true, Function.comp_def]; py_run [h]; simp
  · simp only [h, decide_false, Function.comp_def]; py_run [h]; simp

/-- `pos_ratio_for_score`, the fitting target of one score. -/
theorem pos_ratio_for_score (s : Rat) (d : List (Rat × Rat)) (ts : List Rat) :
    apply (ctx L) (n+100) (.glob "pos_ratio_for_score") [.e (.q s), table d, col ts] [] =
    match MediaModels.target (samples d) ts s with
    | some y => .ok (.e (.q y))
    | none => exc "ValueError" := by
  have h1 : apply (ctx L) (n+95) (.glob "get_interval")
      [.e (.q s), col ts] [] = _ := get_interval L (n+55) s ts
  have h2 (a b : Rat) : apply (ctx L) (n+94) (.glob "pos_ratio_at_threshold")
      [.e (.q a), .e (.q b), table d] [] = _ := pos_ratio_at_threshold L (n+34) a b d
  rw [apply_def _ _ (d_score L)]
  unfold MediaModels.target
  py_run [g_interval, h1]
  cases h : MediaModels.getInterval s ts <;> py_run [g_ratio, h2, Option.map]

/-! ## Metrics -/

/-- `confusion_matrix` on boolean columns, as the model counts them. -/
theorem confusion_cells (d : List α) (hd : d ≠ []) (p g : α → Bool) (s : α → Sample) (t : Rat)
    (hp : ∀ r, (s r).pos = p r) (hg : ∀ r, decide (t ≤ (s r).pred) = g r) :
    confusion (d.map fun r => .b (p r)) (d.map fun r => .b (g r)) =
      let labels := [false, true].filter (seen (d.map s) t)
      .ok (.grid (labels.map fun x => labels.map fun y => .q (cell (d.map s) t x y : Nat))) := by
  have some' : (d.map fun r => E.b (p r)).isEmpty = false := by
    cases d with
    | nil => exact absurd rfl hd
    | cons => rfl
  clear hd
  have mem (f : α → Bool) (v : Bool) : (d.map fun r => E.b (f r)).contains (.b v) = d.any fun r => f r == v := by
    clear some'
    induction d with
    | nil => rfl
    | cons r d ih => simp only [List.map_cons, List.contains_cons, ih, List.any_cons]; congr 1; cases v <;> cases f r <;> rfl
  have has (v : Bool) : ((d.map fun r => E.b (p r)).contains (.b v) || (d.map fun r => E.b (g r)).contains (.b v)) =
      seen (d.map s) t v := by
    rw [mem, mem]; simp only [seen, List.any_map, Function.comp_def, hp, hg]
    clear mem some'
    induction d with
    | nil => rfl
    | cons r d ih => simp only [List.any_cons, ← ih]; cases p r == v <;> cases g r == v <;> simp
  have count (x y : Bool) : (((d.map fun r => E.b (p r)).zip (d.map fun r => E.b (g r))).countP
      fun q => q.1 == .b x && q.2 == .b y) = cell (d.map s) t x y := by
    simp only [cell, List.countP_map, Function.comp_def, hp, hg]
    clear mem has some'
    induction d with
    | nil => rfl
    | cons r d ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.countP_cons, ih]
      cases p r <;> cases g r <;> cases x <;> cases y <;> rfl
  unfold confusion
  simp only [List.length_map, has, count, some', ne_eq, not_true_eq_false, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
  split
  · rename_i h; simp at h
  · rfl

theorem m_at : methodOf (ctx L) "Metrics" "at_threshold" =
    some (reduced% (methodIn (ctx default) "Metrics" "at_threshold")) := rfl
theorem m_all : methodOf (ctx L) "Metrics" "at_all_thresholds" =
    some (reduced% (methodIn (ctx default) "Metrics" "at_all_thresholds")) := rfl
theorem m_init : ((plainClass (ctx L) "Metrics").bind fun b => findFn "__init__" b.toList) =
    some (reduced% (methodIn (ctx default) "Metrics" "__init__")) := rfl
theorem g_metrics : look (ctx L) n "Metrics" none = .ok (.cls "Metrics") := look_val _ _ rfl
theorem g_cm : look (ctx L) n "confusion_matrix" none = .ok (.lib ["confusion_matrix", "metrics", "sklearn"]) :=
  look_val _ _ rfl

/-- `Metrics(df, thresholds)` after `__init__`. -/
def metrics (d : List (Rat × Rat)) (ts : List Rat) : Val := .obj "Metrics"
  [("thresholds", col ts), ("y_true", .vec (d.map fun r => .b (decide (r.2 = 1)))), ("df", table d)]

theorem isNone_col (ts) : isNone (col ts) = false := rfl
theorem metrics_init (d : List (Rat × Rat)) (ts : List Rat) :
    apply (ctx L) (n+30) (.cls "Metrics") [table d, col ts] [] = .ok (metrics d ts) := by
  rw [apply_cls _ _ (m_init L)]
  py_run [col_label, vec_e, isNone_col]
  rfl

theorem metrics_all_bound (d ts) : attrV (ctx L) (metrics d ts) "at_all_thresholds" =
    .ok (.bound (metrics d ts) "at_all_thresholds") := rfl
theorem metrics_at_bound (d ts) : attrV (ctx L) (metrics d ts) "at_threshold" =
    .ok (.bound (metrics d ts) "at_threshold") := rfl
end PythonBridge.Calibration
