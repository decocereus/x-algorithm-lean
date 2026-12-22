import PythonSource.Rules
import PythonSource.Text
import MediaModels

/-! `adult-content/calibration.py`, evaluated from its own text, against the model in MediaModels.lean. -/
namespace PythonBridge.Calibration
open MediaModels (Sample Row)
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false

/-- The module is the whole upstream file. -/
def ctx (L : Lib) : Ctx := { mod := Src.calibration.toList, lib := L }

/-- A table read by `pd.read_csv(…, names=["pred", "label"])`. -/
def table (d : List (Rat × Rat)) : Val := .frame ["pred", "label"] (d.map fun r => [.q r.1, .q r.2])
/-- The model keeps only whether the label is 1. -/
def samples (d : List (Rat × Rat)) : List Sample := d.map fun r => ⟨r.1, decide (r.2 = 1)⟩
def col (xs : List Rat) : Val := .vec (xs.map .q)

/-- The source returns what the model returns, and raises a Python exception where the model has none. -/
def Agrees (r : M Val) : Option Val → Prop
  | some v => r = .ok v
  | none => ∃ k, r = exc k

section
variable (L : Lib) (n : Nat)

theorem g_max : look (ctx L) n "max" none = .ok (.lib ["max", "builtins"]) := look_val _ _ rfl
theorem g_min : look (ctx L) n "min" none = .ok (.lib ["min", "builtins"]) := look_val _ _ rfl
theorem g_filter : look (ctx L) n "filter" none = .ok (.lib ["filter", "builtins"]) := look_val _ _ rfl
theorem g_np : look (ctx L) n "np" none = .ok (.lib ["numpy"]) := look_val _ _ rfl
theorem g_pd : look (ctx L) n "pd" none = .ok (.lib ["pandas"]) := look_val _ _ rfl
theorem g_interval : look (ctx L) n "get_interval" none = .ok (.glob "get_interval") := look_val _ _ rfl
theorem g_ratio : look (ctx L) n "pos_ratio_at_threshold" none = .ok (.glob "pos_ratio_at_threshold") :=
  look_val _ _ rfl

theorem d_interval : fnOf (ctx L) "get_interval" =
    some (reduced% ((fnOf (ctx default) "get_interval").getD default)) := rfl

theorem nums_iter (xs : List Rat) : nums (.iter (xs.map fun t => .e (.q t))) = .ok xs := by
  show (match E.rats ((xs.map fun t => Val.e (.q t)).map _) with
    | some xs => (Except.ok xs : M _) | none => stuck) = _
  rw [List.map_map]
  exact (by rw [rats_q] : (match E.rats (xs.map .q) with | some xs => (Except.ok xs : M _) | none => stuck) = _)
theorem max_iter (xs : List Rat) : apply (ctx L) (n+1) (.lib ["max", "builtins"])
    [.iter (xs.map fun t => .e (.q t))] [] =
    match MediaModels.maxOf xs with | some m => .ok (.e (.q m)) | none => exc "ValueError" := by
  rw [p_max, nums_iter]; cases xs <;> rfl
theorem min_iter (xs : List Rat) : apply (ctx L) (n+1) (.lib ["min", "builtins"])
    [.iter (xs.map fun t => .e (.q t))] [] =
    match MediaModels.minOf xs with | some m => .ok (.e (.q m)) | none => exc "ValueError" := by
  rw [p_min, nums_iter]; cases xs <;> rfl

/-- `get_interval`: the nearest thresholds strictly below and above, or `ValueError`. -/
theorem get_interval (s : Rat) (ts : List Rat) :
    apply (ctx L) (n+40) (.glob "get_interval") [.e (.q s), col ts] [] =
    match MediaModels.getInterval s ts with
    | some p => .ok (.tup [.e (.q p.1), .e (.q p.2)])
    | none => exc "ValueError" := by
  have below (m : Nat) := filter_q (ctx L) (m+20) (fun t => decide (t < s))
    (.fn (.cons (.param "i" .nil .nil) .nil) (.cons (.ret (.cmp "<" (.name "i") (.name "score"))) .nil)
      [("score", .e (.q s)), ("thresholds", .vec (ts.map .q))]) ts (fun t => by py_run [])
  have above (m : Nat) := filter_q (ctx L) (m+20) (fun t => decide (s < t))
    (.fn (.cons (.param "i" .nil .nil) .nil) (.cons (.ret (.cmp ">" (.name "i") (.name "score"))) .nil)
      [("score", .e (.q s)), ("thresholds", .vec (ts.map .q))]) ts (fun t => by py_run [])
  rw [apply_def _ _ (d_interval L)]
  py_run [g_max, g_min, g_filter, col, below, above, max_iter, min_iter]
  unfold MediaModels.getInterval
  cases MediaModels.maxOf _ <;> cases MediaModels.minOf _ <;> py_run []

/-! ## Rows of a table -/

theorem col_pred (d : List (Rat × Rat)) :
    index (table d) (.str "pred") = .ok (.vec (d.map fun r => .q r.1)) := by
  show Except.ok (Val.vec (List.map _ (List.map _ d))) = _
  rw [List.map_map]; rfl
theorem col_label (d : List (Rat × Rat)) :
    index (table d) (.str "label") = .ok (.vec (d.map fun r => .q r.2)) := by
  show Except.ok (Val.vec (List.map _ (List.map _ d))) = _
  rw [List.map_map]; rfl
theorem rows_where (d : List (Rat × Rat)) (p : Rat × Rat → Bool) :
    index (table d) (.vec (d.map fun r => .b (p r))) = .ok (table (d.filter p)) := by
  simp only [table, index, pick_map]
theorem size (d : List (Rat × Rat)) :
    attrV (ctx L) (table d) "size" = .ok (.e (.q ((d.length * 2 : Nat) : Rat))) := by
  simp only [table, attrV, ite_true, List.length_map]; rfl
theorem vec_e (h : E → E → E) (f : Rat × Rat → E) (d : List (Rat × Rat)) (a : E) :
    lift2 h (.vec (d.map f)) (.e a) = .ok (.vec (d.map fun r => h (f r) a)) := by
  rw [lift2_ve, List.map_map]; rfl
theorem look_table (x d) : look (ctx L) n x (some (table d)) = .ok (table d) := rfl
theorem st_table (d) : storable (table d) = true := rfl

theorem d_ratio : fnOf (ctx L) "pos_ratio_at_threshold" =
    some (reduced% ((fnOf (ctx default) "pos_ratio_at_threshold").getD default)) := rfl
theorem d_score : fnOf (ctx L) "pos_ratio_for_score" =
    some (reduced% ((fnOf (ctx default) "pos_ratio_for_score").getD default)) := rfl

theorem filter_samples (d : List (Rat × Rat)) (p : Sample → Bool) :
    ((samples d).filter p).length = (d.filter fun r => p ⟨r.1, decide (r.2 = 1)⟩).length := by
  simp only [samples, List.filter_map, List.length_map]; rfl

@[py] theorem look_col (x ts) : look (ctx L) n x (some (col ts)) = .ok (col ts) := rfl
@[py] theorem st_col (ts) : storable (col ts) = true := rfl
attribute [py] look_table st_table

end
end PythonBridge.Calibration
