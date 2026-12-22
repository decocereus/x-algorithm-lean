import PythonSource.CalibrationTable
import PythonSource.Clip
import PythonSource.Features
import PythonSource.PageRun

/-!
# Theorems about upstream Python text

Each theorem says that the parser accepts the exact upstream text, and that calling a function defined
there gives the stated result. `PythonSource/Syntax.lean` has the parser, which refuses anything outside
its fragment. `PythonSource/Semantics.lean` says what the accepted Python, NumPy, pandas, scikit-learn,
PyTorch, TensorFlow and JAX mean here. That meaning is written by hand and is trusted, and its numbers
are exact rationals. `notes/PythonBridge.md` lists the limits.
-/
namespace PythonBridge
open MediaModels

/-! ## Reading and calling source -/

/-- Parse excerpts of one file, in order. -/
def load : List String → Option (List Py)
  | [] => some []
  | s :: r => (parseModule s).bind fun m => (load r).map (m.toList ++ ·)
theorem load_cons {s m r ms} (h : parseModule s = some m) (hr : load r = some ms) :
    load (s :: r) = some (m.toList ++ ms) := by rw [load, h, Option.bind_some, hr, Option.map_some]

abbrev Extern := List String → List Val → Option Val
def noExtern : Extern := fun _ _ => none

/-- The texts parse, and with any evaluation budget from 200 up, calling `f` on `xs` satisfies `post`.
`L` supplies the functions that are left abstract. -/
def Calls (texts : List String) (L : Lib) (f : Val) (xs : List Val) (post : M Val → Prop) (ext : Extern := noExtern) : Prop :=
  ∃ mod, load texts = some mod ∧ ∀ N, 200 ≤ N → post (apply { mod := mod, lib := L, extern := ext } N f xs [])

theorem calls {texts mod L f xs post} {ext : Extern} (k : Nat) (hk : k ≤ 200) (h : load texts = some mod)
    (r : ∀ n, post (apply { mod := mod, lib := L, extern := ext } (n+k) f xs [])) : Calls texts L f xs post ext :=
  ⟨mod, h, fun N hN => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans hk hN); exact r n⟩

theorem load_calibration : load [Src.calibration.src] = some Src.calibration.toList :=
  (load_cons Src.calibration.parses rfl).trans (by rw [List.append_nil])

section
variable (L : Lib)

/-! ## adult-content/calibration.py, the whole file -/

/-- `get_interval` returns the model's pair of thresholds, and raises `ValueError` where it has none. -/
theorem get_interval (s : Rat) (ts : List Rat) :
    Calls [Src.calibration.src] L (.glob "get_interval") [.e (.q s), Calibration.col ts] fun r =>
      r = match getInterval s ts with
        | some p => .ok (.tup [.e (.q p.1), .e (.q p.2)])
        | none => exc "ValueError" :=
  calls 40 (by decide) load_calibration fun n => Calibration.get_interval L n s ts

/-- `pos_ratio_at_threshold` is the share of positives in the half-open window, or the upper threshold if it is empty. -/
theorem pos_ratio_at_threshold (lo hi : Rat) (d : List (Rat × Rat)) :
    Calls [Src.calibration.src] L (.glob "pos_ratio_at_threshold") [.e (.q lo), .e (.q hi), Calibration.table d] fun r =>
      r = .ok (.e (.q (posRatio lo hi (Calibration.samples d)))) :=
  calls 60 (by decide) load_calibration fun n => Calibration.pos_ratio_at_threshold L n lo hi d

theorem pos_ratio_for_score (s : Rat) (d : List (Rat × Rat)) (ts : List Rat) :
    Calls [Src.calibration.src] L (.glob "pos_ratio_for_score") [.e (.q s), Calibration.table d, Calibration.col ts] fun r =>
      r = match target (Calibration.samples d) ts s with
        | some y => .ok (.e (.q y))
        | none => exc "ValueError" :=
  calls 100 (by decide) load_calibration fun n => Calibration.pos_ratio_for_score L n s d ts

/-- `Metrics(df, thresholds)`, the receiver in the next two theorems. -/
theorem metrics_init (d : List (Rat × Rat)) (ts : List Rat) :
    Calls [Src.calibration.src] L (.cls "Metrics") [Calibration.table d, Calibration.col ts] fun r =>
      r = .ok (Calibration.metrics d ts) :=
  calls 30 (by decide) load_calibration fun n => Calibration.metrics_init L n d ts

/-- One row of precision, recall and false positive rate. It raises `IndexError` where the model has none,
which is when only one class occurs. What scikit-learn does with an empty table depends on its version. -/
theorem at_threshold (d : List (Rat × Rat)) (hd : d ≠ []) (ts : List Rat) (t : Rat) :
    Calls [Src.calibration.src] L (.bound (Calibration.metrics d ts) "at_threshold") [.e (.q t)] fun r =>
      r = match atThreshold (Calibration.samples d) t with
        | some r => .ok (Calibration.rowV r)
        | none => exc "IndexError" :=
  calls 40 (by decide) load_calibration fun n => Calibration.at_threshold L n d hd ts t

theorem at_all_thresholds (d : List (Rat × Rat)) (hd : d ≠ []) (ts : List Rat) :
    Calls [Src.calibration.src] L (.bound (Calibration.metrics d ts) "at_all_thresholds") [] fun r =>
      r = match ts.mapM (atThreshold (Calibration.samples d)) with
        | some rs => .ok (.list (rs.map Calibration.rowV))
        | none => exc "IndexError" :=
  calls 60 (by decide) load_calibration fun n => Calibration.at_all_thresholds L n d hd ts

/-- The regression is fitted to the sorted scores and the model's target for each. -/
theorem fit_isotonic_regression (d : List (Rat × Rat)) (ts : List Rat) :
    Calls [Src.calibration.src] L (.glob "fit_isotonic_regression") [Calibration.table d, Calibration.col ts] fun r =>
      r = match (if d = [] then none else
          (Calibration.sorted (d.map (·.1))).mapM (target (Calibration.samples d) ts)) with
        | some ys => .ok (Calibration.fit (Calibration.sorted (d.map (·.1))) ys)
        | none => exc "ValueError" :=
  calls 130 (by decide) load_calibration fun n => Calibration.fit_isotonic_regression L n d ts

/-- `calibrate_scores` returns the table of `MediaModels.calibrate`, and raises exactly where that has no
value. `isotonicModel` stands for scikit-learn's regression. It is a model of the library, not its code. -/
theorem calibrate_scores (hL : L.isotonic = Calibration.isotonicModel) (d : List (Rat × Rat)) (ts : List Rat) :
    Calls [Src.calibration.src] L (.glob "calibrate_scores") [Calibration.table d, Calibration.col ts] fun r =>
      Calibration.Agrees r ((calibrate (Calibration.samples d) ts).map Calibration.tableOf) :=
  calls 150 (by decide) load_calibration fun n => Calibration.calibrate_scores_model L n d ts hL

/-! ## clip -/

theorem get_avg (a x : Rat) (k : Nat) :
    Calls [Src.clipGetAvg.src] L (.glob "get_avg") [.e (.q a), .e (.q x), .e (.q (k : Rat))] fun r =>
      r = .ok (.e (.q (getAvg a x k))) :=
  calls 20 (by decide) ((load_cons Src.clipGetAvg.parses rfl).trans (by rw [List.append_nil]))
    fun n => Clip.get_avg L n a x k

theorem load_modules : load [Src.clipModules.src] = some Src.clipModules.toList :=
  (load_cons Src.clipModules.parses rfl).trans (by rw [List.append_nil])

/-- `GeLU.forward` on an array of any shape. -/
theorem gelu (s : List Nat) (f : List Nat → Rat) (hp : 0 < L.pi) :
    Calls [Src.clipModules.src] L (.bound (.obj "GeLU" []) "forward") [.arr s fun i => .q (f i)] fun r =>
      r = .ok (.arr s fun i => .q (MediaModels.gelu L.tanh (L.sqrt (2 / L.pi)) (f i))) :=
  calls 40 (by decide) load_modules fun n => Clip.gelu L n s f hp

/-- `LayerNorm.forward` on a matrix. `L.std` is the spread that `x.std(-1)` returns. -/
theorem layer_norm (rows d : Nat) (f : Nat → Nat → Rat) (a b : Nat → Rat) (eps : Rat) (he : 0 < eps)
    (hs : ∀ x, 0 ≤ L.std x) :
    Calls [Src.clipModules.src] L (.bound (.obj "LayerNorm" [("eps", .e (.q eps)), ("b_2", line d fun j => .q (b j)),
      ("a_2", line d fun j => .q (a j))]) "forward") [mat rows d fun i j => .q (f i j)] fun r =>
      r = .ok (mat rows d fun i j => .q (a j *
        (layerNorm (L.std (Clip.rowOf d f i)) eps (Clip.rowOf d f i)).getD j 0 + b j)) :=
  calls 40 (by decide) load_modules fun n => Clip.layer_norm L n rows d f a b eps he hs

/-- `create_logits` returns the scaled cosines and their transpose, for rows whose norm is not zero. -/
theorem create_logits (d r s : Nat) (f g : Nat → Nat → Rat) (c : Rat)
    (hf : ∀ i, i < r → L.norm (Clip.rowOf d f i) ≠ 0) (hg : ∀ j, j < s → L.norm (Clip.rowOf d g j) ≠ 0) :
    Calls [Src.clipLogits.src] L (.glob "create_logits") [mat r d fun i j => .q (f i j), mat s d fun i j => .q (g i j),
      .e (.q c)] fun out => out = .ok (.tup [mat r s fun i j => .q (Clip.logit L c d f g i j),
        mat s r fun j i => .q (Clip.logit L c d f g i j)]) :=
  calls 40 (by decide) ((load_cons Src.clipLogits.parses rfl).trans (by rw [List.append_nil]))
    fun n => Clip.create_logits L n d r s f g c hf hg

/-! ## pnsfwmedia/model_experimental.py -/

/-- `Model._get_final_feature_tensor` appends the seven account features to the embedding of each row.
`net` is the CLIP network, which is not modelled. -/
theorem final_features (net : Val → Option Val) (B d : Nat) (media : Val) (f : Nat → Nat → Rat) (a : Nat → Account)
    (hn : net media = some (mat B d fun i j => .q (f i j))) :
    Calls [Src.nsfwImports.src, Src.nsfwFeatures.src] L (.glob "_get_final_feature_tensor")
      [Features.self_, Features.features media B a]
      (fun r => r = .ok (mat B (d+7) fun i j => .q ((finalFeatures L.log ((List.range d).map (f i)) (a i)).getD j 0)))
      (fun p xs => match p, xs with
        | ["_clip_model"], [x] => net x
        | _, _ => none) :=
  calls 60 (by decide) (load_cons Src.nsfwImports.parses ((load_cons Src.nsfwFeatures.parses rfl).trans
    (by rw [List.append_nil]))) fun n => Features.final_features L net n B d media f a hn

/-! ## phoenix/xrex/models/page_rl.py -/

def pageTexts : List String := [Src.pageImports.src, Src.pageCompleted.src, Src.pageConfig.src, Src.pageFields.src,
  Src.pageMinDuration.src, Src.pageRowOrDefault.src, Src.pageScore.src]
theorem load_page : load pageTexts = some (Page.ctx L).mod :=
  (load_cons Src.pageImports.parses (load_cons Src.pageCompleted.parses (load_cons Src.pageConfig.parses
    (load_cons Src.pageFields.parses (load_cons Src.pageMinDuration.parses (load_cons Src.pageRowOrDefault.parses
    (load_cons Src.pageScore.parses rfl))))))).trans (by simp only [Page.ctx, List.append_assoc, List.append_nil])

/-- `_row_or_default`: an absent argument and a NaN entry both give the default. -/
theorem row_or_default (B : Nat) (v : Option (Nat → Option Rat)) (d : Rat) :
    Calls pageTexts L (.glob "_row_or_default") [Page.optV B v, .e (.q d)] fun r => r = .ok (par B (Page.rowP v d)) :=
  calls 30 (by decide) (load_page L) fun n => Page.row_or_default L n B v d
end

/-- `page_serve_weighted_score`: entry `(i, j)` of the result is the model's score of post `j` for request
`i`, for every configuration, every mix of absent options and NaN entries, and arrays of every size that
hold the action numbers the function reads. -/
theorem page_score (c : Page.Call) (h : Page.InRange c) :
    Calls pageTexts c.L (.glob "page_serve_weighted_score") (Page.args c) fun r =>
      r = .ok (mat c.B c.K fun i j =>
        .q (Page.score c.L.rpow (Page.weights c i) (Page.post c i j) (Page.options c i) c.offset)) :=
  calls 152 (by decide) (load_page c.L) fun m => Page.page_score c m h

/-! ### What the page score does to the order of posts -/

/-- The last step keeps strict order when the offset and both sums are positive. A post with a negative
raw score stays below the offset, and every other post is at or above it. -/
theorem squash_order (o n t a b : Rat) (ho : 0 < o) (ht : 0 < t) (hn : n ≤ t) (h : a < b) :
    Page.squash o n t a < Page.squash o n t b ∧ (a < 0 → Page.squash o n t a < o) ∧ (0 ≤ a → o ≤ Page.squash o n t a) := by
  have k : t ≠ 0 := by grind
  have up {x y : Rat} (h : x < y) : (x + n) / t * o < (y + n) / t * o := by
    refine Rat.mul_lt_mul_of_pos_right ?_ ho
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_lt_mul_of_pos_right (by grind) (Rat.inv_pos.mpr ht)
  have low {x : Rat} (h : x < 0) : (x + n) / t * o < o := by
    have e : (t - n + n) / t * o = o := by
      rw [show t - n + n = t by grind, Rat.div_def, Rat.mul_inv_cancel _ k, Rat.one_mul]
    have := up (show x < t - n by grind)
    rwa [e] at this
  unfold Page.squash
  simp only [k, ite_false]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, ite_true, ite_false]
    · exact up h
    · have := low ha; grind
    · grind
    · grind
  · rw [ite_eq_left h]; exact low h
  · rw [ite_eq_right (by grind)]; grind

/-- For one request, a higher raw score always means a higher final score, under positivity conditions on
the weights in use. -/
theorem score_order (c : Page.Call) (i j k : Nat) (ho : 0 < c.offset)
    (hp : 0 ≤ Page.positiveSum (Page.weights c i) (Page.options c i))
    (ht : 0 < Page.positiveSum (Page.weights c i) (Page.options c i) + Page.negativeSum (Page.weights c i) (Page.options c i))
    (h : Page.raw c.L.rpow (Page.weights c i) (Page.post c i j) (Page.options c i) <
      Page.raw c.L.rpow (Page.weights c i) (Page.post c i k) (Page.options c i)) :
    Page.score c.L.rpow (Page.weights c i) (Page.post c i j) (Page.options c i) c.offset <
      Page.score c.L.rpow (Page.weights c i) (Page.post c i k) (Page.options c i) c.offset :=
  (squash_order _ _ _ _ _ ho ht (by grind) h).1

/-- Default values of the annotated fields of a class body. -/
def fieldDefaults (C : Ctx) : List Py → M (List (String × Val))
  | .annot (.name x) _ e :: r => eval C 10 [] e >>= fun v => fieldDefaults C r >>= fun vs => .ok ((x, v) :: vs)
  | _ => .ok []
def published : Page.Weights where
  favorite := 1/2
  reply := 2
  retweet := 1
  click := 2/5
  profileClick := 1/2
  vqv := 1
  share := 4
  shareDm := 0
  shareLink := 0
  quot := 5
  completion := 0
  dwell := 1/10
  notInterested := -500
  report := -1000
  notDwelled := -6/5
  minVideo := 10000

/-- The class body of `PageServeScoreConfig` as parsed: these fields, in this order, with these defaults. -/
theorem published_defaults (L : Lib) : parseModule Src.pageConfig.src = some Src.pageConfig ∧
    ∃ body, Src.pageConfig.toList = [.deco (.name "configclass") (.cls "PageServeScoreConfig" (.cons (.name "Config") .nil) body)] ∧
      (fieldDefaults (Page.ctx L) body.toList).map (Val.obj "PageServeScoreConfig") = .ok (Page.config published (1/1000)) := by
  refine ⟨Src.pageConfig.parses, _, rfl, ?_⟩
  py_run [fieldDefaults, Page.config]
  simp only [Except.ok.injEq, Val.obj.injEq, List.cons.injEq, Prod.mk.injEq, Val.e.injEq, E.q.injEq, true_and, and_true]
  decide +kernel

/-- With the default weights, and no per-request weights or multiplicative option, the final score orders
the posts of a request exactly as the raw score does. -/
theorem default_order (c : Page.Call) (i j k : Nat) (hw : c.w = published) (ho : c.offset = 1/1000)
    (hr : c.request = none) (hm : c.mult = none)
    (h : Page.raw c.L.rpow (Page.weights c i) (Page.post c i j) (Page.options c i) <
      Page.raw c.L.rpow (Page.weights c i) (Page.post c i k) (Page.options c i)) :
    Page.score c.L.rpow (Page.weights c i) (Page.post c i j) (Page.options c i) c.offset <
      Page.score c.L.rpow (Page.weights c i) (Page.post c i k) (Page.options c i) c.offset := by
  have w : Page.weights c i = published := by
    simp only [Page.weights, hw, hr, Page.column, Option.map_none, Page.given]
  have u : Page.useMult (Page.options c i) = false := by
    simp only [Page.useMult, Page.options, hm, Page.given]; decide +kernel
  have p : Page.positiveSum published (Page.options c i) = 72/5 := by
    simp only [Page.positiveSum, u, Bool.false_eq_true, ite_false]; decide +kernel
  have n : Page.negativeSum published (Page.options c i) = 7506/5 := by
    simp only [Page.negativeSum, u, Bool.false_eq_true, ite_false]; decide +kernel
  refine score_order c i j k (by rw [ho]; decide +kernel) ?_ ?_ h
  · rw [w, p]; decide +kernel
  · rw [w, p, n]; decide +kernel

/-! ## Texts the parser refuses

These are controls, not results. Each is valid Python that the evaluator has no meaning for, or a program
whose names it could resolve wrongly. -/

example : parseModule "x = {1, 2}\n" = none := by decide +kernel
example : parseModule "x = f\"{y}\"\n" = none := by decide +kernel
example : parseModule "while True:\n    pass\n" = none := by decide +kernel
example : parseModule "try:\n    x = 1\nexcept ValueError:\n    x = 2\n" = none := by decide +kernel
example : parseModule "def f(x):\n    global y\n    y = x\n    return y\n" = none := by decide +kernel
example : parseModule "x = 1\nx = 2\n" = none := by decide +kernel
example : parseModule "def f(x):\n    return 1 < x < 3\n" = none := by decide +kernel
example : parseModule "def f(*xs):\n    return xs\n" = none := by decide +kernel
example : parseModule "def f(x):\n  return x\n return x\n" = none := by decide +kernel
/-- The parser is not simply refusing everything. -/
example : (parseModule "def f(x):\n    return x + 1\n").isSome = true := by decide +kernel

end PythonBridge
