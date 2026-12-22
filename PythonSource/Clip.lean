import PythonSource.Arrays
import PythonSource.Text
import MediaModels

/-! `clip`: running average, activation, layer norm and similarity logits, from their own text. -/
namespace PythonBridge.Clip
attribute [local congr] bind_first
set_option linter.unusedSimpArgs false
variable (L : Lib) (n : Nat)

/-- Row `i` of a matrix with `d` columns. -/
def rowOf (d : Nat) (f : Nat → Nat → Rat) (i : Nat) : List Rat := (List.range d).map (f i)

theorem sum_q (d : Nat) (f : Nat → Rat) : E.sum d (fun j => .q (f j)) = .q ((List.range d).map f).sum := by
  unfold E.sum
  induction List.range d with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, add_q, List.map_cons, List.sum_cons]
theorem vec_q (g : List Rat → Rat) (d : Nat) (f : Nat → Rat) : vecE g d (fun j => .q (f j)) = .q (g ((List.range d).map f)) := by
  unfold vecE
  rw [show (List.range d).map (fun j => E.q (f j)) = ((List.range d).map f).map .q by rw [List.map_map]; rfl, rats_q]
theorem mean_q (d : Nat) (hd : 0 < d) (f : Nat → Rat) :
    meanE d (fun j => .q (f j)) = .q (MediaModels.average ((List.range d).map f)) := by
  have : (d : Rat) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [meanE, sum_q, div_q, this, ite_false, MediaModels.average, List.length_map, List.length_range]

def avgCtx (L : Lib) : Ctx := { mod := Src.clipGetAvg.toList, lib := L }
theorem d_avg : fnOf (avgCtx L) "get_avg" = some (reduced% ((fnOf (avgCtx default) "get_avg").getD default)) := rfl
/-- `get_avg`. -/
theorem get_avg (a x : Rat) (k : Nat) :
    apply (avgCtx L) (n+20) (.glob "get_avg") [.e (.q a), .e (.q x), .e (.q (k : Rat))] [] =
    .ok (.e (.q (MediaModels.getAvg a x k))) := by
  have h : ((k : Rat) + ((1 : Nat) : Rat) = 0) ↔ False := by
    rw [← Rat.natCast_add]; exact iff_false_intro (by exact_mod_cast Nat.succ_ne_zero k)
  rw [apply_def _ _ (d_avg L)]
  py_run [h]
  rfl

def modCtx (L : Lib) : Ctx := { mod := Src.clipModules.toList, lib := L }
theorem m_gelu : methodOf (modCtx L) "GeLU" "forward" = some (reduced% (methodIn (modCtx default) "GeLU" "forward")) := rfl
theorem m_norm : methodOf (modCtx L) "LayerNorm" "forward" =
    some (reduced% (methodIn (modCtx default) "LayerNorm" "forward")) := rfl
theorem g_math : look (modCtx L) n "math" none = .ok (.lib ["math"]) := look_val _ _ rfl
theorem g_torch : look (modCtx L) n "torch" none = .ok (.lib ["torch"]) := look_val _ _ rfl
theorem pow_three (x : Rat) : E.pow L (.q x) (.q ((3 : Nat) : Rat)) = .q (x ^ 3) := by
  simp [E.pow, E.num, E.powR, Rat.den_natCast, Rat.num_natCast]

/-- `GeLU.forward` on an array of finite numbers of any shape, elementwise. -/
theorem gelu (s : List Nat) (f : List Nat → Rat) (hp : 0 < L.pi) :
    apply (modCtx L) (n+40) (.bound (.obj "GeLU" []) "forward") [.arr s fun i => .q (f i)] [] =
    .ok (.arr s fun i => .q (MediaModels.gelu L.tanh (L.sqrt (2 / L.pi)) (f i))) := by
  have h : (modCtx L).lib.pi ≠ 0 := by show L.pi ≠ 0; grind
  have h2 : (0 : Rat) ≤ ((2 : Nat) : Rat) / (modCtx L).lib.pi :=
    MediaModels.div_nonneg (by decide +kernel) (Rat.le_of_lt hp)
  rw [apply_method _ _ (m_gelu L)]
  py_run [g_math, g_torch, a_pi, h, pow_three, h2, decide_true]
  refine congrArg Except.ok (arr_ext fun ix _ => congrArg E.q ?_)
  unfold MediaModels.gelu
  rw [show ((10 ^ 1 : Nat) : Rat) = 10 from rfl, show ((10 ^ 6 : Nat) : Rat) = 1000000 from rfl,
    show f ix ^ 3 = f ix * f ix * f ix by grind]
  rfl

theorem last_two : isLast 2 (.e (.q (((2 : Nat) : Rat) - ((1 : Nat) : Rat)))) = true := by decide +kernel
theorem method_mean (B K : Nat) (f) (C : Ctx) : method C (mat B K f) "mean"
    [.e (.q (((2 : Nat) : Rat) - ((1 : Nat) : Rat)))] [("keepdim", .e (.b true))] = .ok (col1 B fun i => meanE K (f i)) := by
  show (if isLast 2 _ = true then reduceLast meanE (mat B K f) else stuck) = _
  rw [last_two]; exact reduce_mat B K meanE f (mean_congr K)
theorem method_std (B K : Nat) (f) (C : Ctx) : method C (mat B K f) "std"
    [.e (.q (((2 : Nat) : Rat) - ((1 : Nat) : Rat)))] [("keepdim", .e (.b true))] =
    .ok (col1 B fun i => vecE C.lib.std K (f i)) := by
  show (if isLast 2 _ = true then reduceLast (vecE C.lib.std) (mat B K f) else stuck) = _
  rw [last_two]; exact reduce_mat B K _ f (vec_congr _ K)
theorem method_norm (B K : Nat) (f) (C : Ctx) : method C (mat B K f) "norm" []
    [("dim", .e (.q (-((1 : Nat) : Rat)))), ("keepdim", .e (.b true))] =
    .ok (col1 B fun i => vecE C.lib.norm K (f i)) := reduce_mat B K _ f (vec_congr _ K)
theorem method_dim (B K : Nat) (f) (C : Ctx) : method C (mat B K f) "dim" [] [] = .ok (.e (.q ((2 : Nat) : Rat))) := rfl
@[py] theorem attr_mat (B K : Nat) (f) (C : Ctx) (m) : attrV C (mat B K f) m = if methods.contains m then .ok (.bound (mat B K f) m) else stuck := rfl

theorem get_row (d : Nat) (f : Nat → Nat → Rat) (i j : Nat) (h : j < d) (g : Rat → Rat) :
    ((rowOf d f i).map g).getD j 0 = g (f i j) := by
  simp [rowOf, h]

/-- `LayerNorm.forward` on a matrix. The spread comes from `x.std`, and `a_2`, `b_2` are the learned
scale and shift. -/
theorem layer_norm (rows d : Nat) (f : Nat → Nat → Rat) (a b : Nat → Rat) (eps : Rat) (he : 0 < eps)
    (hs : ∀ x, 0 ≤ L.std x) :
    apply (modCtx L) (n+40) (.bound (.obj "LayerNorm" [("eps", .e (.q eps)), ("b_2", line d fun j => .q (b j)),
      ("a_2", line d fun j => .q (a j))]) "forward") [mat rows d fun i j => .q (f i j)] [] =
    .ok (mat rows d fun i j => .q (a j *
      (MediaModels.layerNorm (L.std (rowOf d f i)) eps (rowOf d f i)).getD j 0 + b j)) := by
  have ao (k fs f) : attrV (modCtx L) (.obj k fs) f = match get f fs with
    | some v => .ok v
    | .none => if (methodOf (modCtx L) k f).isSome || k == "IsotonicRegression" && methods.contains f then
        .ok (.bound (.obj k fs) f) else stuck := rfl
  rw [apply_method _ _ (m_norm L)]
  py_run [method_dim, method_mean, method_std, ao, show methods.contains "dim" = true from rfl,
    show methods.contains "mean" = true from rfl, show methods.contains "std" = true from rfl, col1_par, lm, ml]
  refine congrArg Except.ok (mat_ext fun i j hi hj => ?_)
  have hd : 0 < d := by omega
  have hne : L.std (rowOf d f i) + eps ≠ 0 := by have := hs (rowOf d f i); grind
  simp only [M2, M1, Par.m, Par.map2, Par.of, Par.col, vec_q, mean_q d hd, sub_q, mul_q, add_q, div_q]
  rw [show (List.range d).map (f i) = rowOf d f i from rfl, show (modCtx L).lib.std (rowOf d f i) = L.std (rowOf d f i) from rfl]
  simp only [hne, ite_false, MediaModels.layerNorm, get_row d f i j hj, add_q, Rat.div_def, Rat.mul_assoc]

def logitCtx (L : Lib) : Ctx := { mod := Src.clipLogits.toList, lib := L }
theorem d_logits : fnOf (logitCtx L) "create_logits" =
    some (reduced% ((fnOf (logitCtx default) "create_logits").getD default)) := rfl

theorem dot_range (d : List Nat) (f g : Nat → Rat) : MediaModels.dot (d.map f) (d.map g) = (d.map fun k => f k * g k).sum := by
  induction d with
  | nil => rfl
  | cons a d ih => simp only [List.map_cons, MediaModels.dot, ih, List.sum_cons]
theorem sum_scale (c : Rat) (d : List Nat) (f : Nat → Rat) : (d.map fun k => c * f k).sum = c * (d.map f).sum := by
  induction d with
  | nil => simp
  | cons a d ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- Cosine similarity of row `i` of `f` and row `j` of `g`, times the scale. -/
def logit (L : Lib) (c : Rat) (d : Nat) (f g : Nat → Nat → Rat) (i j : Nat) : Rat :=
  c * MediaModels.dot (MediaModels.normalize (L.norm (rowOf d f i)) (rowOf d f i))
    (MediaModels.normalize (L.norm (rowOf d g j)) (rowOf d g j))

/-- `create_logits`: both outputs, for embeddings with nonzero norms. -/
theorem create_logits (d r s : Nat) (f g : Nat → Nat → Rat) (c : Rat)
    (hf : ∀ i, i < r → L.norm (rowOf d f i) ≠ 0) (hg : ∀ j, j < s → L.norm (rowOf d g j) ≠ 0) :
    apply (logitCtx L) (n+40) (.glob "create_logits") [mat r d fun i j => .q (f i j), mat s d fun i j => .q (g i j),
      .e (.q c)] [] =
    .ok (.tup [mat r s fun i j => .q (logit L c d f g i j), mat s r fun j i => .q (logit L c d f g i j)]) := by
  have unit (r) (f : Nat → Nat → Rat) (hf : ∀ i, i < r → L.norm (rowOf d f i) ≠ 0) :
      mat r d (M2 E.div (fun i j => .q (f i j)) (Par.col fun i => vecE (logitCtx L).lib.norm d fun j => .q (f i j)).m) =
      mat r d fun i j => .q (f i j / L.norm (rowOf d f i)) := mat_ext fun i j hi _ => by
    simp only [M2, Par.m, Par.col, vec_q, div_q]
    rw [show (logitCtx L).lib.norm ((List.range d).map (f i)) = L.norm (rowOf d f i) from rfl]
    simp only [hf i hi, ite_false]
  rw [apply_def _ _ (d_logits L)]
  py_run [method_norm, show methods.contains "norm" = true from rfl, show methods.contains "t" = true from rfl,
    col1_par, unit r f hf, unit s g hg, transpose, matmul_mat, cst, M2, sum_q]
  have e : (fun i j => E.q ((List.range d).map fun k => c * (f i k / L.norm (rowOf d f i)) *
      (g j k / L.norm (rowOf d g j))).sum) = fun i j => .q (logit L c d f g i j) := by
    funext i j
    simp only [logit, MediaModels.normalize, rowOf, List.map_map, Function.comp_def, dot_range, ← sum_scale]
    congr 3; funext k; grind
  have e' : (fun i j => E.q ((List.range d).map fun k => c * (f j k / L.norm (rowOf d f j)) *
      (g i k / L.norm (rowOf d g i))).sum) = fun j i => .q (logit L c d f g i j) := by
    funext i j; exact congrFun (congrFun e j) i
  rw [e, e']
end PythonBridge.Clip
