import PythonSource.Rules

/-! Equations for arrays: elementwise operations, broadcasting and subscripts. -/
namespace PythonBridge

theorem arr_ext {s : List Nat} {f g : List Nat → E} (h : ∀ ix, inside s ix = true → f ix = g ix) :
    Val.arr s f = .arr s g := by
  unfold Val.arr; congr 1; funext ix
  cases k : inside s ix
  · rfl
  · simp only [ite_true]; exact h ix k

theorem proj_self : (s ix : List Nat) → inside s ix = true → proj s ix = ix
  | s, ix, h => by
    have len : (s ix : List Nat) → inside s ix = true → ix.length = s.length := by
      intro s; induction s with
      | nil => intro ix h; cases ix <;> simp_all [inside]
      | cons d s ih =>
        intro ix h; cases ix with
        | nil => simp [inside] at h
        | cons i ix => simp only [inside, Bool.and_eq_true] at h; simp [ih ix h.2]
    have go : (s ix : List Nat) → inside s ix = true → List.zipWith (fun d i => if d = 1 then 0 else i) s ix = ix := by
      intro s; induction s with
      | nil => intro ix h; cases ix <;> simp_all [inside]
      | cons d s ih =>
        intro ix h; cases ix with
        | nil => simp [inside] at h
        | cons i ix =>
          simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [List.zipWith_cons_cons, ih ix h.2, List.cons.injEq, and_true]
          split <;> omega
    unfold proj
    rw [len s ix h, Nat.sub_self, List.drop_zero]; exact go s ix h
theorem broadcast_self (s : List Nat) : broadcast s s = some s := by
  have go : bdims s s = some s := by
    induction s with
    | nil => rfl
    | cons d s ih => simp [bdims, ih]
  simp only [broadcast, padTo, Nat.sub_self, List.replicate_zero, List.nil_append, go]

variable (C : Ctx) (n : Nat)
@[py] theorem arr_e (h) (a : E) (s f) : lift2 h (.e a) (.arr s f) = .ok (.arr s fun ix => h a (f ix)) := by
  show Except.ok _ = _; congr 1; exact arr_ext fun ix k => by simp only [k, ite_true]
@[py] theorem arr_e' (h) (a : E) (s f) : lift2 h (.arr s f) (.e a) = .ok (.arr s fun ix => h (f ix) a) := by
  show Except.ok _ = _; congr 1; exact arr_ext fun ix k => by simp only [k, ite_true]
@[py] theorem arr_1 (h s f) : lift1 h (.arr s f) = .ok (.arr s fun ix => h (f ix)) := by
  show Except.ok _ = _; congr 1; exact arr_ext fun ix k => by simp only [k, ite_true]
@[py] theorem arr_same (h) (s f g) : lift2 h (.arr s f) (.arr s g) = .ok (.arr s fun ix => h (f ix) (g ix)) := by
  simp only [Val.arr, lift2, broadcast_self]; congr 1
  exact arr_ext fun ix k => by simp only [proj_self s ix k, k, ite_true]
@[py] theorem look_arr (x s f) : look C n x (some (.arr s f)) = .ok (.arr s f) := rfl
@[py] theorem st_arr (s f) : storable (.arr s f) = true := rfl
@[py] theorem isNone_arr (s f) : isNone (.arr s f) = false := rfl
@[py] theorem apply_arr (s f m pos kw) :
    apply C (n+1) (.bound (.arr s f) m) pos kw = method C (.arr s f) m pos kw := rfl
macro "arr_method" n:ident x:str : command =>
  `(@[py] theorem $n (s f) : attrV C (.arr s f) $x = .ok (.bound (.arr s f) $x) := rfl)
arr_method r_astype "astype"
arr_method r_clip "clip"
arr_method r_t "t"
arr_method r_dim "dim"
arr_method r_norm "norm"
arr_method r_mean "mean"
arr_method r_std "std"

/-! ## Matrices with `B` rows, and columns with one number for each row -/

def col1 (B : Nat) (f : Nat → E) : Val := .arr [B, 1] fun ix => f (ix.getD 0 0)
def mat (B K : Nat) (f : Nat → Nat → E) : Val := .arr [B, K] fun ix => f (ix.getD 0 0) (ix.getD 1 0)
/-- One number for each row, as a one-dimensional array. -/
def line (B : Nat) (f : Nat → E) : Val := .arr [B] fun ix => f (ix.getD 0 0)
def cube (B K A : Nat) (f : Nat → Nat → Nat → E) : Val :=
  .arr [B, K, A] fun ix => f (ix.getD 0 0) (ix.getD 1 0) (ix.getD 2 0)

theorem in_two {B K : Nat} {P : List Nat → Prop} (h : ∀ i j, i < B → j < K → P [i, j]) :
    ∀ ix, inside [B, K] ix = true → P ix
  | [i, j], k => by simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at k; exact h i j k.1 k.2.1
  | [], k => by simp [inside] at k
  | [_], k => by simp [inside] at k
  | _ :: _ :: _ :: _, k => by simp [inside] at k
theorem mat_ext {B K : Nat} {f g : Nat → Nat → E} (h : ∀ i j, i < B → j < K → f i j = g i j) :
    mat B K f = mat B K g := arr_ext (in_two h)

/-- A value with one number for each row: a scalar, or a column. -/
structure Par where
  wide : Bool
  f : Nat → E
  const : wide = false → ∀ i, f i = f 0
namespace Par
def of (x : E) : Par := ⟨false, fun _ => x, fun _ _ => rfl⟩
def col (f : Nat → E) : Par := ⟨true, f, nofun⟩
def map1 (h : E → E) (p : Par) : Par := ⟨p.wide, fun i => h (p.f i), fun w i => by rw [p.const w i]⟩
def map2 (h : E → E → E) (p q : Par) : Par := ⟨p.wide || q.wide, fun i => h (p.f i) (q.f i), fun w i => by
  have ⟨a, b⟩ := Bool.or_eq_false_iff.mp w; rw [p.const a i, q.const b i]⟩
def map3 (h : E → E → E → E) (p q r : Par) : Par :=
  ⟨p.wide || q.wide || r.wide, fun i => h (p.f i) (q.f i) (r.f i), fun w i => by
    have ⟨a, c⟩ := Bool.or_eq_false_iff.mp w; have ⟨a, b⟩ := Bool.or_eq_false_iff.mp a
    rw [p.const a i, q.const b i, r.const c i]⟩
end Par
def par (B : Nat) (p : Par) : Val := if p.wide then col1 B p.f else .e (p.f 0)
def M1 (h : E → E) (f : Nat → Nat → E) : Nat → Nat → E := fun i j => h (f i j)
def M2 (h : E → E → E) (f g : Nat → Nat → E) : Nat → Nat → E := fun i j => h (f i j) (g i j)
def M3 (h : E → E → E → E) (f g k : Nat → Nat → E) : Nat → Nat → E := fun i j => h (f i j) (g i j) (k i j)
/-- The same number in every column. -/
def Par.m (p : Par) : Nat → Nat → E := fun i _ => p.f i
def cst (x : E) : Nat → Nat → E := fun _ _ => x

section
variable (B K : Nat)
theorem bc_cm : broadcast [B, 1] [B, K] = some [B, K] := by
  show bdims [B, 1] [B, K] = _; simp only [bdims, ite_true]; by_cases h : 1 = K <;> simp [h]
theorem bc_mc : broadcast [B, K] [B, 1] = some [B, K] := by
  show bdims [B, K] [B, 1] = _; simp only [bdims, ite_true]; by_cases h : K = 1 <;> simp [h]
theorem bc_nil (s : List Nat) : broadcast [] s = some s := by
  have go : bdims (List.replicate s.length 1) s = some s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      simp only [List.length_cons, List.replicate_succ, bdims, ih]; by_cases h : 1 = b <;> simp [h]
  simpa [broadcast, padTo] using go
theorem bc_nil' (s : List Nat) : broadcast s [] = some s := by
  have go : bdims s (List.replicate s.length 1) = some s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      simp only [List.length_cons, List.replicate_succ, bdims, ih]; by_cases h : b = 1 <;> simp [h]
  simpa [broadcast, padTo] using go
theorem bc_lm : broadcast [K] [B, K] = some [B, K] := by
  show bdims [1, K] [B, K] = _; simp only [bdims, ite_true]; by_cases h : 1 = B <;> simp [h]
theorem bc_ml : broadcast [B, K] [K] = some [B, K] := by
  show bdims [B, K] [1, K] = _; simp only [bdims, ite_true]; by_cases h : B = 1 <;> simp [h]

variable {B K : Nat} {i j : Nat}
theorem pick_row (h : i < B) : (if B = 1 then 0 else i) = i := by split <;> omega
theorem pr_m (hi : i < B) (hj : j < K) : proj [B, K] [i, j] = [i, j] := by
  show [if B = 1 then 0 else i, if K = 1 then 0 else j] = _; rw [pick_row hi, pick_row hj]
theorem pr_c (hi : i < B) : proj [B, 1] [i, j] = [i, 0] := by
  show [if B = 1 then 0 else i, 0] = _; rw [pick_row hi]
theorem pr_l (hj : j < K) : proj [K] [i, j] = [j] := by
  show [if K = 1 then 0 else j] = _; rw [pick_row hj]
theorem pr_n (ix) : proj [] ix = [] := rfl
theorem in_m (hi : i < B) (hj : j < K) : inside [B, K] [i, j] = true := by simp [inside, hi, hj]
theorem in_l (hj : j < K) : inside [K] [j] = true := by simp [inside, hj]
theorem in_n : inside [] [] = true := rfl
end

/-- Settle one combination of shapes. -/
macro "shapes" : tactic => `(tactic|
  (simp only [par, col1, mat, line, Val.arr, lift2, where3, where3.arr, bc_cm, bc_mc, bc_nil, bc_nil', bc_lm, bc_ml,
    broadcast_self, ite_true, ite_false, Bool.false_eq_true, ok_bind, pure_ok, Bool.or_true, Bool.true_or,
    Bool.or_false, Par.map2, Par.map3, Par.of, *]
   refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
   simp only [pr_c hi, pr_l hj, pr_m hi hj, pr_n, in_m hi hj, in_m hi Nat.zero_lt_one, in_l hj, in_n, ite_true,
     M2, M3, Par.m, cst, List.getD_cons_zero, List.getD_cons_succ, *]))

variable (B K : Nat) (h : E → E → E)
@[py] theorem mm (f g) : lift2 h (mat B K f) (mat B K g) = .ok (mat B K (M2 h f g)) := arr_same ..
@[py] theorem em (a g) : lift2 h (.e a) (mat B K g) = .ok (mat B K (M2 h (cst a) g)) := arr_e ..
@[py] theorem me (f a) : lift2 h (mat B K f) (.e a) = .ok (mat B K (M2 h f (cst a))) := arr_e' ..
@[py] theorem m1 (h f) : lift1 h (mat B K f) = .ok (mat B K (M1 h f)) := arr_1 ..
@[py] theorem p1 (h p) : lift1 h (par B p) = .ok (par B (p.map1 h)) := by
  cases w : p.wide <;> simp only [par, Par.map1, w, ite_true, ite_false, Bool.false_eq_true]
  · rfl
  · exact arr_1 ..
@[py] theorem pe (p a) : lift2 h (par B p) (.e a) = .ok (par B (p.map2 h (.of a))) := by
  cases w : p.wide <;> simp only [par, Par.map2, Par.of, w, Bool.or_false, ite_true, ite_false, Bool.false_eq_true]
  · rfl
  · exact arr_e' ..
@[py] theorem ep (a p) : lift2 h (.e a) (par B p) = .ok (par B ((Par.of a).map2 h p)) := by
  cases w : p.wide <;> simp only [par, Par.map2, Par.of, w, Bool.or_false, Bool.false_or, ite_true, ite_false, Bool.false_eq_true]
  · rfl
  · exact arr_e ..
@[py] theorem pp (p q) : lift2 h (par B p) (par B q) = .ok (par B (p.map2 h q)) := by
  cases w : p.wide <;> cases v : q.wide <;>
    simp only [par, Par.map2, w, v, Bool.or_false, Bool.or_true, ite_true, ite_false, Bool.false_eq_true]
  · rfl
  · exact (arr_e ..).trans (by simp only [p.const w]; rfl)
  · exact (arr_e' ..).trans (by simp only [q.const v]; rfl)
  · exact arr_same ..
theorem cm (f g) : lift2 h (col1 B f) (mat B K g) = .ok (mat B K (M2 h (fun i _ => f i) g)) := by
  shapes
theorem mc (f g) : lift2 h (mat B K f) (col1 B g) = .ok (mat B K (M2 h f (fun i _ => g i))) := by
  shapes
@[py] theorem pm (p g) : lift2 h (par B p) (mat B K g) = .ok (mat B K (M2 h p.m g)) := by
  cases w : p.wide <;> simp only [par, w, ite_true, ite_false, Bool.false_eq_true]
  · refine (em ..).trans ?_; congr 2; funext i j; simp only [M2, cst, Par.m, p.const w i]
  · exact cm ..
@[py] theorem mp (f p) : lift2 h (mat B K f) (par B p) = .ok (mat B K (M2 h f p.m)) := by
  cases w : p.wide <;> simp only [par, w, ite_true, ite_false, Bool.false_eq_true]
  · refine (me ..).trans ?_; congr 2; funext i j; simp only [M2, cst, Par.m, p.const w i]
  · exact mc ..
theorem lm (f g) : lift2 h (line K f) (mat B K g) = .ok (mat B K (M2 h (fun _ j => f j) g)) := by
  shapes
theorem ml (f g) : lift2 h (mat B K f) (line K g) = .ok (mat B K (M2 h f (fun _ j => g j))) := by
  shapes

/-! ## Selection -/

section
variable (a b : E) (p q r : Par) (f g k : Nat → Nat → E)
@[py] theorem w_ppp : where3 (par B p) (par B q) (par B r) = .ok (par B (.map3 E.sel p q r)) := by
  cases u : p.wide <;> cases v : q.wide <;> cases w : r.wide
  · simp only [par, Par.map3, u, v, w, Bool.or_false, ite_false, Bool.false_eq_true]; rfl
  all_goals
    have hp := p.const; have hq := q.const; have hr := r.const
    simp only [u, v, w, true_implies, false_implies, Bool.true_eq_false] at hp hq hr
    shapes
@[py] theorem w_ppm : where3 (par B p) (par B q) (mat B K k) = .ok (mat B K (M3 E.sel p.m q.m k)) := by
  cases hp : p.wide <;> cases hq : q.wide
  all_goals
    have kp := p.const
    have kq := q.const
    simp only [hp, hq, true_implies, false_implies, Bool.true_eq_false] at kp kq
    shapes
@[py] theorem w_pmp : where3 (par B p) (mat B K g) (par B r) = .ok (mat B K (M3 E.sel p.m g r.m)) := by
  cases hp : p.wide <;> cases hr : r.wide
  all_goals
    have kp := p.const
    have kr := r.const
    simp only [hp, hr, true_implies, false_implies, Bool.true_eq_false] at kp kr
    shapes
@[py] theorem w_pmm : where3 (par B p) (mat B K g) (mat B K k) = .ok (mat B K (M3 E.sel p.m g k)) := by
  cases hp : p.wide
  all_goals
    have kp := p.const
    simp only [hp, true_implies, false_implies, Bool.true_eq_false] at kp
    shapes
@[py] theorem w_mpp : where3 (mat B K f) (par B q) (par B r) = .ok (mat B K (M3 E.sel f q.m r.m)) := by
  cases hq : q.wide <;> cases hr : r.wide
  all_goals
    have kq := q.const
    have kr := r.const
    simp only [hq, hr, true_implies, false_implies, Bool.true_eq_false] at kq kr
    shapes
@[py] theorem w_mpm : where3 (mat B K f) (par B q) (mat B K k) = .ok (mat B K (M3 E.sel f q.m k)) := by
  cases hq : q.wide
  all_goals
    have kq := q.const
    simp only [hq, true_implies, false_implies, Bool.true_eq_false] at kq
    shapes
@[py] theorem w_mmp : where3 (mat B K f) (mat B K g) (par B r) = .ok (mat B K (M3 E.sel f g r.m)) := by
  cases hr : r.wide
  all_goals
    have kr := r.const
    simp only [hr, true_implies, false_implies, Bool.true_eq_false] at kr
    shapes
@[py] theorem w_mmm : where3 (mat B K f) (mat B K g) (mat B K k) = .ok (mat B K (M3 E.sel f g k)) := by
  shapes
@[py] theorem w_pep : where3 (par B p) (.e a) (par B r) = .ok (par B (.map3 E.sel p (Par.of a) r)) := w_ppp B p (.of a) r
@[py] theorem w_ppe : where3 (par B p) (par B q) (.e b) = .ok (par B (.map3 E.sel p q (Par.of b))) := w_ppp B p q (.of b)
@[py] theorem w_pee : where3 (par B p) (.e a) (.e b) = .ok (par B (.map3 E.sel p (Par.of a) (Par.of b))) := w_ppp B p (.of a) (.of b)
@[py] theorem w_pem : where3 (par B p) (.e a) (mat B K k) = .ok (mat B K (M3 E.sel p.m (Par.of a).m k)) := w_ppm B K p (.of a) k
@[py] theorem w_pme : where3 (par B p) (mat B K g) (.e b) = .ok (mat B K (M3 E.sel p.m g (Par.of b).m)) := w_pmp B K p (.of b) g
@[py] theorem w_mep : where3 (mat B K f) (.e a) (par B r) = .ok (mat B K (M3 E.sel f (Par.of a).m r.m)) := w_mpp B K (.of a) r f
@[py] theorem w_mpe : where3 (mat B K f) (par B q) (.e b) = .ok (mat B K (M3 E.sel f q.m (Par.of b).m)) := w_mpp B K q (.of b) f
@[py] theorem w_mee : where3 (mat B K f) (.e a) (.e b) = .ok (mat B K (M3 E.sel f (Par.of a).m (Par.of b).m)) := w_mpp B K (.of a) (.of b) f
@[py] theorem w_mem : where3 (mat B K f) (.e a) (mat B K k) = .ok (mat B K (M3 E.sel f (Par.of a).m k)) := w_mpm B K (.of a) f k
@[py] theorem w_mme : where3 (mat B K f) (mat B K g) (.e b) = .ok (mat B K (M3 E.sel f g (Par.of b).m)) := w_mmp B K (.of b) f g
end

/-! ## Subscripts and reductions -/

section
variable (B K A : Nat)
macro "opaque_value" v:ident as:ident* : command => do
  let nm (s : String) := Lean.mkIdent (.str .anonymous (s ++ "_" ++ v.getId.toString))
  `(@[py] theorem $(nm "look") $as* (C : Ctx) (n x) : look C n x (some ($v $as*)) = .ok ($v $as*) := rfl
    @[py] theorem $(nm "st") $as* : storable ($v $as*) = true := rfl
    @[py] theorem $(nm "notIter") $as* : notIter ($v $as*) = true := rfl
    @[py] theorem $(nm "isNone") $as* : isNone ($v $as*) = false := rfl
    @[py] theorem $(nm "astype") $as* (C : Ctx) : attrV C ($v $as*) "astype" = .ok (.bound ($v $as*) "astype") := rfl
    @[py] theorem $(nm "clip") $as* (C : Ctx) : attrV C ($v $as*) "clip" = .ok (.bound ($v $as*) "clip") := rfl
    @[py] theorem $(nm "apply") $as* (C : Ctx) (n m pos kw) :
      apply C (n+1) (.bound ($v $as*) m) pos kw = method C ($v $as*) m pos kw := rfl)
opaque_value mat B K f
opaque_value line B f
opaque_value col1 B f
opaque_value cube B K A f

@[py] theorem l1 (h) (f : Nat → E) : lift1 h (line B f) = .ok (line B fun i => h (f i)) := arr_1 ..
@[py] theorem c1 (h) (f : Nat → E) : lift1 h (col1 B f) = .ok (col1 B fun i => h (f i)) := arr_1 ..
theorem col1_par (f : Nat → E) : col1 B f = par B (.col f) := rfl
theorem e_par (x : E) : .e x = par B (.of x) := rfl
@[py] theorem look_par (C : Ctx) (n x p) : look C n x (some (par B p)) = .ok (par B p) := by
  unfold par; split <;> rfl
@[py] theorem notIter_par (p) : notIter (par B p) = true := by unfold par; split <;> rfl
@[py] theorem st_par (p) : storable (par B p) = true := by unfold par; split <;> rfl

theorem ix_nat (a : Nat) : Val.ix (.e (.q (a : Rat))) = some (.at a) := by simp only [Val.ix, nat?_cast, Option.map_some]
/-- `x[..., a]`. -/
theorem index_last (f) (a : Nat) (h : a < A) :
    index (cube B K A f) (.tup [.ell, .e (.q (a : Rat))]) = .ok (mat B K fun i j => f i j a) := by
  simp only [index, cube, Val.arr, indexT, List.mapM_cons, List.mapM_nil, ix_nat, show Val.ix .ell = some .ell from rfl, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some]
  show (match ixGo [.all, .all, .at a] [B, K, A] with | some ([], p) => _ | some (r, p) => _ | none => _) = _
  simp only [ixGo, h, ite_true, Option.map_some]
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
  simp [inside, hi, hj, h]
/-- `x[:, a, None]`. -/
theorem index_column (f) (a : Nat) (h : a < K) :
    index (mat B K f) (.tup [.all, .e (.q (a : Rat)), .none]) = .ok (col1 B fun i => f i a) := by
  simp only [index, mat, Val.arr, indexT, List.mapM_cons, List.mapM_nil, ix_nat, show Val.ix .all = some .all from rfl,
    show Val.ix .none = some .new from rfl, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  show (match ixGo [.all, .at a, .new] [B, K] with | some ([], p) => _ | some (r, p) => _ | none => _) = _
  simp only [ixGo, h, ite_true, Option.map_some]
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
  simp [inside, hi, h]
/-- `x[:, None]`. -/
@[py] theorem index_new (f) : index (line B f) (.tup [.all, .none]) = .ok (col1 B f) := by
  show Except.ok (Val.arr [B, 1] _) = _
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
  simp [inside, hi]

/-- `keepdim=True` reductions of a matrix. -/
theorem reduce_mat (h : (d : Nat) → (Nat → E) → E) (f : Nat → Nat → E)
    (hc : ∀ g g' : Nat → E, (∀ j, j < K → g j = g' j) → h K g = h K g') :
    reduceLast h (mat B K f) = .ok (col1 B fun i => h K (f i)) := by
  show Except.ok (Val.arr [B, 1] _) = _
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => hc _ _ fun k hk => ?_))
  show (if inside [B, K] [i, k] then f i k else .bad) = _
  rw [in_m hi hk]; rfl
theorem sum_congr (d : Nat) (g g' : Nat → E) (h : ∀ j, j < d → g j = g' j) : E.sum d g = E.sum d g' := by
  unfold E.sum
  have h : ∀ j ∈ List.range d, g j = g' j := fun j hj => h j (List.mem_range.mp hj)
  revert h
  induction List.range d with
  | nil => intro _; rfl
  | cons a l ih => intro h; simp only [List.foldr_cons, h a (by simp), ih fun j hj => h j (by simp [hj])]
theorem vec_congr (k) (d : Nat) (g g' : Nat → E) (h : ∀ j, j < d → g j = g' j) : vecE k d g = vecE k d g' := by
  unfold vecE; rw [List.map_congr_left fun j hj => h j (List.mem_range.mp hj)]
theorem mean_congr (d : Nat) (g g' : Nat → E) (h : ∀ j, j < d → g j = g' j) : meanE d g = meanE d g' := by
  unfold meanE; rw [sum_congr d g g' h]
theorem transpose (C : Ctx) (f) : method C (mat B K f) "t" [] [] = .ok (mat K B fun i j => f j i) := by
  show Except.ok (Val.arr [K, B] _) = _
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => ?_))
  show (if inside [B, K] [j, i] then f j i else .bad) = _
  rw [in_m hj hi]; rfl
theorem matmul_mat (f g) : matmul (mat B K f) (mat K A g) =
    .ok (mat B A fun i j => E.sum K fun k => E.mul (f i k) (g k j)) := by
  simp only [matmul, mat, Val.arr, ite_true]
  refine congrArg Except.ok (arr_ext (in_two fun i j hi hj => sum_congr _ _ _ fun k hk => ?_))
  show E.mul (if inside [B, K] [i, k] then f i k else .bad) (if inside [K, A] [k, j] then g k j else .bad) = _
  rw [in_m hi hk, in_m hk hj]; rfl
/-- `Concatenate(axis=1)` of columns, and of a matrix before them. -/
theorem concat_cols (B : Nat) : (cs : List (Nat → E)) → cs ≠ [] → ∃ h, concat (cs.map (col1 B)) = some (B, cs.length, h) ∧
    ∀ i j, i < B → j < cs.length → h i j = (cs.map (· i)).getD j .bad
  | [], h => absurd rfl h
  | [g], _ => ⟨_, rfl, fun i j hi hj => by
      cases show j = 0 by simp only [List.length_cons, List.length_nil] at hj; omega
      show (if inside [B, 1] [i, 0] then g i else .bad) = _
      rw [in_m hi Nat.zero_lt_one]; rfl⟩
  | g :: g' :: cs, _ => by
    obtain ⟨h, e, k⟩ := concat_cols B (g' :: cs) (by simp)
    have e' : concat (col1 B g :: (g' :: cs).map (col1 B)) = some (B, 1 + (g' :: cs).length,
        fun i j => if j < 1 then (if inside [B, 1] [i, j] then g i else .bad) else h i (j - 1)) := by
      simp only [List.map_cons] at e ⊢
      show (match concat (col1 B g' :: cs.map (col1 B)) with | some (m, k, g) => _ | none => _) = _
      rw [e]; simp only [ite_true]; rfl
    refine ⟨_, by rw [List.map_cons, e', Nat.add_comm]; rfl, fun i j hi hj => ?_⟩
    cases j with
    | zero => simp only [Nat.zero_lt_one, ite_true, in_m hi Nat.zero_lt_one]; rfl
    | succ j =>
      simp only [show ¬ j + 1 < 1 by omega, ite_false, Nat.add_sub_cancel]
      rw [k i j hi (by simpa using hj)]; rfl
theorem concat_mat (B d : Nat) (f) (cs : List (Nat → E)) (hc : cs ≠ []) : ∃ h,
    concat (mat B d f :: cs.map (col1 B)) = some (B, d + cs.length, h) ∧
    ∀ i j, i < B → j < d + cs.length → h i j = if j < d then f i j else (cs.map (· i)).getD (j - d) .bad := by
  obtain ⟨h, e, k⟩ := concat_cols B cs hc
  refine ⟨fun i j => if j < d then (if inside [B, d] [i, j] then f i j else .bad) else h i (j - d), ?_, fun i j hi hj => ?_⟩
  · cases cs with
    | nil => exact absurd rfl hc
    | cons g cs =>
      simp only [List.map_cons] at e ⊢
      show (match concat (col1 B g :: cs.map (col1 B)) with | some (m, k, g) => _ | none => _) = _
      rw [e]; simp only [ite_true]; rfl
  · by_cases hd : j < d
    · simp only [hd, ite_true, in_m hi hd]
    · simp only [hd, ite_false]; exact k i _ hi (by omega)
end
end PythonBridge
