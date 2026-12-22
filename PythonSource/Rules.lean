import PythonSource.Semantics

/-!
One equation for each step of the evaluator, so that proofs can run it on concrete syntax with
unknown inputs. Every equation is definitional, or a short calculation about one operator.
-/
namespace PythonBridge

variable (C : Ctx) (n : Nat) (env : Env)

@[py] theorem ok_bind (x : α) (f : α → M β) : (Except.ok x >>= f) = f x := rfl
@[py] theorem exc_bind (k : String) (f : α → M β) : ((exc k : M α) >>= f) = exc k := rfl
@[py] theorem stuck_bind (f : α → M β) : ((stuck : M α) >>= f) = stuck := rfl
@[py] theorem err_bind (k : Err) (f : α → M β) : ((Except.error k : M α) >>= f) = .error k := rfl
@[py] theorem pure_ok (x : α) : (pure x : M α) = .ok x := rfl
@[py] theorem ok_map (x : α) (f : α → β) : (Except.ok x : M α).map f = .ok (f x) := rfl

@[py] theorem toList_nil : Py.toList .nil = [] := rfl
@[py] theorem toList_cons (a b) : Py.toList (.cons a b) = a :: b.toList := rfl

@[py] theorem get_nil (x : String) : get x ([] : List (String × α)) = none := rfl
@[py] theorem get_hit (x : String) (v : α) (r) : get x ((x, v) :: r) = some v := by simp [get]
@[py] theorem get_if (x y : String) (v : α) (r) :
    get x ((y, v) :: r) = if y = x then some v else get x r := rfl

/-- Run the evaluator on concrete syntax, with extra equations. -/
macro "py_run" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [py, String.reduceEq, String.reduceBEq, reduceIte, $ls,*])

/-! ## Expressions -/

@[py] theorem eval_int (k) : eval C (n+1) env (.int k) = .ok (.e (.q (k : Rat))) := rfl
@[py] theorem eval_flt (m x) :
    eval C (n+1) env (.flt m x) = .ok (.e (.q ((m : Rat) / ((10 ^ x : Nat) : Rat)))) := rfl
@[py] theorem eval_str (s) : eval C (n+1) env (.str s) = .ok (.str s) := rfl
@[py] theorem eval_none : eval C (n+1) env .none = .ok .none := rfl
@[py] theorem eval_bool (b) : eval C (n+1) env (.bool b) = .ok (.e (.b b)) := rfl
@[py] theorem eval_ell : eval C (n+1) env .ell = .ok .ell := rfl
@[py] theorem eval_all : eval C (n+1) env (.slice .nil .nil .nil) = .ok .all := rfl

/-- A variable, once its binding is known. -/
def look (C : Ctx) (n : Nat) (x : String) : Option Val → M Val
  | some v => if v matches .unbound then stuck else .ok v
  | .none => match globalOf C x with
    | some (.val v) => .ok v
    | some (.code e) => eval C n [] e
    | .none => stuck
@[py] theorem eval_name (x) : eval C (n+1) env (.name x) = look C n x (get x env) := rfl
@[py] theorem look_e (x v) : look C n x (some (.e v)) = .ok (.e v) := rfl
@[py] theorem look_none (x) : look C n x (some .none) = .ok .none := rfl
@[py] theorem look_str (x v) : look C n x (some (.str v)) = .ok (.str v) := rfl
@[py] theorem look_tens (x s f) : look C n x (some (.tens s f)) = .ok (.tens s f) := rfl
@[py] theorem look_vec (x v) : look C n x (some (.vec v)) = .ok (.vec v) := rfl
@[py] theorem look_grid (x v) : look C n x (some (.grid v)) = .ok (.grid v) := rfl
@[py] theorem look_list (x v) : look C n x (some (.list v)) = .ok (.list v) := rfl
@[py] theorem look_tup (x v) : look C n x (some (.tup v)) = .ok (.tup v) := rfl
@[py] theorem look_dict (x v) : look C n x (some (.dict v)) = .ok (.dict v) := rfl
@[py] theorem look_frame (x c r) : look C n x (some (.frame c r)) = .ok (.frame c r) := rfl
@[py] theorem look_obj (x c r) : look C n x (some (.obj c r)) = .ok (.obj c r) := rfl
@[py] theorem look_fn (x p b e) : look C n x (some (.fn p b e)) = .ok (.fn p b e) := rfl
@[py] theorem look_lib (x p) : look C n x (some (.lib p)) = .ok (.lib p) := rfl
theorem look_val {x v} (h : globalOf C x = some (.val v)) : look C n x none = .ok v := by simp [look, h]
theorem look_code {x e} (h : globalOf C x = some (.code e)) : look C n x none = eval C n [] e := by
  simp [look, h]

@[py] theorem eval_un (op a) : eval C (n+1) env (.un op a) = (eval C n env a >>= unV op) := rfl
@[py] theorem eval_bin (op a b) : eval C (n+1) env (.bin op a b) =
    (eval C n env a >>= fun x => eval C n env b >>= fun y => binV C.lib op x y) := rfl
@[py] theorem eval_cmp (op a b) : eval C (n+1) env (.cmp op a b) =
    (eval C n env a >>= fun x => eval C n env b >>= fun y => cmpV op x y) := rfl
@[py] theorem eval_ite (c a b) : eval C (n+1) env (.ite c a b) =
    (eval C n env c >>= fun v => truth v >>= fun t => if t then eval C n env a else eval C n env b) := rfl
@[py] theorem eval_attr (a f) : eval C (n+1) env (.attr a f) =
    (eval C n env a >>= fun x => attrV C x f) := rfl
@[py] theorem eval_sub (a i) : eval C (n+1) env (.sub a i) =
    (eval C n env a >>= fun x => eval C n env i >>= fun i => index x i) := rfl
@[py] theorem eval_tup (es) : eval C (n+1) env (.tup es) =
    (evals C n env es >>= fun vs => noIter vs >>= fun vs => .ok (.tup vs)) := rfl
@[py] theorem eval_lst (es) : eval C (n+1) env (.lst es) =
    (evals C n env es >>= fun vs => noIter vs >>= fun vs => .ok (.list vs)) := rfl
@[py] theorem eval_lam (ps b) : eval C (n+1) env (.lam ps b) = .ok (.fn ps (.cons (.ret b) .nil) env) := rfl
@[py] theorem eval_comp (elt x it) : eval C (n+1) env (.comp elt (.name x) it) =
    (eval C n env it >>= fun v => items v >>= fun xs =>
      xs.mapM (fun v => eval C n ((x, v) :: env) elt) >>= fun vs => noIter vs >>= fun vs => .ok (.list vs)) := rfl
@[py] theorem eval_call (f args) : eval C (n+1) env (.call f args) =
    (eval C n env f >>= fun f => evalArgs C n env args >>= fun a => apply C n f a.1 a.2) := rfl

@[py] theorem evals_nil : evals C (n+1) env .nil = .ok [] := rfl
@[py] theorem evals_cons (e es) : evals C (n+1) env (.cons e es) =
    (eval C n env e >>= fun v => evals C n env es >>= fun vs => .ok (v :: vs)) := rfl

@[py] theorem args_nil : evalArgs C (n+1) env .nil = .ok ([], []) := rfl
@[py] theorem args_kw (x e es) : evalArgs C (n+1) env (.cons (.kwarg x e) es) =
    (eval C n env e >>= fun v => evalArgs C n env es >>= fun a =>
      if a.1.isEmpty && (get x a.2).isNone then .ok ([], (x, v) :: a.2) else stuck) := rfl
theorem args_pos (e es) (h : ∀ x v, e ≠ .kwarg x v) : evalArgs C (n+1) env (.cons e es) =
    (eval C n env e >>= fun v => evalArgs C n env es >>= fun a => .ok (v :: a.1, a.2)) := by
  cases e <;> first | rfl | exact absurd rfl (h _ _)
macro "pos_args" c:ident as:ident* : command =>
  `(@[py] theorem $(Lean.mkIdent (.str .anonymous ("args_" ++ c.getId.toString))) $as* (es) :
      evalArgs C (n+1) env (.cons (.$c $as*) es) =
      (eval C n env (.$c $as*) >>= fun v => evalArgs C n env es >>= fun a => .ok (v :: a.1, a.2)) := rfl)
pos_args int k
pos_args flt m x
pos_args str s
pos_args none
pos_args name x
pos_args un o a
pos_args bin o a b
pos_args cmp o a b
pos_args attr a f
pos_args sub a i
pos_args lst a
pos_args tup a
pos_args lam a b
pos_args call a b

/-! ## Operators -/

variable (L : Lib) (x y : Val)
@[py] theorem bin_add : binV L "+" x y = lift2 E.add x y := rfl
@[py] theorem bin_sub : binV L "-" x y = lift2 E.sub x y := rfl
@[py] theorem bin_mul : binV L "*" x y = lift2 E.mul x y := rfl
@[py] theorem bin_div : binV L "/" x y = lift2 E.div x y := rfl
@[py] theorem bin_and : binV L "&" x y = lift2 E.and x y := rfl
@[py] theorem bin_mat : binV L "@" x y = matmul x y := rfl
@[py] theorem cmp_lt : cmpV "<" x y = lift2 E.lt x y := rfl
@[py] theorem cmp_gt : cmpV ">" x y = lift2 E.gt x y := rfl
@[py] theorem cmp_ge : cmpV ">=" x y = lift2 E.ge x y := rfl
@[py] theorem cmp_eq : cmpV "==" x y = lift2 E.eq x y := rfl
@[py] theorem cmp_is : cmpV "is" x .none = .ok (.e (.b (isNone x))) := rfl
@[py] theorem cmp_is_not : cmpV "is not" x .none = .ok (.e (.b !(isNone x))) := rfl
@[py] theorem un_neg : unV "-" x = lift1 E.neg x := rfl

@[py] theorem lift2_ee (h) (a b : E) : lift2 h (.e a) (.e b) = .ok (.e (h a b)) := rfl
theorem lift2_et (h) (a : E) (s f) : lift2 h (.e a) (.tens s f) = .ok (.arr s fun ix => h a (f ix)) := rfl
theorem lift2_te (h) (a : E) (s f) : lift2 h (.tens s f) (.e a) = .ok (.arr s fun ix => h (f ix) a) := rfl
@[py] theorem lift2_ve (h) (a : E) (xs) : lift2 h (.vec xs) (.e a) = .ok (.vec (xs.map fun x => h x a)) := rfl
@[py] theorem lift1_e (h) (a : E) : lift1 h (.e a) = .ok (.e (h a)) := rfl
theorem lift1_t (h s f) : lift1 h (.tens s f) = .ok (.arr s fun ix => h (f ix)) := rfl
@[py] theorem truth_b (t) : truth (.e (.b t)) = .ok t := rfl

@[py] theorem num_q (r) : E.num (.q r) = .q r := rfl
@[py] theorem add_q (a b) : E.add (.q a) (.q b) = .q (a + b) := rfl
@[py] theorem sub_q (a b) : E.sub (.q a) (.q b) = .q (a - b) := rfl
@[py] theorem mul_q (a b) : E.mul (.q a) (.q b) = .q (a * b) := rfl
@[py] theorem div_q (a b) : E.div (.q a) (.q b) = if b = 0 then .bad else .q (a / b) := rfl
@[py] theorem max_q (a b) : E.max (.q a) (.q b) = .q (max a b) := rfl
@[py] theorem min_q (a b) : E.min (.q a) (.q b) = .q (min a b) := rfl
@[py] theorem neg_q (a) : E.neg (.q a) = .q (-a) := rfl
@[py] theorem lt_q (a b) : E.lt (.q a) (.q b) = .b (decide (a < b)) := rfl
@[py] theorem gt_q (a b) : E.gt (.q a) (.q b) = .b (decide (b < a)) := rfl
@[py] theorem ge_q (a b) : E.ge (.q a) (.q b) = .b (decide (b ≤ a)) := rfl
@[py] theorem eq_q (a b) : E.eq (.q a) (.q b) = .b (decide (a = b)) := rfl
@[py] theorem and_b (a b) : E.and (.b a) (.b b) = .b (a && b) := rfl
@[py] theorem isnan_q (a) : E.isnan (.q a) = .b false := rfl
@[py] theorem isnan_nan : E.isnan .nan = .b true := rfl
@[py] theorem sel_b (c x y) : E.sel (.b c) x y = if c then x else y := by cases c <;> rfl
@[py] theorem fn_q (ok f a) : E.fn ok f (.q a) = if ok a then .q (f a) else .bad := rfl

/-! ## Calls and statements -/

@[py] theorem apply_fn (ps b cenv pos kw) : apply C (n+1) (.fn ps b cenv) pos kw =
    (bindArgs (fun _ => stuck) false ps.toList pos kw >>= fun a => run C n b a cenv) := rfl
theorem apply_filter (f xs) : apply C (n+1) (.lib ["filter", "builtins"]) [f, xs] [] =
    (items xs >>= fun xs => xs.filterM (fun v => apply C n f [v] [] >>= truth) >>= fun r => .ok (.iter r)) := rfl
theorem apply_glob {g ps r b} (h : findDef g C.mod = some (.fn g ps r b)) (pos kw) :
    apply C (n+1) (.glob g) pos kw =
    (bindArgs (eval C n []) false ps.toList pos kw >>= fun a => run C n b a []) := by
  simp only [apply, h]
theorem apply_method {c m ps b} (h : methodOf C c m = some (ps, b)) (fs pos kw) :
    apply C (n+1) (.bound (.obj c fs) m) pos kw =
    (bindArgs (eval C n []) false ps.toList (.obj c fs :: pos) kw >>= fun a => run C n b a []) := by
  simp only [apply, h]
theorem apply_lib {p} (h : p ≠ ["filter", "builtins"] ∧ p ≠ ["getattr", "builtins"]) (pos kw) :
    apply C (n+1) (.lib p) pos kw = prim C p pos kw := by simp only [apply, h.1, h.2, ite_false]
@[py] theorem apply_tens (s f m pos kw) :
    apply C (n+1) (.bound (.tens s f) m) pos kw = method C (.tens s f) m pos kw := rfl
@[py] theorem apply_e (v m pos kw) :
    apply C (n+1) (.bound (.e v) m) pos kw = method C (.e v) m pos kw := rfl
@[py] theorem apply_vec (v m pos kw) :
    apply C (n+1) (.bound (.vec v) m) pos kw = method C (.vec v) m pos kw := rfl
@[py] theorem apply_tup (v m pos kw) :
    apply C (n+1) (.bound (.tup v) m) pos kw = method C (.tup v) m pos kw := rfl

theorem apply_cls {c d} (h : ((plainClass C c).bind fun b => findFn "__init__" b.toList) = some d) (pos kw) :
    apply C (n+1) (.cls c) pos kw =
    (bindArgs (eval C n []) false d.1.toList (.obj c [] :: pos) kw >>= fun env =>
      exec C n (env ++ (assigned d.2).map (·, .unbound)) d.2 >>= fun
      | .go env => match get "self" env with
        | some v => .ok v
        | none => stuck
      | .ret _ => stuck) := by
  simp only [apply, h]; rfl

@[py] theorem run_eq (b a cenv) : run C (n+1) b a cenv =
    (exec C n (a ++ ((assigned b).map (·, .unbound) ++ cenv)) b >>= fun
      | .ret v => .ok v
      | .go _ => .ok .none) := rfl
@[py] theorem exec_nil : exec C (n+1) env .nil = .ok (.go env) := rfl
/-- What follows a statement. -/
def next (C : Ctx) (n : Nat) (ss : Py) : Flow → M Flow
  | .go env => exec C n env ss
  | .ret v => .ok (.ret v)
@[py] theorem exec_cons (s ss) : exec C (n+1) env (.cons s ss) = (stmt C n env s >>= next C n ss) := rfl
@[py] theorem next_go (ss) : next C n ss (.go env) = exec C n env ss := rfl
@[py] theorem next_ret (ss v) : next C n ss (.ret v) = .ok (.ret v) := rfl
@[py] theorem stmt_name (x e) : stmt C (n+1) env (.assign (.name x) e) =
    (eval C n env e >>= fun v => store env (.name x) v .none >>= fun env => .ok (.go env)) := rfl
@[py] theorem stmt_ret (e) : stmt C (n+1) env (.ret e) =
    (eval C n env e >>= fun v => if storable v then .ok (.ret v) else stuck) := rfl
@[py] theorem stmt_ifs (c a b) : stmt C (n+1) env (.ifs c a b) =
    (eval C n env c >>= fun v => truth v >>= fun t => if t then exec C n env a else exec C n env b) := rfl
@[py] theorem stmt_fn (f ps r b) : stmt C (n+1) env (.fn f ps r b) =
    if ps.toList.all (fun | .param _ _ d => d == .nil | _ => false) then
      .ok (.go ((f, .fn ps b env) :: env)) else stuck := rfl

/-! ## Finding definitions -/

/-- Parameters and body of a module-level function. -/
def fnOf (C : Ctx) (g : String) : Option (Py × Py) :=
  match findDef g C.mod with
  | some (.fn _ ps _ b) => some (ps, b)
  | _ => .none
theorem apply_def {g d} (h : fnOf C g = some d) (pos kw) : apply C (n+1) (.glob g) pos kw =
    (bindArgs (eval C n []) false d.1.toList pos kw >>= fun a => run C n d.2 a []) := by
  unfold fnOf at h
  simp only [apply]
  split at h
  · cases h; rename_i h; simp only [h]
  · cases h

/-- Parameters and body of a method. -/
def methodIn (C : Ctx) (c m : String) : Py × Py := (methodOf C c m).getD default

open Lean Elab Term Meta in
/-- `reduced% t` is the normal form of the closed term `t`. Theorems that use it are proved by `rfl`. -/
elab "reduced% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  withTransparency .all <| reduce (← instantiateMVars e) (skipTypes := true) (skipProofs := true)

/-- Simplify the first step of a computation before what follows it. -/
theorem bind_first {x y : M α} (f : α → M β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

@[py] theorem targets_name (x) : targets (.name x) = [x] := rfl
@[py] theorem targets_two (x y) : targets (.tup (.cons (.name x) (.cons (.name y) .nil))) = [x, y] := rfl
@[py] theorem targets_attr (a x) : targets (.attr a x) = [] := rfl
@[py] theorem targets_sub (a x) : targets (.sub a x) = [] := rfl
attribute [py] assigned List.append_nil List.nil_append List.cons_append List.map_cons List.map_nil

@[py] theorem bind_done (d) : bindArgs d k [] [] [] = .ok [] := by cases k <;> rfl
@[py] theorem bind_pos (d x t e ps v vs) : bindArgs d false (.param x t e :: ps) (v :: vs) [] =
    if storable v then bindArgs d false ps vs [] >>= fun r => .ok ((x, v) :: r) else stuck := by
  cases h : storable v <;> simp [bindArgs, h, get] <;> rfl
@[py] theorem bind_dflt (d x t e ps) : bindArgs d k (.param x t e :: ps) [] [] =
    ((if e = .nil then stuck else d e) >>= fun v => bindArgs d k ps [] [] >>= fun r => .ok ((x, v) :: r)) := by
  cases k <;> by_cases h : e = .nil <;> simp [bindArgs, get, h] <;> rfl

@[py] theorem st_none : storable .none = true := rfl
@[py] theorem st_str (v) : storable (.str v) = true := rfl
@[py] theorem st_e (v) : storable (.e v) = true := rfl
@[py] theorem st_tup (v) : storable (.tup v) = true := rfl
@[py] theorem st_list (v) : storable (.list v) = true := rfl
@[py] theorem st_vec (v) : storable (.vec v) = true := rfl
@[py] theorem st_grid (v) : storable (.grid v) = true := rfl
@[py] theorem st_tens (s f) : storable (.tens s f) = true := rfl
@[py] theorem st_frame (s f) : storable (.frame s f) = true := rfl
@[py] theorem st_obj (s f) : storable (.obj s f) = true := rfl
@[py] theorem st_lib (p) : storable (.lib p) = true := rfl
@[py] theorem st_glob (p) : storable (.glob p) = true := rfl
@[py] theorem store_name (x v k) : store env (.name x) v k = if storable v then .ok ((x, v) :: env) else stuck := by
  cases h : storable v <;> simp [store, h]
@[py] theorem not_true_eq : (!true) = false := rfl
@[py] theorem not_false_eq : (!false) = true := rfl
attribute [py] List.isEmpty_nil List.isEmpty_cons Option.isNone_none Option.isNone_some Bool.and_self
attribute [py] ite_true ite_false Bool.false_eq_true reduceCtorEq

@[py] theorem isNone_none : isNone .none = true := rfl
@[py] theorem isNone_tens (s f) : isNone (.tens s f) = false := rfl
@[py] theorem isNone_vec (v) : isNone (.vec v) = false := rfl
@[py] theorem isNone_e (v) : isNone (.e v) = false := rfl

@[py] theorem items_vec (v) : items (.vec v) = .ok (v.map .e) := rfl
@[py] theorem items_list (v) : items (.list v) = .ok v := rfl
@[py] theorem items_iter (v) : items (.iter v) = .ok v := rfl

/-! ## Library names and calls -/

/-- `lib_attr [path] name` says that `path.name` is only a longer path. -/
macro "lib_attr" n:ident p:term:max x:str : command =>
  `(@[py] theorem $n : attrV C (.lib $p) $x = .ok (.lib ($x :: $p)) := rfl)
lib_attr a_where ["numpy", "jax"] "where"
lib_attr a_maximum ["numpy", "jax"] "maximum"
lib_attr a_minimum ["numpy", "jax"] "minimum"
lib_attr a_power ["numpy", "jax"] "power"
lib_attr a_isnan ["numpy", "jax"] "isnan"
lib_attr a_asarray ["numpy", "jax"] "asarray"
lib_attr a_float32 ["numpy", "jax"] "float32"
lib_attr a_nn ["jax"] "nn"
lib_attr a_sigmoid ["nn", "jax"] "sigmoid"
lib_attr a_action ["recsys_pb2", "xai_proto"] "ActionName"
lib_attr a_cont ["recsys_pb2", "xai_proto"] "ContinuousActionName"
lib_attr a_sqrt ["math"] "sqrt"
lib_attr a_tanh ["torch"] "tanh"
lib_attr a_pow ["torch"] "pow"
lib_attr a_sort ["numpy"] "sort"
lib_attr a_array ["numpy"] "array"
lib_attr a_dataframe ["pandas"] "DataFrame"
lib_attr a_tfmath ["tensorflow"] "math"
lib_attr a_tffloat ["tensorflow"] "float32"
lib_attr a_tfcast ["tensorflow"] "cast"
lib_attr a_tflog ["math", "tensorflow"] "log"
lib_attr a_tfequal ["math", "tensorflow"] "equal"
lib_attr a_keras ["tensorflow"] "keras"
lib_attr a_layers ["keras", "tensorflow"] "layers"
lib_attr a_concat ["layers", "keras", "tensorflow"] "Concatenate"
@[py] theorem a_enum (e f) : attrV C (.lib [e, "recsys_pb2", "xai_proto"]) f = .ok (.e (.q (C.lib.enum e f))) := by
  simp [attrV]
@[py] theorem a_pi : attrV C (.lib ["math"]) "pi" = .ok (.e (.q C.lib.pi)) := rfl

variable (a b c : Val)
@[py] theorem p_where : apply C (n+1) (.lib ["where", "numpy", "jax"]) [a, b, c] [] = where3 a b c := rfl
@[py] theorem p_maximum : apply C (n+1) (.lib ["maximum", "numpy", "jax"]) [a, b] [] = lift2 E.max a b := rfl
@[py] theorem p_minimum : apply C (n+1) (.lib ["minimum", "numpy", "jax"]) [a, b] [] = lift2 E.min a b := rfl
@[py] theorem p_power : apply C (n+1) (.lib ["power", "numpy", "jax"]) [a, b] [] = lift2 (E.pow C.lib) a b := rfl
@[py] theorem p_isnan : apply C (n+1) (.lib ["isnan", "numpy", "jax"]) [a] [] = lift1 E.isnan a := rfl
@[py] theorem p_asarray (x) : apply C (n+1) (.lib ["asarray", "numpy", "jax"]) [.e x]
    [("dtype", .lib ["float32", "numpy", "jax"])] = .ok (.e x.num) := rfl
@[py] theorem p_sigmoid : apply C (n+1) (.lib ["sigmoid", "nn", "jax"]) [a] [] =
    lift1 (E.fn (fun _ => true) C.lib.sigmoid) a := rfl
@[py] theorem p_sqrt : apply C (n+1) (.lib ["sqrt", "math"]) [a] [] =
    lift1 (E.fn (fun r => decide (0 ≤ r)) C.lib.sqrt) a := rfl
@[py] theorem p_tanh : apply C (n+1) (.lib ["tanh", "torch"]) [a] [] =
    lift1 (E.fn (fun _ => true) C.lib.tanh) a := rfl
@[py] theorem p_pow : apply C (n+1) (.lib ["pow", "torch"]) [a, b] [] = lift2 (E.pow C.lib) a b := rfl
@[py] theorem p_log : apply C (n+1) (.lib ["log", "math", "tensorflow"]) [a] [] =
    lift1 (E.fn (fun r => decide (0 < r)) C.lib.log) a := rfl
@[py] theorem p_cast : apply C (n+1) (.lib ["cast", "tensorflow"]) [a, .lib ["float32", "tensorflow"]] [] =
    lift1 E.num a := rfl
@[py] theorem p_equal : apply C (n+1) (.lib ["equal", "math", "tensorflow"]) [a, b] [] = lift2 E.eq a b := rfl
@[py] theorem p_astype : method C a "astype" [.lib ["float32", "numpy", "jax"]] [] = lift1 E.num a := rfl
@[py] theorem p_clip : method C a "clip" [] [("min", b)] = lift2 E.max a b := rfl
macro "lib_method" n:ident x:str : command =>
  `(@[py] theorem $n (s f) : attrV C (.tens s f) $x = .ok (.bound (.tens s f) $x) := rfl)
lib_method m_astype "astype"
lib_method m_clip "clip"
lib_method m_t "t"
lib_method m_dim "dim"
lib_method m_norm "norm"
lib_method m_mean "mean"
lib_method m_std "std"
@[py] theorem m_index (v) : attrV C (.tup v) "index" = .ok (.bound (.tup v) "index") := rfl
theorem attr_field {f fs v} (h : get f fs = some v) (k) : attrV C (.obj k fs) f = .ok v := by simp [attrV, h]

theorem p_max : apply C (n+1) (.lib ["max", "builtins"]) [a] [] = (nums a >>= fun
    | [] => exc "ValueError"
    | x :: xs => .ok (.e (.q (xs.foldl max x)))) := rfl
theorem p_min : apply C (n+1) (.lib ["min", "builtins"]) [a] [] = (nums a >>= fun
    | [] => exc "ValueError"
    | x :: xs => .ok (.e (.q (xs.foldl min x)))) := rfl

/-- `filter` with a test that always succeeds. -/
theorem filterM_ok (p : α → Bool) (g : α → Val) (f : Val → M Bool) (h : ∀ t, f (g t) = .ok (p t)) (ts : List α) :
    (ts.map g).filterM f = .ok ((ts.filter p).map g) := by
  have aux (ts : List α) (acc : List Val) :
      List.filterAuxM f (ts.map g) acc = .ok (((ts.filter p).map g).reverse ++ acc) := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.filterAuxM, h, ok_bind, ih]
      cases hp : p t <;> simp [hp]
  simp only [List.filterM, aux, ok_bind, pure_ok]
  simp

theorem mapM_ok (g : α → β) (f : α → M β) (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), ok_bind, pure_ok, List.map_cons]

theorem rats_q (xs : List Rat) : E.rats (xs.map .q) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [E.rats, List.map_cons, List.mapM_cons] at ih ⊢; rw [ih]; rfl

/-! ## Tables, columns and subscripts -/

theorem nat?_cast (k : Nat) : E.nat? (.q (k : Rat)) = some k := by
  simp [E.nat?, Rat.den_natCast, Rat.num_natCast]
@[py] theorem nth_cast (xs : List α) (k : Nat) : nth xs (.q (k : Rat)) = match xs[k]? with
    | some x => .ok x
    | none => exc "IndexError" := by
  simp only [nth, nat?_cast]; cases xs[k]? <;> rfl
@[py] theorem index_list (xs k) : index (.list xs) (.e k) = nth xs k := rfl
@[py] theorem index_tup (xs k) : index (.tup xs) (.e k) = nth xs k := rfl
@[py] theorem index_vec (xs k) : index (.vec xs) (.e k) = (nth xs k).map .e := rfl
@[py] theorem index_grid (xs k) : index (.grid xs) (.e k) = (nth xs k).map .vec := rfl
@[py] theorem exc_map (k : String) (f : α → β) : (exc k : M α).map f = exc k := rfl

theorem vec_map2 (h : E → E → E) (f g : α → E) (d : List α) :
    lift2 h (.vec (d.map f)) (.vec (d.map g)) = .ok (.vec (d.map fun r => h (f r) (g r))) := by
  simp only [lift2, List.length_map, ite_true, List.zipWith_map, List.zipWith_self]
theorem pick_map (p : α → Bool) (g : α → β) (d : List α) :
    pick (d.map fun r => .b (p r)) (d.map g) = some ((d.filter p).map g) := by
  induction d with
  | nil => rfl
  | cons r d ih => simp only [List.map_cons, pick, ih, Option.map_some]; cases h : p r <;> simp [h]

@[py] theorem isSome_none' : (none : Option α).isSome = false := rfl
@[py] theorem isSome_some' (x : α) : (some x).isSome = true := rfl
@[py] theorem stmt_attr (x f e) : stmt C (n+1) env (.assign (.attr (.name x) f) e) =
    (eval C n env e >>= fun v => store env (.attr (.name x) f) v .none >>= fun env => .ok (.go env)) := rfl
@[py] theorem stmt_tup (t e) : stmt C (n+1) env (.assign (.tup t) e) =
    (eval C n env e >>= fun v => store env (.tup t) v .none >>= fun env => .ok (.go env)) := rfl
@[py] theorem stmt_sub (x i e) : stmt C (n+1) env (.assign (.sub (.name x) i) e) =
    (eval C n env e >>= fun v => eval C n env i >>= fun k =>
      store env (.sub (.name x) i) v k >>= fun env => .ok (.go env)) := rfl
@[py] theorem store_attr (x f v k) : store env (.attr (.name x) f) v k =
    if storable v then match get x env with
      | some (.obj c fs) => if (get f fs).isSome then stuck else .ok ((x, .obj c ((f, v) :: fs)) :: env)
      | _ => stuck
    else stuck := by
  cases h : storable v <;> simp only [store, h] <;> rfl
@[py] theorem store_two (x y : String) (v w k) (h : storable v = true) (h' : storable w = true) :
    store env (.tup (.cons (.name x) (.cons (.name y) .nil))) (.tup [v, w]) k =
      .ok ((y, w) :: (x, v) :: env) := by
  simp [store, store.go, st_tup, Py.toList, h, h']
@[py] theorem store_two_e (x y : String) (v w k) :
    store env (.tup (.cons (.name x) (.cons (.name y) .nil))) (.tup [.e v, .e w]) k =
      .ok ((y, .e w) :: (x, .e v) :: env) := store_two env x y _ _ k rfl rfl

/-- A loop whose body either returns or raises one kind of exception. -/
theorem mapM_raise (k : String) (f : α → M β) (g : α → Option γ) (h : γ → β)
    (hf : ∀ x, f x = match g x with | some r => .ok (h r) | none => exc k) (xs : List α) :
    xs.mapM f = match xs.mapM g with | some rs => .ok (rs.map h) | none => exc k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, hf, ih]
    cases g x with
    | none => rfl
    | some r => cases xs.mapM g <;> rfl

/-- The same loop over a list of numbers. -/
theorem mapM_e (k : String) (f : Val → M β) (g : Rat → Option γ) (h : γ → β)
    (hf : ∀ x, f (.e (.q x)) = match g x with | some r => .ok (h r) | none => exc k) (xs : List Rat) :
    (xs.map (Val.e ∘ E.q)).mapM f = match xs.mapM g with | some rs => .ok (rs.map h) | none => exc k := by
  rw [List.mapM_map]; exact mapM_raise k (fun x => f (.e (.q x))) g h hf xs

theorem noIter_ok (xs : List Val) (h : ∀ v ∈ xs, storable v = true) : noIter xs = .ok xs := by
  unfold noIter; rw [ite_eq_left]
  rw [List.all_eq_true]; intro v hv; have := h v hv
  cases v <;> first | rfl | cases this
theorem noIter_map (f : α → Val) (xs : List α) (h : ∀ x, storable (f x) = true) : noIter (xs.map f) = .ok (xs.map f) :=
  noIter_ok _ fun v hv => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; exact h x
@[py] theorem noIter_nil : noIter [] = .ok [] := rfl
def notIter (v : Val) : Bool := match v with | .iter _ => false | _ => true
@[py] theorem noIter_cons (v vs) : noIter (v :: vs) =
    if notIter v then (noIter vs >>= fun vs => .ok (v :: vs)) else stuck := by
  unfold noIter notIter; simp only [List.all_cons, Bool.and_eq_true]
  cases v <;> simp <;> split <;> rfl
macro "not_iter" c:ident as:ident* : command =>
  `(@[py] theorem $(Lean.mkIdent (.str .anonymous ("notIter_" ++ c.getId.toString))) $as* : notIter (.$c $as*) = true := rfl)
not_iter e x
not_iter str x
not_iter none
not_iter tup x
not_iter list x
not_iter vec x
not_iter all
not_iter ell
not_iter arr s f

/-- `filter` over a column of numbers. -/
theorem filter_q (p : Rat → Bool) (f : Val) (ts : List Rat)
    (h : ∀ t, (apply C n f [.e (.q t)] [] >>= truth) = .ok (p t)) :
    apply C (n+1) (.lib ["filter", "builtins"]) [f, .vec (ts.map .q)] [] =
      .ok (.iter ((ts.filter p).map fun t => .e (.q t))) := by
  rw [apply_filter, items_vec, ok_bind, List.map_map, filterM_ok p (Val.e ∘ .q) _ h]; rfl

end PythonBridge
