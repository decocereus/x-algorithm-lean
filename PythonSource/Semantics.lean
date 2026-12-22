import PythonSource.Syntax

/-!
The meaning given to the Python fragment. This file is trusted: nothing here is proved against
CPython, NumPy, pandas, scikit-learn, JAX, PyTorch or TensorFlow. notes/PythonBridge.md lists what a
reader has to accept. checks/PythonBridge.py runs the upstream functions and this evaluator on the
same inputs.

A run ends in a value, in a Python exception, or in `stuck`. `stuck` means the program left the
modelled fragment, and says nothing about what Python does.
-/
namespace PythonBridge

/-! ## Numbers and array elements -/

/-- A Python number or bool, or one array element. Finite numbers are exact rationals. `bad` stands
for a value that is not modelled, such as an infinity. It spreads through every operation except the
branch that `where` does not select. -/
inductive E
  | q (r : Rat)
  | b (x : Bool)
  | nan
  | bad
  deriving DecidableEq, Repr, Inhabited

/-- Functions and constants that are not computed here. Theorems hold for every choice. -/
structure Lib where
  sigmoid : Rat → Rat
  tanh : Rat → Rat
  log : Rat → Rat
  sqrt : Rat → Rat
  pi : Rat
  /-- `x ** y` for positive `x` and `y` that is not a natural number. -/
  rpow : Rat → Rat → Rat
  /-- Euclidean norm and spread of a vector. -/
  norm : List Rat → Rat
  std : List Rat → Rat
  /-- Numbers of protobuf enum members, by enum and member. -/
  enum : String → String → Nat
  /-- `IsotonicRegression(y_min=0, y_max=1, increasing=True, out_of_bounds="clip").fit(X, y).predict(T)`. -/
  isotonic : List Rat → List Rat → List Rat → List Rat
  deriving Inhabited

namespace E

/-- A bool used as a number is 0 or 1. -/
def num : E → E
  | .b true => .q 1
  | .b false => .q 0
  | x => x

def arith (f : Rat → Rat → E) (x y : E) : E :=
  match x.num, y.num with
  | .q x, .q y => f x y
  | .q _, .nan | .nan, .q _ | .nan, .nan => .nan
  | _, _ => .bad

def add := arith fun x y => .q (x + y)
def sub := arith fun x y => .q (x - y)
def mul := arith fun x y => .q (x * y)
/-- Division by zero is not modelled. -/
def div := arith fun x y => if y = 0 then .bad else .q (x / y)
def max := arith fun x y => .q (Max.max x y)
def min := arith fun x y => .q (Min.min x y)
def fdiv := arith fun x y => if y = 0 then .bad else .q (x / y).floor

/-- Exact for natural exponents. Other powers need a positive base. -/
def powR (L : Lib) (x y : Rat) : E :=
  if y.den = 1 ∧ 0 ≤ y.num then .q (x ^ y.num.toNat) else if 0 < x then .q (L.rpow x y) else .bad
/-- `nan ** 0` is 1 in floating point, so a NaN here is not modelled. -/
def pow (L : Lib) (x y : E) : E :=
  match x.num, y.num with
  | .q x, .q y => powR L x y
  | _, _ => .bad

/-- Comparisons with NaN are false, except `!=`. -/
def cmp (f : Rat → Rat → Bool) (onNan : Bool) (x y : E) : E :=
  match x.num, y.num with
  | .q x, .q y => .b (f x y)
  | .q _, .nan | .nan, .q _ | .nan, .nan => .b onNan
  | _, _ => .bad

def lt := cmp (fun x y => decide (x < y)) false
def le := cmp (fun x y => decide (x ≤ y)) false
def gt := cmp (fun x y => decide (y < x)) false
def ge := cmp (fun x y => decide (y ≤ x)) false
def eq := cmp (fun x y => decide (x = y)) false
def ne := cmp (fun x y => decide (x ≠ y)) true

/-- `&`, `|` and `~` on booleans only. -/
def and : E → E → E
  | .b x, .b y => .b (x && y)
  | _, _ => .bad
def or : E → E → E
  | .b x, .b y => .b (x || y)
  | _, _ => .bad
def not : E → E
  | .b x => .b !x
  | _ => .bad

def neg (x : E) : E := match x.num with
  | .q x => .q (-x)
  | y => y
def isnan : E → E
  | .nan => .b true
  | .bad => .bad
  | _ => .b false
/-- Element of `where(c, x, y)`. -/
def sel : E → E → E → E
  | .b true, x, _ => x
  | .b false, _, y => y
  | _, _, _ => .bad

/-- A real function on finite inputs where `ok` holds. -/
def fn (ok : Rat → Bool) (f : Rat → Rat) (x : E) : E := match x.num with
  | .q x => if ok x then .q (f x) else .bad
  | y => y

def sum (n : Nat) (f : Nat → E) : E := (List.range n).foldr (fun i a => add (f i) a) (.q 0)
/-- All elements, if every one is a finite number. -/
def rats (xs : List E) : Option (List Rat) := xs.mapM fun
  | .q r => some r
  | _ => .none
def nat? : E → Option Nat
  | .q r => if r.den = 1 ∧ 0 ≤ r.num then some r.num.toNat else .none
  | _ => .none

end E

/-! ## Values -/

inductive Val
  | none
  | str (s : String)
  | e (x : E)
  | tup (xs : List Val)
  | list (xs : List Val)
  /-- A `filter` result. It can be consumed once, so it cannot be stored. -/
  | iter (xs : List Val)
  | dict (kv : List (String × Val))
  /-- A one-dimensional NumPy array or a pandas column. -/
  | vec (xs : List E)
  /-- A small two-dimensional NumPy array. -/
  | grid (rows : List (List E))
  /-- A JAX, PyTorch or TensorFlow array: its shape and its elements. -/
  | tens (shape : List Nat) (at_ : List Nat → E)
  /-- A pandas table: column names and rows. -/
  | frame (cols : List String) (rows : List (List E))
  | obj (cls : String) (fields : List (String × Val))
  /-- A `lambda` or nested function with the variables it captured. -/
  | fn (ps body : Py) (env : List (String × Val))
  /-- A function or class defined at the top of the module. -/
  | glob (name : String)
  | cls (name : String)
  /-- An imported or built-in name, as a reversed dotted path. -/
  | lib (path : List String)
  | bound (recv : Val) (m : String)
  /-- `:` and `...` in a subscript. -/
  | all
  | ell
  /-- A local name before its first assignment. -/
  | unbound
  deriving Inhabited

inductive Err
  /-- A Python exception. -/
  | exc (kind : String)
  | stuck
  deriving DecidableEq, Repr

abbrev M := Except Err
def stuck : M α := .error .stuck
def exc (k : String) : M α := .error (.exc k)
abbrev Env := List (String × Val)

def get (x : String) : List (String × α) → Option α
  | [] => .none
  | (y, v) :: r => if y = x then some v else get x r

/-- The module text and the uninterpreted library. `extern` gives results of calls to values that are
not modelled at all, such as a trained network. -/
structure Ctx where
  mod : List Py
  lib : Lib
  extern : List String → List Val → Option Val := fun _ _ => .none

/-! ## Arrays -/

/-- Whether a position lies in an array of shape `s`. -/
def inside : List Nat → List Nat → Bool
  | [], [] => true
  | d :: s, i :: ix => decide (i < d) && inside s ix
  | _, _ => false
/-- An array. Reading outside its shape gives `bad`, so arrays with equal elements are equal. -/
def Val.arr (s : List Nat) (f : List Nat → E) : Val := .tens s fun ix => if inside s ix then f ix else .bad

/-- Right-aligned broadcasting of two shapes of equal rank. -/
def bdims : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: s, b :: t => match bdims s t with
    | some r => if a = b then some (a :: r) else if a = 1 then some (b :: r)
      else if b = 1 then some (a :: r) else .none
    | .none => .none
  | _, _ => .none
def padTo (n : Nat) (s : List Nat) : List Nat := List.replicate (n - s.length) 1 ++ s
def broadcast (s t : List Nat) : Option (List Nat) := bdims (padTo t.length s) (padTo s.length t)
/-- Position in an array of shape `s` for a position in the broadcast result. -/
def proj (s ix : List Nat) : List Nat :=
  List.zipWith (fun d i => if d = 1 then 0 else i) s (ix.drop (ix.length - s.length))

/-- Elementwise operation with broadcasting. Table columns and NumPy vectors need equal lengths. -/
def lift2 (h : E → E → E) : Val → Val → M Val
  | .e x, .e y => .ok (.e (h x y))
  | .e x, .tens s f => .ok (.arr s fun ix => h x (f ix))
  | .tens s f, .e y => .ok (.arr s fun ix => h (f ix) y)
  | .tens s f, .tens t g => match broadcast s t with
    | some r => .ok (.arr r fun ix => h (f (proj s ix)) (g (proj t ix)))
    | .none => stuck
  | .vec xs, .e y => .ok (.vec (xs.map fun x => h x y))
  | .e x, .vec ys => .ok (.vec (ys.map fun y => h x y))
  | .vec xs, .vec ys => if xs.length = ys.length then .ok (.vec (List.zipWith h xs ys)) else stuck
  | _, _ => stuck

def lift1 (h : E → E) : Val → M Val
  | .e x => .ok (.e (h x))
  | .tens s f => .ok (.arr s fun ix => h (f ix))
  | .vec xs => .ok (.vec (xs.map h))
  | _ => stuck

/-- `where(c, x, y)`: broadcast the pair, then select. The pair is encoded by selecting twice. -/
def where3 : Val → Val → Val → M Val
  | .e c, .e x, .e y => .ok (.e (E.sel c x y))
  | c, x, y => do
    let (s, f) ← arr c; let (t, g) ← arr x; let (u, k) ← arr y
    match broadcast s t with
    | some r => match broadcast r u with
      | some r' => .ok (.arr r' fun ix =>
          E.sel (f (proj s (proj r ix))) (g (proj t (proj r ix))) (k (proj u ix)))
      | .none => stuck
    | .none => stuck
where arr : Val → M (List Nat × (List Nat → E))
  | .e x => .ok ([], fun _ => x)
  | .tens s f => .ok (s, f)
  | _ => stuck

/-- `x @ y` for two matrices. -/
def matmul : Val → Val → M Val
  | .tens [n, d] f, .tens [d', m] g =>
    if d = d' then .ok (.arr [n, m] fun ix =>
      E.sum d fun k => E.mul (f [ix.getD 0 0, k]) (g [k, ix.getD 1 0])) else stuck
  | _, _ => stuck

inductive Ix
  | all
  | ell
  | new
  | at (i : Nat)

def Val.ix : Val → Option Ix
  | .all => some .all
  | .ell => some .ell
  | .none => some .new
  | .e x => x.nat?.map .at
  | _ => .none

def Ix.uses : Ix → Nat
  | .all | .at _ => 1
  | _ => 0

/-- Shape of the result, and where each of its positions comes from. -/
def ixGo : List Ix → List Nat → Option (List Nat × (List Nat → List Nat))
  | [], [] => some ([], fun _ => [])
  | .all :: is, d :: s => (ixGo is s).map fun (r, p) => (d :: r, fun ix => ix.headD 0 :: p ix.tail)
  | .at i :: is, d :: s => if i < d then (ixGo is s).map fun (r, p) => (r, fun ix => i :: p ix) else .none
  | .new :: is, s => (ixGo is s).map fun (r, p) => (1 :: r, fun ix => p ix.tail)
  | _, _ => .none

/-- Replace `...`, or the missing end, by as many `:` as fit. -/
def ixFill (rank : Nat) (is : List Ix) : List Ix :=
  let free := List.replicate (rank - (is.map Ix.uses).sum) Ix.all
  if is.any (· matches .ell) then is.flatMap fun | .ell => free | i => [i] else is ++ free

def indexT (s : List Nat) (f : List Nat → E) (is : List Val) : M Val :=
  match is.mapM Val.ix with
  | some is => match ixGo (ixFill s.length is) s with
    | some ([], p) => .ok (.e (f (p [])))
    | some (r, p) => .ok (.arr r fun ix => f (p ix))
    | .none => stuck
  | .none => stuck

def colIdx (c : String) : List String → Option Nat
  | [] => .none
  | x :: xs => if x = c then some 0 else (colIdx c xs).map (· + 1)

/-- Rows whose mask is true. `none` if the mask is not one boolean per row. -/
def pick : List E → List α → Option (List α)
  | [], [] => some []
  | .b k :: ms, r :: rs => (pick ms rs).map fun t => if k then r :: t else t
  | _, _ => .none

def nth (xs : List α) (i : E) : M α := match i.nat? with
  | some k => match xs[k]? with
    | some x => .ok x
    | .none => exc "IndexError"
  | .none => stuck

/-- `x[i]`. -/
def index (x i : Val) : M Val :=
  match x, i with
  | .tup xs, .e k | .list xs, .e k => nth xs k
  | .vec xs, .e k => (nth xs k).map .e
  | .grid rows, .e k => (nth rows k).map .vec
  | .dict kv, .str k => match get k kv with
    | some v => .ok v
    | .none => exc "KeyError"
  | .frame cols rows, .str c => match colIdx c cols with
    | some k => .ok (.vec (rows.map (·.getD k .bad)))
    | .none => exc "KeyError"
  | .frame cols rows, .vec mask => match pick mask rows with
    | some rows => .ok (.frame cols rows)
    | .none => stuck
  | .tens s f, .tup is => indexT s f is
  | .tens s f, i => indexT s f [i]
  | _, _ => stuck

/-- Reduce the last axis and keep it with length one, as `keepdim=True` does. -/
def reduceLast (h : (d : Nat) → (Nat → E) → E) : Val → M Val
  | .tens s f => match s.getLast? with
    | some d => .ok (.arr (s.dropLast ++ [1]) fun ix => h d fun j => f (ix.dropLast ++ [j]))
    | .none => stuck
  | _ => stuck

def meanE (d : Nat) (f : Nat → E) : E := E.div (E.sum d f) (.q d)
def vecE (g : List Rat → Rat) (d : Nat) (f : Nat → E) : E := match E.rats ((List.range d).map f) with
  | some xs => .q (g xs)
  | .none => .bad

/-- `Concatenate(axis=1)` of matrices with equal numbers of rows. -/
def concat : List Val → Option (Nat × Nat × (Nat → Nat → E))
  | [.tens [n, d] f] => some (n, d, fun i j => f [i, j])
  | .tens [n, d] f :: r => match concat r with
    | some (m, k, g) => if n = m then some (n, d + k, fun i j => if j < d then f [i, j] else g i (j - d))
      else .none
    | .none => .none
  | _ => .none

/-! ## Operators -/

def binV (L : Lib) (op : String) (x y : Val) : M Val :=
  match op with
  | "+" => lift2 E.add x y
  | "-" => lift2 E.sub x y
  | "*" => lift2 E.mul x y
  | "/" => lift2 E.div x y
  | "//" => lift2 E.fdiv x y
  | "**" => lift2 (E.pow L) x y
  | "&" => lift2 E.and x y
  | "|" => lift2 E.or x y
  | "@" => matmul x y
  | _ => stuck

def isNone : Val → Bool
  | .none => true
  | _ => false

/-- `is` is modelled for `None` only. -/
def cmpV (op : String) (x y : Val) : M Val :=
  match op with
  | "<" => lift2 E.lt x y
  | "<=" => lift2 E.le x y
  | ">" => lift2 E.gt x y
  | ">=" => lift2 E.ge x y
  | "==" => lift2 E.eq x y
  | "!=" => lift2 E.ne x y
  | "is" => if isNone y then .ok (.e (.b (isNone x))) else stuck
  | "is not" => if isNone y then .ok (.e (.b !(isNone x))) else stuck
  | _ => stuck

def truth : Val → M Bool
  | .e (.b x) => .ok x
  | .e (.q r) => .ok (decide (r ≠ 0))
  | .none => .ok false
  | .list xs | .tup xs => .ok !xs.isEmpty
  | _ => stuck

def unV (op : String) (x : Val) : M Val :=
  match op with
  | "-" => lift1 E.neg x
  | "~" => lift1 E.not x
  | "not" => (truth x).map fun t => .e (.b !t)
  | _ => stuck

/-- What a `for` loop, a comprehension or `filter` visits. -/
def items : Val → M (List Val)
  | .list xs | .tup xs | .iter xs => .ok xs
  | .vec xs => .ok (xs.map .e)
  | _ => stuck

/-- Elements as finite numbers. Order statistics of anything else are not modelled. -/
def nums (v : Val) : M (List Rat) := do
  match E.rats ((← items v).map fun | .e x => x | _ => .bad) with
  | some xs => .ok xs
  | .none => stuck

/-! ## Library calls -/

/-- `confusion_matrix`: one row and column per class that occurs in either argument. What happens with
no rows depends on the scikit-learn version, so that is not modelled. -/
def confusion (truth guess : List E) : M Val := do
  if truth.length ≠ guess.length || truth.isEmpty then return ← stuck
  let has (v : Bool) := truth.contains (.b v) || guess.contains (.b v)
  if !(truth ++ guess).all fun | .b _ => true | _ => false then return ← stuck
  let labels := [false, true].filter has
  return .grid (labels.map fun t => labels.map fun g =>
    .q ((truth.zip guess).countP fun p => p.1 == .b t && p.2 == .b g : Nat))

/-- The one configuration of `IsotonicRegression` that is modelled. -/
def isoConfig (kw : List (String × Val)) : Bool :=
  match get "y_min" kw, get "y_max" kw, get "increasing" kw, get "out_of_bounds" kw with
  | some (.e lo), some (.e hi), some (.e inc), some (.str o) =>
    kw.length == 4 && lo == .q 0 && hi == .q 1 && inc == .b true && o == "clip"
  | _, _, _, _ => false

/-- `DataFrame(rows, columns=names)` from a list of rows. -/
def frameOf (rows cols : Val) : M Val := do
  let cs ← (← items cols).mapM fun | .str s => .ok s | _ => stuck
  let rs ← (← items rows).mapM fun
    | .list r => r.mapM fun | .e x => .ok x | _ => stuck
    | _ => stuck
  if rs.all (·.length == cs.length) then return .frame cs rs else stuck

/-- A call to a library function, named by its reversed path. -/
def prim (C : Ctx) (path : List String) (pos : List Val) (kw : List (String × Val)) : M Val :=
  let L := C.lib
  match path, pos, kw with
  | ["max", "builtins"], [xs], [] => do
    match ← nums xs with
    | [] => exc "ValueError"
    | x :: xs => return .e (.q (xs.foldl Max.max x))
  | ["min", "builtins"], [xs], [] => do
    match ← nums xs with
    | [] => exc "ValueError"
    | x :: xs => return .e (.q (xs.foldl Min.min x))
  | ["sqrt", "math"], [x], [] => lift1 (E.fn (fun r => decide (0 ≤ r)) L.sqrt) x
  | ["sort", "numpy"], [.vec xs], [] => match E.rats xs with
    | some rs => .ok (.vec ((rs.mergeSort fun a b => decide (a ≤ b)).map .q))
    | .none => stuck
  | ["array", "numpy"], [.list xs], [] => do
    return .vec (← xs.mapM fun | .e x => .ok x | _ => stuck)
  | ["confusion_matrix", "metrics", "sklearn"], [.vec t, .vec g], [] => confusion t g
  | ["IsotonicRegression", "isotonic", "sklearn"], [], kw =>
    if isoConfig kw then .ok (.obj "IsotonicRegression" []) else stuck
  | ["DataFrame", "pandas"], [rows], [("columns", cols)] => frameOf rows cols
  | ["where", "numpy", "jax"], [c, x, y], [] => where3 c x y
  | ["maximum", "numpy", "jax"], [x, y], [] => lift2 E.max x y
  | ["minimum", "numpy", "jax"], [x, y], [] => lift2 E.min x y
  | ["power", "numpy", "jax"], [x, y], [] => lift2 (E.pow L) x y
  | ["isnan", "numpy", "jax"], [x], [] => lift1 E.isnan x
  | ["asarray", "numpy", "jax"], [.e x], [("dtype", .lib ["float32", "numpy", "jax"])] => .ok (.e x.num)
  | ["sigmoid", "nn", "jax"], [x], [] => lift1 (E.fn (fun _ => true) L.sigmoid) x
  | ["tanh", "torch"], [x], [] => lift1 (E.fn (fun _ => true) L.tanh) x
  | ["pow", "torch"], [x, y], [] => lift2 (E.pow L) x y
  | ["log", "math", "tensorflow"], [x], [] => lift1 (E.fn (fun r => decide (0 < r)) L.log) x
  | ["cast", "tensorflow"], [x, .lib ["float32", "tensorflow"]], [] => lift1 E.num x
  | ["equal", "math", "tensorflow"], [x, y], [] => lift2 E.eq x y
  | ["Concatenate", "layers", "keras", "tensorflow"], [], [("axis", .e (.q r))] =>
    if r = 1 then .ok (.lib ["concat 1"]) else stuck
  | ["concat 1"], [.list xs], [] => match concat xs with
    | some (n, d, f) => .ok (.arr [n, d] fun ix => f (ix.getD 0 0) (ix.getD 1 0))
    | .none => stuck
  | p, xs, [] => match C.extern p xs with
    | some v => .ok v
    | .none => stuck
  | _, _, _ => stuck

/-- The last axis, written as `-1` or as the rank minus one. -/
def isLast (rank : Nat) (x : Val) : Bool :=
  match x with
  | .e x => x == .q (-1) || (0 < rank && x == .q ((rank - 1 : Nat) : Rat))
  | _ => false

def strIndex (x : String) : Nat → List Val → M Val
  | _, [] => exc "ValueError"
  | k, .str y :: r => if y = x then .ok (.e (.q (k : Nat))) else strIndex x (k + 1) r
  | _, _ => stuck

/-- A method of a library object. -/
def method (C : Ctx) (x : Val) (m : String) (pos : List Val) (kw : List (String × Val)) : M Val :=
  match m, x, pos, kw with
  | "astype", x, [.lib ["float32", "numpy", "jax"]], [] => lift1 E.num x
  | "to_numpy", .vec xs, [], [] => .ok (.vec xs)
  | "t", .tens [n, d] f, [], [] => .ok (.arr [d, n] fun ix => f [ix.getD 1 0, ix.getD 0 0])
  | "dim", .tens s _, [], [] => .ok (.e (.q s.length))
  | "clip", x, [], [("min", lo)] => lift2 E.max x lo
  | "norm", .tens s f, [], [("dim", d), ("keepdim", .e (.b true))] =>
    if isLast s.length d then reduceLast (vecE C.lib.norm) (.tens s f) else stuck
  | "mean", .tens s f, [d], [("keepdim", .e (.b true))] =>
    if isLast s.length d then reduceLast meanE (.tens s f) else stuck
  | "std", .tens s f, [d], [("keepdim", .e (.b true))] =>
    if isLast s.length d then reduceLast (vecE C.lib.std) (.tens s f) else stuck
  | "index", .tup xs, [.str s], [] => strIndex s 0 xs
  | "fit", .obj "IsotonicRegression" [], [.vec xs, .vec ys], [] =>
    if xs.length ≠ ys.length || xs.isEmpty then exc "ValueError"
    else .ok (.obj "IsotonicRegression" [("X", .vec xs), ("y", .vec ys)])
  | "predict", .obj "IsotonicRegression" [("X", .vec xs), ("y", .vec ys)], [.vec ts], [] =>
    match E.rats xs, E.rats ys, E.rats ts with
    | some xs, some ys, some ts => .ok (.vec ((C.lib.isotonic xs ys ts).map .q))
    | _, _, _ => stuck
  | _, _, _, _ => stuck

/-! ## Names -/

def findDef (x : String) : List Py → Option Py
  | [] => .none
  | s :: r => if (assigned s).contains x then some s else findDef x r

/-- `tensorflow.compat.v2` offers the same functions as `tensorflow` 2. -/
def alias : List String → List String
  | ["v2", "compat", "tensorflow"] => ["tensorflow"]
  | p => p
/-- What an import statement binds to `x`. -/
def imported (x : String) : Py → Option (List String)
  | .imp p (some _) => some (alias p)
  | .imp p .none => p.getLast?.map ([·])
  | .impFrom p ns => (ns.toList.findSome? fun
    | .impName y a => if a.getD y = x then some y else .none
    | _ => .none).map (· :: p)
  | _ => .none

inductive Global
  | val (v : Val)
  | code (e : Py)

def builtins : List String := ["max", "min", "filter", "getattr", "object"]

def globalOf (C : Ctx) (x : String) : Option Global :=
  match findDef x C.mod with
  | some s => match s with
    | .fn .. => some (.val (.glob x))
    | .cls .. => some (.val (.cls x))
    | .assign (.name _) e => some (.code e)
    | .annot _ _ e => if e = .nil then .none else some (.code e)
    | s => (imported x s).map fun p => .val (.lib p)
  | .none => if builtins.contains x then some (.val (.lib [x, "builtins"])) else .none

def findFn (x : String) : List Py → Option (Py × Py)
  | [] => .none
  | .fn y ps _ b :: r => if y = x then some (ps, b) else findFn x r
  | _ :: r => findFn x r

/-- Body of a class with no base class, or whose base is `object`. -/
def plainClass (C : Ctx) (c : String) : Option Py :=
  match findDef c C.mod with
  | some (.cls _ bases b) => if bases = .nil ∨ bases = .cons (.name "object") .nil then some b else .none
  | _ => .none

/-- Parameters and body of a method written in the class itself, whatever its base classes. -/
def methodOf (C : Ctx) (c m : String) : Option (Py × Py) :=
  match findDef c C.mod with
  | some (.cls _ _ b) => findFn m b.toList
  | _ => .none

/-- Methods of library objects. Any other attribute is `stuck`. -/
def methods : List String :=
  ["astype", "to_numpy", "t", "dim", "clip", "norm", "mean", "std", "index", "fit", "predict"]

def attrV (C : Ctx) (x : Val) (f : String) : M Val :=
  match x with
  | .lib p =>
    if p = ["math"] ∧ f = "pi" then .ok (.e (.q C.lib.pi))
    else match p with
      | [e, "recsys_pb2", "xai_proto"] => .ok (.e (.q (C.lib.enum e f)))
      | p => .ok (.lib (f :: p))
  | .obj c fs => match get f fs with
    | some v => .ok v
    | .none => if (methodOf C c f).isSome || c == "IsotonicRegression" && methods.contains f then
        .ok (.bound (.obj c fs) f) else stuck
  | .frame cols rows => if f = "size" then .ok (.e (.q (rows.length * cols.length : Nat))) else stuck
  | .vec xs => if f = "size" then .ok (.e (.q xs.length)) else lib (.vec xs)
  | .tens s g => lib (.tens s g)
  | .e x => lib (.e x)
  | .tup xs => lib (.tup xs)
  | _ => stuck
where lib (x : Val) : M Val := if methods.contains f then .ok (.bound x f) else stuck

/-! ## Evaluation -/

/-- A `filter` result may only be used at once, so it cannot be put in a tuple or list. -/
def noIter (xs : List Val) : M (List Val) :=
  if xs.all fun | .iter _ => false | _ => true then .ok xs else stuck

def storable : Val → Bool
  | .iter _ | .unbound | .all | .ell => false
  | _ => true

/-- Match arguments with parameters. `dflt` gives defaults. -/
def bindArgs (dflt : Py → M Val) : (kwonly : Bool) → List Py → List Val → List (String × Val) → M Env
  | _, [], [], [] => .ok []
  | _, .star :: ps, [], kw => bindArgs dflt true ps [] kw
  | false, .param x _ _ :: ps, v :: vs, kw => do
    if (get x kw).isSome || !storable v then return ← stuck
    return (x, v) :: (← bindArgs dflt false ps vs kw)
  | ko, .param x _ d :: ps, [], kw => do
    let v ← match get x kw with
      | some v => if storable v then .ok v else stuck
      | .none => if d = .nil then stuck else dflt d
    return (x, v) :: (← bindArgs dflt ko ps [] (kw.filter fun p => p.1 != x))
  | _, _, _, _ => stuck

/-- `x = v` and its relatives. A new attribute may be added to `self`, but not changed: other names
for the same object would see the change, and this evaluator copies. -/
def store (env : Env) (t : Py) (v : Val) (key : Val) : M Env :=
  if !storable v then stuck else
  match t with
  | .name x => .ok ((x, v) :: env)
  | .tup ns => match v with
    | .tup vs => go env ns.toList vs
    | _ => stuck
  | .attr (.name x) f => match get x env with
    | some (.obj c fs) => if (get f fs).isSome then stuck else .ok ((x, .obj c ((f, v) :: fs)) :: env)
    | _ => stuck
  | .sub (.name x) _ => match get x env, key, v with
    | some (.frame cols rows), .str c, .vec xs =>
      if (colIdx c cols).isSome then stuck
      else if xs.length = rows.length then
        .ok ((x, .frame (cols ++ [c]) (List.zipWith (fun r x => r ++ [x]) rows xs)) :: env)
      else exc "ValueError"
    | _, _, _ => stuck
  | _ => stuck
where go (env : Env) : List Py → List Val → M Env
  | [], [] => .ok env
  | .name x :: ns, v :: vs => if storable v then go ((x, v) :: env) ns vs else stuck
  | _, _ => stuck

inductive Flow
  | go (env : Env)
  | ret (v : Val)

mutual

/-- Evaluate an expression. `n` bounds the depth. Running out is `stuck`. -/
def eval (C : Ctx) (n : Nat) (env : Env) (e : Py) : M Val :=
  match n with
  | 0 => stuck
  | n+1 => match e with
    | .int k => .ok (.e (.q (k : Rat)))
    | .flt m x => .ok (.e (.q ((m : Rat) / ((10 ^ x : Nat) : Rat))))
    | .str s => .ok (.str s)
    | .none => .ok .none
    | .bool b => .ok (.e (.b b))
    | .ell => .ok .ell
    | .slice lo hi st => if lo = .nil ∧ hi = .nil ∧ st = .nil then .ok .all else stuck
    | .name x => match get x env with
      | some v => if v matches .unbound then stuck else .ok v
      | .none => match globalOf C x with
        | some (.val v) => .ok v
        | some (.code e) => eval C n [] e
        | .none => stuck
    | .un op a => do unV op (← eval C n env a)
    | .bin op a b => do
      let x ← eval C n env a
      let y ← eval C n env b
      binV C.lib op x y
    | .cmp op a b => do
      let x ← eval C n env a
      let y ← eval C n env b
      cmpV op x y
    | .and a b => do
      let x ← eval C n env a
      if ← truth x then eval C n env b else return x
    | .or a b => do
      let x ← eval C n env a
      if ← truth x then return x else eval C n env b
    | .ite c a b => do
      if ← truth (← eval C n env c) then eval C n env a else eval C n env b
    | .attr a f => do attrV C (← eval C n env a) f
    | .sub a i => do
      let x ← eval C n env a
      let i ← eval C n env i
      index x i
    | .tup es => return .tup (← noIter (← evals C n env es))
    | .lst es => return .list (← noIter (← evals C n env es))
    | .lam ps b => .ok (.fn ps (.cons (.ret b) .nil) env)
    | .comp elt x it => match x with
      | .name x => do
        let xs ← items (← eval C n env it)
        return .list (← noIter (← xs.mapM fun v => eval C n ((x, v) :: env) elt))
      | _ => stuck
    | .call f args => do
      let f ← eval C n env f
      let (pos, kw) ← evalArgs C n env args
      apply C n f pos kw
    | _ => stuck

def evals (C : Ctx) (n : Nat) (env : Env) (es : Py) : M (List Val) :=
  match n with
  | 0 => stuck
  | n+1 => match es with
    | .nil => .ok []
    | .cons e es => do
      let v ← eval C n env e
      return v :: (← evals C n env es)
    | _ => stuck

/-- Positional arguments, then keyword arguments. -/
def evalArgs (C : Ctx) (n : Nat) (env : Env) (es : Py) : M (List Val × List (String × Val)) :=
  match n with
  | 0 => stuck
  | n+1 => match es with
    | .nil => .ok ([], [])
    | .cons e es => match e with
      | .kwarg x e => do
        let v ← eval C n env e
        let (pos, kw) ← evalArgs C n env es
        if pos.isEmpty && (get x kw).isNone then return ([], (x, v) :: kw) else stuck
      | e => do
        let v ← eval C n env e
        let (pos, kw) ← evalArgs C n env es
        return (v :: pos, kw)
    | _ => stuck

def apply (C : Ctx) (n : Nat) (f : Val) (pos : List Val) (kw : List (String × Val)) : M Val :=
  match n with
  | 0 => stuck
  | n+1 => match f with
    | .fn ps body cenv => do run C n body ((← bindArgs (fun _ => stuck) false ps.toList pos kw)) cenv
    | .glob g => match findDef g C.mod with
      | some (.fn _ ps _ body) => do run C n body (← bindArgs (eval C n []) false ps.toList pos kw) []
      | _ => stuck
    | .cls c => match (plainClass C c).bind fun b => findFn "__init__" b.toList with
      | some (ps, body) => do
        let env ← bindArgs (eval C n []) false ps.toList (.obj c [] :: pos) kw
        match ← exec C n (env ++ (assigned body).map (·, .unbound)) body with
        | .go env => match get "self" env with
          | some v => return v
          | .none => stuck
        | .ret _ => stuck
      | .none => stuck
    | .bound x m => match x with
      | .obj c fs => match methodOf C c m with
        | some (ps, body) => do
          run C n body (← bindArgs (eval C n []) false ps.toList (.obj c fs :: pos) kw) []
        | .none => method C (.obj c fs) m pos kw
      | x => method C x m pos kw
    | .lib p =>
      if p = ["filter", "builtins"] then match pos, kw with
        | [f, xs], [] => do
          let xs ← items xs
          return .iter (← xs.filterM fun v => do truth (← apply C n f [v] []))
        | _, _ => stuck
      else if p = ["getattr", "builtins"] then match pos, kw with
        | [.obj _ fs, .str f], [] => match get f fs with
          | some v => return v
          | .none => stuck
        | _, _ => stuck
      else prim C p pos kw
    | _ => stuck

/-- Run a function body. Names that the body assigns are local from the start. -/
def run (C : Ctx) (n : Nat) (body : Py) (args cenv : Env) : M Val :=
  match n with
  | 0 => stuck
  | n+1 => do
    match ← exec C n (args ++ ((assigned body).map (·, .unbound) ++ cenv)) body with
    | .ret v => return v
    | .go _ => return .none

def exec (C : Ctx) (n : Nat) (env : Env) (ss : Py) : M Flow :=
  match n with
  | 0 => stuck
  | n+1 => match ss with
    | .nil => .ok (.go env)
    | .cons s ss => do
      match ← stmt C n env s with
      | .go env => exec C n env ss
      | .ret v => return .ret v
    | _ => stuck

def stmt (C : Ctx) (n : Nat) (env : Env) (s : Py) : M Flow :=
  match n with
  | 0 => stuck
  | n+1 => match s with
    | .assign t e => do
      let v ← eval C n env e
      let k ← match t with
        | .sub _ i => eval C n env i
        | _ => .ok .none
      return .go (← store env t v k)
    | .ret e => do
      let v ← eval C n env e
      if storable v then return .ret v else stuck
    | .ifs c a b => do
      if ← truth (← eval C n env c) then exec C n env a else exec C n env b
    | .fn f ps _ body => if ps.toList.all fun | .param _ _ d => d == .nil | _ => false then
        .ok (.go ((f, .fn ps body env) :: env)) else stuck
    | .raise _ => exc "raise"
    | .assert c _ => do
      if ← truth (← eval C n env c) then return .go env else exc "AssertionError"
    | .pass => .ok (.go env)
    | _ => stuck

end

/-- Call a module-level function. The bound on depth is generous for every function used here. -/
def call (C : Ctx) (f : String) (pos : List Val) (kw : List (String × Val) := []) : M Val :=
  apply C 200 (.glob f) pos kw
/-- Call a method on an object whose fields are given. -/
def callMethod (C : Ctx) (c : String) (fields : List (String × Val)) (m : String) (pos : List Val) : M Val :=
  apply C 200 (.bound (.obj c fields) m) pos []

end PythonBridge
