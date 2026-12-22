import Bridge.Syntax

/-!
A dynamic semantics for the parsed Rust fragment.

`eval` is a total function by structural recursion on syntax. It threads a
stack of variables, so mutation, early return, `break` and `?` behave as in
Rust. Three outcomes matter to the theorems:

* `ok v s`  the expression finished with value `v`,
* `panic`   Rust would panic, or a checked integer operation overflowed,
* `stuck`   the fragment gives no meaning to this program.

Every bridge theorem states an `ok` result, so it also rules out the other two.
This is about `eval`, which a reader must compare with Rust. See
`notes/SemanticsAudit.md` for an independent audit. Where the model cannot tell
what Rust does, it is meant to be `stuck`: an unlinked constant, a comparison it
does not define, or arithmetic on two untyped literals that leaves `0..128`.

`eval` gives these outcomes to any tree. They are meant to be Rust's only for trees
that `parseItem` returns, because `accepts` refuses some programs that `eval` would
get wrong.

Floating point is a parameter. `FloatModel F` lists the operations used and
assumes no law about them. A theorem about every model `fm`, with no hypothesis on
`fm`, holds for exact rationals and for any model of `f64`. A theorem with a
hypothesis on `fm` holds only where that hypothesis does. `Sortable fm` in
`Pool.lean` asks for an order on every value of `F`. NaN has none, so no faithful
model of `f64` satisfies it, and `pool_eq`, `multipliers_eq`, `adjusted_eq` and
`scores_eq` say nothing about `f64`, not even for finite scores.
`MachineBridge.lean` proves versions that need an order on the pool's scores only.
-/
namespace Bridge

inductive IntTy
  | u8 | u32 | u64 | u128 | usize | i32 | i64
  /-- A literal whose type is fixed by its context. -/
  | lit
  deriving DecidableEq, Repr

def IntTy.lo : IntTy → Int
  | .i32 => -2^31 | .i64 => -2^63 | .lit => -2^127 | _ => 0

def IntTy.hi : IntTy → Int
  | .u8 => 2^8 | .u32 => 2^32 | .u64 => 2^64 | .usize => 2^64 | .u128 => 2^128
  | .i32 => 2^31 | .i64 => 2^63 | .lit => 2^127

/-- Decides the range by `Nat.ble`, which stops at once on a variable. The
default instance makes the kernel count down from `2 ^ 128`. -/
def IntTy.fits (t : IntTy) : Int → Bool
  | .ofNat n => Nat.ble (n + 1) t.hi.toNat
  | .negSucc n => Nat.ble (n + 1) (-t.lo).toNat

theorem IntTy.fits_iff (t : IntTy) (n : Int) : t.fits n = true ↔ t.lo ≤ n ∧ n < t.hi := by
  have h : t.lo ≤ 0 ∧ 0 < t.hi := by cases t <;> simp [lo, hi]
  cases n <;> simp only [fits, Nat.ble_eq, Int.ofNat_eq_natCast] <;> omega

def IntTy.fitsDec (t : IntTy) (n : Int) : Decidable (t.lo ≤ n ∧ n < t.hi) :=
  decidable_of_decidable_of_iff (t.fits_iff n)

structure FloatModel (F : Type) where
  /-- The value of the literal `m / 10^e`. -/
  lit : Nat → Nat → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → F
  neg : F → F
  lt : F → F → Bool
  le : F → F → Bool
  eq : F → F → Bool
  max : F → F → F
  min : F → F → F
  powf : F → F → F
  finite : F → Bool
  nan : F → Bool
  negInf : F
  ofInt : Int → F
  total : F → F → Ordering
  /-- What `Iterator::sum` starts from. -/
  sum0 : F

mutual
inductive Val (F : Type)
  | bool (b : Bool)
  | int (t : IntTy) (n : Int)
  | flt (x : F)
  | str (s : String)
  | none
  | some (v : Val F)
  /-- `Vec`, slice, array, or a fully evaluated iterator. -/
  | list (vs : List (Val F))
  | tup (vs : List (Val F))
  | struct (name : String) (fields : List (String × Val F))
  | ctor (name : String) (args : List (Val F))
  | set (vs : List (Val F))
  | map (es : List (Val F × Val F))
  /-- `&mut` place: stack level and path. Shared references are plain values. -/
  | ref (level : Nat) (path : List (Proj F))
  | closure (captured : List (String × Val F))
inductive Proj (F : Type)
  | fld (f : String)
  | idx (i : Nat)
  | key (k : Val F)
  | slice (lo hi : Nat)
end

variable {F : Type}

abbrev Val.unit : Val F := .tup []
abbrev Env (F : Type) := List (String × Val F)

inductive Res (F α : Type)
  | ok (a : α) (s : Env F)
  | ret (v : Val F) (s : Env F)
  | brk (s : Env F)
  | cont (s : Env F)
  | panic
  | stuck (why : String)

def Res.bind {α β} : Res F α → (α → Env F → Res F β) → Res F β
  | .ok a s, f => f a s
  | .ret v s, _ => .ret v s
  | .brk s, _ => .brk s
  | .cont s, _ => .cont s
  | .panic, _ => .panic
  | .stuck w, _ => .stuck w

/-- Drop variables above stack height `n`. -/
def popTo (n : Nat) (s : Env F) : Env F := s.drop (s.length - n)

def Res.pop {α} (n : Nat) : Res F α → Res F α
  | .ok a s => .ok a (popTo n s)
  | .ret v s => .ret v (popTo n s)
  | .brk s => .brk (popTo n s)
  | .cont s => .cont (popTo n s)
  | .panic => .panic
  | .stuck w => .stuck w

/-- `return` inside a closure leaves the closure only. -/
def Res.unret : Res F (Val F) → Res F (Val F)
  | .ret v s => .ok v s
  | .brk _ | .cont _ => .stuck "loop control in closure"
  | r => r

def need {α} (o : Option α) (s : Env F) (w : String) : Res F α :=
  match o with | .some a => .ok a s | .none => .stuck w

def orPanic {α} (o : Option α) (s : Env F) : Res F α :=
  match o with | .some a => .ok a s | .none => .panic

/-! ## Places -/

def tupIdx (f : String) : Option Nat :=
  if f = "0" then some 0 else if f = "1" then some 1 else if f = "2" then some 2
  else f.toNat?

/-- The field name of component `i` of a tuple. -/
def tupName (i : Nat) : String :=
  if i = 0 then "0" else if i = 1 then "1" else if i = 2 then "2" else toString i

def assoc {α} (k : String) : List (String × α) → Option α
  | [] => .none
  | (x, v) :: t => if x = k then .some v else assoc k t

def setAssoc {α} (k : String) (v : α) : List (String × α) → Option (List (String × α))
  | [] => .none
  | (x, u) :: t =>
    if x = k then .some ((x, v) :: t) else (setAssoc k v t).map ((x, u) :: ·)

def find (x : String) : Env F → Option (Nat × Val F)
  | [] => .none
  | (y, v) :: t => if y = x then .some (t.length, v) else find x t

def atLevel (l : Nat) : Env F → Option (Val F)
  | [] => .none
  | (_, v) :: t => if t.length = l then .some v else atLevel l t

def setLevel (l : Nat) (v : Val F) : Env F → Env F
  | [] => []
  | (x, u) :: t => if t.length = l then (x, v) :: t else (x, u) :: setLevel l v t

def unify (a b : IntTy) : Option IntTy :=
  if a = b then .some a else if a = .lit then .some b
  else if b = .lit then .some a else .none

/-- Derived `PartialEq`. `none` if the fragment does not define the comparison. -/
def valEq (fm : FloatModel F) : Val F → Val F → Option Bool
  | .int t a, .int u b => (unify t u).map fun _ => decide (a = b)
  | .bool a, .bool b => .some (a == b)
  | .str a, .str b => .some (decide (a = b))
  | .flt a, .flt b => .some (fm.eq a b)
  | .none, .none => .some true
  | .some a, .some b => valEq fm a b
  | .none, .some _ => .some false
  | .some _, .none => .some false
  | .ctor a [], .ctor b [] => .some (decide (a = b))
  | _, _ => .none

def eqTrue (fm : FloatModel F) (a b : Val F) : Bool := valEq fm a b == .some true

def lookupKey (fm : FloatModel F) (k : Val F) : List (Val F × Val F) → Option (Val F)
  | [] => .none
  | (x, v) :: t => if eqTrue fm x k then .some v else lookupKey fm k t

def setKey (fm : FloatModel F) (k v : Val F) :
    List (Val F × Val F) → Option (List (Val F × Val F))
  | [] => .none
  | (x, u) :: t =>
    if eqTrue fm x k then .some ((x, v) :: t) else (setKey fm k v t).map ((x, u) :: ·)

def readP (fm : FloatModel F) : List (Proj F) → Val F → Option (Val F)
  | [], v => .some v
  | .fld f :: p, .struct _ fs => (assoc f fs).bind (readP fm p)
  | .fld f :: p, .tup vs => ((tupIdx f).bind (vs[·]?)).bind (readP fm p)
  | .idx i :: p, .list vs => vs[i]?.bind (readP fm p)
  | .key k :: p, .map es => (lookupKey fm k es).bind (readP fm p)
  | .slice lo hi :: p, .list vs => readP fm p (.list ((vs.take hi).drop lo))
  | _, _ => .none

def writeP (fm : FloatModel F) (new : Val F) : List (Proj F) → Val F → Option (Val F)
  | [], _ => .some new
  | .fld f :: p, .struct n fs =>
    (assoc f fs).bind fun u => (writeP fm new p u).bind fun u =>
      (setAssoc f u fs).map (.struct n)
  | .fld f :: p, .tup vs =>
    (tupIdx f).bind fun i => vs[i]?.bind fun u =>
      (writeP fm new p u).map fun u => .tup (vs.set i u)
  | .idx i :: p, .list vs =>
    vs[i]?.bind fun u => (writeP fm new p u).map fun u => .list (vs.set i u)
  | .key k :: p, .map es =>
    (lookupKey fm k es).bind fun u => (writeP fm new p u).bind fun u =>
      (setKey fm k u es).map .map
  | _, _ => .none

/-- Indexing below a sub-slice addresses the underlying vector. -/
def addProj (p : List (Proj F)) (q : Proj F) : List (Proj F) :=
  match p.getLast?, q with
  | .some (.slice lo _), .idx i => p.dropLast ++ [.idx (lo + i)]
  | _, _ => p ++ [q]

abbrev Place (F : Type) := Nat × List (Proj F)

def readPl (fm : FloatModel F) (pl : Place F) (s : Env F) : Option (Val F) :=
  (atLevel pl.1 s).bind (readP fm pl.2)

def writePl (fm : FloatModel F) (pl : Place F) (v : Val F) (s : Env F) : Option (Env F) :=
  (atLevel pl.1 s).bind fun u => (writeP fm v pl.2 u).map fun u => setLevel pl.1 u s

/-- Auto-dereference. -/
def rd (fm : FloatModel F) (s : Env F) : Val F → Option (Val F)
  | .ref l p => readPl fm (l, p) s
  | v => .some v

/-! ## Operators -/

def mkInt (t : IntTy) (n : Int) : Option (Val F) :=
  @ite _ (t.lo ≤ n ∧ n < t.hi) (t.fitsDec n) (.some (.int t n)) .none

/-- `a op b`. Integer overflow and division by zero panic. -/
def arith (fm : FloatModel F) (op : String) (a b : Val F) (s : Env F) : Res F (Val F) :=
  match a, b with
  | .int t x, .int u y =>
    match unify t u with
    | .none => .stuck "integer types"
    | .some t =>
      if op = "+" then orPanic (mkInt t (x + y)) s
      else if op = "-" then orPanic (mkInt t (x - y)) s
      else if op = "*" then orPanic (mkInt t (x * y)) s
      else if op = "/" then if y = 0 then .panic else orPanic (mkInt t (x.tdiv y)) s
      else if op = "%" then if y = 0 then .panic else orPanic (mkInt t (x.tmod y)) s
      else if op = "<" then .ok (.bool (decide (x < y))) s
      else if op = "<=" then .ok (.bool (decide (x ≤ y))) s
      else if op = ">" then .ok (.bool (decide (y < x))) s
      else if op = ">=" then .ok (.bool (decide (y ≤ x))) s
      else .stuck op
  | .flt x, .flt y =>
    if op = "+" then .ok (.flt (fm.add x y)) s
    else if op = "-" then .ok (.flt (fm.sub x y)) s
    else if op = "*" then .ok (.flt (fm.mul x y)) s
    else if op = "/" then .ok (.flt (fm.div x y)) s
    else if op = "<" then .ok (.bool (fm.lt x y)) s
    else if op = "<=" then .ok (.bool (fm.le x y)) s
    else if op = ">" then .ok (.bool (fm.lt y x)) s
    else if op = ">=" then .ok (.bool (fm.le y x)) s
    else .stuck op
  | _, _ => .stuck op

/-- Both operands are integers of unstated type. Rust infers a type this model
does not know, so the result must fit every integer type. -/
def litArith (fm : FloatModel F) (op : String) (x y : Int) (s : Env F) : Res F (Val F) :=
  match arith fm op (.int .lit x) (.int .lit y) s with
  | .ok (.int _ r) s =>
    if 0 ≤ r ∧ r < 128 ∧ 0 ≤ y then .ok (.int .lit r) s else .stuck "literal type"
  | .ok v s => .ok v s
  | .panic => if y = 0 then .panic else .stuck "literal type"
  | _ => .stuck "literal type"

/-- `a op b` as evaluated. `T::MIN % -1` panics in Rust although the
mathematical remainder is `0`. -/
def arithL (fm : FloatModel F) (op : String) (a b : Val F) (s : Env F) : Res F (Val F) :=
  match a, b with
  | .int .lit x, .int .lit y => litArith fm op x y s
  | .int t x, .int u y =>
    if op = "%" ∧ y = -1 ∧ (unify t u).any (fun t => x == t.lo) then .panic
    else arith fm op a b s
  | _, _ => arith fm op a b s

def binop (fm : FloatModel F) (op : String) (a b : Val F) (s : Env F) : Res F (Val F) :=
  if op = "==" then need ((valEq fm a b).map .bool) s "=="
  else if op = "!=" then need ((valEq fm a b).map fun r => .bool !r) s "!="
  else arithL fm op a b s

def intTyOf (n : String) : Option IntTy :=
  if n = "u64" then .some .u64 else if n = "usize" then .some .usize
  else if n = "i64" then .some .i64 else if n = "u32" then .some .u32
  else if n = "i32" then .some .i32 else if n = "u128" then .some .u128
  else if n = "u8" then .some .u8 else .none

/-- Two's complement wrap-around, as in `x as T`. -/
def wrap (t : IntTy) (n : Int) : Int := (n - t.lo) % (t.hi - t.lo) + t.lo

def castV (fm : FloatModel F) (ty : String) : Val F → Option (Val F)
  | .int _ n =>
    if ty = "f64" then .some (.flt (fm.ofInt n))
    else (intTyOf ty).map fun t => .int t (wrap t n)
  | _ => .none

/-- What a type annotation decides: the type of integer literals, and which
collection `collect` builds. -/
def coerce : Rs → Val F → Val F
  | .ty n as, v => match v with
    | .int .lit k => match intTyOf n with
      | .some t => if t.fits k then .int t k else v
      | .none => v
    | .list vs =>
      if n = "HashSet" then .set vs else if n = "FxHashSet" then .set vs else v
    | .some u => match as with | .cons t _ => .some (coerce t u) | _ => v
    | _ => v
  | .addr t, v => coerce t v
  | _, v => v

def emptySum (fm : FloatModel F) : Val F → Val F
  | .int .lit _ => .flt fm.sum0
  | v => v

/-- `coerce`, where an integer literal of type `f64` can only be the sum of an
empty iterator, whose element type `sum` cannot see. -/
def coerceF (fm : FloatModel F) (t : Rs) (v : Val F) : Val F :=
  match t with
  | .ty n _ => if n = "f64" then emptySum fm v else coerce t v
  | _ => coerce t v

def ordV (o : Ordering) : Val F :=
  match o with
  | .lt => .ctor "Ordering::Less" []
  | .eq => .ctor "Ordering::Equal" []
  | .gt => .ctor "Ordering::Greater" []

def toOrd : Val F → Option Ordering
  | .ctor n [] =>
    if n = "Ordering::Less" then .some .lt else if n = "Ordering::Equal" then .some .eq
    else if n = "Ordering::Greater" then .some .gt else .none
  | _ => .none

def partialCmp (fm : FloatModel F) (x y : F) : Option Ordering :=
  match fm.le x y, fm.le y x with
  | true, true => .some .eq
  | true, false => .some .lt
  | false, true => .some .gt
  | false, false => .none

/-! ## Closures and iterators -/

inductive Arg (F : Type)
  | val (v : Val F)
  /-- `pure` records that the closure body has no syntactic side effect. -/
  | fn (pure : Bool) (f : List (Val F) → Env F → Res F (Val F))

abbrev Fun (F : Type) := List (Val F) → Env F → Res F (Val F)

/-- Elements visited by iteration. Hash collections have no defined order, so
iterating over one is `stuck`. -/
def iterOf (fm : FloatModel F) (s : Env F) : Val F → Option (List (Val F))
  | .list vs => .some vs
  | .none => .some []
  | .some v => .some [v]
  | .ref l p => match readPl fm (l, p) s with
    | .some (.list vs) => .some ((List.range vs.length).map fun i => .ref l (addProj p (.idx i)))
    | _ => .none
  | _ => .none

def forLoop (f : Val F → Env F → Res F (Val F)) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok .unit s
  | v :: vs, s => match f v s with
    | .ok _ s => forLoop f vs s
    | .cont s => forLoop f vs s
    | .brk s => .ok .unit s
    | .ret v s => .ret v s
    | .panic => .panic
    | .stuck w => .stuck w

def mapF (f : Fun F) : List (Val F) → Env F → Res F (List (Val F))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun u s => (mapF f vs s).bind fun us s => .ok (u :: us) s

def asBool (v : Val F) (s : Env F) : Res F Bool :=
  match v with | .bool b => .ok b s | _ => .stuck "bool"

/-- Split by a predicate, called once per element in order. -/
def splitF (f : Fun F) : List (Val F) → Env F → Res F (List (Val F) × List (Val F))
  | [], s => .ok ([], []) s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      (splitF f vs s).bind fun (l, r) s => .ok (if b then (v :: l, r) else (l, v :: r)) s

def anyF (f : Fun F) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok (.bool false) s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      if b then .ok (.bool true) s else anyF f vs s

def allF (f : Fun F) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok (.bool true) s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      if b then allF f vs s else .ok (.bool false) s

def findF (f : Fun F) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok .none s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      if b then .ok (.some v) s else findF f vs s

/-- Stops at the first element for which the closure returns `Some`. -/
def findMapF (f : Fun F) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok .none s
  | v :: vs, s => (f [v] s).bind fun u s => match u with
      | .none => findMapF f vs s
      | .some u => .ok (.some u) s
      | _ => .stuck "find_map"

def positionF (f : Fun F) (i : Nat) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok .none s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      if b then .ok (.some (.int .usize i)) s else positionF f (i+1) vs s

def catOptions : List (Val F) → Option (List (Val F))
  | [] => .some []
  | .none :: vs => catOptions vs
  | .some v :: vs => (catOptions vs).map (v :: ·)
  | _ => .none

def foldF (f : Fun F) : Val F → List (Val F) → Env F → Res F (Val F)
  | a, [], s => .ok a s
  | a, v :: vs, s => (f [a, v] s).bind fun a s => foldF f a vs s

def asFlts : List (Val F) → Option (List F)
  | [] => .some []
  | .flt x :: vs => (asFlts vs).map (x :: ·)
  | _ => .none

def sumInts (fm : FloatModel F) (s : Env F) : Val F → List (Val F) → Res F (Val F)
  | a, [] => .ok a s
  | a, v :: vs => (arithL fm "+" a v s).bind fun a _ => sumInts fm s a vs

def sumV (fm : FloatModel F) (vs : List (Val F)) (s : Env F) : Res F (Val F) :=
  match vs with
  | .flt _ :: _ => need ((asFlts vs).map fun xs => .flt (xs.foldl fm.add fm.sum0)) s "sum"
  | _ => sumInts fm s (.int .lit 0) vs

def minInt : List (Val F) → Option (Option (IntTy × Int))
  | [] => .some .none
  | .int t n :: vs => (minInt vs).map fun
    | .none => .some (t, n)
    | .some (_, m) => .some (t, min n m)
  | _ => .none

/-- The comparator behind `sort_by`, run in the environment of the call. -/
def cmpOf (f : Fun F) (s : Env F) (a b : Val F) : Option Ordering :=
  match f [a, b] s with
  | .ok o _ => toOrd o
  | _ => .none

/-- Rust specifies `sort_by` only for a total order on the elements. -/
def totalOn {α} (c : α → α → Option Ordering) (l : List α) : Bool :=
  (l.all fun a => l.all fun b =>
    (c a b).isSome && c b a == (c a b).map Ordering.swap) &&
  l.all fun a => l.all fun b => l.all fun d =>
    !(c a b != .some .gt && c b d != .some .gt) || c a d != .some .gt

/-- Stable sort. `stuck` where Rust leaves the order unspecified. -/
def sortV (c : Val F → Val F → Option Ordering) (l : List (Val F)) : Option (List (Val F)) :=
  if totalOn c l then .some (l.mergeSort fun a b => c a b != .some .gt) else .none

/-- Rust runs the closure of a lazy adaptor only for the elements consumed, so a
panic here need not happen there. -/
def Res.lazy {α} : Res F α → Res F α
  | .panic => .stuck "lazy panic"
  | r => r

/-! ## Library functions -/

def vArgs : List (Arg F) → Option (List (Val F))
  | [] => .some []
  | .val v :: as => (vArgs as).map (v :: ·)
  | _ => .none

def containsV (fm : FloatModel F) (vs : List (Val F)) (k : Val F) : Bool :=
  vs.any fun v => eqTrue fm v k

def insertAll (fm : FloatModel F) : List (Val F) → List (Val F) → List (Val F)
  | vs, [] => vs
  | vs, k :: ks => insertAll fm (if containsV fm vs k then vs else vs ++ [k]) ks

/-- Free and associated functions of the standard library. -/
def libFn (fm : FloatModel F) (n : String) (as : List (Val F)) (s : Env F) : Res F (Val F) :=
  if n = "Vec::new" then .ok (.list []) s
  else if n = "Vec::with_capacity" then .ok (.list []) s
  else if n = "HashSet::new" then .ok (.set []) s
  else if n = "HashSet::with_capacity" then .ok (.set []) s
  else if n = "FxHashMap::default" then .ok (.map []) s
  else if n = "FxHashMap::with_capacity_and_hasher" then .ok (.map []) s
  else if n = "Default::default" then .ok (.ctor "Default::default" []) s
  else if n = "iter::once" then .ok (.list as) s
  else if n = "f64::from" then match as with
    | [.int _ k] => .ok (.flt (fm.ofInt k)) s
    | _ => .stuck n
  else if n = "mem::replace" then match as with
    | [.ref l p, v] => match readPl fm (l, p) s, writePl fm (l, p) v s with
      | .some old, .some s => .ok old s
      | _, _ => .stuck n
    | _ => .stuck n
  else .stuck n

/-- A value that means something only in the function that made it: a `&mut`, or
the state of a closure whose code is in `Ctx.clos`. -/
def isRef : Val F → Bool
  | .ref .. => true
  | .closure _ => true
  | _ => false

/-- Every comparison between `k` and the stored keys is defined. -/
def keysOk (fm : FloatModel F) (ks : List (Val F)) (k : Val F) : Bool :=
  ks.all fun x => (valEq fm x k).isSome

def keyedAt (fm : FloatModel F) : Val F → List (Arg F) → Bool
  | .list vs, .val k :: _ => keysOk fm vs k
  | .set vs, .val k :: _ => keysOk fm vs k
  | .map es, .val k :: _ => keysOk fm (es.map (·.1)) k
  | _, _ => true

/-- Checked before a lookup, whose helpers read an undefined comparison as
"different". -/
def keyed (fm : FloatModel F) (m : String) (v : Val F) (as : List (Arg F)) : Bool :=
  if m = "contains" ∨ m = "insert" ∨ m = "entry" ∨ m = "get_mut" ∨ m = "get" then
    keyedAt fm v as
  else true

abbrev Meth (F : Type) := FloatModel F → Val F → List (Arg F) → Env F → Res F (Val F)

namespace M
def same : Meth F := fun _ v _ s => .ok v s
/-- `iter`, `into_iter`. -/
def iter : Meth F := fun fm v _ s => need ((iterOf fm s v).map .list) s "iter"
def len : Meth F
  | _, .list vs, _, s => .ok (.int .usize vs.length) s
  | _, _, _, _ => .stuck "len"
def isEmpty : Meth F
  | _, .list vs, _, s => .ok (.bool vs.isEmpty) s
  | _, _, _, _ => .stuck "is_empty"
def isSome : Meth F
  | _, .some _, _, s => .ok (.bool true) s
  | _, .none, _, s => .ok (.bool false) s
  | _, _, _, _ => .stuck "is_some"
def isNone : Meth F
  | _, .some _, _, s => .ok (.bool false) s
  | _, .none, _, s => .ok (.bool true) s
  | _, _, _, _ => .stuck "is_none"
def unwrap : Meth F
  | _, .some v, _, s => .ok v s
  | _, .none, _, _ => .panic
  | _, _, _, _ => .stuck "unwrap"
def unwrapOr : Meth F
  | _, .some v, _, s => .ok v s
  | _, .none, [.val d], s => .ok d s
  | _, _, _, _ => .stuck "unwrap_or"
def unwrapOrElse : Meth F
  | _, .some v, _, s => .ok v s
  | _, .none, [.fn _ f], s => f [] s
  | _, _, _, _ => .stuck "unwrap_or_else"
def isSomeAnd : Meth F
  | _, .some v, [.fn _ f], s => f [v] s
  | _, .none, _, s => .ok (.bool false) s
  | _, _, _, _ => .stuck "is_some_and"
def isNoneOr : Meth F
  | _, .some v, [.fn _ f], s => f [v] s
  | _, .none, _, s => .ok (.bool true) s
  | _, _, _, _ => .stuck "is_none_or"
def orElse : Meth F
  | _, .some v, _, s => .ok (.some v) s
  | _, .none, [.fn _ f], s => f [] s
  | _, _, _, _ => .stuck "or_else"
def andThen : Meth F
  | _, .some v, [.fn _ f], s => f [v] s
  | _, .none, _, s => .ok .none s
  | _, _, _, _ => .stuck "and_then"
def mapOr : Meth F
  | _, .some v, [_, .fn _ f], s => f [v] s
  | _, .none, [.val d, _], s => .ok d s
  | _, _, _, _ => .stuck "map_or"
/-- `Option::map`, or `Iterator::map` with a side-effect-free closure. Rust
runs iterator closures lazily, so an effect there is `stuck`. -/
def map : Meth F
  | _, .some v, [.fn _ f], s => (f [v] s).bind fun u s => .ok (.some u) s
  | _, .none, _, s => .ok .none s
  | _, .list vs, [.fn true f], s => (mapF f vs s).lazy.bind fun us s => .ok (.list us) s
  | _, _, _, _ => .stuck "map"
def filter : Meth F
  | _, .some v, [.fn _ f], s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      .ok (if b then .some v else .none) s
  | _, .none, _, s => .ok .none s
  | _, .list vs, [.fn true f], s =>
    (splitF f vs s).lazy.bind fun p s => .ok (.list p.1) s
  | _, _, _, _ => .stuck "filter"
def filterMap : Meth F
  | _, .list vs, [.fn true f], s => (mapF f vs s).lazy.bind fun us s =>
      need ((catOptions us).map .list) s "filter_map"
  | _, _, _, _ => .stuck "filter_map"
def any : Meth F
  | _, .list vs, [.fn _ f], s => anyF f vs s
  | _, _, _, _ => .stuck "any"
def all : Meth F
  | _, .list vs, [.fn _ f], s => allF f vs s
  | _, _, _, _ => .stuck "all"
def findMap : Meth F
  | _, .list vs, [.fn _ f], s => findMapF f vs s
  | _, _, _, _ => .stuck "find_map"
def findM : Meth F
  | _, .list vs, [.fn _ f], s => findF f vs s
  | _, _, _, _ => .stuck "find"
def position : Meth F
  | _, .list vs, [.fn _ f], s => positionF f 0 vs s
  | _, _, _, _ => .stuck "position"
def partition : Meth F
  | _, .list vs, [.fn _ f], s =>
    (splitF f vs s).bind fun p s => .ok (.tup [.list p.1, .list p.2]) s
  | _, _, _, _ => .stuck "partition"
def fold : Meth F
  | _, .list vs, [.val a, .fn _ f], s => foldF f a vs s
  | _, _, _, _ => .stuck "fold"
def enumerate : Meth F
  | _, .list vs, _, s =>
    .ok (.list (vs.zipIdx.map fun (v, i) => .tup [.int .usize (i : Nat), v])) s
  | _, _, _, _ => .stuck "enumerate"
def zip : Meth F
  | fm, .list vs, [.val w], s =>
    need ((iterOf fm s w).map fun us => .list (List.zipWith (fun a b => .tup [a, b]) vs us)) s "zip"
  | _, _, _, _ => .stuck "zip"
def chain : Meth F
  | fm, .list vs, [.val w], s => need ((iterOf fm s w).map fun us => .list (vs ++ us)) s "chain"
  | _, _, _, _ => .stuck "chain"
def take : Meth F
  | _, .list vs, [.val (.int _ n)], s => .ok (.list (vs.take n.toNat)) s
  | _, _, _, _ => .stuck "take"
def first : Meth F
  | _, .list [], _, s => .ok .none s
  | _, .list (v :: _), _, s => .ok (.some v) s
  | _, _, _, _ => .stuck "first"
def contains : Meth F
  | fm, .set vs, [.val k], s => .ok (.bool (containsV fm vs k)) s
  | fm, .list vs, [.val k], s => .ok (.bool (containsV fm vs k)) s
  | _, _, _, _ => .stuck "contains"
def sum : Meth F
  | fm, .list vs, _, s => sumV fm vs s
  | _, _, _, _ => .stuck "sum"
def max : Meth F
  | fm, .flt x, [.val (.flt y)], s => .ok (.flt (fm.max x y)) s
  | _, _, _, _ => .stuck "max"
def min : Meth F
  | fm, .flt x, [.val (.flt y)], s => .ok (.flt (fm.min x y)) s
  | _, .int t x, [.val (.int u y)], s =>
    need ((unify t u).map fun t => .int t (if y < x then y else x)) s "min"
  | _, .list vs, [], s =>
    need ((minInt vs).map fun | .none => .none | .some (t, n) => .some (.int t n)) s "min"
  | _, _, _, _ => .stuck "min"
/-- `f64::clamp` as in core: it panics unless `lo <= hi`. -/
def clamp : Meth F
  | fm, .flt x, [.val (.flt lo), .val (.flt hi)], s =>
    if fm.le lo hi then
      let x := if fm.lt x lo then lo else x
      .ok (.flt (if fm.lt hi x then hi else x)) s
    else .panic
  | _, _, _, _ => .stuck "clamp"
def powf : Meth F
  | fm, .flt x, [.val (.flt y)], s => .ok (.flt (fm.powf x y)) s
  | _, _, _, _ => .stuck "powf"
def isFinite : Meth F
  | fm, .flt x, _, s => .ok (.bool (fm.finite x)) s
  | _, _, _, _ => .stuck "is_finite"
def cmp : Meth F
  | _, .int _ x, [.val (.int _ y)], s => .ok (ordV (compare x y)) s
  | _, _, _, _ => .stuck "cmp"
def partialCmp : Meth F
  | fm, .flt x, [.val (.flt y)], s =>
    .ok (match Bridge.partialCmp fm x y with | .some o => .some (ordV o) | .none => .none) s
  | _, _, _, _ => .stuck "partial_cmp"
def totalCmp : Meth F
  | fm, .flt x, [.val (.flt y)], s => .ok (ordV (fm.total x y)) s
  | _, _, _, _ => .stuck "total_cmp"
/-- `Ordering::then`. -/
def then_ : Meth F
  | _, .ctor n [], [.val o], s =>
    .ok (if n = "Ordering::Equal" then o else .ctor n []) s
  | _, _, _, _ => .stuck "then"
/-- `HashMap::get`, `Params::get` and `OccupiedEntry::get`. A `Params` value
is a structure whose fields are named after the feature types. -/
def get : Meth F
  | fm, .map es, [.val k], s =>
    .ok (match lookupKey fm k es with | .some v => .some v | .none => .none) s
  | _, .struct _ fs, [.val (.ctor n [])], s => need (assoc n fs) s "param"
  | fm, .ctor "OccupiedEntry" [.ref l p], [], s => need (readPl fm (l, p) s) s "entry"
  | _, _, _, _ => .stuck "get"
end M

/-- Methods that read their receiver. -/
def libMeths : List (String × Meth F) :=
  [("iter", M.iter), ("into_iter", M.iter), ("copied", M.same), ("cloned", M.same),
   ("clone", M.same), ("collect", M.same), ("to_vec", M.same), ("as_ref", M.same),
   ("len", M.len), ("is_empty", M.isEmpty), ("is_some", M.isSome), ("is_none", M.isNone),
   ("unwrap", M.unwrap), ("expect", M.unwrap), ("unwrap_or", M.unwrapOr),
   ("unwrap_or_else", M.unwrapOrElse), ("is_some_and", M.isSomeAnd),
   ("is_none_or", M.isNoneOr), ("or_else", M.orElse), ("and_then", M.andThen),
   ("map_or", M.mapOr), ("map", M.map), ("filter", M.filter), ("filter_map", M.filterMap),
   ("any", M.any), ("all", M.all), ("find", M.findM), ("find_map", M.findMap), ("position", M.position),
   ("partition", M.partition), ("fold", M.fold), ("enumerate", M.enumerate),
   ("zip", M.zip), ("chain", M.chain), ("take", M.take), ("first", M.first),
   ("contains", M.contains), ("sum", M.sum), ("max", M.max), ("min", M.min),
   ("clamp", M.clamp), ("powf", M.powf), ("is_finite", M.isFinite), ("cmp", M.cmp),
   ("partial_cmp", M.partialCmp), ("total_cmp", M.totalCmp), ("then", M.then_),
   ("get", M.get)]

/-- A method that changes its receiver returns the new receiver and a result. -/
abbrev MutMeth (F : Type) :=
  FloatModel F → Option (Place F) → Val F → List (Arg F) → Env F → Res F (Val F × Val F)

namespace MM
def push : MutMeth F
  | _, _, .list vs, [.val v], s => .ok (.list (vs ++ [v]), .unit) s
  | _, _, _, _, _ => .stuck "push"
def insert : MutMeth F
  | fm, _, .set vs, [.val v], s =>
    .ok (if containsV fm vs v then (.set vs, .bool false) else (.set (vs ++ [v]), .bool true)) s
  | fm, _, .map es, [.val k, .val v], s =>
    .ok (match lookupKey fm k es, setKey fm k v es with
      | .some old, .some es => (.map es, .some old)
      | _, _ => (.map (es ++ [(k, v)]), .none)) s
  -- `VacantEntry::insert` writes to the map it borrows and returns `&mut V`
  | fm, _, .ctor "VacantEntry" [.ref l p, k], [.val v], s =>
    match readPl fm (l, p) s with
    | .some (.map es) =>
      need ((writePl fm (l, p) (.map (es ++ [(k, v)])) s)) s "entry" |>.bind fun s' _ =>
        .ok (.ctor "VacantEntry" [.ref l p, k], .ref l (addProj p (.key k))) s'
    | _ => .stuck "entry"
  | _, _, _, _, _ => .stuck "insert"
def extend : MutMeth F
  | fm, _, .list vs, [.val w], s =>
    need ((iterOf fm s w).map fun us => (.list (vs ++ us), .unit)) s "extend"
  | fm, _, .set vs, [.val w], s =>
    need ((iterOf fm s w).bind fun us =>
      if us.all (keysOk fm (vs ++ us)) then .some (.set (insertAll fm vs us), .unit) else .none)
      s "extend"
  | _, _, _, _, _ => .stuck "extend"
/-- `Vec::append` empties its argument. -/
def append : MutMeth F
  | fm, .some pl, .list vs, [.val (.ref l p)], s =>
    match readPl fm (l, p) s with
    | .some (.list us) => match writePl fm (l, p) (.list []) s with
      | .some s' => match readPl fm pl s' with
        -- the borrow checker rules out aliasing
        | .some (.list vs') => if vs'.length = vs.length then .ok (.list (vs ++ us), .unit) s'
          else .stuck "alias"
        | _ => .stuck "append"
      | .none => .stuck "append"
    | _ => .stuck "append"
  | _, _, _, _, _ => .stuck "append"
def splitOff : MutMeth F
  | _, _, .list vs, [.val (.int _ n)], s =>
    if n.toNat ≤ vs.length then .ok (.list (vs.take n.toNat), .list (vs.drop n.toNat)) s
    else .panic
  | _, _, _, _, _ => .stuck "split_off"
/-- `Iterator::next` on a materialised iterator. -/
def next : MutMeth F
  | _, _, .list [], _, s => .ok (.list [], .none) s
  | _, _, .list (v :: vs), _, s => .ok (.list vs, .some v) s
  | _, _, _, _, _ => .stuck "next"
def entry : MutMeth F
  | fm, .some (l, p), .map es, [.val k], s =>
    .ok (.map es, match lookupKey fm k es with
      | .some _ => .ctor "Entry::Occupied" [.ctor "OccupiedEntry" [.ref l (addProj p (.key k))]]
      | .none => .ctor "Entry::Vacant" [.ctor "VacantEntry" [.ref l p, k]]) s
  | _, _, _, _, _ => .stuck "entry"
def getMut : MutMeth F
  | fm, .some (l, p), .map es, [.val k], s =>
    .ok (.map es, match lookupKey fm k es with
      | .some _ => .some (.ref l (addProj p (.key k)))
      | .none => .none) s
  | _, _, _, _, _ => .stuck "get_mut"
def splitAtMut : MutMeth F
  | _, .some (l, p), .list vs, [.val (.int _ n)], s =>
    if n.toNat ≤ vs.length then
      .ok (.list vs, .tup [.ref l (addProj p (.slice 0 n.toNat)),
        .ref l (addProj p (.slice n.toNat vs.length))]) s
    else .panic
  | _, _, _, _, _ => .stuck "split_at_mut"
def sortBy : MutMeth F
  | _, _, .list vs, [.fn true f], s =>
    need ((sortV (cmpOf f s) vs).map fun us => (.list us, .unit)) s "sort_by"
  | _, _, _, _, _ => .stuck "sort_by"
/-- `Vec::extract_if(.., f)`, consumed at once: removes what satisfies `f`. -/
def extractIf : MutMeth F
  | _, _, .list vs, [.val (.ctor ".." []), .fn _ f], s =>
    (splitF f vs s).bind fun p s => .ok (.list p.2, .list p.1) s
  | _, _, _, _, _ => .stuck "extract_if"
end MM

def libMutMeths : List (String × MutMeth F) :=
  [("push", MM.push), ("insert", MM.insert), ("extend", MM.extend), ("append", MM.append),
   ("split_off", MM.splitOff), ("next", MM.next), ("entry", MM.entry),
   ("get_mut", MM.getMut), ("split_at_mut", MM.splitAtMut), ("sort_by", MM.sortBy),
   ("extract_if", MM.extractIf)]

def isMutName (m : String) : Bool :=
  (["push", "insert", "extend", "append", "split_off", "next", "entry", "get_mut",
    "split_at_mut", "sort_by", "extract_if"] : List String).contains m

/-- No syntactic side effect. Inside lazy adaptors `accepts` rejects calls to
closure parameters and to unknown methods of outside variables, so they need no
case here. -/
def isPure : Rs → Bool
  | .assign .. | .opAssign .. | .addrMut _ | .forE .. | .letc .. => false
  | .mcall r m _ as => !isMutName m && isPure r && isPure as
  | .call _ as => isPure as
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b =>
    isPure a && isPure b
  | .not a | .neg a | .addr a | .deref a | .field a _ | .cast a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .clos _ a | .init _ a => isPure a
  | .ite a b c => isPure a && isPure b && isPure c
  | .mtch a b => isPure a && isPure b
  | .arm _ g b => isPure g && isPure b
  | .letS _ _ i e => isPure i && isPure e
  | .struct _ a b => isPure a && isPure b
  | _ => true

/-- A name in capitals is a constant. If it is not linked its value is unknown,
so it must not be read as a constructor. -/
def constName (p : String) : Bool :=
  let l := (p.toList.reverse.takeWhile (· != ':'))
  l.length ≥ 2 && l.all (fun c => c.isUpper || c.isDigit || c == '_')

/-- The constructors `eval` knows, under the names it compares them by. Every other
name in capitals could be a constant, a renamed type, an imported variant or a
variant whose `==` is not derived, so it is stuck. `checks/SemanticsAudit.py`
confirms that upstream derives `PartialEq` for `Action`, that these are all its
variants, and that no embedded file renames one of the four types on import.
`ServedType` comes from a schema that is not published. -/
def variants : List String :=
  ["Ordering::Less", "Ordering::Equal", "Ordering::Greater", "Entry::Occupied", "Entry::Vacant",
   "Action::Allow", "Action::Interstitial", "Action::Avoid", "Action::Downrank", "Action::Drop",
   "Action::Tombstone", "Action::NotEvaluated",
   "ServedType::ForYouPhoenixRetrieval", "ServedType::ForYouPhoenixRetrievalCold",
   "ServedType::ForYouSimclusters", "ServedType::ForYouPopularTopics"]

def isVariant (p : String) : Bool := variants.contains p

/-- The feature type `X` in `params.get(X)`. It names a field of `Params`, and
only this position gives it that meaning. -/
def paramKey (m : String) (as : Rs) : Option String :=
  if m = "get" then match as with
    | .cons (.path p) .nil => if p.toList.contains ':' || constName p then .none else .some p
    | _ => .none
  else .none

/-! ## Patterns -/

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Bind (F : Type) := Option (Option (List (String × Val F)))

def Bind.seq (a b : Bind F) : Bind F :=
  match a, b with
  | .some (.some x), .some (.some y) => .some (.some (y ++ x))
  | .some .none, .some _ => .some .none
  | .some _, .some .none => .some .none
  | _, _ => .none

def matchIf (o : Option Bool) : Bind F := o.map fun b => if b then .some [] else .none

mutual
def bindPat (fm : FloatModel F) (s : Env F) : Rs → Val F → Bind F
  | .wild, _ => .some (.some [])
  | .var x, v => .some (.some [(x, v)])
  | .bindMut x, v => .some (.some [(x, v)])
  | .bool b, v => matchIf (valEq fm v (.bool b))
  | .int n _, v => matchIf (valEq fm v (.int .lit n))
  | .str t, v => matchIf (valEq fm v (.str t))
  | .path p, v =>
    if p = "None" then match v with
      | .none => .some (.some [])
      | .some _ => .some .none
      | _ => .none
    else if !isVariant p then .none
    else match v with
      | .ctor q _ => .some (if q = p then .some [] else .none)
      | _ => .none
  | .call (.path p) ps, v =>
    if p = "Some" then match v with
      | .none => .some .none
      | .some u => bindPats fm s ps [u]
      | _ => .none
    else if !isVariant p then .none
    else match v with
      | .ctor q us => if q = p then bindPats fm s ps us else .some .none
      | _ => .none
  | .tup ps, v => match v with
    | .tup us => bindPats fm s ps us
    -- matching through `&mut` binds `&mut` to the components
    | .ref l p => match readPl fm (l, p) s with
      | .some (.tup us) => bindPats fm s ps ((List.range us.length).map fun i =>
          .ref l (addProj p (.fld (tupName i))))
      | _ => .none
    | _ => .none
  | .alt a b, v => match bindPat fm s a v with
    | .some .none => bindPat fm s b v
    | r => r
  | _, _ => .none
def bindPats (fm : FloatModel F) (s : Env F) : Rs → List (Val F) → Bind F
  | .nil, [] => .some (.some [])
  | .cons p ps, v :: vs => (bindPat fm s p v).seq (bindPats fm s ps vs)
  | _, _ => .none
end

/-! ## Evaluation -/

/-- What a program is linked against. `fns` and `meths` map a name to the
meaning of an upstream item or to an assumption stated in a theorem. -/
structure Ctx (F : Type) where
  fm : FloatModel F
  consts : List (String × Val F) := []
  fns : List (String × (List (Arg F) → Env F → Res F (Val F))) := []
  /-- The Boolean says that the method takes `&mut self`. -/
  meths : List (String × Bool × (List (Arg F) → Env F → Res F (Val F))) := []
  decls : List (String × Rs) := []
  clos : List (String × Fun F) := []
  self : String := "Self"

def zeroOf (fm : FloatModel F) : Rs → Option (Val F)
  | .ty n _ =>
    if n = "f64" then .some (.flt (fm.lit 0 0)) else if n = "bool" then .some (.bool false)
    else if n = "Option" then .some .none else if n = "Vec" then .some (.list [])
    else (intTyOf n).map (.int · 0)
  | _ => .none

/-- Fields in declaration order: explicit ones, then `..Default::default()`. -/
def fillDefault (fm : FloatModel F) (fs : List (String × Val F)) :
    Rs → Option (List (String × Val F))
  | .nil => .some []
  | .cons (.param (.var f) t) r =>
    ((assoc f fs).orElse fun _ => zeroOf fm t).bind fun v =>
      (fillDefault fm fs r).map ((f, v) :: ·)
  | _ => .none

def overlay (fs : List (String × Val F)) : List (String × Val F) → List (String × Val F)
  | [] => []
  | (f, v) :: r => (f, (assoc f fs).getD v) :: overlay fs r

def mkStruct (G : Ctx F) (n : String) (fs : List (String × Val F)) :
    Val F → Option (Val F)
  | .struct m gs => .some (.struct m (overlay fs gs))
  | .ctor "Default::default" [] =>
    (assoc n G.decls).bind fun d => (fillDefault G.fm fs d).map (.struct n)
  | _ => .none

def fieldV (f : String) : Val F → Option (Val F)
  | .struct _ fs => assoc f fs
  | .tup vs => (tupIdx f).bind (vs[·]?)
  | _ => .none

/-- A variable denotes its own slot, or what it points to if it is `&mut`. -/
def varPlace (l : Nat) : Val F → Place F
  | .ref l p => (l, p)
  | _ => (l, [])

/-- A vector index. -/
def idxOf : Val F → Option Nat
  | .int _ n => .some n.toNat
  | _ => .none

def rdArg (fm : FloatModel F) (s : Env F) : Arg F → Option (Val F)
  | .val v => rd fm s v
  | _ => .none

/-- Call a closure held in parameter `x`. Its captured state lives in the slot
of `x`, so effects persist between calls. -/
def callClos (x : String) (f : Fun F) (vs : List (Val F)) (s : Env F) : Res F (Val F) :=
  if vs.any isRef then .stuck "reference to closure" else match find x s with
  | .some (l, .closure st) => match f vs st with
    | .ok v st => .ok v (setLevel l (.closure st) s)
    | .panic => .panic
    | _ => .stuck "closure"
  | _ => .stuck "closure"

mutual
def eval (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .int n suf, s => .ok (if suf = "f64" then .flt (G.fm.lit n 0)
      else .int ((intTyOf suf).getD .lit) n) s
  | .flt m e, s => .ok (.flt (G.fm.lit m e)) s
  | .str t, s => .ok (.str t) s
  | .bool b, s => .ok (.bool b) s
  | .var x, s => match find x s with
    | .some (_, v) => .ok v s
    | .none => .stuck x
  | .path p, s => if p = "None" then .ok .none s else match assoc p G.consts with
    | .some v => .ok v s
    | .none => if isVariant p then .ok (.ctor p []) s else .stuck p
  | .bin op a b, s => (eval G a s).bind fun x s => (eval G b s).bind fun y s =>
      match rd G.fm s x, rd G.fm s y with
      | .some x, .some y => binop G.fm op x y s
      | _, _ => .stuck op
  | .and a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then eval G b s else .ok (.bool false) s
  | .or a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then .ok (.bool true) s else eval G b s
  | .not a, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s => .ok (.bool !x) s
  | .neg a, s => (eval G a s).bind fun x s => match x with
      | .flt x => .ok (.flt (G.fm.neg x)) s
      -- `-n` fits the signed type of a literal `n ≥ 0`
      | .int .lit n => if -128 < n then .ok (.int .lit (-n)) s else .stuck "literal type"
      | .int t n => orPanic (mkInt t (-n)) s
      | _ => .stuck "-"
  | .addr a, s => eval G a s
  | .addrMut a, s => (place G a s).bind fun pl s => match pl with
      | .some (l, p) => .ok (.ref l p) s
      | .none => .stuck "&mut"
  | .deref a, s => (eval G a s).bind fun x s => need (rd G.fm s x) s "*"
  | .field a f, s => (eval G a s).bind fun x s =>
      need ((rd G.fm s x).bind (fieldV f)) s f
  | .index a i, s => (eval G a s).bind fun x s => (eval G i s).bind fun i s =>
      match rd G.fm s x, (rd G.fm s i).bind idxOf with
      | .some (.list vs), .some n => orPanic vs[n]? s
      | _, _ => .stuck "index"
  | .call (.path p) as, s => (args G as s).bind fun as s =>
      match vArgs as with
      | .some vs => if p = "Some" then match vs with
          | [v] => .ok (.some v) s
          | _ => .stuck p
        else if isVariant p then .ok (.ctor p vs) s else .stuck p
      | .none => .stuck p
  | .call (.var g) as, s => (args G as s).bind fun as s =>
      match assoc g G.clos with
      | .some f => need (vArgs as) s g |>.bind fun vs s => callClos g f vs s
      | .none => match assoc g G.fns with
        | .some f => f as s
        | .none => need (vArgs as) s g |>.bind fun vs s => libFn G.fm g vs s
  | .mcall r m _ as, s => match assoc m G.meths with
      -- `accepts` and `isPure` take these names for methods that write nothing
      | .some (true, f) => if readNames.contains m then .stuck m else
        (place G r s).bind fun pl s => match pl with
        | .some (l, p) => (args G as s).bind fun as s => f (.val (.ref l p) :: as) s
        | .none => .stuck m
      | .some (false, f) => (eval G r s).bind fun v s => (args G as s).bind fun as s =>
          need (rd G.fm s v) s m |>.bind fun v s => f (.val v :: as) s
      | .none => if isMutName m then
          (place G r s).bind fun pl s => match pl with
          | .some pl => (args G as s).bind fun as s =>
            match readPl G.fm pl s, assoc m libMutMeths with
            | .some v, .some f => if keyed G.fm m v as then
                (f G.fm (.some pl) v as s).bind fun (v, r) s =>
                  need (writePl G.fm pl v s) s m |>.bind fun s' _ => .ok r s'
                else .stuck "key comparison"
            | _, _ => .stuck m
          | .none => .stuck m
        else (eval G r s).bind fun v s => (match paramKey m as with
            | .some p => Res.ok [Arg.val (.ctor p [])] s
            | .none => args G as s).bind fun as s =>
          match assoc m libMeths with
          -- `r.into_iter()` on a `&mut` visits `&mut` elements. `r.iter()` visits
          -- shared ones, which are plain values.
          | .some f => if m = "into_iter" then f G.fm v as s
            else need (rd G.fm s v) s m |>.bind fun v s =>
                if keyed G.fm m v as then f G.fm v as s else .stuck "key comparison"
          | .none => .stuck m
  | .cast a (.ty t _), s => (eval G a s).bind fun x s =>
      need ((rd G.fm s x).bind (castV G.fm t)) s "as"
  | .tryE a, s => (eval G a s).bind fun x s => match x with
      | .some v => .ok v s
      | .none => .ret .none s
      | _ => .stuck "?"
  | .ite c t e, s => Res.pop s.length <| (eval G c s).bind fun x s' =>
      (asBool x s').bind fun x s' =>
        if x then eval G t s' else eval G e (popTo s.length s')
  | .letc p e, s => (eval G e s).bind fun v s => match bindPat G.fm s p v with
      | .some (.some bs) => .ok (.bool true) (bs ++ s)
      | .some .none => .ok (.bool false) s
      | .none => .stuck "let"
  | .mtch e as, s => (eval G e s).bind fun v s => arms G as v s
  | .blk ss, s => Res.pop s.length (stmts G ss s)
  | .semi e, s => (eval G e s).bind fun _ s => .ok .unit s
  | .forE p it b, s => (eval G it s).bind fun v s => match iterOf G.fm s v with
      | .some vs => forLoop (fun v s => match bindPat G.fm s p v with
          | .some (.some bs) => Res.pop s.length (eval G b (bs ++ s))
          | _ => .stuck "for") vs s
      | .none => .stuck "for"
  | .ret e, s => (eval G e s).bind fun v s => .ret v s
  | .brk, s => .brk s
  | .cont, s => .cont s
  | .assign a b, s => (eval G b s).bind fun v s => (place G a s).bind fun pl s =>
      match pl with
      | .some pl => if isRef v then .stuck "reference rebound" else
          need (writePl G.fm pl v s) s "=" |>.bind fun s' _ => .ok .unit s'
      | .none => .stuck "="
  | .opAssign op a b, s => (eval G b s).bind fun v s => (place G a s).bind fun pl s =>
      match pl with
      | .some pl => match readPl G.fm pl s, rd G.fm s v with
        | .some u, .some v => (arithL G.fm op u v s).bind fun w s =>
            need (writePl G.fm pl w s) s "=" |>.bind fun s' _ => .ok .unit s'
        | _, _ => .stuck op
      | .none => .stuck op
  | .struct n fs base, s => (inits G fs s).bind fun fs s => match base with
      | .nil => .ok (.struct (if n = "Self" then G.self else n) fs) s
      | base => (eval G base s).bind fun b s => need (mkStruct G n fs b) s n
  | .range .nil .nil, s => .ok (.ctor ".." []) s
  | .range a b, s => (eval G a s).bind fun x s => (eval G b s).bind fun y s =>
      match x, y with
      | .int t m, .int u n => if m < 0 then .stuck ".." else match unify t u with
        | .some t => .ok (.list ((List.range' m.toNat (n.toNat - m.toNat)).map
            fun i => .int t (i : Nat))) s
        | .none => .stuck ".."
      | _, _ => .stuck ".."
  | .tup es, s => (args G es s).bind fun as s => need ((vArgs as).map .tup) s "tuple"
  | .arr es, s => (args G es s).bind fun as s => need ((vArgs as).map .list) s "array"
  | .rep e n, s => (eval G e s).bind fun v s => (eval G n s).bind fun n s =>
      match n with
      | .int _ n => .ok (.list (List.replicate n.toNat v)) s
      | _ => .stuck "vec!"
  | _, _ => .stuck "syntax"

/-- The place an expression denotes, following `&mut` variables. -/
def place (G : Ctx F) : Rs → Env F → Res F (Option (Place F))
  | .var x, s => match find x s with
    | .some (l, v) => .ok (.some (varPlace l v)) s
    | .none => .stuck x
  | .deref a, s => place G a s
  | .field a f, s => (place G a s).bind fun pl s =>
      .ok (pl.map fun (l, p) => (l, addProj p (.fld f))) s
  | .index a i, s => (place G a s).bind fun pl s => (eval G i s).bind fun i s =>
      match pl, (rd G.fm s i).bind idxOf with
      | .some (l, p), .some n => match readPl G.fm (l, p) s with
        | .some (.list vs) => if n < vs.length then
            .ok (.some (l, addProj p (.idx n))) s else .panic
        | _ => .stuck "index"
      | _, _ => .stuck "index"
  | _, _ => .stuck "place"

def args (G : Ctx F) : Rs → Env F → Res F (List (Arg F))
  | .nil, s => .ok [] s
  | .cons (.clos ps b) t, s => (args G t s).bind fun as s =>
      .ok (.fn (isPure b) (fun vs s₀ => match bindPats G.fm s₀ ps vs with
        | .some (.some bs) => (eval G b (bs ++ s₀)).unret.pop s₀.length
        | _ => .stuck "closure parameters") :: as) s
  | .cons (.var x) t, s => match find x s, assoc x G.fns with
    -- a function item passed by name
    | .none, .some f => (args G t s).bind fun as s =>
        .ok (.fn true (fun vs s₀ => f (vs.map .val) s₀) :: as) s
    | .none, .none => .stuck x
    | .some (_, v), _ => (args G t s).bind fun as s => .ok (.val v :: as) s
  | .cons h t, s => (eval G h s).bind fun v s => (args G t s).bind fun as s =>
      .ok (.val v :: as) s
  | _, _ => .stuck "arguments"

def inits (G : Ctx F) : Rs → Env F → Res F (List (String × Val F))
  | .nil, s => .ok [] s
  | .cons (.init f e) t, s => (eval G e s).bind fun v s => (inits G t s).bind fun fs s =>
      .ok ((f, v) :: fs) s
  | _, _ => .stuck "fields"

def arms (G : Ctx F) : Rs → Val F → Env F → Res F (Val F)
  | .nil, _, _ => .stuck "match"
  | .cons (.arm p g b) t, v, s => match bindPat G.fm s p v with
    | .some (.some bs) => match g with
      | .nil => Res.pop s.length (eval G b (bs ++ s))
      | g => (eval G g (bs ++ s)).bind fun x s' => (asBool x s').bind fun x s' =>
          if x then Res.pop s.length (eval G b s') else arms G t v (popTo s.length s')
    | .some .none => arms G t v s
    | .none => .stuck "match"
  | _, _, _ => .stuck "match"

def stmts (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .nil, s => .ok .unit s
  | .cons (.letS p ty i els) t, s => (eval G i s).bind fun v s =>
      match bindPat G.fm s p (coerceF G.fm ty v) with
      | .some (.some bs) => stmts G t (bs ++ s)
      | .some .none => (eval G els s).bind fun _ _ => .stuck "let else"
      | .none => .stuck "let"
  | .cons h .nil, s => eval G h s
  | .cons h t, s => (eval G h s).bind fun _ s => stmts G t s
  | _, _ => .stuck "statements"
end

/-! ## Linking -/

def paramName : Rs → Option String
  | .var x => .some x
  | .bindMut x => .some x
  | .wild => .some "_"
  | _ => .none

/-- Closure and `&mut` arguments are written back separately, so a call mixes
at most one closure with shared or owned arguments. -/
def argsOk : List (Arg F) → Bool := fun as =>
  let c := (as.filter fun | .fn .. => true | _ => false).length
  c == 0 || (c == 1 && as.all fun | .val (.ref ..) => false | _ => true)

/-- A `&mut` parameter needs a place to write back to, and a parameter taken by
value must not receive one. -/
def refOk (t : Rs) (v : Val F) : Bool :=
  match t with
  | .addrMut _ => isRef v
  | .addr _ => true
  | _ => !isRef v

/-- Bind arguments to parameters. Parameter `i` occupies stack level `i`. -/
def frame (fm : FloatModel F) (s : Env F) :
    Rs → List (Arg F) → Option (List (String × Val F) × List (String × Fun F))
  | .nil, [] => .some ([], [])
  | .cons (.param p ty) ps, a :: as =>
    match paramName p with
    | .none => .none
    | .some x => (frame fm s ps as).bind fun (e, c) => match a with
      | .val v => if refOk ty v then (rd fm s v).map fun v => ((x, coerce ty v) :: e, c)
        else .none
      | .fn _ f => .some ((x, .closure s) :: e, (x, f) :: c)
  | _, _ => .none

/-- After a call, the caller sees the closure's effects and `&mut` writes. -/
def copyOut (fm : FloatModel F) (callee : Env F) :
    Nat → Rs → List (Arg F) → Env F → Option (Env F)
  | _, .nil, _, s => .some s
  | i, .cons (.param _ ty) ps, a :: as, s =>
    match a, ty with
    | .fn _ _, _ => match atLevel i callee with
      | .some (.closure st) => copyOut fm callee (i+1) ps as st
      | _ => .none
    | .val (.ref l p), .addrMut _ => (atLevel i callee).bind fun v =>
      (writePl fm (l, p) v s).bind (copyOut fm callee (i+1) ps as)
    | _, _ => copyOut fm callee (i+1) ps as s
  | _, _, _, _ => .none

/-- The meaning of a parsed function item in context `G`. -/
def callFn (G : Ctx F) (self : String) (f : Rs) (as : List (Arg F)) (s : Env F) :
    Res F (Val F) :=
  match f with
  | .fn _ ps rt body => if !argsOk as then .stuck "arguments" else match frame G.fm s ps as with
    | .none => .stuck "parameters"
    | .some (e, c) => match eval { G with clos := c, self := self } body e.reverse with
      | .ok v s' | .ret v s' =>
        need (copyOut G.fm s' 0 ps as s) s "out" |>.bind fun s _ => .ok (coerceF G.fm rt v) s
      | .panic => .panic
      | .stuck w => .stuck w
      | _ => .stuck "loop control"
  | _ => .stuck "not a function"

/-- Link upstream items under the names their callers use. -/
def Ctx.fn (G : Ctx F) (name : String) (f : Rs) (self : String := "Self") : Ctx F :=
  { G with fns := (name, callFn G self f) :: G.fns }
def Ctx.meth (G : Ctx F) (name : String) (f : Rs) (self : String := "Self") : Ctx F :=
  { G with meths := (name, (match f with
      | .fn _ (.cons (.param _ (.addrMut _)) _) _ _ => true
      | _ => false), callFn G self f) :: G.meths }

/-- Call an item from an empty environment and read off a normal result. -/
def run (G : Ctx F) (f : Rs) (as : List (Val F)) : Option (Val F) :=
  match callFn G "Self" f (as.map .val) [] with
  | .ok v _ => .some v
  | _ => .none

end Bridge
