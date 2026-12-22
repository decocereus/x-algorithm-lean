import ScalaSource.Syntax

/-!
A meaning for the parsed Scala fragment.

`eval n w c e env h` runs the expression `e` with nesting depth at most `n` and at
most `w` rounds of each `while`. The outcomes are

* `ok v h`   finished with value `v` and heap `h`,
* `ret v h`  a `return` on its way to the enclosing method,
* `throw`    an exception,
* `fuel`     the depth or loop bound was too small,
* `stuck`    this file gives the program no meaning.

A theorem that ends in `ok` therefore rules out the other four for its inputs.

What a reader has to accept:

* `Double` is a parameter. `FloatModel` lists the operations and assumes no law.
* `Int` and `Long` wrap. Mixed arithmetic widens as on the JVM.
* A mutable hash map is a list of entries in insertion order. Iterating over it
  uses `Ctx.order`, an unknown function. Theorems hold for every permutation.
* `Seq`, `Array` and `Set` values, and immutable `Map`s, are plain values. The
  fragment has no array update. `mapValues`, `view` and default arguments of
  `getOrElse` are evaluated at once, which only matters for side effects.
* `sortBy` is a stable sort by `Double.compare`, as in Scala 2.12.
* Members of other classes come from `Ctx.call`. The theorems say what is linked.
-/
namespace ScalaSource

structure FloatModel (F : Type) where
  /-- The literal `m / 10^e`. -/
  lit : Nat → Nat → F
  ofInt : Int → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → F
  neg : F → F
  lt : F → F → Bool
  le : F → F → Bool
  eq : F → F → Bool
  max : F → F → F
  sqrt : F → F
  log : F → F
  exp : F → F
  abs : F → F
  negInf : F
  /-- `java.lang.Double.compare` -/
  cmp : F → F → Ordering

inductive Val (F : Type)
  | unit
  | bool (b : Bool)
  | int (long : Bool) (n : Int)
  | flt (x : F)
  | str (n : Nat)
  /-- The decimal text of an integer. -/
  | text (n : Int)
  | null
  | none
  | some (v : Val F)
  | tup (vs : List (Val F))
  /-- `Seq`, `Array`, a view, or a stream. -/
  | seq (vs : List (Val F))
  | set (vs : List (Val F))
  | map (es : List (Val F × Val F))
  /-- An immutable record. -/
  | obj (cls : Nat) (fields : List (Nat × Val F))
  /-- An enumeration constant. -/
  | ctor (name : Nat)
  /-- `Time` or `Duration`, in milliseconds. -/
  | time (ms : Int)
  /-- A package or companion object. -/
  | mod (name : Nat)
  /-- The variable at a heap address. -/
  | cell (a : Nat)
  | ref (a : Nat)
  | clo (env : List (Nat × Val F)) (ps body : Sc)
  | pfun (env : List (Nat × Val F)) (cs : Sc)
  /-- A callback whose effect is outside the model. -/
  | sink
  /-- `Comparators.greatest(k, by score)` -/
  | greatest (k : Int)
  | byScore
  deriving Inhabited

inductive HObj (F : Type)
  | var (v : Val F)
  | map (java : Bool) (es : List (Val F × Val F))
  | buf (vs : List (Val F))
  | iter (vs : List (Val F))
  | rcd (fields : List (Nat × Val F))

variable {F : Type}

/-- `sealed f : T := e` defines `f` so that the kernel does not look inside it, and
proves `f_eq : f = e`. Library loops and comparisons are sealed. A proof can then run
the evaluator by computation and stop at each of them. -/
macro "sealed " f:ident bs:bracketedBinder* " : " t:term " := " e:term : command => do
  let box := Lean.mkIdentFrom f (f.getId.appendAfter "_box")
  let eq := Lean.mkIdentFrom f (f.getId.appendAfter "_eq")
  `(opaque $box $bs* : { x : $t // x = $e } := ⟨$e, rfl⟩
    def $f $bs* : $t := ($box).1
    theorem $eq $bs* : ($f : $t) = $e := ($box).2)

abbrev Env (F : Type) := List (Nat × Val F)
/-- An address is a position. Objects are never freed. -/
abbrev Heap (F : Type) := List (HObj F)

inductive Res (F α : Type)
  | ok (a : α) (h : Heap F)
  | ret (v : Val F) (h : Heap F)
  | throw
  | fuel
  | stuck (why : Nat)

@[inline] def Res.bind {α β} : Res F α → (α → Heap F → Res F β) → Res F β
  | .ok a h, f => f a h
  | .ret v h, _ => .ret v h
  | .throw, _ => .throw
  | .fuel, _ => .fuel
  | .stuck w, _ => .stuck w

/-- What a linked member returns. It sees no heap, so it must not be given one. -/
inductive Out (F : Type)
  | ok (v : Val F)
  | throw
  | stuck

structure Ctx (F : Type) where
  fm : FloatModel F
  /-- Iteration order of a hash map with these entries. -/
  order : List (Val F × Val F) → List (Val F × Val F)
  /-- Order in which `Comparators.greatest` settles equal scores. -/
  ties : List (Val F) → List (Val F)
  /-- `call owner name args`. The owner is a class or companion object, or `0` for a
  name used on its own. The receiver is the first argument of a class member. -/
  call : Nat → Nat → List (Val F) → Out F
  /-- Fields of a record class, in order, with their defaults. -/
  recs : Nat → Option (List (Nat × Option (Val F)))

def assoc {α} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (x, v) :: t => bif Nat.beq x k then some v else assoc k t

def setAssoc {α} (k : Nat) (v : α) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (x, u) :: t => bif Nat.beq x k then (x, v) :: t else (x, u) :: setAssoc k v t

def getH : Nat → Heap F → Option (HObj F)
  | _, [] => none
  | 0, o :: _ => some o
  | a+1, _ :: h => getH a h

def setH : Nat → HObj F → Heap F → Heap F
  | _, _, [] => []
  | 0, o, _ :: h => o :: h
  | a+1, o, x :: h => x :: setH a o h

/-! ## Keys -/

sealed ltI : Int → Int → Bool := fun x y => decide (x < y)
sealed leI : Int → Int → Bool := fun x y => decide (x ≤ y)
sealed eqI : Int → Int → Bool := fun x y => decide (x = y)

/-- Values the fragment may use as map or set keys. -/
def isKey : Val F → Bool
  | .int .. | .text _ => true
  | _ => false

def keyEq : Val F → Val F → Bool
  | .int _ a, .int _ b => eqI a b
  | .text a, .text b => eqI a b
  | _, _ => false

def Raw.lookupK (k : Val F) : List (Val F × Val F) → Option (Val F)
  | [] => none
  | (x, v) :: t => bif keyEq x k then some v else Raw.lookupK k t

sealed lookupK {F : Type} : Val F → List (Val F × Val F) → Option (Val F) := Raw.lookupK

/-- A new key goes last. An old one keeps its place. -/
def Raw.putK (k v : Val F) : List (Val F × Val F) → List (Val F × Val F)
  | [] => [(k, v)]
  | (x, u) :: t => bif keyEq x k then (x, v) :: t else (x, u) :: Raw.putK k v t

sealed putK {F : Type} : Val F → Val F → List (Val F × Val F) → List (Val F × Val F) := Raw.putK

def Raw.pairsOf : List (Val F) → Option (List (Val F × Val F))
  | [] => some []
  | .tup [a, b] :: r => bif isKey a then (Raw.pairsOf r).map ((a, b) :: ·) else none
  | _ => none

sealed pairsOf {F : Type} : List (Val F) → Option (List (Val F × Val F)) := Raw.pairsOf

def tupOf (e : Val F × Val F) : Val F := .tup [e.1, e.2]

-- `toMap`: a later pair replaces an earlier one with the same key.
sealed buildMap {F : Type} : List (Val F × Val F) → List (Val F × Val F) :=
  fun es => es.foldl (fun m e => putK e.1 e.2 m) []

/-! ## Numbers -/

def wrap (long : Bool) (n : Int) : Int :=
  bif long then (n + 2^63) % 2^64 - 2^63 else (n + 2^31) % 2^32 - 2^31

def mkInt (long : Bool) (n : Int) : Val F := .int long (wrap long n)

def ordInt : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

/-- `Double op Double` for the operators in the fragment. -/
def fltOp (fm : FloatModel F) (op : Nat) (x y : F) : Option (Val F) :=
  bif op.beq n%"+" then some (.flt (fm.add x y))
  else bif op.beq n%"-" then some (.flt (fm.sub x y))
  else bif op.beq n%"*" then some (.flt (fm.mul x y))
  else bif op.beq n%"/" then some (.flt (fm.div x y))
  else bif op.beq n%"<" then some (.bool (fm.lt x y))
  else bif op.beq n%"<=" then some (.bool (fm.le x y))
  else bif op.beq n%">" then some (.bool (fm.lt y x))
  else bif op.beq n%">=" then some (.bool (fm.le y x))
  else bif op.beq n%"==" then some (.bool (fm.eq x y))
  else bif op.beq n%"!=" then some (.bool (!fm.eq x y))
  else bif op.beq n%"compare" then some (.int false (ordInt (fm.cmp x y)))
  else none

/-- `Int` or `Long`. Integer division is not in the fragment. -/
def intOp (op : Nat) (l : Bool) (x y : Int) : Option (Val F) :=
  bif op.beq n%"+" then some (mkInt l (x + y))
  else bif op.beq n%"-" then some (mkInt l (x - y))
  else bif op.beq n%"*" then some (mkInt l (x * y))
  else bif op.beq n%"<" then some (.bool (ltI x y))
  else bif op.beq n%"<=" then some (.bool (leI x y))
  else bif op.beq n%">" then some (.bool (ltI y x))
  else bif op.beq n%">=" then some (.bool (leI y x))
  else bif op.beq n%"==" then some (.bool (eqI x y))
  else bif op.beq n%"!=" then some (.bool (!eqI x y))
  else bif op.beq n%"compare" then some (.int false (ordInt (compare x y)))
  else none

def isNull : Val F → Option Bool
  | .null => some true
  | .ref _ => some false
  | _ => none

/-- An operator with built-in meaning. `none` means: try it as a method. -/
def prim (fm : FloatModel F) (op : Nat) : Val F → Val F → Option (Val F)
  | .flt x, .flt y => fltOp fm op x y
  | .flt x, .int _ y => fltOp fm op x (fm.ofInt y)
  | .int _ x, .flt y => fltOp fm op (fm.ofInt x) y
  | .int l x, .int k y =>
    bif op.beq n%"until" then
      some (.seq ((List.range (y - x).toNat).map fun (i : Nat) => .int false (x + i)))
    else intOp op (l || k) x y
  | .time a, .time b => bif op.beq n%"-" then some (.time (a - b)) else none
  | a, .null => bif op.beq n%"==" then (isNull a).map .bool else none
  | .seq a, .seq b => bif op.beq n%"++" then some (.seq (a ++ b)) else none
  | _, _ => none

def binop (fm : FloatModel F) (op : Nat) (a b : Val F) : Option (Val F) :=
  bif op.beq n%"->" then some (.tup [a, b]) else prim fm op a b

/-- Widening at a type annotation, a parameter or a result. -/
def coerce (fm : FloatModel F) : Sc → Val F → Val F
  | .ty t _, .int l n => bif t.beq n%"Double" then .flt (fm.ofInt n)
    else bif t.beq n%"Long" then .int true n else .int l n
  | _, v => v

/-! ## Patterns -/

inductive Fit (F : Type)
  | no
  | yes (env : Env F)
  | stuck

def lastName : Sc → Nat
  | .var x => x
  | .sel _ f => f
  | _ => 0

mutual
def fit : Sc → Val F → Env F → Fit F
  | .wild, _, env => .yes env
  | .var x, v, env => .yes ((x, v) :: env)
  | .int n _, .int _ k, env => bif eqI (Int.ofNat n) k then .yes env else .no
  | .tup ps, .tup vs, env => fits ps vs env
  | .pcon c .nil, .none, env => bif (lastName c).beq n%"None" then .yes env else .no
  | .pcon c (.cons p .nil), .some v, env =>
    bif (lastName c).beq n%"Some" then fit p v env else .no
  | .pcon c .nil, .ctor k, env => bif (lastName c).beq k then .yes env else .no
  | .pcon c ps, .obj k fs, env =>
    bif (lastName c).beq k then fits ps (fs.map (·.2)) env else .no
  | .pcon _ (.cons _ _), .none, _ => .no
  | .pcon _ .nil, .some _, _ => .no
  | _, _, _ => .stuck
def fits : Sc → List (Val F) → Env F → Fit F
  | .nil, [], env => .yes env
  | .cons p ps, v :: vs, env => match fit p v env with
    | .yes env => fits ps vs env
    | .no => .no
    | .stuck => .stuck
  | _, _, _ => .stuck
end

/-! ## Library -/

abbrev Ap (F : Type) := List (Val F) → Heap F → Res F (Val F)

def Raw.forEach (f : Ap F) : List (Val F) → Heap F → Res F (Val F)
  | [], h => .ok .unit h
  | v :: vs, h => (f [v] h).bind fun _ h => Raw.forEach f vs h

sealed forEach {F : Type} : Ap F → List (Val F) → Heap F → Res F (Val F) := Raw.forEach

def Raw.mapL (f : Ap F) : List (Val F) → Heap F → Res F (List (Val F))
  | [], h => .ok [] h
  | v :: vs, h => (f [v] h).bind fun u h => (Raw.mapL f vs h).bind fun us h => .ok (u :: us) h

sealed mapL {F : Type} : Ap F → List (Val F) → Heap F → Res F (List (Val F)) := Raw.mapL

def asBool (v : Val F) (h : Heap F) : Res F Bool :=
  match v with | .bool b => .ok b h | _ => .stuck 1

def Raw.filterL (f : Ap F) : List (Val F) → Heap F → Res F (List (Val F))
  | [], h => .ok [] h
  | v :: vs, h => (f [v] h).bind fun b h => (asBool b h).bind fun b h =>
      (Raw.filterL f vs h).bind fun us h => .ok (bif b then v :: us else us) h

sealed filterL {F : Type} : Ap F → List (Val F) → Heap F → Res F (List (Val F)) := Raw.filterL

def Raw.existsL (f : Ap F) : List (Val F) → Heap F → Res F (Val F)
  | [], h => .ok (.bool false) h
  | v :: vs, h => (f [v] h).bind fun b h => (asBool b h).bind fun b h =>
      bif b then .ok (.bool true) h else Raw.existsL f vs h

sealed existsL {F : Type} : Ap F → List (Val F) → Heap F → Res F (Val F) := Raw.existsL

def Raw.foldLL (f : Ap F) : Val F → List (Val F) → Heap F → Res F (Val F)
  | a, [], h => .ok a h
  | a, v :: vs, h => (f [a, v] h).bind fun a h => Raw.foldLL f a vs h

sealed foldLL {F : Type} : Ap F → Val F → List (Val F) → Heap F → Res F (Val F) := Raw.foldLL

def need {α} (o : Option α) (h : Heap F) (w : Nat) : Res F α :=
  match o with | some a => .ok a h | none => .stuck w

/-- `Ordering[K]` for the key types in the fragment. -/
def keyLe (fm : FloatModel F) : Val F → Val F → Bool
  | .flt x, .flt y => fm.cmp x y != .gt
  | .int _ x, .int _ y => decide (x ≤ y)
  | _, _ => false

def sameKind : List (Val F) → Bool
  | [] => true
  | .flt _ :: r => r.all fun | .flt _ => true | _ => false
  | .int .. :: r => r.all fun | .int .. => true | _ => false
  | _ => false

def Raw.sortKeyed (fm : FloatModel F) (ks vs : List (Val F)) : Option (List (Val F)) :=
  bif sameKind ks then
    some (((ks.zip vs).mergeSort fun a b => keyLe fm a.1 b.1).map (·.2))
  else none

sealed sortKeyed {F : Type} : FloatModel F → List (Val F) → List (Val F) → Option (List (Val F)) := Raw.sortKeyed

/-- `sorted(order)` with a comparison closure. It must return an `Int` for every pair. -/
def leBy (f : Ap F) (h : Heap F) (a b : Val F) : Option Bool :=
  match f [a, b] h with
  | .ok (.int _ n) _ => some (decide (n ≤ 0))
  | _ => none

def Raw.sortedBy (f : Ap F) (h : Heap F) (vs : List (Val F)) : Option (List (Val F)) :=
  bif vs.all fun a => vs.all fun b => (leBy f h a b).isSome then
    some (vs.mergeSort fun a b => leBy f h a b == some true)
  else none

sealed sortedBy {F : Type} : Ap F → Heap F → List (Val F) → Option (List (Val F)) := Raw.sortedBy

def fltsOf : List (Val F) → Option (List F)
  | [] => some []
  | .flt x :: r => (fltsOf r).map (x :: ·)
  | _ => none

/-- `TraversableOnce.max` for `Double`: keeps the left one when `x >= y`. -/
def maxF (fm : FloatModel F) : List F → Option F
  | [] => none
  | x :: r => some (r.foldl (fun x y => bif fm.le y x then x else y) x)

-- `none` if some element is not a `Double`, `some none` for an empty sequence.
sealed maxSeq {F : Type} : FloatModel F → List (Val F) → Option (Option F) :=
  fun fm vs => (fltsOf vs).map (maxF fm)

-- `vs(n)`
sealed nth {F : Type} : List (Val F) → Int → Option (Val F) :=
  fun vs n => if 0 ≤ n then vs[n.toNat]? else none

def scoreOf : Val F → Option F
  | .tup [_, .flt x] => some x
  | _ => none

/-- The `k` greatest by score, in descending order. -/
def Raw.greatestOf (c : Ctx F) (k : Int) (vs : List (Val F)) : Option (List (Val F)) :=
  bif vs.all fun v => (scoreOf v).isSome then
    some (((c.ties vs).mergeSort fun a b => match scoreOf a, scoreOf b with
      | some x, some y => c.fm.cmp y x != .gt
      | _, _ => false).take k.toNat)
  else none

sealed greatestOf {F : Type} : Ctx F → Int → List (Val F) → Option (List (Val F)) := Raw.greatestOf

/-- `collect` keeps the results of the elements that some case fits. -/
def Raw.collectL (f : Val F → Heap F → Res F (Option (Val F))) :
    List (Val F) → Heap F → Res F (List (Val F))
  | [], h => .ok [] h
  | v :: vs, h => (f v h).bind fun u h => (Raw.collectL f vs h).bind fun us h =>
      .ok (match u with | some u => u :: us | none => us) h

sealed collectL {F : Type} : (Val F → Heap F → Res F (Option (Val F))) → List (Val F) → Heap F → Res F (List (Val F)) := Raw.collectL

/-- How to apply a function value, and how to try a partial one. -/
structure Fns (F : Type) where
  ap : Val F → Ap F
  part : Val F → Val F → Heap F → Res F (Option (Val F))

def seqMeth (c : Ctx F) (fs : Fns F) (vs : List (Val F)) (m : Nat) (as : List (Val F))
    (h : Heap F) : Res F (Val F) :=
  match as with
  | [] =>
    bif m.beq n%"length" then .ok (.int false vs.length) h
    else bif m.beq n%"size" then .ok (.int false vs.length) h
    else bif m.beq n%"isEmpty" then .ok (.bool vs.isEmpty) h
    else bif m.beq n%"nonEmpty" then .ok (.bool !vs.isEmpty) h
    else bif m.beq n%"toSeq" then .ok (.seq vs) h
    else bif m.beq n%"toArray" then .ok (.seq vs) h
    else bif m.beq n%"asScala" then .ok (.seq vs) h
    else bif m.beq n%"stream" then .ok (.seq vs) h
    else bif m.beq n%"iterator" then .ok (.ref h.length) (h ++ [.iter vs])
    else bif m.beq n%"toSet" then bif vs.all isKey then .ok (.set vs) h else .stuck m
    else bif m.beq n%"toMap" then need ((pairsOf vs).map fun es => .map (buildMap es)) h m
    else bif m.beq n%"unzip" then
      need ((pairsOf vs).map fun es => .tup [.seq (es.map (·.1)), .seq (es.map (·.2))]) h m
    else bif m.beq n%"max" then
      match maxSeq c.fm vs with
      | some (some x) => .ok (.flt x) h
      | some none => .throw
      | none => .stuck m
    else .stuck m
  | [a] =>
    bif m.beq n%"map" then (mapL (fs.ap a) vs h).bind fun us h => .ok (.seq us) h
    else bif m.beq n%"filter" then (filterL (fs.ap a) vs h).bind fun us h => .ok (.seq us) h
    else bif m.beq n%"foreach" then forEach (fs.ap a) vs h
    else bif m.beq n%"exists" then existsL (fs.ap a) vs h
    else bif m.beq n%"take" then
      match a with | .int _ n => .ok (.seq (vs.take n.toNat)) h | _ => .stuck m
    else bif m.beq n%"zip" then
      match a with | .seq us => .ok (.seq (List.zipWith (fun a b => .tup [a, b]) vs us)) h | _ => .stuck m
    else bif m.beq n%"sortBy" then
      (mapL (fs.ap a) vs h).bind fun ks h => need ((sortKeyed c.fm ks vs).map .seq) h m
    else bif m.beq n%"sorted" then need ((sortedBy (fs.ap a) h vs).map .seq) h m
    else bif m.beq n%"collect" then
      match a with
      | .greatest k => need ((greatestOf c k vs).map .seq) h m
      | f => (collectL (fs.part f) vs h).bind fun us h => .ok (.seq us) h
    else .stuck m
  | [a, f] => bif m.beq n%"foldLeft" then foldLL (fs.ap f) a vs h else .stuck m
  | _ => .stuck m

/-- `Map.map` gives a map when the function returns pairs. -/
def remap (us : List (Val F)) : Val F :=
  match pairsOf us with
  | some es => .map (buildMap es)
  | none => .seq us

def mapMeth (ap : Val F → Ap F) (es : List (Val F × Val F)) (m : Nat) (as : List (Val F))
    (h : Heap F) : Res F (Val F) :=
  match as with
  | [] =>
    bif m.beq n%"isEmpty" then .ok (.bool es.isEmpty) h
    else bif m.beq n%"nonEmpty" then .ok (.bool !es.isEmpty) h
    else bif m.beq n%"size" then .ok (.int false es.length) h
    else bif m.beq n%"view" then .ok (.seq (es.map tupOf)) h
    else bif m.beq n%"toSeq" then .ok (.seq (es.map tupOf)) h
    else .stuck m
  | [a] =>
    bif m.beq n%"foreach" then forEach (ap a) (es.map tupOf) h
    else bif m.beq n%"map" then (mapL (ap a) (es.map tupOf) h).bind fun us h => .ok (remap us) h
    else bif m.beq n%"mapValues" then
      (mapL (ap a) (es.map (·.2)) h).bind fun us h => .ok (.map ((es.map (·.1)).zip us)) h
    else bif m.beq n%"contains" then
      bif isKey a then .ok (.bool (lookupK a es).isSome) h else .stuck m
    else .stuck m
  | [k, d] =>
    bif m.beq n%"getOrElse" then
      bif isKey k then .ok ((lookupK k es).getD d) h else .stuck m
    else .stuck m
  | _ => .stuck m

def optMeth (ap : Val F → Ap F) (o : Option (Val F)) (m : Nat) (as : List (Val F)) (h : Heap F) :
    Res F (Val F) :=
  match as with
  | [] =>
    bif m.beq n%"isEmpty" then .ok (.bool o.isNone) h
    else bif m.beq n%"isDefined" then .ok (.bool o.isSome) h
    else bif m.beq n%"get" then match o with | some v => .ok v h | none => .throw
    else .stuck m
  | [a] =>
    bif m.beq n%"getOrElse" then .ok (o.getD a) h
    else bif m.beq n%"map" then match o with
      | some v => (ap a [v] h).bind fun u h => .ok (.some u) h
      | none => .ok .none h
    else bif m.beq n%"foreach" then match o with
      | some v => (ap a [v] h).bind fun _ h => .ok .unit h
      | none => .ok .unit h
    else bif m.beq n%"exists" then match o with
      | some v => ap a [v] h
      | none => .ok (.bool false) h
    else bif m.beq n%"contains" then match o with
      | some v => bif isKey v && isKey a then .ok (.bool (keyEq v a)) h else .stuck m
      | none => .ok (.bool false) h
    else .stuck m
  | _ => .stuck m

def entryOf (e : Val F × Val F) : Val F :=
  .obj n%"Entry" [(n%"getKey", e.1), (n%"getValue", e.2)]

/-- Methods of the heap object at `r`. -/
def refMeth (c : Ctx F) (ap : Val F → Ap F) (r : Nat) (o : HObj F) (m : Nat) (as : List (Val F))
    (h : Heap F) : Res F (Val F) :=
  match o with
  | .map java es =>
    match as with
    | [] =>
      bif m.beq n%"size" then .ok (.int false es.length) h
      else bif m.beq n%"toSeq" then .ok (.seq ((c.order es).map tupOf)) h
      else bif m.beq n%"entrySet" then .ok (.seq ((c.order es).map entryOf)) h
      else .stuck m
    | [a] =>
      bif m.beq n%"map" then
        (mapL (ap a) ((c.order es).map tupOf) h).bind fun us h => .ok (remap us) h
      else bif !isKey a then .stuck m
      else bif m.beq n%"contains" then .ok (.bool (lookupK a es).isSome) h
      else bif m.beq n%"apply" then
        match java, lookupK a es with
        | false, some v => .ok v h
        | false, none => .throw
        | true, _ => .stuck m
      else bif m.beq n%"get" then
        match java, lookupK a es with
        | true, some v => .ok v h
        | true, none => .ok .null h
        | false, some v => .ok (.some v) h
        | false, none => .ok .none h
      else .stuck m
    | [k, v] =>
      bif !isKey k then .stuck m
      else bif m.beq n%"put" then .ok .unit (setH r (.map java (putK k v es)) h)
      else bif m.beq n%"update" then .ok .unit (setH r (.map java (putK k v es)) h)
      else bif m.beq n%"getOrElse" then .ok ((lookupK k es).getD v) h
      else bif m.beq n%"getOrDefault" then .ok ((lookupK k es).getD v) h
      else .stuck m
    | _ => .stuck m
  | .buf vs =>
    match as with
    | [] => bif m.beq n%"asScala" then .ok (.seq vs) h else .stuck m
    | [a] => bif m.beq n%"add" then .ok (.bool true) (setH r (.buf (vs ++ [a])) h) else .stuck m
    | _ => .stuck m
  | .iter vs =>
    bif m.beq n%"hasNext" then .ok (.bool !vs.isEmpty) h
    else bif m.beq n%"next" then
      match vs with
      | [] => .throw
      | v :: vs => .ok v (setH r (.iter vs) h)
    else .stuck m
  | _ => .stuck m

/-- `merged += k -> v` -/
def refAdd (r : Nat) (v : Val F) (h : Heap F) : Res F (Val F) :=
  match getH r h, v with
  | some (.map java es), .tup [k, v] =>
    bif isKey k then .ok .unit (setH r (.map java (putK k v es)) h) else .stuck 2
  | _, _ => .stuck 2

def modMeth (fm : FloatModel F) (o m : Nat) (as : List (Val F)) : Option (Val F) :=
  bif o.beq n%"math" || o.beq n%"Math" then
    match as with
    | [.flt x] => bif m.beq n%"sqrt" then some (.flt (fm.sqrt x))
      else bif m.beq n%"log" then some (.flt (fm.log x)) else none
    | [.int _ n] => bif m.beq n%"sqrt" then some (.flt (fm.sqrt (fm.ofInt n))) else none
    | [.flt x, .flt y] => bif m.beq n%"max" then some (.flt (fm.max x y)) else none
    | [.int l x, .int k y] =>
      bif m.beq n%"min" then some (.int (l || k) (min x y))
      else bif m.beq n%"max" then some (.int (l || k) (max x y)) else none
    | _ => none
  else bif o.beq n%"Duration" then
    match as with
    | [.int _ n] => bif m.beq n%"fromHours" then some (.time (3600000 * n)) else none
    | _ => none
  else none

/-- Guava rejects a negative size. -/
def greatestM (as : List (Val F)) (h : Heap F) (w : Nat) : Res F (Val F) :=
  match as with
  | [.int _ k, .byScore] => bif ltI k 0 then .throw else .ok (.greatest k) h
  | _ => .stuck w

def liftOut (o : Out F) (h : Heap F) (w : Nat) : Res F (Val F) :=
  match o with
  | .ok v => .ok v h
  | .throw => .throw
  | .stuck => .stuck w

def numMeth (fm : FloatModel F) (n : Int) (m : Nat) : Option (Val F) :=
  bif m.beq n%"toString" then some (.text n)
  else bif m.beq n%"toDouble" then some (.flt (fm.ofInt n))
  else none

/-- `v.m(as)`, or `v.m` when `as` is empty. -/
def invoke (c : Ctx F) (fs : Fns F) (v : Val F) (m : Nat) (as : List (Val F)) (h : Heap F) :
    Res F (Val F) :=
  match v with
  | .obj cls xs => match assoc m xs, as with
    | some u, [] => .ok u h
    | some u, as => fs.ap u as h
    | none, as => liftOut (c.call cls m (v :: as)) h m
  | .ref r => match getH r h with
    | some (.rcd xs) => match as with
      | [] => need (assoc m xs) h m
      | _ => .stuck m
    | some o => refMeth c fs.ap r o m as h
    | none => .stuck m
  | .mod o => match modMeth c.fm o m as with
    | some u => .ok u h
    | none =>
      bif o.beq n%"mutable" && m.beq n%"HashMap" then
        match as with | [] => .ok (.ref h.length) (h ++ [.map false []]) | _ => .stuck m
      else bif o.beq n%"Comparators" && m.beq n%"greatest" then greatestM as h m
      else match c.call o m as with
      | .stuck => match as with
        -- an enumeration constant
        | [] => bif isUpperId m then .ok (.ctor m) h else .stuck m
        | _ => .stuck m
      | r => liftOut r h m
  | .seq vs => seqMeth c fs vs m as h
  | .map es => mapMeth fs.ap es m as h
  | .some v => optMeth fs.ap (some v) m as h
  | .none => optMeth fs.ap none m as h
  | .set vs => match as with
    | [k] => bif m.beq n%"contains" && isKey k then .ok (.bool (vs.any (keyEq k))) h else .stuck m
    | _ => .stuck m
  | .tup vs =>
    bif m.beq n%"_1" then need vs[0]? h m
    else bif m.beq n%"_2" then need vs[1]? h m
    else bif m.beq n%"_3" then need vs[2]? h m
    else .stuck m
  | .int _ n => match as with
    | [] => need (numMeth c.fm n m) h m
    | _ => .stuck m
  | .flt x => match as with
    | [] => bif m.beq n%"toDouble" then .ok (.flt x) h else .stuck m
    | _ => .stuck m
  | _ => .stuck m

/-! ## Records -/

/-- Positional arguments first, then named ones, then defaults. -/
def fillFields : List (Nat × Option (Val F)) → List (Option Nat × Val F) →
    Option (List (Nat × Val F))
  | [], [] => some []
  | (x, _) :: fs, (none, v) :: as => (fillFields fs as).map ((x, v) :: ·)
  | (x, d) :: fs, as =>
    match as.find? (fun a => a.1 == some x) with
    | some (_, v) => (fillFields fs (as.filter fun a => !(a.1 == some x))).map ((x, v) :: ·)
    | none => match d with
      | some v => (fillFields fs as).map ((x, v) :: ·)
      | none => none
  | [], _ :: _ => none

/-- `v.copy(x = …)` -/
def copyFields : List (Nat × Val F) → List (Option Nat × Val F) → Option (List (Nat × Val F))
  | fs, [] => some fs
  | fs, (some x, v) :: as =>
    bif (assoc x fs).isSome then copyFields (setAssoc x v fs) as else none
  | _, _ => none

def positional : List (Option Nat × Val F) → Option (List (Val F))
  | [] => some []
  | (none, v) :: as => (positional as).map (v :: ·)
  | _ => none

/-! ## Evaluator -/

/-- Names that denote packages and companion objects when nothing binds them. -/
def isModule (x : Nat) : Bool :=
  x.beq n%"math" || x.beq n%"Math" || x.beq n%"Time" || x.beq n%"Duration" ||
  x.beq n%"SnowflakeId" || x.beq n%"ScoringAlgorithm" || x.beq n%"Comparators" ||
  x.beq n%"CosineSimilarityUtil" || x.beq n%"DecayedValueImplicits" || x.beq n%"DecayedValue" ||
  x.beq n%"Implicits" || x.beq n%"mutable"

abbrev Self (F : Type) := Sc → Env F → Heap F → Res F (Val F)

def args (self : Self F) (env : Env F) : Sc → Heap F → Res F (List (Option Nat × Val F))
  | .nil, h => .ok [] h
  | .cons (.named x e) r, h => (self e env h).bind fun v h =>
      (args self env r h).bind fun vs h => .ok ((some x, v) :: vs) h
  | .cons e r, h => (self e env h).bind fun v h =>
      (args self env r h).bind fun vs h => .ok ((none, v) :: vs) h
  | _, _ => .stuck 3

/-- The first case that fits. `none` if none does. -/
def cases (self : Self F) (env : Env F) (v : Val F) : Sc → Heap F → Res F (Option (Val F))
  | .cons (.cas p g b) r, h => match fit p v env with
    | .stuck => .stuck 4
    | .no => cases self env v r h
    | .yes env' => match g with
      | .nil => (self b env' h).bind fun u h => .ok (some u) h
      | g => (self g env' h).bind fun t h => (asBool t h).bind fun t h =>
          bif t then (self b env' h).bind fun u h => .ok (some u) h else cases self env v r h
  | _, h => .ok none h

def orThrow (r : Res F (Option (Val F))) : Res F (Val F) :=
  r.bind fun o h => match o with | some v => .ok v h | none => .throw

def bindPs (fm : FloatModel F) : Sc → List (Val F) → Env F → Option (Env F)
  | .nil, [], env => some env
  | .cons (.param x t _) ps, v :: vs, env => bindPs fm ps vs ((x, coerce fm t v) :: env)
  | _, _, _ => none

/-- Apply a function value, a map or a sequence. -/
def apply (c : Ctx F) (self : Self F) (f : Val F) (as : List (Val F)) (h : Heap F) :
    Res F (Val F) :=
  match f with
  | .clo env ps b => (need (bindPs c.fm ps as env) h 5).bind fun env h => self b env h
  | .pfun env cs => match as with
    | [v] => orThrow (cases self env v cs h)
    | vs => orThrow (cases self env (.tup vs) cs h)
  | .sink => .ok .unit h
  | .seq vs => match as with
    | [.int _ n] => match nth vs n with | some v => .ok v h | none => .throw
    | _ => .stuck 6
  | .ref r => match getH r h with
    | some o => refMeth c (fun _ _ _ => .stuck 6) r o n%"apply" as h
    | none => .stuck 6
  | _ => .stuck 6

def fns (c : Ctx F) (self : Self F) : Fns F where
  ap := apply c self
  part f v h := match f with
    | .pfun env cs => cases self env v cs h
    | _ => .stuck 6

def var (c : Ctx F) (x : Nat) (env : Env F) (h : Heap F) : Res F (Val F) :=
  match assoc x env with
  | some (.cell a) => match getH a h with
    | some (.var v) => .ok v h
    | _ => .stuck x
  | some v => .ok v h
  | none =>
    bif x.beq n%"None" then .ok .none h
    else bif isModule x then .ok (.mod x) h
    else liftOut (c.call 0 x []) h x

def stmts (c : Ctx F) (self : Self F) : Sc → Env F → Heap F → Res F (Val F)
  | .nil, _, h => .ok .unit h
  | .cons (.valS p t e) r, env, h => (self e env h).bind fun v h =>
      match fit p (coerce c.fm t v) env with
      | .yes env => stmts c self r env h
      | .no => .throw
      | .stuck => .stuck 7
  | .cons (.varS x t e) r, env, h => (self e env h).bind fun v h =>
      stmts c self r ((x, .cell h.length) :: env) (h ++ [.var (coerce c.fm t v)])
  | .cons .imp r, env, h => stmts c self r env h
  | .cons e .nil, env, h => self e env h
  | .cons e r, env, h => (self e env h).bind fun _ h => stmts c self r env h
  | _, _, _ => .stuck 8

def Raw.loop (cond body : Heap F → Res F (Val F)) : Nat → Heap F → Res F (Val F)
  | 0, _ => .fuel
  | w+1, h => (cond h).bind fun t h => (asBool t h).bind fun t h =>
      bif t then (body h).bind fun _ h => Raw.loop cond body w h else .ok .unit h

sealed loop {F : Type} : (Heap F → Res F (Val F)) → (Heap F → Res F (Val F)) → Nat → Heap F → Res F (Val F) := Raw.loop

/-- `a op= b` for a variable. -/
def opAssign (c : Ctx F) (op x : Nat) (v : Val F) (env : Env F) (h : Heap F) : Res F (Val F) :=
  match assoc x env with
  | some (.cell a) => match getH a h with
    | some (.var u) => match binop c.fm op u v with
      | some r => .ok .unit (setH a (.var r) h)
      | none => .stuck op
    | _ => .stuck x
  | some (.ref r) => bif op.beq n%"+" then refAdd r v h else .stuck op
  | _ => .stuck x

def unop (fm : FloatModel F) (op : Nat) : Val F → Option (Val F)
  | .bool b => bif op.beq n%"!" then some (.bool !b) else none
  | .flt x => bif op.beq n%"-" then some (.flt (fm.neg x)) else none
  | .int l n => bif op.beq n%"-" then some (mkInt l (-n)) else none
  | _ => none

/-- `f(as)` where nothing binds `f`. -/
def callName (c : Ctx F) (f : Nat) (as : List (Option Nat × Val F)) (h : Heap F) : Res F (Val F) :=
  match c.recs f with
  | some fs => need ((fillFields fs as).map (.obj f)) h f
  | none => match positional as with
    | none => .stuck f
    | some vs =>
      bif f.beq n%"Some" then match vs with | [v] => .ok (.some v) h | _ => .stuck f
      else bif f.beq n%"require" then match vs with
        | .bool b :: _ => bif b then .ok .unit h else .throw
        | _ => .stuck f
      else liftOut (c.call 0 f vs) h f

def newObj (c : Ctx F) (cls : Nat) (as : List (Option Nat × Val F)) (h : Heap F) : Res F (Val F) :=
  bif cls.beq n%"HashMap" then .ok (.ref h.length) (h ++ [.map false []])
  else bif cls.beq n%"HashMap!" then .ok (.ref h.length) (h ++ [.map true []])
  else bif cls.beq n%"ArrayList!" then .ok (.ref h.length) (h ++ [.buf []])
  else match c.recs cls with
    | some fs => (need (fillFields fs as) h cls).bind fun fs h =>
        .ok (.ref h.length) (h ++ [.rcd fs])
    | none => .stuck cls

def evalStep (c : Ctx F) (w : Nat) (self : Self F) : Self F
  | .int n l, _, h => .ok (.int l n) h
  | .flt m e, _, h => .ok (.flt (c.fm.lit m e)) h
  | .str n, _, h => .ok (.str n) h
  | .bool b, _, h => .ok (.bool b) h
  | .null, _, h => .ok .null h
  | .unit, _, h => .ok .unit h
  | .var x, env, h => var c x env h
  | .tup es, env, h => (args self env es h).bind fun vs h =>
      need ((positional vs).map .tup) h 9
  | .lam ps b, env, h => .ok (.clo env ps b) h
  | .pf cs, env, h => .ok (.pfun env cs) h
  | .blk ss, env, h => stmts c self ss env h
  | .ite t a b, env, h => (self t env h).bind fun t h => (asBool t h).bind fun t h =>
      bif t then self a env h else self b env h
  | .mtch e cs, env, h => (self e env h).bind fun v h => orThrow (cases self env v cs h)
  | .whl t b, env, h => loop (self t env) (self b env) w h
  | .forD (.cons (.gen p e) .nil) b, env, h => (self e env h).bind fun v h => match v with
      | .seq vs => forEach (fun as h => match as with
          | [v] => match fit p v env with
            | .yes env => self b env h
            | .no => .ok .unit h
            | .stuck => .stuck 10
          | _ => .stuck 10) vs h
      | _ => .stuck 10
  | .ret e, env, h => (self e env h).bind fun v h => .ret v h
  | .un op e, env, h => (self e env h).bind fun v h => need (unop c.fm op v) h op
  | .bin op a b, env, h => (self a env h).bind fun u h =>
      bif op.beq n%"&&" then (asBool u h).bind fun u h =>
        bif u then self b env h else .ok (.bool false) h
      else bif op.beq n%"||" then (asBool u h).bind fun u h =>
        bif u then .ok (.bool true) h else self b env h
      else (self b env h).bind fun v h => match binop c.fm op u v with
        | some r => .ok r h
        | none => invoke c (fns c self) u op [v] h
  | .asg (.var x) e, env, h => (self e env h).bind fun v h => match assoc x env with
      | some (.cell a) => .ok .unit (setH a (.var v) h)
      | _ => .stuck x
  | .asg (.sel r f) e, env, h => (self r env h).bind fun r h => (self e env h).bind fun v h =>
      match r with
      | .ref a => match getH a h with
        | some (.rcd fs) => .ok .unit (setH a (.rcd (setAssoc f v fs)) h)
        | _ => .stuck f
      | _ => .stuck f
  | .opAsg op (.var x) e, env, h => (self e env h).bind fun v h => opAssign c op x v env h
  | .new (.ty n _) as, env, h => (args self env as h).bind fun as h =>
      newObj c n as h
  | .sel e m, env, h => (self e env h).bind fun v h => invoke c (fns c self) v m [] h
  | .tapp f _, env, h => self f env h
  -- `f[T](as)` and the curried `foldLeft(z)(f)`
  | .app (.tapp f _) as, env, h => self (.app f as) env h
  | .app (.app (.sel e m) a) b, env, h =>
      bif m.beq n%"foldLeft" then
        (self e env h).bind fun v h => (args self env a h).bind fun a h =>
          (args self env b h).bind fun b h => (need (positional (a ++ b)) h m).bind fun as h =>
            invoke c (fns c self) v m as h
      else .stuck m
  | .app (.sel e m) as, env, h => (self e env h).bind fun v h =>
      (args self env as h).bind fun as h =>
        bif m.beq n%"copy" then match v with
          | .obj k fs => need ((copyFields fs as).map (.obj k)) h m
          | _ => .stuck m
        else (need (positional as) h m).bind fun as h =>
          invoke c (fns c self) v m as h
  | .app (.var f) as, env, h => match assoc f env with
      | some _ => (var c f env h).bind fun v h => (args self env as h).bind fun as h =>
          (need (positional as) h f).bind fun as h => apply c self v as h
      | none => (args self env as h).bind fun as h => callName c f as h
  | _, _, _ => .stuck 11

def eval (c : Ctx F) (w : Nat) : Nat → Self F
  | 0 => fun _ _ _ => .fuel
  | n+1 => evalStep c w (eval c w n)

/-- Runs one member. `this` holds the names in scope inside its class. The result of a
`Double` or `Long` member is widened to its declared type. -/
def run (c : Ctx F) (n w : Nat) (f : Sc) (this : Env F) (as : List (Val F)) : Res F (Val F) :=
  match f with
  | .member _ ps t b => match bindPs c.fm ps as this with
    | some env => match eval c w n b env [] with
      | .ok v h => .ok (coerce c.fm t v) h
      | .ret v h => .ok (coerce c.fm t v) h
      | r => r
    | none => .stuck 12
  | _ => .stuck 12

end ScalaSource
