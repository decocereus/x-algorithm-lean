import ScoringInputProof.Reader
import Bridge.Semantics

/-!
# A small evaluator for the Rust that builds value-model inputs

It is separate from `Bridge.eval` and shares only its data: syntax trees, values,
integer ranges and the abstract `f64`. It has no references.

**`&mut` is copy in, copy out.** A `&mut` argument is a copy of the place, and the
place receives the final value when the call returns. A loop over a `&mut` slice
copies each element into the loop variable and back. Rust gives the borrower
exclusive access while the borrow lives, so nobody can see the difference. A
`return` from inside such a loop is `stuck`.

**Closures** run in the environment of the call, at once. Rust runs the closure of
`map` or `filter` later, so `strict` refuses a function in which such a closure has
an effect, unless it is the `map` of `.map(..).collect()`. A closure held in a
variable keeps the environment in which it was written and must have no effect.

**No answer.** `stuck` means that the evaluator gives no meaning. `panic` is a
checked integer overflow. A theorem that states a result rules out both. Two
integer literals of unknown type cannot be combined, and an unknown constant,
function or method is `stuck`. So are a type annotation on `let` and explicit
type arguments of a method. `collect` always builds a `Vec`.

This is a definition. It is compared with rustc on samples, not proved against it.
-/
namespace ScoringInputs
open Bridge (Rs Val FloatModel IntTy assoc setAssoc unify mkInt intTyOf wrap)
variable {F : Type}

/-! ## Results and variables -/

inductive Ans (α : Type)
  | ok (a : α)
  | panic
  | stuck (why : String)

/-- A variable holds a value or a closure. -/
inductive Ent (F : Type)
  | val (v : Val F)
  | fn (f : List (Val F) → Ans (Val F))

abbrev Env (F : Type) := List (String × Ent F)

inductive Res (F α : Type)
  | ok (a : α) (s : Env F)
  | ret (v : Val F) (s : Env F)
  | panic
  | stuck (why : String)

def Res.bind {α β} : Res F α → (α → Env F → Res F β) → Res F β
  | .ok a s, f => f a s
  | .ret v s, _ => .ret v s
  | .panic, _ => .panic
  | .stuck w, _ => .stuck w

/-- Leave a block: forget the variables above height `n`. -/
def Res.pop {α} (n : Nat) : Res F α → Res F α
  | .ok a s => .ok a (s.drop (s.length - n))
  | .ret v s => .ret v (s.drop (s.length - n))
  | .panic => .panic
  | .stuck w => .stuck w

/-- `return` and `?` inside a closure leave the closure only. -/
def Res.unret : Res F (Val F) → Res F (Val F)
  | .ret v s => .ok v s
  | r => r

def Res.ans {α} : Res F α → Ans α
  | .ok a _ => .ok a
  | .ret _ _ => .stuck "return"
  | .panic => .panic
  | .stuck w => .stuck w

def Ans.res {α} (s : Env F) : Ans α → Res F α
  | .ok a => .ok a s
  | .panic => .panic
  | .stuck w => .stuck w

def need {α} (o : Option α) (s : Env F) (w : String) : Res F α :=
  match o with | some a => .ok a s | none => .stuck w

def checked (o : Option (Val F)) : Ans (Val F) :=
  match o with | some v => .ok v | none => .panic

/-- The innermost variable of that name. -/
def look (x : String) : Env F → Option (Ent F)
  | [] => none
  | (y, e) :: t => if y = x then some e else look x t

/-- A variable, then fields. -/
abbrev Place := String × List String

def placeOf : Rs → Option Place
  | .var x => some (x, [])
  | .field a f => (placeOf a).map fun p => (p.1, p.2 ++ [f])
  | .deref a => placeOf a
  | _ => none

def setPath (new : Val F) : List String → Val F → Option (Val F)
  | [], _ => some new
  | f :: p, .struct n fs => (assoc f fs).bind fun u => (setPath new p u).bind fun u =>
      (setAssoc f u fs).map (.struct n)
  | _, _ => none

def store (p : Place) (v : Val F) : Env F → Option (Env F)
  | [] => none
  | (y, e) :: t => if y = p.1 then match e with
      | .val u => (setPath v p.2 u).map fun u => (y, .val u) :: t
      | .fn _ => none
    else (store p v t).map ((y, e) :: ·)

/-! ## Operators -/

def compareInt (op : String) (x y : Int) : Option Bool :=
  if op = "<" then some (decide (x < y)) else if op = "<=" then some (decide (x ≤ y))
  else if op = ">" then some (decide (y < x)) else if op = ">=" then some (decide (y ≤ x))
  else if op = "==" then some (decide (x = y)) else if op = "!=" then some (decide (x ≠ y))
  else none

def compareFlt (fm : FloatModel F) (op : String) (x y : F) : Option Bool :=
  if op = "<" then some (fm.lt x y) else if op = "<=" then some (fm.le x y)
  else if op = ">" then some (fm.lt y x) else if op = ">=" then some (fm.le y x)
  else if op = "==" then some (fm.eq x y) else if op = "!=" then some (!fm.eq x y)
  else none

def intOp (op : String) (t : IntTy) (x y : Int) : Ans (Val F) :=
  if t = .lit then .stuck "literal type"
  else if op = "+" then checked (mkInt t (x + y))
  else if op = "-" then checked (mkInt t (x - y))
  else if op = "/" then if y = 0 then .panic else checked (mkInt t (x.tdiv y))
  else .stuck op

def fltOp (fm : FloatModel F) (op : String) (x y : F) : Ans (Val F) :=
  if op = "+" then .ok (.flt (fm.add x y)) else if op = "-" then .ok (.flt (fm.sub x y))
  else if op = "*" then .ok (.flt (fm.mul x y)) else if op = "/" then .ok (.flt (fm.div x y))
  else .stuck op

def binop (fm : FloatModel F) (op : String) : Val F → Val F → Ans (Val F)
  | .int t x, .int u y => match unify t u with
    | none => .stuck "integer types"
    | some t => match compareInt op x y with
      | some b => .ok (.bool b)
      | none => intOp op t x y
  | .flt x, .flt y => match compareFlt fm op x y with
    | some b => .ok (.bool b)
    | none => fltOp fm op x y
  | _, _ => .stuck op

/-- `x as T` between integer types. -/
def castTo (t : Rs) : Val F → Option (Val F)
  | .int u n => match t with
    | .ty m _ => if u = .lit then none else (intTyOf m).map fun t => .int t (wrap t n)
    | _ => none
  | _ => none

def asBool (v : Val F) (s : Env F) : Res F Bool :=
  match v with | .bool b => .ok b s | _ => .stuck "bool"

/-! ## Patterns -/

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Match (F : Type) := Option (Option (Env F))

def Match.seq (a b : Match F) : Match F :=
  match a, b with
  | some (some x), some (some y) => some (some (y ++ x))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

mutual
def bindPat : Rs → Val F → Match F
  | .var x, v => some (some [(x, .val v)])
  | .bindMut x, v => some (some [(x, .val v)])
  | .tup ps, .tup vs => bindPats ps vs
  | .path p, v => if p = "None" then match v with
      | .none => some (some [])
      | .some _ => some none
      | _ => none
    else none
  | .call (.path p) ps, v => if p = "Some" then match v with
      | .none => some none
      | .some u => bindPats ps [u]
      | _ => none
    else if p = "Ok" ∨ p = "Err" then match v with
      | .ctor q us => if q = p then bindPats ps us else some none
      | _ => none
    else none
  | _, _ => none
def bindPats : Rs → List (Val F) → Match F
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
end

/-! ## Methods -/

inductive Arg (F : Type)
  | val (v : Val F)
  | fn (f : List (Val F) → Env F → Res F (Val F))

abbrev Fun (F : Type) := List (Val F) → Env F → Res F (Val F)

/-- What a linked function returns, and the final value of each `&mut` parameter. -/
abbrev Fn (F : Type) := List (Val F) → Ans (Val F × List (Option (Val F)))

/-- What a program is linked against. -/
structure Ctx (F : Type) where
  fm : FloatModel F
  consts : List (String × Val F) := []
  fns : List (String × Fn F) := []
  /-- `AuthorRulesEvaluator::get(author, AuthorExplorationBonus)`. -/
  rules : Nat → F := fun _ => fm.lit 0 0
  /-- What `unwrap_or_default` returns for `None`. The caller's type decides it. -/
  dflt : Option (Val F) := none

def mapF (f : Fun F) : List (Val F) → Env F → Res F (List (Val F))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun u s => (mapF f vs s).bind fun us s => .ok (u :: us) s

def filterF (f : Fun F) : List (Val F) → Env F → Res F (List (Val F))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      (filterF f vs s).bind fun us s => .ok (if b then v :: us else us) s

def filterMapF (f : Fun F) : List (Val F) → Env F → Res F (List (Val F))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun o s => (filterMapF f vs s).bind fun us s => match o with
      | .none => .ok us s
      | .some u => .ok (u :: us) s
      | _ => .stuck "filter_map"

def foldF (f : Fun F) : Val F → List (Val F) → Env F → Res F (Val F)
  | a, [], s => .ok a s
  | a, v :: vs, s => (f [a, v] s).bind fun a s => foldF f a vs s

def allF (f : Fun F) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok (.bool true) s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      if b then allF f vs s else .ok (.bool false) s

/-- A hash map is a list of entries with integer keys. `none`: a key is not an integer. -/
def mapGet (k : Val F) : List (Val F × Val F) → Option (Option (Val F))
  | [] => match k with | .int _ _ => some none | _ => none
  | (x, v) :: t => match x, k with
    | .int _ a, .int _ b => if a = b then some (some v) else mapGet k t
    | _, _ => none

abbrev Meth (F : Type) := Ctx F → Option Place → Val F → List (Arg F) → Env F → Res F (Val F)

namespace M
def same : Meth F := fun _ _ v _ s => .ok v s
def iter : Meth F
  | _, _, .list vs, [], s => .ok (.list vs) s
  | _, _, _, _, _ => .stuck "iter"
def collect : Meth F
  | _, _, .list vs, [], s => .ok (.list vs) s
  | _, _, _, _, _ => .stuck "collect"
def isSome : Meth F
  | _, _, .some _, [], s => .ok (.bool true) s
  | _, _, .none, [], s => .ok (.bool false) s
  | _, _, _, _, _ => .stuck "is_some"
def isNone : Meth F
  | _, _, .some _, [], s => .ok (.bool false) s
  | _, _, .none, [], s => .ok (.bool true) s
  | _, _, _, _, _ => .stuck "is_none"
def isSomeAnd : Meth F
  | _, _, .some v, [.fn f], s => f [v] s
  | _, _, .none, [.fn _], s => .ok (.bool false) s
  | _, _, _, _, _ => .stuck "is_some_and"
def map : Meth F
  | _, _, .some v, [.fn f], s => (f [v] s).bind fun u s => .ok (.some u) s
  | _, _, .none, [.fn _], s => .ok .none s
  | _, _, .list vs, [.fn f], s => (mapF f vs s).bind fun us s => .ok (.list us) s
  | _, _, _, _, _ => .stuck "map"
def filter : Meth F
  | _, _, .some v, [.fn f], s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      .ok (if b then .some v else .none) s
  | _, _, .none, [.fn _], s => .ok .none s
  | _, _, .list vs, [.fn f], s => (filterF f vs s).bind fun us s => .ok (.list us) s
  | _, _, _, _, _ => .stuck "filter"
def filterMap : Meth F
  | _, _, .list vs, [.fn f], s => (filterMapF f vs s).bind fun us s => .ok (.list us) s
  | _, _, _, _, _ => .stuck "filter_map"
def fold : Meth F
  | _, _, .list vs, [.val a, .fn f], s => foldF f a vs s
  | _, _, _, _, _ => .stuck "fold"
def all : Meth F
  | _, _, .list vs, [.fn f], s => allF f vs s
  | _, _, _, _, _ => .stuck "all"
def mapOrElse : Meth F
  | _, _, .some v, [.fn _, .fn g], s => g [v] s
  | _, _, .none, [.fn f, .fn _], s => f [] s
  | _, _, _, _, _ => .stuck "map_or_else"
def unwrapOr : Meth F
  | _, _, .some v, [.val _], s => .ok v s
  | _, _, .none, [.val d], s => .ok d s
  | _, _, _, _, _ => .stuck "unwrap_or"
def unwrapOrDefault : Meth F
  | _, _, .some v, [], s => .ok v s
  | G, _, .none, [], s => need G.dflt s "unwrap_or_default"
  | _, _, _, _, _ => .stuck "unwrap_or_default"
def okOrElse : Meth F
  | _, _, .some v, [.fn _], s => .ok (.ctor "Ok" [v]) s
  | _, _, .none, [.fn f], s => (f [] s).bind fun e s => .ok (.ctor "Err" [e]) s
  | _, _, _, _, _ => .stuck "ok_or_else"
/-- `Option::zip` and `Iterator::zip`. -/
def zip : Meth F
  | _, _, .some a, [.val (.some b)], s => .ok (.some (.tup [a, b])) s
  | _, _, .some _, [.val .none], s => .ok .none s
  | _, _, .none, [.val (.some _)], s => .ok .none s
  | _, _, .none, [.val .none], s => .ok .none s
  | _, _, .list vs, [.val (.list us)], s => .ok (.list (List.zipWith (fun a b => .tup [a, b]) vs us)) s
  | _, _, _, _, _ => .stuck "zip"
def then_ : Meth F
  | _, _, .bool b, [.fn f], s => if b then (f [] s).bind fun v s => .ok (.some v) s else .ok .none s
  | _, _, _, _, _ => .stuck "then"
def thenSome : Meth F
  | _, _, .bool b, [.val v], s => .ok (if b then .some v else .none) s
  | _, _, _, _, _ => .stuck "then_some"
/-- For the encoded payload, `Bytes [empty, decoded]`. -/
def isEmpty : Meth F
  | _, _, .list vs, [], s => .ok (.bool vs.isEmpty) s
  | _, _, .ctor "Bytes" [b, _], [], s => .ok b s
  | _, _, _, _, _ => .stuck "is_empty"
def len : Meth F
  | _, _, .list vs, [], s => .ok (.int .usize vs.length) s
  | _, _, _, _, _ => .stuck "len"
def isFinite : Meth F
  | G, _, .flt x, [], s => .ok (.bool (G.fm.finite x)) s
  | _, _, _, _, _ => .stuck "is_finite"
/-- `u64 >> u32` for a shift below 64. -/
def shr : Meth F
  | _, _, .int .u64 a, [.val (.int .u32 b)], s =>
    if a < 0 ∨ b < 0 then .stuck ">>" else
    if b < 64 then .ok (.int .u64 ((a.toNat >>> b.toNat : Nat) : Int)) s else .panic
  | _, _, _, _, _ => .stuck ">>"
/-- `Params::get`, on a structure whose fields are named after the feature types, and
`AuthorRulesEvaluator::get`. -/
def get : Meth F
  | _, _, .struct "Params" fs, [.val (.ctor n [])], s => need (assoc n fs) s "param"
  | G, _, .ctor "AuthorRules" [], [.val (.int .u64 a), .val (.ctor "AuthorExplorationBonus" [])], s =>
    .ok (.flt (G.rules a.toNat)) s
  | _, _, _, _, _ => .stuck "get"
/-- `HashMap::entry` names the map it borrows. -/
def entry : Meth F
  | _, some (x, []), .map es, [.val k], s => .ok (.ctor "Entry" [.str x, .map es, k]) s
  | _, _, _, _, _ => .stuck "entry"
/-- Returns a copy of the stored value. Rust returns `&mut V`, and writing through this
copy is `stuck`, because a call is not a place. -/
def orInsertWith : Meth F
  | _, _, .ctor "Entry" [.str x, .map es, k], [.fn f], s => match mapGet k es with
    | some (some v) => .ok v s
    | some none => (f [] s).bind fun v s =>
        (need (store (x, []) (.map (es ++ [(k, v)])) s) s "entry").bind fun s' _ => .ok v s'
    | none => .stuck "key"
  | _, _, _, _, _ => .stuck "or_insert_with"
/-- Metrics have no effect on any value here. -/
def metric (r : Val F) : Meth F
  | _, _, .ctor "metric" [], [.val _], s => .ok r s
  | _, _, .ctor "metric" [], [], s => .ok r s
  | _, _, _, _, _ => .stuck "metric"
end M

abbrev unit : Val F := .tup []

def methods : List (String × Meth F) :=
  [("iter", M.iter), ("iter_mut", M.iter), ("into_iter", M.iter), ("into", M.same), ("as_ref", M.same), ("as_deref", M.same),
   ("copied", M.iter), ("collect", M.collect), ("is_some", M.isSome), ("is_none", M.isNone),
   ("is_some_and", M.isSomeAnd), ("map", M.map), ("filter", M.filter), ("filter_map", M.filterMap),
   ("fold", M.fold), ("all", M.all), ("map_or_else", M.mapOrElse), ("unwrap_or", M.unwrapOr),
   ("unwrap_or_default", M.unwrapOrDefault), ("ok_or_else", M.okOrElse), ("zip", M.zip), ("then", M.then_),
   ("then_some", M.thenSome), ("is_empty", M.isEmpty), ("len", M.len), ("is_finite", M.isFinite),
   ("shr", M.shr), ("get", M.get), ("entry", M.entry), ("or_insert_with", M.orInsertWith),
   ("with_label_values", M.metric (.ctor "metric" [])), ("inc", M.metric unit), ("inc_by", M.metric unit)]

/-- Associated functions of the standard library. -/
def lib (fm : FloatModel F) (g : String) (vs : List (Val F)) : Ans (Val F) :=
  if g = "u64::from" then match vs with
    | [.bool b] => .ok (.int .u64 (if b then 1 else 0))
    | _ => .stuck g
  else if g = "f64::from" then match vs with
    | [.int .u32 n] => .ok (.flt (fm.ofInt n))
    | _ => .stuck g
  else if g = "HashMap::new" then match vs with | [] => .ok (.map []) | _ => .stuck g
  else if g = "Default::default" then match vs with | [] => .ok (.ctor "Default" []) | _ => .stuck g
  else .stuck g

/-! ## Which programs may run -/

/-- No syntactic side effect. -/
def pure : Rs → Bool
  | .assign .. | .opAssign .. | .addrMut _ => false
  | .mcall r m _ as => !(["iter_mut", "entry", "or_insert_with"].contains m) && pure r && pure as
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b | .letc a b
  | .clos a b | .cast a b | .mtch a b | .struct _ a b | .call a b => pure a && pure b
  | .not a | .neg a | .addr a | .deref a | .field a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .init _ a => pure a
  | .ite a b c | .arm a b c | .forE a b c => pure a && pure b && pure c
  | .letS a b c d => pure a && pure b && pure c && pure d
  | _ => true

/-- Every closure argument has no effect. -/
def pureArgs : Rs → Bool
  | .cons (.clos _ b) t => pure b && pureArgs t
  | .cons _ t => pureArgs t
  | _ => true

/-- Closures with an effect appear only as the `map` of `.map(..).collect()`. `free` holds
for the receiver of such a `collect`. -/
def strict (free : Bool) : Rs → Bool
  | .mcall r m _ as => strict (m == "collect") r && strict false as && (free && m == "map" || pureArgs as)
  | .letS a b (.clos _ c) d => pure c && strict false a && strict false b && strict false c && strict false d
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b | .letc a b
  | .clos a b | .cast a b | .mtch a b | .struct _ a b | .assign a b | .opAssign _ a b | .call a b =>
    strict false a && strict false b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .init _ a => strict false a
  | .ite a b c | .arm a b c | .forE a b c => strict false a && strict false b && strict false c
  | .letS a b c d => strict false a && strict false b && strict false c && strict false d
  | _ => true

/-! ## Evaluation -/

/-- The place of each `&mut` argument. -/
def dests : Rs → List (Option Place)
  | .cons (.addrMut e) t => placeOf e :: dests t
  | .cons _ t => none :: dests t
  | _ => []

/-- Copy out. A `&mut` parameter and a `&mut` argument must meet. -/
def writeBack : List (Option Place) → List (Option (Val F)) → Env F → Option (Env F)
  | [], [], s => some s
  | none :: ps, none :: vs, s => writeBack ps vs s
  | some p :: ps, some v :: vs, s => (store p v s).bind (writeBack ps vs)
  | _, _, _ => none

def vals : List (Arg F) → Option (List (Val F))
  | [] => some []
  | .val v :: as => (vals as).map (v :: ·)
  | _ => none

/-- The slice a loop may write through: `x`, `x.iter_mut()` or `x.iter_mut().zip(..)`. -/
def writes : Rs → Option String
  | .var x => some x
  | .mcall r m _ _ => if m = "iter_mut" ∨ m = "zip" then match r with
      | .var x => if m = "iter_mut" then some x else none
      | .mcall (.var x) n _ _ => if m = "zip" ∧ n = "iter_mut" then some x else none
      | _ => none
    else none
  | _ => none

/-- The loop variable that stands for an element of that slice. -/
def element : Rs → Option String
  | .var a => some a
  | .tup (.cons (.var a) _) => some a
  | _ => none

/-- A loop that writes nothing back. -/
def loop (f : Val F → Env F → Res F (Val F)) : List (Val F) → Env F → Res F (Val F)
  | [], s => .ok unit s
  | v :: vs, s => (f v s).bind fun _ s => loop f vs s

/-- A loop whose body also returns the new value of the element. -/
def loopW (f : Val F → Env F → Res F (Val F)) : List (Val F) → Env F → Res F (List (Val F))
  | [], s => .ok [] s
  | v :: vs, s => match f v s with
    | .ok u s => (loopW f vs s).bind fun us s => .ok (u :: us) s
    | .ret _ _ => .stuck "return from a loop over &mut"
    | .panic => .panic
    | .stuck w => .stuck w

def overlay (fs : List (String × Val F)) : List (String × Val F) → List (String × Val F)
  | [] => []
  | (f, v) :: r => (f, (assoc f fs).getD v) :: overlay fs r

/-- Call a function item: linked, or from the library. -/
def callItem (G : Ctx F) (g : String) (vs : List (Val F)) (ds : List (Option Place)) (s : Env F) : Res F (Val F) :=
  match assoc g G.fns with
  | some f => (Ans.res s (f vs)).bind fun r s =>
      (need (writeBack ds r.2 s) s "&mut").bind fun s' _ => .ok r.1 s'
  | none => Ans.res s (lib G.fm g vs)

/-- What a closure argument does. -/
def enclose (ps : Rs) (run : Env F → Res F (Val F)) : Fun F := fun vs s =>
  match bindPats ps vs with
  | some (some bs) => (run (bs ++ s)).unret.pop s.length
  | _ => .stuck "closure parameters"

/-- What a closure held in a variable does, in the environment `s` of its definition. -/
def closed (ps : Rs) (s : Env F) (run : Env F → Res F (Val F)) (vs : List (Val F)) : Ans (Val F) :=
  match bindPats ps vs with
  | some (some bs) => (run (bs ++ s)).unret.ans
  | _ => .stuck "closure parameters"

/-- One round of a loop that writes nothing back. -/
def round (p : Rs) (run : Env F → Res F (Val F)) (v : Val F) (s : Env F) : Res F (Val F) :=
  match bindPat p v with
  | some (some bs) => Res.pop s.length (run (bs ++ s))
  | _ => .stuck "for"

/-- One round of a loop that writes back: the final value of the element. -/
def roundW (p : Rs) (run : Env F → Res F (Val F)) (v : Val F) (s : Env F) : Res F (Val F) :=
  match bindPat p v, element p with
  | some (some bs), some a => Res.pop s.length <| (run (bs ++ s)).bind fun _ s => match look a s with
      | some (.val u) => .ok u s
      | _ => .stuck "for"
  | _, _ => .stuck "for"

/-- `Some` as a function. -/
def wrap1 : Fun F
  | [v], s => .ok (.some v) s
  | _, _ => .stuck "Some"

mutual
def eval (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .int n suf, s => if suf = "" then .ok (.int .lit n) s else
      need ((intTyOf suf).map fun t => .int t n) s "suffix"
  | .flt m e, s => .ok (.flt (G.fm.lit m e)) s
  | .str t, s => .ok (.str t) s
  | .bool b, s => .ok (.bool b) s
  | .var x, s => match look x s with
    | some (.val v) => .ok v s
    | _ => .stuck x
  | .path p, s => if p = "None" then .ok .none s else need (assoc p G.consts) s p
  | .bin op a b, s => (eval G a s).bind fun x s => (eval G b s).bind fun y s => (binop G.fm op x y).res s
  | .and a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then eval G b s else .ok (.bool false) s
  | .or a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then .ok (.bool true) s else eval G b s
  | .not a, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s => .ok (.bool !x) s
  | .addr a, s => eval G a s
  | .deref a, s => eval G a s
  | .field a f, s => (eval G a s).bind fun x s => match x with
      | .struct _ fs => need (assoc f fs) s f
      | _ => .stuck f
  | .cast a t, s => (eval G a s).bind fun x s => need (castTo t x) s "as"
  | .tryE a, s => (eval G a s).bind fun x s => match x with
      | .some v => .ok v s
      | .none => .ret .none s
      | .ctor k [v] => if k = "Ok" then .ok v s else if k = "Err" then .ret x s else .stuck "?"
      | _ => .stuck "?"
  | .call f as, s => (args G as s).bind fun as' s => (need (vals as') s "closure argument").bind fun vs s =>
      match f with
      | .path p => if p = "Some" then match vs with
          | [v] => .ok (.some v) s
          | _ => .stuck p
        else if p = "Ok" ∨ p = "Err" then .ok (.ctor p vs) s else .stuck p
      | .var g => match look g s with
        | some (.fn f) => (f vs).res s
        | some (.val _) => .stuck g
        | none => callItem G g vs (dests as) s
      | _ => .stuck "call"
  | .mcall r m ts as, s => (eval G r s).bind fun v s => (args G as s).bind fun as s =>
      match ts, assoc m methods with
      | .nil, some f => f G (placeOf r) v as s
      | _, _ => .stuck m
  | .ite c t e, s => Res.pop s.length <| (eval G c s).bind fun x s' => (asBool x s').bind fun x s' =>
      if x then eval G t s' else eval G e (s'.drop (s'.length - s.length))
  | .letc p e, s => (eval G e s).bind fun v s => match bindPat p v with
      | some (some bs) => .ok (.bool true) (bs ++ s)
      | some none => .ok (.bool false) s
      | none => .stuck "let"
  | .mtch e as, s => (eval G e s).bind fun v s => arms G as v s
  | .blk ss, s => Res.pop s.length (stmts G ss s)
  | .semi e, s => (eval G e s).bind fun _ s => .ok unit s
  | .ret e, s => (eval G e s).bind fun v s => .ret v s
  | .forE p it b, s => (eval G it s).bind fun v s => match v with
      | .list vs => match writes it with
        | none => loop (round p (eval G b)) vs s
        | some x => (loopW (roundW p (eval G b)) vs s).bind fun us s => match look x s with
              | some (.val (.list old)) =>
                (need (store (x, []) (.list (us ++ old.drop us.length)) s) s "for").bind fun s' _ => .ok unit s'
              | _ => .stuck "for"
      | _ => .stuck "for"
  | .assign a b, s => (eval G b s).bind fun v s => match placeOf a with
      | some p => (need (store p v s) s "=").bind fun s' _ => .ok unit s'
      | none => .stuck "="
  | .opAssign op a b, s => (eval G b s).bind fun v s => match placeOf a with
      | some p => (eval G a s).bind fun u s => (Ans.res s (binop G.fm op u v)).bind fun w s =>
          (need (store p w s) s "=").bind fun s' _ => .ok unit s'
      | none => .stuck op
  | .struct n fs base, s => (inits G fs s).bind fun fs s => match base with
      | .nil => .ok (.struct n fs) s
      | base => (eval G base s).bind fun d s => match d with
        | .ctor k [] => if k = "Default" then match assoc (n ++ "::default") G.fns with
            | some f => (Ans.res s (f [])).bind fun r s => match r.1 with
              | .struct _ gs => .ok (.struct n (overlay fs gs)) s
              | _ => .stuck n
            | none => .stuck n
          else .stuck n
        | _ => .stuck n
  | .tup es, s => (args G es s).bind fun as s => need ((vals as).map .tup) s "tuple"
  | .arr es, s => (args G es s).bind fun as s => need ((vals as).map .list) s "array"
  | .rep e n, s => (eval G e s).bind fun v s => (eval G n s).bind fun n s => match n with
      | .int _ n => .ok (.list (List.replicate n.toNat v)) s
      | _ => .stuck "array"
  | _, _ => .stuck "syntax"

def args (G : Ctx F) : Rs → Env F → Res F (List (Arg F))
  | .nil, s => .ok [] s
  | .cons h t, s => match h with
    | .clos ps b => (args G t s).bind fun as s => .ok (.fn (enclose ps (eval G b)) :: as) s
    | .addrMut e => (eval G e s).bind fun v s => (args G t s).bind fun as s => .ok (.val v :: as) s
    | .var x => match look x s with
      | some (.val v) => (args G t s).bind fun as s => .ok (.val v :: as) s
      | some (.fn _) => .stuck x
      -- a function item passed by name
      | none => (args G t s).bind fun as s => .ok (.fn (fun vs s₀ => callItem G x vs (vs.map fun _ => none) s₀) :: as) s
    -- the constructor `Some` passed by name
    | .path p => if p = "Some" then (args G t s).bind fun as s => .ok (.fn wrap1 :: as) s
      else (need (if p = "None" then some .none else assoc p G.consts) s p).bind fun v s =>
        (args G t s).bind fun as s => .ok (.val v :: as) s
    | h => (eval G h s).bind fun v s => (args G t s).bind fun as s => .ok (.val v :: as) s
  | _, _ => .stuck "arguments"

def inits (G : Ctx F) : Rs → Env F → Res F (List (String × Val F))
  | .nil, s => .ok [] s
  | .cons (.init f e) t, s => (eval G e s).bind fun v s => (inits G t s).bind fun fs s => .ok ((f, v) :: fs) s
  | _, _ => .stuck "fields"

def arms (G : Ctx F) : Rs → Val F → Env F → Res F (Val F)
  | .cons (.arm p g b) t, v, s => match g, bindPat p v with
    | .nil, some (some bs) => Res.pop s.length (eval G b (bs ++ s))
    | .nil, some none => arms G t v s
    | _, _ => .stuck "match"
  | _, _, _ => .stuck "match"

def stmts (G : Ctx F) : Rs → Env F → Res F (Val F)
  | .nil, s => .ok unit s
  | .cons h t, s => match h with
    -- a type annotation could decide the type of a literal, which is not modelled
    | .letS p ty i els => match ty, i with
      | .nil, .clos ps b => match p with
        | .var x => stmts G t ((x, .fn (closed ps s (eval G b))) :: s)
        | _ => .stuck "let"
      | .nil, i => (eval G i s).bind fun v s => match bindPat p v with
        | some (some bs) => stmts G t (bs ++ s)
        | some none => (eval G els s).bind fun _ _ => .stuck "let else"
        | none => .stuck "let"
      | _, _ => .stuck "type annotation"
    | h => match t with
      | .nil => eval G h s
      | t => (eval G h s).bind fun _ s => stmts G t s
  | _, _ => .stuck "statements"
end

/-! ## Functions -/

def isMut : Rs → Bool
  | .addrMut _ => true
  | _ => false

/-- Parameters, first at the bottom of the stack. -/
def frame : Rs → List (Val F) → Option (Env F)
  | .nil, [] => some []
  | .cons (.param (.var x) _) ps, v :: vs => (frame ps vs).map ((x, .val v) :: ·)
  | _, _ => none

/-- The final value of each `&mut` parameter. -/
def finals : Rs → Env F → Option (List (Option (Val F)))
  | .nil, [] => some []
  | .cons (.param _ t) ps, (_, e) :: s => (finals ps s).bind fun r =>
      if isMut t then match e with | .val v => some (some v :: r) | .fn _ => none else some (none :: r)
  | _, _ => none

/-- `Self` in a struct literal. -/
def named (self : String) : Val F → Val F
  | .struct n fs => .struct (if n = "Self" then self else n) fs
  | .some v => .some (named self v)
  | v => v

/-- The meaning of a parsed function. -/
def callFn (G : Ctx F) (self : String) (f : Rs) : Fn F := fun vs =>
  match f with
  | .fn _ ps _ body => if strict false body then match frame ps vs with
      | none => .stuck "parameters"
      | some e => match eval G body e.reverse with
        | .ok v s | .ret v s => match finals ps s.reverse with
          | some outs => .ok (named self v, outs)
          | none => .stuck "parameters"
        | .panic => .panic
        | .stuck w => .stuck w
    else .stuck "a closure with an effect"
  | _ => .stuck "not a function"

-- `enclose`, `round` and `roundW` stay folded, so that inductions over lists can name them.
sir_eqns wrap1 Res.bind Res.pop Res.unret Res.ans Ans.res need checked look placeOf setPath store compareInt compareFlt
  intOp fltOp binop castTo asBool Match.seq bindPat bindPats mapF filterF filterMapF foldF allF mapGet M.same M.iter
  M.collect M.isSome M.isNone M.isSomeAnd M.map M.filter M.filterMap M.fold M.all M.mapOrElse M.unwrapOr
  M.unwrapOrDefault M.okOrElse M.zip M.then_ M.thenSome M.isEmpty M.len M.isFinite M.shr M.get M.entry M.orInsertWith
  M.metric methods lib pure pureArgs strict dests writeBack vals writes element closed loop loopW overlay callItem eval args
  inits arms stmts isMut frame finals named callFn Bridge.assoc Bridge.setAssoc Bridge.unify Bridge.intTyOf
attribute [sir] List.reverse_cons List.length_cons List.length_nil List.drop_zero List.drop_succ_cons Nat.sub_self

end ScoringInputs
