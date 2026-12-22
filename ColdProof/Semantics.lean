import ColdProof.Attr
import ScoringInputProof.Semantics

/-!
# A small evaluator for `author_cold_start.rs`

Syntax trees, values, integer ranges, the abstract `f64`, stable sorting and equality come from
`Bridge`, and arithmetic comes from `ScoringInputs`. What is new here is a **tick**: a counter that goes
up with every reading of the clock and every random draw. Reading number `t` may return anything, so a
theorem covers a clock that moves during the call and any random generator.

**What comes from outside** is in `World`: post age, both random draws, the author rules, the test
that `Beta::new` makes, and the cast from `f64` to `usize`.

**Lazy adaptors.** Rust interleaves the closures of an iterator chain. This evaluator runs one closure
over all elements and then the next. That gives the same result if at most one closure of the chain has
an effect and `collect` consumes the chain at once. Otherwise it is `stuck`.

**No answer.** `stuck` means that the evaluator gives no meaning, `panic` that Rust would panic. A
theorem that states a result rules out both. An unknown name, constant, variant or method is `stuck`.

A `HashSet` is a list, because this file only asks it `contains`. A `Duration` is a number of
nanoseconds. A shared reference is the value it points to. The only `&mut` is the handle of the
thread's random generator, which has no state of its own.

This is a definition. `checks/ColdStartSelection.py` compares it with rustc on samples. It is not proved
against Rust.
-/
namespace ColdProof
open Bridge (Rs Val FloatModel IntTy assoc intTyOf wrap ordV toOrd sortV valEq)
variable {F : Type}

/-! ## Inputs from outside -/

structure World (F : Type) where
  fm : FloatModel F
  /-- `x as usize`. -/
  toUsize : F → Nat
  /-- `duration_since_creation_opt(id)` at tick `t`, in nanoseconds. -/
  age : Nat → Nat → Option Nat
  /-- `random_range(lo..hi)` at tick `t`. -/
  slot : Nat → Nat → Nat → Nat
  /-- Whether `Beta::new(a, b)` succeeds. -/
  betaOk : F → F → Bool
  /-- A sample of that distribution at tick `t`. -/
  beta : Nat → F → F → F
  /-- `AuthorRulesEvaluator::get(author, feature)`, by name of the feature. -/
  rules : String → Nat → Bool

/-! ## Results -/

/-- Variables, innermost first. -/
abbrev Env (F : Type) := List (String × Val F)

/-- `t` is the tick after the step. -/
inductive Res (F α : Type)
  | ok (a : α) (s : Env F) (t : Nat)
  | ret (v : Val F) (t : Nat)
  | panic
  | stuck (why : String)

def Res.bind {α β} : Res F α → (α → Env F → Nat → Res F β) → Res F β
  | .ok a s t, f => f a s t
  | .ret v t, _ => .ret v t
  | .panic, _ => .panic
  | .stuck w, _ => .stuck w

/-- Leave a block: forget the variables above height `n`. -/
def Res.pop {α} (n : Nat) : Res F α → Res F α
  | .ok a s t => .ok a (s.drop (s.length - n)) t
  | r => r

def need {α} (o : Option α) (s : Env F) (t : Nat) (w : String) : Res F α :=
  match o with | some a => .ok a s t | none => .stuck w

def orPanic {α} (o : Option α) (s : Env F) (t : Nat) : Res F α :=
  match o with | some a => .ok a s t | none => .panic

def pureRes {α} (s : Env F) (t : Nat) : ScoringInputs.Ans α → Res F α
  | .ok a => .ok a s t
  | .panic => .panic
  | .stuck w => .stuck w

/-- What a linked function returns, with the tick after the call. -/
inductive Ans (F : Type)
  | ok (v : Val F) (t : Nat)
  | panic
  | stuck (why : String)

/-- A function gets its arguments and the tick. -/
abbrev Fn (F : Type) := List (Val F) → Nat → Ans F

def Ans.res (s : Env F) : Ans F → Res F (Val F)
  | .ok v t => .ok v s t
  | .panic => .panic
  | .stuck w => .stuck w

/-- `return` and the last expression of a function body give its value. -/
def Res.ans : Res F (Val F) → Ans F
  | .ok v _ t => .ok v t
  | .ret v t => .ok v t
  | .panic => .panic
  | .stuck w => .stuck w

/-! ## Variables and operators -/

def store (x : String) (v : Val F) : Env F → Option (Env F)
  | [] => none
  | (y, u) :: s => if y = x then some ((y, v) :: s) else (store x v s).map ((y, u) :: ·)

def asBool (v : Val F) (s : Env F) (t : Nat) : Res F Bool :=
  match v with | .bool b => .ok b s t | _ => .stuck "bool"

/-- Comparison and arithmetic of `ScoringInputs`, with `==` on strings and on enum variants that hold nothing. -/
def binop (fm : FloatModel F) (op : String) : Val F → Val F → ScoringInputs.Ans (Val F)
  | .ctor a [], .ctor b [] => if op = "==" then .ok (.bool (decide (a = b))) else .stuck op
  | .str a, .str b => if op = "==" then .ok (.bool (a == b)) else .stuck op
  | a, b => ScoringInputs.binop fm op a b

/-- `x as T`. -/
def castTo (W : World F) (ty : Rs) : Val F → Option (Val F)
  | .int u n => match ty with
    | .ty m _ => if m = "f64" then some (.flt (W.fm.ofInt n))
      else if u = .lit then none else (intTyOf m).map fun t => .int t (wrap t n)
    | _ => none
  | .flt x => match ty with
    | .ty m _ => if m = "usize" then some (.int .usize (W.toUsize x)) else none
    | _ => none
  | _ => none

/-! ## Patterns -/

/-- The enum variants of the file. Every other name in capitals has to be a constant. -/
def variants : List String :=
  ["ViewerArm::Holdout", "ViewerArm::Control", "ViewerArm::Treatment",
   "AuthorCorpus::NotBucketed", "AuthorCorpus::Control", "AuthorCorpus::Treatment"]

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Match (F : Type) := Option (Option (Env F))

def Match.seq : Match F → Match F → Match F
  | some (some x), some (some y) => some (some (y ++ x))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

mutual
def bindPat : Rs → Val F → Match F
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, v)])
  | .bindMut x, v => some (some [(x, v)])
  | .bool b, .bool c => some (if b = c then some [] else none)
  | .tup ps, .tup vs => bindPats ps vs
  | .path p, v => if p = "None" then match v with
      | .none => some (some [])
      | .some _ => some none
      | _ => none
    else if variants.contains p then match v with
      | .ctor q [] => some (if q = p then some [] else none)
      | _ => none
    else none
  | .call (.path p) ps, v => if p = "Some" then match v with
      | .none => some none
      | .some u => bindPats ps [u]
      | _ => none
    else none
  | .alt a b, v => match bindPat a v with
    | some none => bindPat b v
    | r => r
  | _, _ => none
def bindPats : Rs → List (Val F) → Match F
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
end

/-! ## Closures over lists -/

abbrev Fun (F : Type) := List (Val F) → Env F → Nat → Res F (Val F)

def mapF (f : Fun F) : List (Val F) → Env F → Nat → Res F (List (Val F))
  | [], s, t => .ok [] s t
  | v :: vs, s, t => (f [v] s t).bind fun u s t => (mapF f vs s t).bind fun us s t => .ok (u :: us) s t

def filterF (f : Fun F) : List (Val F) → Env F → Nat → Res F (List (Val F))
  | [], s, t => .ok [] s t
  | v :: vs, s, t => (f [v] s t).bind fun b s t => (asBool b s t).bind fun b s t =>
      (filterF f vs s t).bind fun us s t => .ok (if b then v :: us else us) s t

def anyF (f : Fun F) : List (Val F) → Env F → Nat → Res F (Val F)
  | [], s, t => .ok (.bool false) s t
  | v :: vs, s, t => (f [v] s t).bind fun b s t => (asBool b s t).bind fun b s t =>
      if b then .ok (.bool true) s t else anyF f vs s t

def findF (f : Fun F) : List (Val F) → Env F → Nat → Res F (Val F)
  | [], s, t => .ok .none s t
  | v :: vs, s, t => (f [v] s t).bind fun b s t => (asBool b s t).bind fun b s t =>
      if b then .ok (.some v) s t else findF f vs s t

/-- A comparator, run where it is written. -/
def cmpOf (f : Fun F) (s : Env F) (t : Nat) (a b : Val F) : Option Ordering :=
  match f [a, b] s t with
  | .ok o _ _ => toOrd o
  | _ => none

/-- `Iterator::max_by`: `reduce` that keeps the first of two only if it is `Greater`. -/
def maxBy (c : Val F → Val F → Option Ordering) (a : Val F) : List (Val F) → Option (Val F)
  | [] => some a
  | v :: vs => match c a v with
    | some .gt => maxBy c a vs
    | some _ => maxBy c v vs
    | none => none

def loop (f : Val F → Env F → Nat → Res F (Val F)) : List (Val F) → Env F → Nat → Res F (Val F)
  | [], s, t => .ok (.tup []) s t
  | v :: vs, s, t => (f v s t).bind fun _ s t => loop f vs s t

/-- A hash map is a list of entries with integer keys. `none`: a key is not an integer. -/
abbrev mapGet := @ScoringInputs.mapGet

/-! ## Methods -/

inductive Arg (F : Type)
  | val (v : Val F)
  /-- `quiet`: no effect can happen in the closure. -/
  | fn (quiet : Bool) (f : Fun F)

/-- `one`: `collect` consumes the chain, and at most one of its closures has an effect. -/
abbrev Meth (F : Type) := World F → (one : Bool) → Val F → List (Arg F) → Env F → Nat → Res F (Val F)

def rngV : Val F := .ctor "ThreadRng" []

namespace M
def same : Meth F
  | _, _, v, [], s, t => .ok v s t
  | _, _, _, _, _, _ => .stuck "arguments"
def iter : Meth F
  | _, _, .list vs, [], s, t => .ok (.list vs) s t
  | _, _, _, _, _, _ => .stuck "iter"
def copied : Meth F
  | _, _, .list vs, [], s, t => .ok (.list vs) s t
  | _, _, _, _, _, _ => .stuck "copied"
/-- `String::as_str`, and `ViewerArm::as_str`, whose text only a metric sees. -/
def asStr : Meth F
  | _, _, .str x, [], s, t => .ok (.str x) s t
  | _, _, .ctor n [], [], s, t => .ok (.str n) s t
  | _, _, _, _, _, _ => .stuck "as_str"
/-- ASCII letters only, as in Rust. -/
def lower (x : String) : String := String.ofList (x.toList.map Char.toLower)
def toLower : Meth F
  | _, _, .str x, [], s, t => .ok (.str (lower x)) s t
  | _, _, _, _, _, _ => .stuck "to_ascii_lowercase"
def len : Meth F
  | _, _, .list vs, [], s, t => .ok (.int .usize vs.length) s t
  | _, _, _, _, _, _ => .stuck "len"
def isEmpty : Meth F
  | _, _, .list vs, [], s, t => .ok (.bool vs.isEmpty) s t
  | _, _, _, _, _, _ => .stuck "is_empty"
def isNone : Meth F
  | _, _, .some _, [], s, t => .ok (.bool false) s t
  | _, _, .none, [], s, t => .ok (.bool true) s t
  | _, _, _, _, _, _ => .stuck "is_none"
def isSome : Meth F
  | _, _, .some _, [], s, t => .ok (.bool true) s t
  | _, _, .none, [], s, t => .ok (.bool false) s t
  | _, _, _, _, _, _ => .stuck "is_some"
def isSomeAnd : Meth F
  | _, _, .some v, [.fn _ f], s, t => f [v] s t
  | _, _, .none, [.fn _ _], s, t => .ok (.bool false) s t
  | _, _, _, _, _, _ => .stuck "is_some_and"
def isNoneOr : Meth F
  | _, _, .some v, [.fn _ f], s, t => f [v] s t
  | _, _, .none, [.fn _ _], s, t => .ok (.bool true) s t
  | _, _, _, _, _, _ => .stuck "is_none_or"
/-- `Option::map` and `Result::map` run at once. `Iterator::map` waits for `collect`. -/
def map : Meth F
  | _, _, .some v, [.fn _ f], s, t => (f [v] s t).bind fun u s t => .ok (.some u) s t
  | _, _, .none, [.fn _ _], s, t => .ok .none s t
  | _, _, .ctor "Ok" [v], [.fn _ f], s, t => (f [v] s t).bind fun u s t => .ok (.ctor "Ok" [u]) s t
  | _, _, .ctor "Err" [e], [.fn _ _], s, t => .ok (.ctor "Err" [e]) s t
  | _, one, .list vs, [.fn q f], s, t =>
    if q || one then (mapF f vs s t).bind fun us s t => .ok (.list us) s t else .stuck "lazy effect"
  | _, _, _, _, _, _ => .stuck "map"
def filter : Meth F
  | _, _, .some v, [.fn _ f], s, t => (f [v] s t).bind fun b s t => (asBool b s t).bind fun b s t =>
      .ok (if b then .some v else .none) s t
  | _, _, .none, [.fn _ _], s, t => .ok .none s t
  | _, one, .list vs, [.fn q f], s, t =>
    if q || one then (filterF f vs s t).bind fun us s t => .ok (.list us) s t else .stuck "lazy effect"
  | _, _, _, _, _, _ => .stuck "filter"
def mapOr : Meth F
  | _, _, .some v, [.val _, .fn _ f], s, t => f [v] s t
  | _, _, .none, [.val d, .fn _ _], s, t => .ok d s t
  | _, _, _, _, _, _ => .stuck "map_or"
def unwrapOr : Meth F
  | _, _, .some v, [.val _], s, t => .ok v s t
  | _, _, .none, [.val d], s, t => .ok d s t
  | _, _, .ctor "Ok" [v], [.val _], s, t => .ok v s t
  | _, _, .ctor "Err" [_], [.val d], s, t => .ok d s t
  | _, _, _, _, _, _ => .stuck "unwrap_or"
def any : Meth F
  | _, _, .list vs, [.fn _ f], s, t => anyF f vs s t
  | _, _, _, _, _, _ => .stuck "any"
def find : Meth F
  | _, _, .list vs, [.fn _ f], s, t => findF f vs s t
  | _, _, _, _, _, _ => .stuck "find"
def enumerate : Meth F
  | _, _, .list vs, [], s, t => .ok (.list (vs.zipIdx.map fun p => .tup [.int .usize (p.2 : Nat), p.1])) s t
  | _, _, _, _, _, _ => .stuck "enumerate"
def maxBy : Meth F
  | _, _, .list [], [.fn true _], s, t => .ok .none s t
  | _, _, .list (v :: vs), [.fn true f], s, t => need ((ColdProof.maxBy (cmpOf f s t) v vs).map .some) s t "max_by"
  | _, _, _, _, _, _ => .stuck "max_by"
def contains : Meth F
  | W, _, .list vs, [.val k], s, t =>
    if Bridge.keysOk W.fm vs k then .ok (.bool (Bridge.containsV W.fm vs k)) s t else .stuck "contains"
  | _, _, _, _, _, _ => .stuck "contains"
def max : Meth F
  | W, _, .flt x, [.val (.flt y)], s, t => .ok (.flt (W.fm.max x y)) s t
  | _, _, .int a x, [.val (.int b y)], s, t =>
    need ((Bridge.unify a b).map fun a => .int a (Max.max x y)) s t "max"
  | _, _, _, _, _, _ => .stuck "max"
def min : Meth F
  | W, _, .flt x, [.val (.flt y)], s, t => .ok (.flt (W.fm.min x y)) s t
  | _, _, .int a x, [.val (.int b y)], s, t =>
    need ((Bridge.unify a b).map fun a => .int a (Min.min x y)) s t "min"
  | _, _, _, _, _, _ => .stuck "min"
def cmp : Meth F
  | _, _, .int a x, [.val (.int b y)], s, t =>
    need ((Bridge.unify a b).map fun _ => ordV (compare x y)) s t "cmp"
  | _, _, _, _, _, _ => .stuck "cmp"
def totalCmp : Meth F
  | W, _, .flt x, [.val (.flt y)], s, t => .ok (ordV (W.fm.total x y)) s t
  | _, _, _, _, _, _ => .stuck "total_cmp"
/-- `bool::then` and `Ordering::then`. -/
def then_ : Meth F
  | _, _, .bool b, [.fn _ f], s, t =>
    if b then (f [] s t).bind fun v s t => .ok (.some v) s t else .ok .none s t
  | _, _, .ctor n [], [.val o], s, t =>
    need (match toOrd (.ctor n [] : Val F), toOrd o with
      | some a, some b => some (ordV (a.then b))
      | _, _ => none) s t "then"
  | _, _, _, _, _, _ => .stuck "then"
/-- `rng.random_range(lo..hi)` panics on an empty range. -/
def randomRange : Meth F
  | W, _, .ctor "ThreadRng" [], [.val (.ctor ".." [.int .usize lo, .int .usize hi])], s, t =>
    if lo < hi then .ok (.int .usize (W.slot t lo.toNat hi.toNat : Nat)) s (t + 1) else .panic
  | _, _, _, _, _, _ => .stuck "random_range"
/-- `Beta::sample(rng)`. -/
def sample : Meth F
  | W, _, .ctor "Beta" [.flt a, .flt b], [.val (.ctor "ThreadRng" [])], s, t => .ok (.flt (W.beta t a b)) s (t + 1)
  | _, _, _, _, _, _ => .stuck "sample"
end M

def methods : List (String × Meth F) :=
  [("iter", M.iter), ("copied", M.copied), ("cloned", M.copied), ("collect", M.iter), ("to_vec", M.iter),
   ("as_ref", M.same), ("as_str", M.asStr), ("to_ascii_lowercase", M.toLower), ("len", M.len),
   ("is_empty", M.isEmpty), ("is_none", M.isNone), ("is_some", M.isSome), ("is_some_and", M.isSomeAnd),
   ("is_none_or", M.isNoneOr), ("map", M.map), ("filter", M.filter), ("map_or", M.mapOr),
   ("unwrap_or", M.unwrapOr), ("any", M.any), ("find", M.find), ("enumerate", M.enumerate),
   ("max_by", M.maxBy), ("contains", M.contains), ("max", M.max), ("min", M.min), ("cmp", M.cmp),
   ("total_cmp", M.totalCmp), ("then", M.then_), ("random_range", M.randomRange), ("sample", M.sample)]

/-! ## Which closures have an effect -/

/-- Methods without an effect. A call of any other method counts as one, such as a draw, a write or a
method of another file. -/
def quietMeths : List String :=
  ["iter", "copied", "cloned", "collect", "to_vec", "as_ref", "as_str", "to_ascii_lowercase", "len", "is_empty",
   "is_none", "is_some", "is_some_and", "is_none_or", "map", "filter", "map_or", "unwrap_or", "any", "find",
   "enumerate", "max_by", "contains", "max", "min", "cmp", "total_cmp", "then", "get"]

/-- Functions without an effect. A call of any other function counts as one. -/
def quietFns : List String :=
  ["cold_start_base_eligible", "cold_start_corpus_eligible", "readable_by_viewer", "pick_by_score"]

/-- No effect can happen while this runs. -/
def quiet : Rs → Bool
  | .assign .. | .opAssign .. | .addrMut _ => false
  | .call (.path _) as => quiet as
  | .call (.var g) as => quietFns.contains g && quiet as
  | .call _ _ => false
  | .mcall r m _ as => quietMeths.contains m && quiet r && quiet as
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b | .letc a b
  | .clos a b | .cast a b | .mtch a b | .struct _ a b | .alt a b => quiet a && quiet b
  | .not a | .neg a | .addr a | .deref a | .field a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .init _ a => quiet a
  | .ite a b c | .arm a b c | .forE a b c => quiet a && quiet b && quiet c
  | .letS a b c d => quiet a && quiet b && quiet c && quiet d
  | _ => true

/-- How many steps of an iterator chain have an effect, counted from its end. -/
def louds : Rs → Nat
  | .mcall r _ _ as => louds r + (if quiet as then 0 else 1)
  | e => if quiet e then 0 else 1

/-- Adaptors that pass on what happens to the chain. -/
def adaptors : List String := ["iter", "copied", "cloned", "enumerate", "map", "filter"]

/-! ## Evaluation -/

/-- What a function is linked against. -/
structure Ctx (F : Type) where
  world : World F
  consts : List (String × Val F) := []
  fns : List (String × Fn F) := []
  /-- Methods defined upstream. The receiver is the first argument. -/
  meths : List (String × Fn F) := []
  /-- The type that `Self` names in a struct literal. -/
  self : String := "Self"

/-- What a closure argument does. A `return` inside it is not modelled. -/
def enclose (ps : Rs) (run : Env F → Nat → Res F (Val F)) : Fun F := fun vs s t =>
  match bindPats ps vs with
  | some (some bs) => match run (bs ++ s) t with
    | .ret _ _ => .stuck "return in a closure"
    | r => r.pop s.length
  | _ => .stuck "closure parameters"

/-- One round of a `for` loop. -/
def round (p : Rs) (run : Env F → Nat → Res F (Val F)) (v : Val F) (s : Env F) (t : Nat) : Res F (Val F) :=
  match bindPat p v with
  | some (some bs) => Res.pop s.length (run (bs ++ s) t)
  | _ => .stuck "for"

def vals : List (Arg F) → Option (List (Val F))
  | [] => some []
  | .val v :: as => (vals as).map (v :: ·)
  | _ => none

def fieldOf (f : String) : Val F → Option (Val F)
  | .struct _ fs => assoc f fs
  | .tup [a, b] => if f = "0" then some a else if f = "1" then some b else none
  | _ => none

/-- `Params::get` on a table named after the feature types, and `AuthorRulesEvaluator::get`. -/
def getFeature (W : World F) (p : String) : Val F → List (Val F) → Option (Val F)
  | .struct "Params" fs, [] => assoc p fs
  | .ctor "AuthorRules" [], [.int .u64 a] => some (.bool (W.rules p a.toNat))
  | _, _ => none

/-- A list index, or `[..k]`. -/
def indexInto : Val F → Val F → Env F → Nat → Res F (Val F)
  | .list vs, .int .usize n, s, t => orPanic vs[n.toNat]? s t
  | .list vs, .ctor "..to" [.int .usize n], s, t =>
    if n.toNat ≤ vs.length then .ok (.list (vs.take n.toNat)) s t else .panic
  | _, _, _, _ => .stuck "index"

/-- The type annotations of this file say only that a value is a `Vec`. -/
def vecOrNone : Rs → Bool
  | .nil => true
  | .ty n _ => n == "Vec"
  | _ => false

mutual
/-- `one`: see `Meth`. -/
def eval (G : Ctx F) (one : Bool) : Rs → Env F → Nat → Res F (Val F)
  | .int n suf, s, t => if suf = "" then .ok (.int .lit n) s t else .stuck "suffix"
  | .flt m e, s, t => .ok (.flt (G.world.fm.lit m e)) s t
  | .str x, s, t => .ok (.str x) s t
  | .bool b, s, t => .ok (.bool b) s t
  | .var x, s, t => need (assoc x s) s t x
  | .path p, s, t => if p = "None" then .ok .none s t
      else if variants.contains p then .ok (.ctor p []) s t else need (assoc p G.consts) s t p
  | .bin op a b, s, t => (eval G false a s t).bind fun x s t => (eval G false b s t).bind fun y s t =>
      pureRes s t (binop G.world.fm op x y)
  | .and a b, s, t => (eval G false a s t).bind fun x s t => (asBool x s t).bind fun x s t =>
      if x then eval G false b s t else .ok (.bool false) s t
  | .or a b, s, t => (eval G false a s t).bind fun x s t => (asBool x s t).bind fun x s t =>
      if x then .ok (.bool true) s t else eval G false b s t
  | .not a, s, t => (eval G false a s t).bind fun x s t => (asBool x s t).bind fun x s t => .ok (.bool !x) s t
  | .addr a, s, t => eval G false a s t
  | .deref a, s, t => eval G false a s t
  -- only the handle of the random generator is ever borrowed mutably
  | .addrMut a, s, t => (eval G false a s t).bind fun v s t => match v with
      | .ctor "ThreadRng" [] => .ok rngV s t
      | _ => .stuck "&mut"
  | .field a f, s, t => (eval G false a s t).bind fun x s t => need (fieldOf f x) s t f
  | .index a i, s, t => (eval G false a s t).bind fun x s t => (eval G false i s t).bind fun i s t => indexInto x i s t
  | .range .nil b, s, t => (eval G false b s t).bind fun b s t => .ok (.ctor "..to" [b]) s t
  | .range a b, s, t => (eval G false a s t).bind fun a s t => (eval G false b s t).bind fun b s t =>
      .ok (.ctor ".." [a, b]) s t
  | .cast a ty, s, t => (eval G false a s t).bind fun x s t => need (castTo G.world ty x) s t "as"
  | .tryE a, s, t => (eval G false a s t).bind fun x s t => match x with
      | .some v => .ok v s t
      | .none => .ret .none t
      | _ => .stuck "?"
  | .call (.path p) as, s, t => (args G as s t).bind fun as s t => match p, as with
      | "Some", [.val v] => .ok (.some v) s t
      | _, _ => .stuck p
  | .call (.var g) as, s, t => (args G as s t).bind fun as s t =>
      (need (vals as) s t "closure argument").bind fun vs s t => match assoc g G.fns with
        | some f => (f vs t).res s
        | none => .stuck g
  | .mcall r m _ as, s, t =>
      if m = "get" then match as with
        | .cons (.path p) .nil => (eval G false r s t).bind fun v s t => need (getFeature G.world p v []) s t p
        | .cons a (.cons (.path p) .nil) => (eval G false r s t).bind fun v s t =>
            (eval G false a s t).bind fun a s t => need (getFeature G.world p v [a]) s t p
        | _ => .stuck "get"
      else if m = "sort_by" then match r with
        | .var x => (args G as s t).bind fun as s t => match assoc x s, as with
          | some (.list vs), [.fn true f] => match sortV (cmpOf f s t) vs with
            | some us => (need (store x (.list us) s) s t x).bind fun s' _ t => .ok (.tup []) s' t
            | none => .stuck "sort_by"
          | _, _ => .stuck "sort_by"
        | _ => .stuck "sort_by"
      -- `map.entry(k).or_insert_with(f)`. The result is a copy of the stored value.
      else if m = "or_insert_with" then match r with
        | .mcall (.var x) "entry" _ (.cons k .nil) => (eval G false k s t).bind fun k s t =>
          (args G as s t).bind fun as s t => match assoc x s, as with
          | some (.map es), [.fn _ f] => match mapGet k es with
            | some (some v) => .ok v s t
            | some none => (f [] s t).bind fun v s t =>
                (need (store x (.map (es ++ [(k, v)])) s) s t x).bind fun s' _ t => .ok v s' t
            | none => .stuck "key"
          | _, _ => .stuck "entry"
        | _ => .stuck "or_insert_with"
      else
        let one' := if m = "collect" then decide (louds r ≤ 1) else one && adaptors.contains m
        (eval G one' r s t).bind fun v s t => (args G as s t).bind fun as s t =>
          match assoc m methods with
          | some f => f G.world one v as s t
          | none => (need (vals as) s t "closure argument").bind fun vs s t => match assoc m G.meths with
            | some f => (f (v :: vs) t).res s
            | none => .stuck m
  | .ite c a b, s, t => (eval G false c s t).bind fun x s t => (asBool x s t).bind fun x s t =>
      if x then eval G false a s t else eval G false b s t
  | .mtch e as, s, t => (eval G false e s t).bind fun v s t => arms G as v s t
  | .blk ss, s, t => Res.pop s.length (stmts G ss s t)
  | .semi e, s, t => (eval G false e s t).bind fun _ s t => .ok (.tup []) s t
  | .ret e, s, t => (eval G false e s t).bind fun v _ t => .ret v t
  | .forE p it b, s, t => (eval G false it s t).bind fun v s t => match v with
      | .list vs => loop (round p (eval G false b)) vs s t
      | _ => .stuck "for"
  -- `x[i] = e`
  | .assign (.index (.var x) i) b, s, t => (eval G false b s t).bind fun v s t =>
      (eval G false i s t).bind fun i s t => match assoc x s, i with
      | some (.list vs), .int .usize n => if n.toNat < vs.length then
          (need (store x (.list (vs.set n.toNat v)) s) s t x).bind fun s' _ t => .ok (.tup []) s' t
          else .panic
      | _, _ => .stuck "="
  | .struct n fs .nil, s, t => (inits G fs s t).bind fun fs s t =>
      .ok (.struct (if n = "Self" then G.self else n) fs) s t
  | .tup es, s, t => (args G es s t).bind fun as s t => need ((vals as).map .tup) s t "tuple"
  | .arr es, s, t => (args G es s t).bind fun as s t => need ((vals as).map .list) s t "array"
  | .rep e n, s, t => (eval G false e s t).bind fun v s t => (eval G false n s t).bind fun n s t => match n with
      | .int .usize n => .ok (.list (List.replicate n.toNat v)) s t
      | _ => .stuck "vec!"
  | _, _, _ => .stuck "syntax"

def args (G : Ctx F) : Rs → Env F → Nat → Res F (List (Arg F))
  | .nil, s, t => .ok [] s t
  | .cons h r, s, t => match h with
    | .clos ps b => (args G r s t).bind fun as s t => .ok (.fn (quiet b) (enclose ps (eval G false b)) :: as) s t
    | h => (eval G false h s t).bind fun v s t => (args G r s t).bind fun as s t => .ok (.val v :: as) s t
  | _, _, _ => .stuck "arguments"

def inits (G : Ctx F) : Rs → Env F → Nat → Res F (List (String × Val F))
  | .nil, s, t => .ok [] s t
  | .cons (.init f e) r, s, t => (eval G false e s t).bind fun v s t => (inits G r s t).bind fun fs s t =>
      .ok ((f, v) :: fs) s t
  | _, _, _ => .stuck "fields"

def arms (G : Ctx F) : Rs → Val F → Env F → Nat → Res F (Val F)
  | .cons (.arm p .nil b) r, v, s, t => match bindPat p v with
    | some (some bs) => Res.pop s.length (eval G false b (bs ++ s) t)
    | some none => arms G r v s t
    | none => .stuck "match"
  | _, _, _, _ => .stuck "match"

def stmts (G : Ctx F) : Rs → Env F → Nat → Res F (Val F)
  | .nil, s, t => .ok (.tup []) s t
  | .cons (.letS p ty i els) r, s, t =>
    if vecOrNone ty then (eval G false i s t).bind fun v s t => match bindPat p v with
      | some (some bs) => stmts G r (bs ++ s) t
      | some none => (eval G false els s t).bind fun _ _ _ => .stuck "let else"
      | none => .stuck "let"
    else .stuck "type annotation"
  | .cons h .nil, s, t => eval G false h s t
  | .cons h r, s, t => (eval G false h s t).bind fun _ s t => stmts G r s t
  | _, _, _ => .stuck "statements"
end

/-! ## Functions -/

/-- Parameters, first at the bottom of the stack. -/
def frame : Rs → List (Val F) → Option (Env F)
  | .nil, [] => some []
  | .cons (.param (.var x) _) ps, v :: vs => (frame ps vs).map ((x, v) :: ·)
  | _, _ => none

/-- The meaning of a parsed function. -/
def callFn (G : Ctx F) (f : Rs) : Fn F := fun vs t =>
  match f with
  | .fn _ ps _ body => match frame ps vs with
    | some e => (eval G false body e.reverse t).ans
    | none => .stuck "parameters"
  | _ => .stuck "not a function"

/-- The value of a parsed `const`, run without variables. -/
def constV (W : World F) : Rs → Val F
  | .const _ _ e => match eval { world := W } false e [] 0 with
    | .ok v _ _ => v
    | _ => .none
  | _ => .none

/-- The default of a parsed `param!`, with the type it declares. -/
def defaultV (W : World F) : Rs → String × Val F
  | .feature n (.ty ty _) e => (n, match e with
    | .int k "" => match intTyOf ty with
      | some i => .int i k
      | none => .none
    | .flt a b => if ty = "f64" then .flt (W.fm.lit a b) else .none
    | .bool b => if ty = "bool" then .bool b else .none
    | .str x => if ty = "String" then .str x else .none
    | _ => .none)
  | _ => ("", .none)

open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `cold` simp set. -/
elab "cold_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [cold] $(mkIdent (`_root_ ++ e))))

-- `enclose`, `round`, `mapF`, `filterF`, `loop`, `maxBy` and `cmpOf` stay folded, so that inductions over
-- lists can name them.
cold_eqns Res.bind Res.pop need orPanic pureRes Ans.res Res.ans store asBool binop castTo variants Match.seq
  bindPat bindPats rngV M.same M.iter M.copied M.asStr M.toLower M.len M.isEmpty M.isNone M.isSome M.isSomeAnd
  M.isNoneOr M.map M.filter M.mapOr M.unwrapOr M.any M.find M.enumerate M.maxBy M.contains M.max M.min M.cmp
  M.totalCmp M.then_ M.randomRange M.sample methods quietMeths quietFns quiet louds adaptors vals fieldOf
  getFeature indexInto vecOrNone eval args inits arms stmts frame callFn constV defaultV
  Bridge.assoc Bridge.unify Bridge.intTyOf ScoringInputs.binop ScoringInputs.compareInt ScoringInputs.compareFlt
  ScoringInputs.fltOp
attribute [cold] List.reverse_cons List.length_cons List.length_nil List.drop_zero List.drop_succ_cons Nat.sub_self

end ColdProof
