import DecisionProof.Syntax
import TimelineProof.Semantics

/-!
# An evaluator for the rule engine

Values are those of `TimelineProof/Semantics.lean`, so the lists that the level text evaluates to can
be handed to the engine as they are. An enum value is its full name and data, an integer is a `Nat`,
and a reference that only reads is the value it points to.

**Results.** An expression gives a value and a new environment, or leaves by `return`, `break` or
`continue`, or panics, or is `stuck`. `stuck` means that the evaluator gives no meaning. No theorem
that states a result can hold of a stuck run.

**`&mut`.** A `&mut` parameter is held by value. When the call returns, its last value is written back
to the place that the caller lent. Any other `&mut e` is a `ref`: a variable and a path into it. A `ref`
can be bound to a name, matched, read and written through. It is stuck anywhere else, for example
inside another value or as a result.

**Dispatch.** A method is looked up by the type of its receiver, which its value shows, so
`Policy::gated` and `PostPolicy::gated` cannot be confused. A library method is used only if the
program defines none.

**Iterators** are lists, and run at once. A closure that writes is accepted only in `map(..).collect()`,
where that is also Rust's order. `faithful` in `Syntax.lean` and `pure` below refuse the rest.

This is a definition. `checks/DecisionEngine.py` compares it with rustc on samples.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc put unit enumOf)

/-! ## Results -/

inductive Res (α : Type)
  | ok (a : α) (s : Env)
  | ret (v : Val) (s : Env)
  | brk (s : Env)
  | next (s : Env)
  | panic
  | stuck

def Res.bind {α β} : Res α → (α → Env → Res β) → Res β
  | .ok a s, f => f a s
  | .ret v s, _ => .ret v s
  | .brk s, _ => .brk s
  | .next s, _ => .next s
  | .panic, _ => .panic
  | .stuck, _ => .stuck

/-- Leave a block: forget the variables above height `n`. -/
def Res.pop {α} (n : Nat) : Res α → Res α
  | .ok a s => .ok a (s.drop (s.length - n))
  | .ret v s => .ret v (s.drop (s.length - n))
  | .brk s => .brk (s.drop (s.length - n))
  | .next s => .next (s.drop (s.length - n))
  | .panic => .panic
  | .stuck => .stuck

def need {α} (o : Option α) (s : Env) : Res α :=
  match o with | some a => .ok a s | none => .stuck

/-- The outcome of a call. `ws` are the last values of its `&mut` parameters, in order. -/
inductive Out
  | ok (v : Val) (ws : List Val)
  | panic
  | stuck

/-- `muts` are the positions of the `&mut` parameters. -/
structure Fn where
  muts : List Nat := []
  run : List Val → Out

/-- A function of the environment that only reads. -/
def pureFn (f : List Val → Option Val) : Fn where
  run vs := match f vs with | some v => .ok v [] | none => .stuck

/-- What a body is run against. -/
structure Ctx where
  /-- The type that `Self` means. -/
  self : String := ""
  fns : String → Option Fn := fun _ => none
  consts : List (String × Val) := []
  /-- Enums whose variants may be written `Enum::Variant`. -/
  enums : List String := []
  /-- Variants imported by name, with their full names. -/
  imported : List (String × String) := []

/-- `Self` and `Self::x`, written out. -/
def Ctx.name (G : Ctx) (p : String) : String :=
  if p = "Self" then G.self else
  match p.toList with
  | 'S' :: 'e' :: 'l' :: 'f' :: ':' :: ':' :: r => G.self ++ "::" ++ String.ofList r
  | _ => p

def prelude (p : String) : Bool := p = "None" || p = "Some" || p = "Ok" || p = "Err"

/-- The full name of a variant, or `none` if `p` is not known to be one. -/
def Ctx.variant (G : Ctx) (p : String) : Option String :=
  if prelude p then some p else
  let p := G.name p
  match assoc p G.imported with
  | some q => some q
  | none => if G.enums.contains (enumOf p) && enumOf p != p then some p else none

/-! ## Equality -/

mutual
/-- `==` on values. The engine compares enums without data, names and rules, whose `PartialEq` is
derived. -/
def beq : Val → Val → Bool
  | .nat a, .nat b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .list a, .list b | .tup a, .tup b => beqs a b
  | .ctor m a, .ctor n b => m == n && beqs a b
  | .struct m a, .struct n b => m == n && beqf a b
  | _, _ => false
def beqs : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqs as bs
  | _, _ => false
def beqf : List (String × Val) → List (String × Val) → Bool
  | [], [] => true
  | (f, a) :: as, (g, b) :: bs => f == g && beq a b && beqf as bs
  | _, _ => false
end

/-! ## Places -/

/-- A `&mut`: a variable and a path. A step is a field name, or the position of a variant's data. -/
def ref (x : String) (path : List Val) : Val := .ctor "&mut" [.str x, .list path]
def asRef : Val → Option (String × List Val)
  | .ctor n [x, path] => if n = "&mut" then (match x, path with
      | .str x, .list path => some (x, path)
      | _, _ => none) else none
  | _ => none

/-- The digits of a tuple field. The engine uses no field above 2. -/
def index (f : String) : Option Nat :=
  if f = "0" then some 0 else if f = "1" then some 1 else if f = "2" then some 2 else none

/-- `v.f`. -/
def project (f : String) : Val → Option Val
  | .struct _ fs => assoc f fs
  | .tup vs | .ctor _ vs => (index f).bind (vs[·]?)
  | _ => none

def getAt : List Val → Val → Option Val
  | [], v => some v
  | .str f :: p, .struct _ fs => (assoc f fs).bind (getAt p)
  | .str f :: p, .tup vs | .str f :: p, .ctor _ vs => ((index f).bind (vs[·]?)).bind (getAt p)
  | .nat i :: p, .ctor _ vs => (vs[i]?).bind (getAt p)
  | _, _ => none

def setAt (u : Val) : List Val → Val → Option Val
  | [], _ => some u
  | .str f :: p, .struct n fs =>
    ((assoc f fs).bind (setAt u p)).bind fun v => (put f v fs).map (.struct n)
  | .str f :: p, .tup vs => (index f).bind fun i =>
    ((vs[i]?).bind (setAt u p)).map fun v => .tup (vs.set i v)
  | .str f :: p, .ctor n vs => (index f).bind fun i =>
    ((vs[i]?).bind (setAt u p)).map fun v => .ctor n (vs.set i v)
  | .nat i :: p, .ctor n vs =>
    ((vs[i]?).bind (setAt u p)).map fun v => .ctor n (vs.set i v)
  | _, _ => none

/-- The place of `x`, `e.f` or `*e`. A name that holds a `ref` stands for the place it lends. -/
def place (s : Env) : Rs → Option (String × List Val)
  | .var x => (assoc x s).map fun v => (asRef v).getD (x, [])
  | .field a f => (place s a).map fun p => (p.1, p.2 ++ [.str f])
  | .deref a => place s a
  | _ => none

def readAt (s : Env) (p : String × List Val) : Option Val := (assoc p.1 s).bind (getAt p.2)
def writeAt (s : Env) (p : String × List Val) (u : Val) : Option Env :=
  ((assoc p.1 s).bind (setAt u p.2)).bind (put p.1 · s)

/-- The place that an argument lends to a `&mut` parameter: `&mut e`, or a `&mut` parameter of the
caller passed on by name. -/
def lent (e : Rs) (v : Val) : Option (String × List Val) :=
  match asRef v with
  | some p => some p
  | none => match e with | .var x => some (x, []) | _ => none

def nth : Nat → Rs → Rs
  | 0, .cons h _ => h
  | n+1, .cons _ t => nth n t
  | _, _ => .nil

/-- Arguments as the callee sees them. A `ref` is only passed to a `&mut` parameter. -/
def passed (muts : List Nat) (s : Env) : Nat → List Val → Option (List Val)
  | _, [] => some []
  | i, v :: vs => match asRef v with
    | some p => if muts.contains i then (readAt s p).bind fun u => (passed muts s (i+1) vs).map (u :: ·) else none
    | none => (passed muts s (i+1) vs).map (v :: ·)

/-- Write the last values of the `&mut` parameters back. -/
def writeBack (es : Rs) (vs : List Val) : List Nat → List Val → Env → Option Env
  | [], [], s => some s
  | i :: is, w :: ws, s => ((vs[i]?).bind (lent (nth i es))).bind fun p =>
      (writeAt s p w).bind (writeBack es vs is ws)
  | _, _, _ => none

/-- A call with the argument expressions `es` and their values `vs`. -/
def invoke (f : Fn) (es : Rs) (vs : List Val) (s : Env) : Res Val :=
  match passed f.muts s 0 vs with
  | none => .stuck
  | some us => match f.run us with
    | .ok v ws => (need (writeBack es vs f.muts ws s) s).bind fun s' _ => .ok v s'
    | .panic => .panic
    | .stuck => .stuck

/-! ## Patterns -/

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Match := Option (Option Env)

def Match.seq (a b : Match) : Match :=
  match a, b with
  | some (some x), some (some y) => some (some (y ++ x))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

/-- A variant or structure name in a pattern against one in a value. Names of two enums are
undefined, so an enum named in another way than the value does cannot pass for a mismatch. -/
def agree (p q : String) (m : Match) : Match :=
  if p = q then m else
  if (p = "None" ∨ p = "Some") ∧ (q = "None" ∨ q = "Some") then some none
  else if (p = "Ok" ∨ p = "Err") ∧ (q = "Ok" ∨ q = "Err") then some none
  else if enumOf p = enumOf q ∧ enumOf p ≠ p ∧ enumOf q ≠ q then some none else none

mutual
def bindPat (G : Ctx) : Rs → Val → Match
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, v)])
  | .bindMut x, v => some (some [(x, v)])
  | .init x p, v => Match.seq (some (some [(x, v)])) (bindPat G p v)
  | .bool b, .bool c => some (if b = c then some [] else none)
  | .tup ps, .tup vs => bindPats G ps vs
  | .arr ps, .list vs => match ps, vs with
    | .nil, [] => some (some [])
    | .nil, _ :: _ => some none
    | _, _ => none
  | .path p, .ctor q vs => match G.variant p with
    | some p => agree p q (if vs = [] then some (some []) else none)
    | none => none
  | .path p, .struct q _ => match G.variant p with
    | some p => if p = q then none else agree p q none
    | none => none
  | .call (.path p) ps, .ctor q vs => match G.variant p with
    | some p => agree p q (bindPats G ps vs)
    | none => none
  | .call (.path p) _, .struct q _ => match G.variant p with
    | some p => if p = q then none else agree p q none
    | none => none
  | .struct p fs .nil, .struct q us => agree (G.name p) q (bindFields G fs us)
  | .struct p _ .nil, .ctor q _ => if G.name p = q then none else agree (G.name p) q none
  | .alt p q, v => match bindPat G p v with
    | some none => bindPat G q v
    | r => r
  | _, _ => none
def bindPats (G : Ctx) : Rs → List Val → Match
  | .nil, [] => some (some [])
  | .cons (.init ".." .wild) .nil, _ => some (some [])
  | .cons p ps, v :: vs => Match.seq (bindPat G p v) (bindPats G ps vs)
  | _, _ => none
def bindFields (G : Ctx) : Rs → List (String × Val) → Match
  | .nil, _ => some (some [])
  | .cons (.init f p) ps, us =>
    if f = ".." then some (some []) else match assoc f us with
      | some v => Match.seq (bindPat G p v) (bindFields G ps us)
      | none => none
  | _, _ => none
end

/-- A pattern against a value or a `ref`. Through a `ref`, `C(x)` lends the data of `C`. -/
def bindVal (G : Ctx) (s : Env) (p : Rs) (v : Val) : Match :=
  match asRef v with
  | none => bindPat G p v
  | some r => (readAt s r).bind fun u => match p with
    | .var x => some (some [(x, v)])
    | .wild => some (some [])
    | .path _ => bindPat G p u
    | .call c (.cons (.var x) .nil) => (bindPat G (.call c (.cons .wild .nil)) u).map fun m =>
        m.map fun _ => [(x, ref r.1 (r.2 ++ [.nat 0]))]
    | _ => none

/-! ## The library -/

def optVal : Option Val → Val
  | some v => .ctor "Some" [v]
  | none => .ctor "None" []

/-- The type of a value that the program declares. -/
def typeOf : Val → String
  | .ctor n _ => if prelude n then "" else enumOf n
  | .struct n _ => enumOf n
  | _ => ""

def enumFrom : Nat → List Val → List Val
  | _, [] => []
  | i, v :: vs => .tup [.nat i, v] :: enumFrom (i+1) vs

/-- Library methods that only read. -/
def readMeth (m : String) (v : Val) (as : List Val) : Option Val :=
  match as with
  | [] =>
    if m = "iter" ∨ m = "into_iter" then match v with | .list _ => some v | _ => none
    else if m = "clone" then some v
    else if m = "len" then match v with | .list vs => some (.nat vs.length) | _ => none
    else if m = "is_empty" then match v with | .list vs => some (.bool vs.isEmpty) | _ => none
    else if m = "enumerate" then match v with | .list vs => some (.list (enumFrom 0 vs)) | _ => none
    else if m = "last" then match v with | .list vs => some (optVal vs.getLast?) | _ => none
    else if m = "is_some" then match v with
      | .ctor "Some" [_] => some (.bool true) | .ctor "None" [] => some (.bool false) | _ => none
    else if m = "flatten" then match v with
      | .ctor "Some" [.ctor "Some" [u]] => some (.ctor "Some" [u])
      | .ctor "Some" [.ctor "None" []] => some (.ctor "None" [])
      | .ctor "None" [] => some (.ctor "None" [])
      | _ => none
    else none
  | [a] =>
    if m = "contains" then match v with | .list vs => some (.bool (vs.any (beq a))) | _ => none
    else if m = "chain" then match v, a with | .list vs, .list us => some (.list (vs ++ us)) | _, _ => none
    else if m = "get" then match v, a with | .list vs, .nat i => some (optVal vs[i]?) | _, _ => none
    else none
  | _ => none

/-- Library methods that replace their receiver. -/
def writeMeth (m : String) (v : Val) (as : List Val) : Option Val :=
  if m = "push" then match v, as with | .list vs, [a] => some (.list (vs ++ [a])) | _, _ => none
  else if m = "clear" then match v, as with | .list _, [] => some (.list []) | _, _ => none
  else none

def writers : List String := ["push", "clear"]

/-- Library functions. -/
def lib (g : String) (as : List Val) : Option Val :=
  if g = "Vec::new" then match as with | [] => some (.list []) | _ => none
  else if g = "Vec::with_capacity" then match as with | [.nat _] => some (.list []) | _ => none
  else none

def binary (op : String) (a b : Val) : Option Val :=
  if op = "==" then some (.bool (beq a b))
  else if op = "!=" then some (.bool !(beq a b))
  else match a, b with
    | .nat a, .nat b =>
      if op = "|" then some (.nat (a ||| b)) else if op = "&" then some (.nat (a &&& b))
      else if op = "^" then some (.nat (a ^^^ b)) else none
    | .bool a, .bool b => if op = "|" then some (.bool (a || b)) else none
    | _, _ => none

/-! ## Closures -/

/-- Every name of a method or function with a `&mut` parameter. `muts_complete` in `Engine.lean` checks
the list against the program. -/
def mutating : List String :=
  ["push", "clear", "sort_by_key", "step", "step_gated", "admit", "add", "interned_name", "named",
   "named_rows", "named_policy"]

/-- Nothing in `e` writes. -/
def pure (e : Rs) : Bool := (Bridge.gather (fun
  | .assign .. | .opAssign .. | .addrMut _ => [()]
  | .mcall _ m _ _ => if mutating.contains m then [()] else []
  | .call (.var g) _ => if mutating.contains g then [()] else []
  | _ => []) e).isEmpty

/-- One call of a closure that only reads. -/
def enclose (G : Ctx) (ps : Rs) (run : Env → Res Val) (s : Env) (vs : List Val) : Out :=
  match bindPats G ps vs with
  | some (some bs) => match run (bs ++ s) with
    | .ok u _ | .ret u _ => if (asRef u).isSome then .stuck else .ok u []
    | .panic => .panic
    | _ => .stuck
  | _ => .stuck

def Out.bind (o : Out) (f : Val → Out) : Out :=
  match o with | .ok v _ => f v | .panic => .panic | .stuck => .stuck
def Out.res (o : Out) (s : Env) : Res Val :=
  match o with | .ok v _ => .ok v s | .panic => .panic | .stuck => .stuck

def mapVals (f : List Val → Out) : List Val → Out
  | [] => .ok (.list []) []
  | v :: vs => (f [v]).bind fun u => (mapVals f vs).bind fun
    | .list us => .ok (.list (u :: us)) []
    | _ => .stuck
def anyVal (f : List Val → Out) : List Val → Out
  | [] => .ok (.bool false) []
  | v :: vs => (f [v]).bind fun
    | .bool true => .ok (.bool true) []
    | .bool false => anyVal f vs
    | _ => .stuck
def findVal (f : List Val → Out) : List Val → Out
  | [] => .ok (.ctor "None" []) []
  | v :: vs => (f [v]).bind fun
    | .bool true => .ok (.ctor "Some" [v]) []
    | .bool false => findVal f vs
    | _ => .stuck

/-- Library methods that take a closure. -/
def closMeth (m : String) (f : List Val → Out) (v : Val) : Out :=
  if m = "map" then match v with
    | .list vs => mapVals f vs
    | .ctor "Some" [u] => (f [u]).bind fun u => .ok (.ctor "Some" [u]) []
    | .ctor "None" [] => .ok v []
    | _ => .stuck
  else if m = "any" then match v with | .list vs => anyVal f vs | _ => .stuck
  else if m = "find" then match v with | .list vs => findVal f vs | _ => .stuck
  else if m = "then" then match v with
    | .bool true => (f []).bind fun u => .ok (.ctor "Some" [u]) []
    | .bool false => .ok (.ctor "None" []) []
    | _ => .stuck
  else if m = "and_then" then match v with
    | .ctor "Some" [u] => f [u]
    | .ctor "None" [] => .ok v []
    | _ => .stuck
  else .stuck

/-- Insert before the first element whose key is not larger. -/
def insertDesc (k : Nat) (v : Val) : List (Nat × Val) → List (Nat × Val)
  | [] => [(k, v)]
  | (j, u) :: r => if j ≤ k then (k, v) :: (j, u) :: r else (j, u) :: insertDesc k v r
/-- The stable sort by descending key. -/
def sortDesc (l : List (Nat × Val)) : List (Nat × Val) := l.foldr (fun p r => insertDesc p.1 p.2 r) []

/-- The keys of `sort_by_key`, which must all be `Reverse(n)`. -/
def keyed : List Val → List Val → Option (List (Nat × Val))
  | [], [] => some []
  | .ctor "Reverse" [.nat k] :: ks, v :: vs => (keyed ks vs).map ((k, v) :: ·)
  | _, _ => none

/-- `v.sort_by_key(f)`. The sort of the standard library is stable. -/
def sortByKey (f : List Val → Out) (v : Val) : Out :=
  match v with
  | .list vs => (mapVals f vs).bind fun
    | .list ks => match keyed ks vs with
      | some l => .ok (.list ((sortDesc l).map (·.2))) []
      | none => .stuck
    | _ => .stuck
  | _ => .stuck

/-! ## Loops -/

def loop (f : Val → Env → Res Val) : List Val → Env → Res Val
  | [], s => .ok unit s
  | v :: vs, s => match f v s with
    | .ok _ s | .next s => loop f vs s
    | .brk s => .ok unit s
    | r => r

def round (G : Ctx) (p : Rs) (run : Env → Res Val) (v : Val) (s : Env) : Res Val :=
  match bindPat G p v with
  | some (some bs) => Res.pop s.length (run (bs ++ s))
  | _ => .stuck

/-- `map(f).collect()` for a closure that may write. -/
def collect (G : Ctx) (ps : Rs) (run : Env → Res Val) : List Val → Env → Res (List Val)
  | [], s => .ok [] s
  | v :: vs, s => match bindPats G ps [v] with
    | some (some bs) => match Res.pop s.length (run (bs ++ s)) with
      | .ok u s => if (asRef u).isSome then .stuck else
          (collect G ps run vs s).bind fun us s => .ok (u :: us) s
      | .panic => .panic
      | _ => .stuck
    | _ => .stuck

/-! ## Evaluation -/

def asBool : Val → Env → Res Bool
  | .bool b, s => .ok b s
  | _, _ => .stuck

def bool? : Val → Option Bool
  | .bool b => some b
  | _ => none

/-- Values that may be stored. -/
def stored (vs : List Val) : Bool := vs.all fun v => (asRef v).isNone

/-- `..base`: the fields of `base` that are not given. -/
def withBase (fs : List (String × Val)) (n : String) : Val → Option Val
  | .struct m us => if m = n ∧ fs = [] then some (.struct n us) else none
  | _ => none

mutual
def eval (G : Ctx) : Rs → Env → Res Val
  | .int n _, s => .ok (.nat n) s
  | .str t, s => .ok (.str t) s
  | .bool b, s => .ok (.bool b) s
  | .var x, s => match assoc x s with
    | some v => if (asRef v).isSome then .stuck else .ok v s
    | none => match G.fns (G.name x) with
      | some _ => .ok (.ctor "fn" [.str (G.name x)]) s
      | none => .stuck
  | .path p, s => match assoc p G.consts with
    | some v => .ok v s
    | none => need ((G.variant p).map (.ctor · [])) s
  | .and a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then eval G b s else .ok (.bool false) s
  | .or a b, s => (eval G a s).bind fun x s => (asBool x s).bind fun x s =>
      if x then .ok (.bool true) s else eval G b s
  | .not a, s => (eval G a s).bind fun v s => match bool? v with
      | some b => .ok (.bool !b) s
      | none => match G.fns (typeOf v ++ "::not") with
        | some f => invoke f .nil [v] s
        | none => .stuck
  | .bin op a b, s => (eval G a s).bind fun x s => (eval G b s).bind fun y s => need (binary op x y) s
  | .addr a, s => eval G a s
  | .addrMut a, s => need ((place s a).map fun p => ref p.1 p.2) s
  | .deref a, s => match place s a with
      | some p => need (readAt s p) s
      | none => eval G a s
  | .field a f, s => match place s a with
      | some p => need ((readAt s p).bind (project f)) s
      | none => (eval G a s).bind fun v s => need (project f v) s
  | .call f as, s => (args G as s).bind fun vs s => match f with
      | .path p =>
        if stored vs then
          if p = "Reverse" then .ok (.ctor p vs) s
          else if p = "Self" ∨ p = "Hydrators" then .ok (.ctor (G.name p) vs) s
          else need ((G.variant p).map (.ctor · vs)) s
        else .stuck
      | .var g =>
        if g = "panic!" ∨ g = "debug_panic!" then .panic
        else match assoc g s with
          | some (.ctor "fn" [.str h]) => match G.fns h with
            | some f => invoke f as vs s
            | none => .stuck
          | some _ => .stuck
          | none => match G.fns (G.name g) with
            | some f => invoke f as vs s
            | none => if stored vs then need (lib g vs) s else .stuck
      | _ => .stuck
  | .mcall r m _ as, s => match r, m, as with
      | .mcall it "map" _ (.cons (.clos ps b) .nil), "collect", .nil =>
        (eval G it s).bind fun v s => match v with
          | .list vs => (collect G ps (eval G b) vs s).bind fun us s => .ok (.list us) s
          | _ => .stuck
      | r, m, .cons (.clos ps b) .nil =>
        if pure b then
          if m = "sort_by_key" then match place s r with
            | some p => match readAt s p with
              | some v => (Out.res (sortByKey (enclose G ps (eval G b) s) v) s).bind fun v s =>
                  (need (writeAt s p v) s).bind fun s' _ => .ok unit s'
              | none => .stuck
            | none => .stuck
          else (match place s r with
            | some p => need (readAt s p) s
            | none => eval G r s).bind fun v s => (closMeth m (enclose G ps (eval G b) s) v).res s
        else .stuck
      | r, m, as => (match place s r with
          | some p => need (readAt s p) s
          | none => eval G r s).bind fun v s => (args G as s).bind fun vs s =>
            match G.fns (typeOf v ++ "::" ++ m) with
            | some f => match f.muts, place s r with
              | 0 :: _, some p => invoke f (.cons (.var "") as) (ref p.1 p.2 :: vs) s
              | 0 :: _, none => .stuck
              | _, _ => invoke f (.cons .nil as) (v :: vs) s
            | none =>
              if stored vs then
                if writers.contains m then match place s r with
                  | some p => (need ((writeMeth m v vs).bind (writeAt s p)) s).bind fun s' _ => .ok unit s'
                  | none => .stuck
                else need (readMeth m v vs) s
              else .stuck
  | .ite c t e, s => Res.pop s.length <| (eval G c s).bind fun x s' => (asBool x s').bind fun x s' =>
        if x then eval G t s' else eval G e (s'.drop (s'.length - s.length))
  | .letc p e, s => (eval G e s).bind fun v s => match bindVal G s p v with
      | some (some bs) => .ok (.bool true) (bs ++ s)
      | some none => .ok (.bool false) s
      | none => .stuck
  | .mtch e as, s => (eval G e s).bind fun v s => arms G as v s
  | .blk ss, s => Res.pop s.length (stmts G ss s)
  | .semi e, s => (eval G e s).bind fun _ s => .ok unit s
  | .ret e, s => (eval G e s).bind fun v s => .ret v s
  | .cont, s => .next s
  | .brk, s => .brk s
  | .forE p it b, s => (eval G it s).bind fun v s => match v with
      | .list vs => loop (round G p (eval G b)) vs s
      | _ => .stuck
  | .assign p e, s => (eval G e s).bind fun v s =>
      if (asRef v).isSome then .stuck else
      match p with
      -- `*x = e` is only a write through `x` if `x` holds a `ref`
      | .deref (.var x) => match (assoc x s).bind asRef with
        | some q => (need (writeAt s q v) s).bind fun s' _ => .ok unit s'
        | none => .stuck
      | p => (need ((place s p).bind (writeAt s · v)) s).bind fun s' _ => .ok unit s'
  | .opAssign op p e, s => (eval G e s).bind fun v s =>
      (need ((place s p).bind fun q => ((readAt s q).bind (binary op · v)).bind (writeAt s q)) s).bind
        fun s' _ => .ok unit s'
  | .struct n fs base, s => (inits G fs s).bind fun fs s =>
      if stored (fs.map (·.2)) then match base with
        | .nil => .ok (.struct (G.name n) fs) s
        | .deref b => (eval G b s).bind fun v s => need (withBase fs (G.name n) v) s
        | _ => .stuck
      else .stuck
  | .tup es, s => (args G es s).bind fun vs s => if stored vs then .ok (.tup vs) s else .stuck
  | .arr es, s => (args G es s).bind fun vs s => if stored vs then .ok (.list vs) s else .stuck
  | _, _ => .stuck

def args (G : Ctx) : Rs → Env → Res (List Val)
  | .nil, s => .ok [] s
  | .cons h t, s => (eval G h s).bind fun v s => (args G t s).bind fun vs s => .ok (v :: vs) s
  | _, _ => .stuck

def inits (G : Ctx) : Rs → Env → Res (List (String × Val))
  | .nil, s => .ok [] s
  | .cons (.init f e) t, s => (eval G e s).bind fun v s =>
      (inits G t s).bind fun fs s => .ok ((f, v) :: fs) s
  | _, _ => .stuck

def arms (G : Ctx) : Rs → Val → Env → Res Val
  | .cons (.arm p g b) t, v, s => match g, bindVal G s p v with
    | .nil, some (some bs) => Res.pop s.length (eval G b (bs ++ s))
    | .nil, some none => arms G t v s
    | _, _ => .stuck
  | _, _, _ => .stuck

def stmts (G : Ctx) : Rs → Env → Res Val
  | .nil, s => .ok unit s
  | .cons h t, s => match h with
    | .letS p _ i els => (eval G i s).bind fun v s => match bindVal G s p v with
      | some (some bs) => stmts G t (bs ++ s)
      | some none => match els with
        | .nil => .stuck
        -- the block after `else` leaves the function or the loop
        | els => match eval G els s with
          | .ok _ _ => .stuck
          | r => r
      | none => .stuck
    | h => match t with
      | .nil => eval G h s
      | t => (eval G h s).bind fun _ s => stmts G t s
  | _, _ => .stuck
end

/-! ## Functions -/

/-- Parameters, first at the bottom of the stack. -/
def frame (G : Ctx) : Rs → List Val → Env → Option Env
  | .nil, [], s => some s
  | .cons (.param p _) ps, v :: vs, s => match bindPat G p v with
    | some (some bs) => frame G ps vs (bs ++ s)
    | _ => none
  | _, _, _ => none

/-- The names of the `&mut` parameters, with their positions. -/
def mutParams : Nat → Rs → List (Nat × String)
  | i, .cons (.param (.var x) (.addrMut _)) ps => (i, x) :: mutParams (i+1) ps
  | i, .cons _ ps => mutParams (i+1) ps
  | _, _ => []

def lasts (s : Env) : List (Nat × String) → Option (List Val)
  | [] => some []
  | (_, x) :: r => (assoc x s).bind fun v => (lasts s r).map (v :: ·)

def finishCall (ms : List (Nat × String)) : Res Val → Out
  | .ok v s | .ret v s => if (asRef v).isSome then .stuck else
      match lasts s ms with | some ws => .ok v ws | none => .stuck
  | .panic => .panic
  | _ => .stuck

/-- The function that an item defines. -/
def fnOf (G : Ctx) : Rs → Fn
  | .fn _ ps _ body => {
      muts := (mutParams 0 ps).map (·.1)
      run := fun vs => match frame G ps vs [] with
        | some s => finishCall (mutParams 0 ps) (eval G body s)
        | none => .stuck }
  | _ => { run := fun _ => .stuck }

/-- The value of a constant. -/
def constOf (G : Ctx) : Rs → Option Val
  | .const _ _ e => match eval G e [] with | .ok v _ => some v | _ => none
  | _ => none

/-! ## `#[derive(Default)]` -/

/-- The defaults of declared fields, given that of a type. -/
def defaults (f : Rs → Option Val) : Rs → Option (List (String × Val))
  | .nil => some []
  | .cons (.param (.var x) t) r => match f t, defaults f r with
    | some v, some vs => some ((x, v) :: vs)
    | _, _ => none
  | _ => none

/-- The default of a type: `None` for an `Option`, no nodes for `Hydrators`, and for a structure the
defaults of its declared fields. -/
def derived (decls : List (String × Rs)) : Nat → Rs → Option Val
  | 0, _ => none
  | n+1, .ty t _ =>
    if t = "Option" then some (.ctor "None" [])
    else if t = "Hydrators" then some (.ctor "Hydrators" [.nat 0])
    else match assoc t decls with
      | some (.structDecl _ fs) => (defaults (derived decls n) fs).map (.struct t)
      | _ => none
  | _, _ => none

end DecisionProof
