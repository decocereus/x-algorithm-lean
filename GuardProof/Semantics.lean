import GuardProof.Syntax
import GuardProof.Attr
import Visibility

/-!
# An evaluator for the Rust of the rule guards

**Values.** Unsigned integers of every width are natural numbers, `i32` is `Int`, and an `Option` is an
`Option`. A struct, an enum value or a tuple struct is `data`: its type, its full name and its fields,
where a tuple struct has the fields `"0"`, `"1"`. References are the values they point to. A function
used as a value is its name. `pred` is a supplied test of a text.

**Integers.** `|`, `&`, `^`, `<<`, `>>`, `/` and `%` are the operations on the binary digits. `<<` is
undefined for a shift of 64 or more and for a result of 2^64 or more. `+`, `*` and `-` are undefined if
they leave 0 to 2^64 - 1. `!a` is `2^64 - 1 - a`, so it is right for `u64` only. The embedded text
applies it to nothing else.

**Order.** Expressions change nothing here. `parseItem` refuses a write inside one. So `&&` and
`||` evaluate both sides, and have no value if the right side has none, even where Rust would skip it.
Only a condition with an `if let` in it stops at the first part that is false.

**Writes.** `x = e`, `x |= e`, `x.push(e)` and a call of a function with one `&mut` parameter, whose
last argument is a variable, are statements that replace the variable.

**No answer.** `none` means that the evaluator gives no meaning. A theorem that states a result
excludes it. Unknown names, methods and operators have no meaning. Types are ignored, except for
constants of type `i32`.

This is a definition. `checks/VisibilityGuards.py` compares it with rustc on samples. It is not proved
against a semantics of Rust.
-/
namespace GuardProof
open Bridge (Rs)

inductive Val
  | int (n : Nat)
  | i32 (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (vs : List Val)
  | tup (vs : List Val)
  | opt (o : Option Val)
  | data (ty name : String) (fs : List (String × Val))
  | fn (name : String)
  | pred (f : String → Bool)
  deriving Inhabited

abbrev Env := List (String × Val)
abbrev Fn := List Val → Option Val
abbrev unit : Val := .tup []

/-- What a function body is linked against. -/
structure Sem where
  call : String → Fn
  /-- Functions with one `&mut` parameter, which comes last: the new value of that argument. -/
  out : String → Fn
  const : String → Option Val
  /-- A variant or tuple struct by the path that names it: its type, its full name and its position. -/
  ctor : String → Option (String × String × Nat)

def assoc {α} (k : String) : List (String × α) → Option α
  | [] => none
  | (x, v) :: t => if x = k then some v else assoc k t
def put {α} (k : String) (v : α) : List (String × α) → Option (List (String × α))
  | [] => none
  | (x, u) :: t => if x = k then some ((x, v) :: t) else (put k v t).map ((x, u) :: ·)

/-! ## Operators -/

/-- `==` on values without further structure. -/
def same : Val → Val → Option Bool
  | .int a, .int b => some (a == b)
  | .i32 a, .i32 b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (a == b)
  | .data t n fs, .data u m gs => if t = u then
      match fs, gs with
      | [], [] => some (n == m)
      | [(_, .i32 a)], [(_, .i32 b)] => some (n == m && a == b)
      | _, _ => if n = m then none else some false
    else none
  | _, _ => none
def equal : Val → Val → Option Bool
  | .opt none, .opt none => some true
  | .opt (some a), .opt (some b) => same a b
  | .opt none, .opt (some _) | .opt (some _), .opt none => some false
  | a, b => same a b

/-- The integer `n`, if it is a `u64`. -/
def u64 (n : Nat) : Option Val := if n < 2 ^ 64 then some (.int n) else none

def binop (op : String) (a b : Val) : Option Val :=
  if op = "==" then (equal a b).map .bool
  else if op = "!=" then (equal a b).map (.bool !·)
  else match a, b with
  | .int a, .int b =>
    if op = "|" then some (.int (a ||| b))
    else if op = "&" then some (.int (a &&& b))
    else if op = "^" then some (.int (a ^^^ b))
    else if op = "<<" then if b < 64 then u64 (a <<< b) else none
    else if op = ">>" then if b < 64 then some (.int (a >>> b)) else none
    else if op = "/" then if b = 0 then none else some (.int (a / b))
    else if op = "%" then if b = 0 then none else some (.int (a % b))
    else if op = "+" then u64 (a + b)
    else if op = "*" then u64 (a * b)
    else if op = "-" then if b ≤ a then some (.int (a - b)) else none
    else if op = "<" then some (.bool (decide (a < b)))
    else if op = ">" then some (.bool (decide (b < a)))
    else none
  | .i32 a, .i32 b =>
    if op = "<" then some (.bool (decide (a < b)))
    else if op = ">" then some (.bool (decide (b < a)))
    else none
  | .bool a, .bool b => if op = "|" then some (.bool (a || b)) else none
  | _, _ => none

/-! ## Patterns -/

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Match := Option (Option Env)
def Match.seq (a b : Match) : Match :=
  match a, b with
  | some (some x), some (some y) => some (some (y ++ x))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

mutual
/-- A path in a pattern is a full variant name. `patterns_named` checks this for the whole program. -/
def bindPat : Rs → Val → Match
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, v)])
  | .bindMut x, v => some (some [(x, v)])
  | .bool b, .bool c => some (if b = c then some [] else none)
  | .tup ps, .tup vs => bindPats ps vs
  | .arr ps, .list vs => bindList ps vs
  | .path p, .opt o => if p = "None" then some (match o with | none => some [] | some _ => none) else none
  | .path p, .data _ n _ => some (if p = n then some [] else none)
  | .call (.path p) ps, .opt o => if p = "Some" then match o with
      | some v => bindPats ps [v]
      | none => some none
    else none
  | .call (.path p) ps, .data _ n fs => if p = n then bindPats ps (fs.map (·.2)) else some none
  | .struct p ps .nil, .data _ n fs => if p = n then bindFields ps fs else some none
  | .alt p q, v => match bindPat p v with
    | some none => bindPat q v
    | r => r
  | .bin "@" (.var x) p, v => (bindPat p v).map (·.map ((x, v) :: ·))
  | _, _ => none
def bindPats : Rs → List Val → Match
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
/-- A slice pattern without `..`. -/
def bindList : Rs → List Val → Match
  | .nil, [] => some (some [])
  | .nil, _ :: _ => some none
  | .cons _ _, [] => some none
  | .cons p ps, v :: vs => (bindPat p v).seq (bindList ps vs)
  | _, _ => none
def bindFields : Rs → List (String × Val) → Match
  | .nil, _ => some (some [])
  | .cons (.init f p) ps, fs => if f = ".." then some (some []) else match assoc f fs with
    | some v => (bindPat p v).seq (bindFields ps fs)
    | none => none
  | _, _ => none
end

/-! ## Library -/

def anyOf (f : Val → Option Val) : List Val → Option Bool
  | [] => some false
  | v :: vs => match f v with
    | some (.bool true) => some true
    | some (.bool false) => anyOf f vs
    | _ => none
def filterMap (f : Val → Option Val) : List Val → Option (List Val)
  | [] => some []
  | v :: vs => match f v, filterMap f vs with
    | some (.opt o), some us => some (o.toList ++ us)
    | _, _ => none
def findOf (f : Val → Option Val) : List Val → Option (Option Val)
  | [] => some none
  | v :: vs => match f v with
    | some (.bool true) => some (some v)
    | some (.bool false) => findOf f vs
    | _ => none
def foldOf (f : Val → Val → Option Val) : Val → List Val → Option Val
  | a, [] => some a
  | a, v :: vs => (f a v).bind (foldOf f · vs)
def hasV (a : Val) : List Val → Option Bool
  | [] => some false
  | v :: vs => match same v a, hasV a vs with
    | some x, some y => some (x || y)
    | _, _ => none

/-- Library methods on options, lists, strings and Booleans. -/
def lib (m : String) (v : Val) (as : List Val) : Option Val :=
  match v, as with
  | .opt o, [] =>
    if m = "is_some" then some (.bool o.isSome)
    else if m = "is_none" then some (.bool o.isNone)
    -- `ok` makes an `Option` of a `Result`, which is one here
    else if m = "as_ref" ∨ m = "as_deref" ∨ m = "ok" then some v
    -- the default of an absent value depends on its type
    else if m = "unwrap_or_default" then o
    else none
  | .opt o, [w] =>
    if m = "or" then match w with
      | .opt p => some (.opt (o.or p))
      | _ => none
    else if m = "unwrap_or" then some (o.getD w)
    else if m = "zip" then match o, w with
      | some a, .opt (some b) => some (.opt (some (.tup [a, b])))
      | _, .opt _ => some (.opt none)
      | _, _ => none
    else none
  | .list vs, [] =>
    if m = "iter" ∨ m = "into_iter" then some v
    else if m = "is_empty" then some (.bool vs.isEmpty)
    else none
  | .list vs, [w] =>
    if m = "contains" then (hasV w vs).map .bool
    else if m = "get" then match w with
      | .int i => some (.opt vs[i]?)
      | _ => none
    else none
  | .str s, [.str t] => if m = "eq_ignore_ascii_case" then some (.bool (Visibility.sameCode s t)) else none
  | _, _ => none

/-- Methods that take a closure or a function. -/
def closMeth (m : String) (f : Fn) (v : Val) : Option Val :=
  match v with
  | .opt o =>
    if m = "is_some_and" then match o with
      | none => some (.bool false)
      | some x => match f [x] with
        | some (.bool b) => some (.bool b)
        | _ => none
    else if m = "map" then match o with
      | none => some (.opt none)
      | some x => (f [x]).map fun y => .opt (some y)
    else if m = "and_then" then match o with
      | none => some (.opt none)
      | some x => match f [x] with
        | some (.opt p) => some (.opt p)
        | _ => none
    else none
  | .list vs =>
    if m = "any" then (anyOf (fun x => f [x]) vs).map .bool
    else if m = "filter_map" then (filterMap (fun x => f [x]) vs).map .list
    else if m = "find" then (findOf (fun x => f [x]) vs).map .opt
    else none
  | .bool b => if m = "then" then if b then (f []).map fun y => .opt (some y) else some (.opt none) else none
  | _ => none

/-! ## Evaluation -/

/-- The value of an expression, with the variables after it, or an early return. -/
inductive Out
  | go (v : Val) (s : Env)
  | ret (v : Val)

def valOf : Out → Option Val
  | .go v _ => some v
  | .ret _ => none
def result : Out → Val
  | .go v _ | .ret v => v
/-- Leave a block: forget the variables above height `n`. -/
def Out.pop (n : Nat) : Out → Out
  | .go v s => .go v (s.drop (s.length - n))
  | .ret v => .ret v

/-- Whether an `if let` is part of the condition. -/
def hasLet : Rs → Bool
  | .letc _ _ => true
  | .and a b => hasLet a || hasLet b
  | _ => false

/-- The variable that an argument `&mut x` or `x` lends. -/
def placeOf : Rs → Option String
  | .addrMut (.var x) | .var x => some x
  | _ => none

def numbered (vs : List Val) : List (String × Val) := ["0", "1", "2"].zip vs

def loop (f : Val → Env → Option Out) : List Val → Env → Option Out
  | [], s => some (.go unit s)
  | v :: vs, s => match f v s with
    | some (.go _ s) => loop f vs s
    | r => r

/-- The value of an expression that is not a statement. It leaves the variables alone. -/
abbrev val (o : Option Out) : Option Val := o.bind valOf
/-- An expression with value `v` and the variables as they were. -/
abbrev pure (s : Env) (v : Option Val) : Option Out := v.map (.go · s)

mutual
/-- An expression or a statement. `L` holds the closures bound by `let`. A `let` in a condition gives
whether it matches, and adds its variables. -/
def exec (S : Sem) (L : List (String × Fn)) : Rs → Env → Option Out
  | .int n _, s => some (.go (.int n) s)
  | .str t, s => some (.go (.str t) s)
  | .bool b, s => some (.go (.bool b) s)
  | .var x, s => some (.go (match assoc x s with
    | some v => v
    | none => .fn x) s)
  | .path p, s => pure s <| match assoc p s with
    | some v => some v
    | none => if p = "None" then some (.opt none) else match S.const p with
      | some v => some v
      | none => (S.ctor p).map fun c => .data c.1 c.2.1 []
  | .and a b, s =>
    if hasLet a || hasLet b then match exec S L a s with
      | some (.go (.bool true) s) => exec S L b s
      | r => r
    else pure s <| match val (exec S L a s), val (exec S L b s) with
      | some (.bool x), some (.bool y) => some (.bool (x && y))
      | _, _ => none
  | .or a b, s => pure s <| match val (exec S L a s), val (exec S L b s) with
    | some (.bool x), some (.bool y) => some (.bool (x || y))
    | _, _ => none
  | .not a, s => pure s <| match val (exec S L a s) with
    | some (.bool x) => some (.bool !x)
    | some (.int n) => if n < 2 ^ 64 then some (.int (2 ^ 64 - 1 - n)) else none
    | some (.data t n fs) => S.call (t ++ "::not") [.data t n fs]
    | _ => none
  | .bin op a b, s => pure s <| (val (exec S L a s)).bind fun x => (val (exec S L b s)).bind fun y => binop op x y
  | .addr a, s => pure s <| val (exec S L a s)
  | .deref a, s => pure s <| val (exec S L a s)
  | .field a f, s => pure s <| match val (exec S L a s) with
    | some (.data _ _ fs) => assoc f fs
    | _ => none
  | .index a i, s => pure s <| match val (exec S L a s), val (exec S L i s) with
    | some (.list vs), some (.int i) => vs[i]?
    | _, _ => none
  | .cast a (.ty t .nil), s => pure s <| match val (exec S L a s) with
    | some (.data _ n []) => if t = "u8" then match S.ctor n with
        | some (_, _, i) => if i < 256 then some (.int i) else none
        | none => none
      else none
    | _ => none
  | .call f as, s => pure s <| (args S L as s).bind fun vs => match f with
    | .path p => if p = "Some" then match vs with
        | [v] => some (.opt (some v))
        | _ => none
      else (S.ctor p).map fun c => .data c.1 c.2.1 (numbered vs)
    | .var g => match assoc g L with
      | some f => f vs
      | none => match assoc g s with
        | some (.fn h) => S.call h vs
        | some _ => none
        | none => S.call g vs
    | _ => none
  | .mcall r m _ (.cons (.clos ps b) .nil), s => pure s <| (val (exec S L r s)).bind
      (closMeth m fun us => match bindPats ps us with
        | some (some bs) => (exec S L b (bs ++ s)).map result
        | _ => none)
  | .mcall r m _ (.cons e (.cons (.clos ps b) .nil)), s => pure s <|
    match val (exec S L r s), val (exec S L e s) with
    | some (.list vs), some i => if m = "fold" then foldOf (fun a x => match bindPats ps [a, x] with
        | some (some bs) => (exec S L b (bs ++ s)).map result
        | _ => none) i vs else none
    | _, _ => none
  | .mcall r m _ as, s =>
    if m = "push" then match r with
      | .var x => (args S L as s).bind fun us => match assoc x s, us with
        | some (.list vs), [u] => (put x (.list (vs ++ [u])) s).map (.go unit)
        | _, _ => none
      | _ => none
    else if outNames.contains m then (val (exec S L r s)).bind fun v => match v, as with
      | .data t _ _, .cons a .nil => match placeOf a with
        | some x => (assoc x s).bind fun u => (S.out (t ++ "::" ++ m) [v, u]).bind fun w =>
          (put x w s).map (.go unit)
        | none => none
      | _, _ => none
    else pure s <| (val (exec S L r s)).bind fun v => (args S L as s).bind fun vs => match v, vs with
      | .data t _ _, vs => S.call (t ++ "::" ++ m) (v :: vs)
      | v, [.fn g] => closMeth m (S.call g) v
      | v, vs => lib m v vs
  | .ite c t e, s => match exec S L c s with
    | some (.go (.bool true) s') => (exec S L t s').map (·.pop s.length)
    | some (.go (.bool false) _) => (exec S L e s).map (·.pop s.length)
    | _ => none
  | .letc p e, s => (val (exec S L e s)).bind fun v => match bindPat p v with
    | some (some bs) => some (.go (.bool true) (bs ++ s))
    | some none => some (.go (.bool false) s)
    | none => none
  | .mtch e as, s => (val (exec S L e s)).bind fun v => arms S L as v s
  | .blk ss, s => (stmts S L ss s).map (·.pop s.length)
  | .struct n fs .nil, s => pure s <| (inits S L fs s).bind fun fs =>
      (S.ctor n).map fun c => .data c.1 c.2.1 fs
  -- only `T { ..e }`
  | .struct _ .nil e, s => pure s <| val (exec S L e s)
  | .tup es, s => pure s <| (args S L es s).map .tup
  | .arr es, s => pure s <| (args S L es s).map .list
  | .semi e, s => match exec S L e s with
    | some (.go _ s) => some (.go unit s)
    | r => r
  | .ret e, s => (val (exec S L e s)).map .ret
  | .assign (.var x) e, s => (val (exec S L e s)).bind fun v => (put x v s).map (.go unit)
  | .opAssign op (.var x) e, s => (val (exec S L e s)).bind fun v => (assoc x s).bind fun u =>
      (binop op u v).bind fun w => (put x w s).map (.go unit)
  | .forE p it b, s => match val (exec S L it s) with
    | some (.list vs) => loop (fun v s => match bindPat p v with
        | some (some bs) => (exec S L b (bs ++ s)).map (·.pop s.length)
        | _ => none) vs s
    | _ => none
  | _, _ => none

def args (S : Sem) (L : List (String × Fn)) : Rs → Env → Option (List Val)
  | .nil, _ => some []
  | .cons h t, s => (val (exec S L h s)).bind fun v => (args S L t s).map (v :: ·)
  | _, _ => none

def inits (S : Sem) (L : List (String × Fn)) : Rs → Env → Option (List (String × Val))
  | .nil, _ => some []
  | .cons (.init f e) t, s => (val (exec S L e s)).bind fun v => (inits S L t s).map ((f, v) :: ·)
  | _, _ => none

/-- The first arm that matches. A guard sees the variables of its pattern. -/
def arms (S : Sem) (L : List (String × Fn)) : Rs → Val → Env → Option Out
  | .cons (.arm p .nil b) t, v, s => match bindPat p v with
    | some (some bs) => (exec S L b (bs ++ s)).map (·.pop s.length)
    | some none => arms S L t v s
    | none => none
  | .cons (.arm p g b) t, v, s => match bindPat p v with
    | some (some bs) => match val (exec S L g (bs ++ s)) with
      | some (.bool true) => (exec S L b (bs ++ s)).map (·.pop s.length)
      | some (.bool false) => arms S L t v s
      | _ => none
    | some none => arms S L t v s
    | none => none
  | _, _, _ => none

def stmts (S : Sem) (L : List (String × Fn)) : Rs → Env → Option Out
  | .nil, s => some (.go unit s)
  | .cons (.letS (.var f) _ (.clos ps b) _) t, s => stmts S ((f, fun us => match bindPats ps us with
      | some (some bs) => (exec S L b (bs ++ s)).map result
      | _ => none) :: L) t s
  | .cons (.letS p _ (.tryE e) _) t, s => match val (exec S L e s) with
    | some (.opt none) => some (.ret (.opt none))
    | some (.opt (some v)) => match bindPat p v with
      | some (some bs) => stmts S L t (bs ++ s)
      | _ => none
    | _ => none
  | .cons (.letS p _ i _) t, s => (val (exec S L i s)).bind fun v => match bindPat p v with
    | some (some bs) => stmts S L t (bs ++ s)
    | _ => none
  | .cons h .nil, s => exec S L h s
  | .cons h t, s => match exec S L h s with
    | some (.go _ s) => stmts S L t s
    | r => r
  | _, _ => none
end

/-! ## Functions -/

/-- Parameters, first at the bottom of the stack. -/
def frame : Rs → List Val → Env → Option Env
  | .nil, [], s => some s
  | .cons (.param (.var x) _) ps, v :: vs, s => frame ps vs ((x, v) :: s)
  | _, _, _ => none

/-- A function without `&mut` parameters. -/
def runFn (S : Sem) (f : Rs) (vs : List Val) : Option Val :=
  match f with
  | .fn _ ps _ b => if (Bridge.namesOf Bridge.hasMutRef ps).isEmpty then
      (frame ps vs []).bind fun s => (exec S [] b s).map result
    else none
  | _ => none

/-- A function whose only `&mut` parameter is its last: the value it leaves there. -/
def runOut (S : Sem) (f : Rs) (vs : List Val) : Option Val :=
  match f with
  | .fn _ ps _ b => match Bridge.namesOf Bridge.hasMutRef ps with
    | [x] => (frame ps vs []).bind fun s => match s with
      | (y, _) :: _ => if x = y then match exec S [] b s with
          | some (.go _ s) => assoc x s
          | _ => none
        else none
      | [] => none
    | _ => none
  | _ => none

/-- A constant by name, with its value. Only `i32` matters among the types. -/
def constOf (S : Sem) : Rs → Option (String × Val)
  | .const n t e => match t, val (exec S [] e []) with
    | .ty "i32" .nil, some (.int k) => some (n, .i32 k)
    | _, some v => some (n, v)
    | _, none => none
  | _ => none

gd_eqns assoc put binop bindPat bindPats bindList bindFields valOf result Out.pop args inits exec arms
  stmts frame hasLet placeOf

end GuardProof

