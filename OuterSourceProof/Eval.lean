import OuterSourceProof.Source
import ServerProof.Semantics

/-!
An evaluator for the bodies of the seven sources and their helpers. It has the shape of `ReplyProof.eval`.

* A future is a value: `ready v`, `panicking` or `pending`. `pending` is one that never completes, or whose task is dropped while it waits.
  An `async` block is evaluated where it stands. That is right only for a future that is awaited, and each one here is.
* `join_all` polls every future. So it panics if one of them panics, also when an earlier one never completes.
* A closure may use `return` and `?`. They end the closure.
* `turn` is the position of the element that `map` is at. A client gets it, so two calls with the same arguments may have different answers.
* `collect` gives a list. In a function that returns a `Result`, `run` turns a list into a `Result`, as `FromIterator` does.

Anything outside the fragment is `stuck`, and every theorem about a body shows that it is not. This is a definition. `checks/OuterSources.py`
compares it with rustc. It is not proved to match Rust.
-/
namespace OuterSource
open Bridge (Rs)

inductive Val
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | none
  | some (v : Val)
  | ok (v : Val)
  | err (v : Val)
  | tup (vs : List Val)
  /-- A `Vec`, a slice, a set or an iterator. -/
  | list (vs : List Val)
  /-- `HashMap<u64, _>` -/
  | map (kvs : List (Int × Val))
  | struct (name : String) (fields : List (String × Val))
  /-- A constant, a function or a variant without data. -/
  | tag (name : String)
  /-- A tuple variant, or the result of a library function that is only passed on. -/
  | app (f : String) (args : List Val)
  | ready (v : Val)
  | panicking
  | pending
  deriving Repr, Inhabited

/-- What the bodies ask from outside. -/
structure World where
  /-- Constants, and functions that are passed as values. -/
  const : String → Option Val := fun _ => .none
  /-- Functions that are not in `function`. -/
  fn : String → List Val → Option Val := fun _ _ => .none
  /-- Methods that are not in `method`: those of `self`, of its clients and of a placement. The number is the turn. -/
  ask : Nat → String → Val → List Val → Option Val := fun _ _ _ _ => .none

abbrev Env := List (String × Val)

/-- The last `outer` variables belong to the function around a closure. Rust would let some closures change them, and here that is `stuck`. -/
structure St where
  env : Env := []
  outer : Nat := 0
  turn : Nat := 0

inductive Out (α : Type)
  | ok (a : α) (s : St)
  | ret (v : Val) (s : St)
  | panic
  | never
  | stuck

def M (α : Type) := St → Out α

namespace M
def pure {α : Type} (a : α) : M α := fun s => .ok a s
def bind {α β : Type} (m : M α) (f : α → M β) : M β := fun s => match m s with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .panic => .panic
  | .never => .never
  | .stuck => .stuck
instance : Monad M where
  pure := M.pure
  bind := M.bind
end M

def stuck {α : Type} : M α := fun _ => .stuck
def lift {α : Type} : Option α → M α | .some a => pure a | .none => stuck

/-! ## Values -/

def lookup {α β : Type} [DecidableEq α] (a : α) : List (α × β) → Option β
  | [] => .none
  | (b, v) :: r => if a = b then .some v else lookup a r

/-- `n as i64` and `n as i32`. -/
def i64 (n : Int) : Int := (n + 9223372036854775808) % 18446744073709551616 - 9223372036854775808
def i32 (n : Int) : Int := (n + 2147483648) % 4294967296 - 2147483648
def u64 (n : Int) : Int := n % 18446744073709551616
def u32 (n : Int) : Int := n % 4294967296

def castTo (ty : String) (v : Val) : Option Val :=
  match v with
  | .int n =>
    if ty = "i64" then .some (.int (i64 n)) else if ty = "u64" then .some (.int (u64 n))
    else if ty = "i32" then .some (.int (i32 n)) else if ty = "u32" then .some (.int (u32 n)) else .none
  | .tag t => .some (.app ("as " ++ ty) [.tag t])
  | .app f vs => .some (.app ("as " ++ ty) [.app f vs])
  | _ => .none

def pick (f : Val → Option (Option Val)) : List Val → Option (List Val)
  | [] => .some []
  | v :: r => do let a ← f v; let b ← pick f r; pure (a.toList ++ b)

/-- `Iterator::flatten` over options and vectors. -/
def flat : List Val → Option (List Val)
  | [] => .some []
  | .list l :: r => (flat r).map (l ++ ·)
  | .some v :: r => (flat r).map (v :: ·)
  | .none :: r => flat r
  | _ => .none

/-- `collect` into a `Result`: the first error, or every value. -/
def gather : List Val → Option Val
  | [] => .some (.ok (.list []))
  | .err e :: _ => .some (.err e)
  | .ok v :: r => (gather r).bind fun | .ok (.list l) => .some (.ok (.list (v :: l))) | .err e => .some (.err e) | _ => .none
  | _ => .none

/-- The key of `sort_by_key` in `requests`: whether the frame recurs, and its occurrence. `false` comes first. -/
def keyOf : Val → Option (Bool × Int) | .tup [.bool b, .int n] => .some (b, n) | _ => .none
def before (a b : Bool × Int) : Bool := (!a.1 && b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))
/-- A stable sort, as `slice::sort_by_key` is. -/
def insertKey {α : Type} (a : (Bool × Int) × α) : List ((Bool × Int) × α) → List ((Bool × Int) × α)
  | [] => [a]
  | b :: bs => if before a.1 b.1 then a :: b :: bs else b :: insertKey a bs
def sortKeys {α : Type} (l : List ((Bool × Int) × α)) : List ((Bool × Int) × α) := l.foldr insertKey []

/-! ## Variables -/

def setIn (x : String) (v : Val) : Env → Nat → Option Env
  | [], _ => .none
  | (y, w) :: r, outer => if x = y then (if outer ≤ r.length then .some ((y, v) :: r) else .none) else (setIn x v r outer).map ((y, w) :: ·)

def withField (f : String) (v : Val) : List (String × Val) → List (String × Val)
  | [] => []
  | (g, w) :: r => if f = g then (g, v) :: r else (g, w) :: withField f v r

def get (x : String) : M Val := fun s => match lookup x s.env with | .some v => .ok v s | .none => .stuck

/-- A variable, or else a function with that name. -/
def getOr (W : World) (x : String) : M Val := fun s => match lookup x s.env with
  | .some v => .ok v s
  | .none => match W.const x with | .some v => .ok v s | .none => .stuck

def set (x : String) (v : Val) : M Unit := fun s => match setIn x v s.env s.outer with
  | .some env => .ok () { s with env }
  | .none => .stuck

/-- A pattern of another variant. -/
def other (p t : String) : Option (Option Env) := if ServerProof.apart p t then .some .none else .none

mutual
/-- `none`: outside the fragment. `some none`: the pattern does not match. A path or a name of a struct fails only if it is another variant of the same enum
(`ServerProof.apart`). It may also be a constant, an alias or an imported name, and those are outside. -/
def bindPat : Rs → Val → Option (Option Env)
  | .var x, v | .bindMut x, v => .some (.some [(x, v)])
  | .wild, _ => .some (.some [])
  | .bool b, .bool c => .some (if b = c then .some [] else .none)
  | .path p, .none => if p = "None" then .some (.some []) else .none
  | .path p, .some _ => if p = "None" then .some .none else .none
  | .path p, .tag t => if p = t then .some (.some []) else other p t
  | .call (.path p) (.cons q .nil), v => match v with
    | .some w => if p = "Some" then bindPat q w else .none
    | .none => if p = "Some" then .some .none else .none
    | .ok w => if p = "Ok" then bindPat q w else if p = "Err" then .some .none else .none
    | .err w => if p = "Err" then bindPat q w else if p = "Ok" then .some .none else .none
    | _ => .none
  | .tup ps, .tup vs => bindAll ps vs
  | .struct n fs _, .struct m gs => if n = m then bindFields fs gs else other n m
  | .struct n _ _, .tag t => other n t
  | _, _ => .none

def bindAll : Rs → List Val → Option (Option Env)
  | .nil, [] => .some (.some [])
  | .cons p r, v :: vs => do
    let a ← bindPat p v
    let b ← bindAll r vs
    pure (do let a ← a; let b ← b; pure (b ++ a))
  | _, _ => .none

def bindFields : Rs → List (String × Val) → Option (Option Env)
  | .nil, _ => .some (.some [])
  | .cons (.init f p) r, gs => do
    let v ← lookup f gs
    let a ← bindPat p v
    let b ← bindFields r gs
    pure (do let a ← a; let b ← b; pure (b ++ a))
  | _, _ => .none
end

/-- Leave a block, whichever way: its variables go. -/
def inBlock {α : Type} (m : M α) : M α := fun s =>
  let trim (s' : St) : St := { s' with env := s'.env.drop (s'.env.length - s.env.length) }
  match m s with
  | .ok a s => .ok a (trim s)
  | .ret v s => .ret v (trim s)
  | .panic => .panic
  | .never => .never
  | .stuck => .stuck

def push (b : Env) : M Unit := fun s => .ok () { s with env := b ++ s.env }

/-- A pattern that must match. -/
def bindTo (p : Rs) (v : Val) : M Unit := match bindPat p v with
  | .some (.some b) => push b
  | _ => stuck

def unlist : Rs → List Rs
  | .cons a b => a :: unlist b
  | _ => []

def binds : List Rs → List Val → Option Env
  | [], [] => .some []
  | p :: ps, v :: vs => do let a ← (bindPat p v).join; let b ← binds ps vs; pure (a ++ b)
  | _, _ => .none

/-- The value of a closure for these arguments. It can read the variables around it. -/
def closure (ps : List Rs) (body : M Val) (vs : List Val) : M Val := fun s =>
  match binds ps vs with
  | .none => .stuck
  | .some b => match body { s with env := b ++ s.env, outer := s.env.length } with
    | .ok v _ | .ret v _ => .ok v s
    | .panic => .panic
    | .never => .never
    | .stuck => .stuck

/-- `async { body }` -/
def future (body : M Val) : M Val := fun s =>
  match body { s with outer := s.env.length } with
  | .ok v _ | .ret v _ => .ok (.ready v) s
  | .panic => .ok .panicking s
  | .never => .ok .pending s
  | .stuck => .stuck

def loop {α : Type} (body : α → M Unit) : List α → M Unit
  | [] => pure ()
  | a :: as => do inBlock (body a); loop body as

def each {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: as => do let b ← f a; let bs ← each f as; pure (b :: bs)

/-- `m` at turn `i`. -/
def atTurn {α : Type} (i : Nat) (m : M α) : M α := fun s => match m { s with turn := i } with
  | .ok a s' => .ok a { s' with turn := s.turn }
  | .ret v s' => .ret v { s' with turn := s.turn }
  | .panic => .panic
  | .never => .never
  | .stuck => .stuck

/-- `each`, where the element at `i` is done at turn `i`. -/
def eachAt {α β : Type} (f : α → M β) : Nat → List α → M (List β)
  | _, [] => pure []
  | i, a :: as => do let b ← atTurn i (f a); let bs ← eachAt f (i + 1) as; pure (b :: bs)

/-! ## The library -/

/-- `join_all`. A panic wins, since every future is polled. -/
def joined : List Val → Option Val
  | [] => .some (.ready (.list []))
  | v :: r => match v, joined r with
    | .panicking, .some _ => .some .panicking
    | _, .some .panicking => .some .panicking
    | .pending, .some _ => .some .pending
    | .ready _, .some .pending => .some .pending
    | .ready v, .some (.ready (.list l)) => .some (.ready (.list (v :: l)))
    | _, _ => .none

/-- `format!` keeps its pattern and arguments, except for the route of a rotating frame, which is written out. -/
def format : List Val → Val
  | [.str "{}?i={}", .str r, .int n] => .str (r ++ "?i=" ++ toString n)
  | vs => .app "format!" vs

def function (W : World) (f : String) (vs : List Val) : Option Val :=
  match f, vs with
  | "Vec::new", [] => .some (.list [])
  | "join_all", [.list l] => match joined l with | .some v => .some v | .none => .none
  | "format!", vs => .some (format vs)
  | "i64::from", [.int n] => .some (.int n)
  | f, vs => W.fn f vs

/-- Methods that take values and change nothing. References and iterators are the value itself. -/
def method (W : World) (turn : Nat) (m : String) (v : Val) (vs : List Val) : Option Val :=
  match m, v, vs with
  | "iter", .list l, [] | "into_iter", .list l, [] | "collect", .list l, [] | "cloned", .list l, [] => .some (.list l)
  | "iter", .some v, [] => .some (.list [v])
  | "iter", .none, [] => .some (.list [])
  | "flatten", .list l, [] => (flat l).map .list
  | "take", .list l, [.int n] => .some (.list (l.take n.toNat))
  | "is_empty", .list l, [] => .some (.bool l.isEmpty)
  | "is_empty", .str s, [] => .some (.bool (s == ""))
  | "len", .list l, [] => .some (.int l.length)
  | "join", .list l, [v] => .some (.app "join" [.list l, v])
  | "clone", v, [] => .some v
  | "into", v, [] => .some v
  | "to_string", .str s, [] => .some (.str s)
  | "to_string", v, [] => .some (.app "to_string" [v])
  | "as_ref", v, [] => .some v
  | "is_none", .some _, [] => .some (.bool false)
  | "is_none", .none, [] => .some (.bool true)
  | "unwrap_or", .some v, [_] => .some v
  | "unwrap_or", .none, [v] => .some v
  | "then_some", .bool b, [v] => .some (bif b then .some v else .none)
  | "wrapping_add", .int a, [.int b] => .some (.int (u32 (a + b)))
  | "get", .map kvs, [.int k] => .some (match lookup k kvs with | .some v => .some v | .none => .none)
  | "incr", .tag "receiver", [_, _, _] => .some .unit
  | m, v, vs => W.ask turn m v vs

/-- Methods that take a closure, with the argument before it for `map_or`. `Option`, `Result` and iterators have some of the same names. -/
def higher (m : String) (v d : Val) (f : List Val → M Val) : M Val :=
  match m, v with
  | "map", .some x => do let y ← f [x]; pure (.some y)
  | "map", .none => pure .none
  | "map", .ok x => do let y ← f [x]; pure (.ok y)
  | "map", .err e => pure (.err e)
  | "map", .list l => do let ys ← eachAt (fun x => f [x]) 0 l; pure (.list ys)
  | "map_or", .some x => f [x]
  | "map_or", .none => pure d
  | "map_err", .ok x => pure (.ok x)
  | "map_err", .err e => do let e ← f [e]; pure (.err e)
  | "filter", .some x => do
    match ← f [x] with | .bool b => pure (bif b then .some x else .none) | _ => stuck
  | "filter", .none => pure .none
  | "filter", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .bool b => pure (bif b then [x] else []) | _ => stuck) l
    pure (.list ys.flatten)
  | "filter_map", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) l
    pure (.list ys.flatten)
  | "flat_map", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .list y => pure y | _ => stuck) l
    pure (.list ys.flatten)
  | "any", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .bool b => pure b | _ => stuck) l
    pure (.bool (ys.any id))
  | "is_some_and", .some x => f [x]
  | "is_some_and", .none => pure (.bool false)
  | _, _ => stuck

def await : Val → M Val
  | .ready v => pure v
  | .panicking => fun _ => .panic
  | .pending => fun _ => .never
  | _ => stuck

def field (v : Val) (f : String) : Option Val :=
  match v with
  | .struct _ fs => lookup f fs
  | .tag "self" => .some (.tag f)
  | _ => .none

/-- Methods that change the place they are called on. -/
def change (m : String) (v : Val) (vs : List Val) : Option Val :=
  match m, v, vs with
  | "push", .list l, [x] => .some (.list (l ++ [x]))
  | "truncate", .list l, [.int n] => .some (.list (l.take n.toNat))
  | _, _, _ => .none

def changes (m : String) : Bool := m = "push" ∨ m = "truncate"

/-- Change a variable, or one field of it. -/
def changeAt (m : String) (vs : List Val) : Rs → M Val
  | .var x => do let v ← get x; let v ← lift (change m v vs); set x v; pure .unit
  | .field (.var x) f => do
    match ← get x with
    | .struct n fs => let v ← lift (lookup f fs); let v ← lift (change m v vs); set x (.struct n (withField f v fs)); pure .unit
    | _ => stuck
  | _ => stuck

def sortAt (f : List Val → M Val) : Rs → M Val
  | .var x => do
    match ← get x with
    | .list l =>
      let ks ← each (fun v => do let k ← f [v]; let k ← lift (keyOf k); pure (k, v)) l
      set x (.list ((sortKeys ks).map (·.2))); pure .unit
    | _ => stuck
  | _ => stuck

/-! ## Expressions -/

def equal : Val → Val → Option Bool
  | .int a, .int b => .some (a == b)
  | .tag a, .tag b => .some (a == b)
  | .struct _ _, .tag _ => .some false
  | _, _ => .none

def binary (op : String) (a b : Val) : Option Val :=
  if op = "==" then (equal a b).map .bool else if op = "!=" then (equal a b).map (.bool !·) else .none

def question : Val → M Val
  | .ok v => pure v
  | .err e => fun s => .ret (.err e) s
  | _ => stuck

def truth : Val → M Bool | .bool b => pure b | _ => stuck
def asList : Val → M (List Val) | .list l => pure l | _ => stuck
def upTo : Val → Val → M Val
  | .int 0, .int n => pure (.list ((List.range n.toNat).map fun (i : Nat) => .int i))
  | _, _ => stuck

/-- `Some(v)`, `Ok(v)`, `Err(v)` and any other tuple variant. -/
def variant (p : String) (vs : List Val) : M Val :=
  match vs with
  | [v] => pure (if p = "Some" then .some v else if p = "Ok" then .ok v else if p = "Err" then .err v else .app p [v])
  | _ => stuck

/-- `f(vs)`, where `f` may be a parameter that holds a function. -/
def apply (W : World) (f : String) (vs : List Val) : M Val := fun s => match lookup f s.env with
  | .some (.tag g) => lift (function W g vs) s
  | .some _ => .stuck
  | .none => lift (function W f vs) s

/-- A closure as an argument, with the argument before it, if there is one. -/
abbrev Fun := M Val × List Rs × M Val

mutual
def eval (W : World) : Rs → M Val
  | .int n _ => pure (.int n)
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .tup es => do let vs ← args W es; pure (if vs.isEmpty then .unit else .tup vs)
  | .var x => getOr W x
  | .path p => pure (if p = "None" then .none else (W.const p).getD (.tag p))
  | .addr e | .deref e => eval W e
  | .field e f => do let v ← eval W e; if f = "await" then await v else lift (field v f)
  | .not e => do let b ← eval W e; let b ← truth b; pure (.bool !b)
  | .or a b => do let v ← eval W a; bif ← truth v then pure (.bool true) else eval W b
  | .bin op a b => do let v ← eval W a; let w ← eval W b; lift (binary op v w)
  | .cast e (.ty t .nil) => do let v ← eval W e; lift (castTo t v)
  | .tryE e => do let v ← eval W e; question v
  | .arr es => do let vs ← args W es; pure (.list vs)
  | .range a b => do let v ← eval W a; let w ← eval W b; upTo v w
  | .struct n fs b => do
    let fs ← inits W fs
    match b with
    | .nil => pure (.struct n fs)
    | .call (.var d) .nil => if d = "Default::default" then pure (.struct n (fs ++ [("..", .tag d)])) else stuck
    | _ => stuck
  | .call (.path p) as => do let vs ← args W as; variant p vs
  | .call (.var f) as =>
    if f = "async block" then match as with | .blk b => future (seq W b) | _ => stuck
    else if f = "tracing::warn!" ∨ f = "tracing::error!" then pure .unit
    else do let vs ← args W as; apply W f vs
  | .mcall r m _ as =>
    if changes m then do let vs ← args W as; changeAt m vs r
    else if m = "sort_by_key" then match fn W as with | .some (_, ps, b) => sortAt (closure ps b) r | .none => stuck
    else do
      let v ← eval W r
      match fn W as with
      | .some (d, ps, b) => do let d ← d; higher m v d (closure ps b)
      | .none => do let vs ← args W as; fun s => lift (method W s.turn m v vs) s
  | .letS p _ e els => do
    let v ← eval W e
    match bindPat p v with
    | .some (.some b) => do push b; pure .unit
    | .some .none => do let _ ← eval W els; stuck
    | .none => stuck
  | .semi e => do let _ ← eval W e; pure .unit
  | .ret e => do let v ← eval W e; fun s => .ret v s
  | .blk ss => inBlock (seq W ss)
  | .letc p e => do
    let v ← eval W e
    match bindPat p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck
  | .ite c t f => inBlock do let v ← eval W c; bif ← truth v then eval W t else eval W f
  | .mtch e as => do let v ← eval W e; arms W as v
  | .forE p it body => do
    let l ← eval W it
    let l ← asList l
    loop (fun v => do bindTo p v; let _ ← eval W body; pure ()) l
    pure .unit
  | _ => stuck

/-- The statements of a block. Its value is that of the last one. -/
def seq (W : World) : Rs → M Val
  | .nil => pure .unit
  | .cons e r => match r with
    | .nil => eval W e
    | r => do let _ ← eval W e; seq W r
  | _ => stuck

def args (W : World) : Rs → M (List Val)
  | .nil => pure []
  | .cons e r => do let v ← eval W e; let vs ← args W r; pure (v :: vs)
  | _ => stuck

def inits (W : World) : Rs → M (List (String × Val))
  | .nil => pure []
  | .cons (.init f e) r => do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)
  | _ => stuck

/-- The first arm whose pattern matches and whose guard holds. -/
def arms (W : World) : Rs → Val → M Val
  | .cons (.arm p g b) r, v => match bindPat p v with
    | .none => stuck
    | .some .none => arms W r v
    | .some (.some bs) => match g with
      | .nil => inBlock do push bs; eval W b
      | g => do
        bif ← inBlock (do push bs; let v ← eval W g; truth v) then inBlock (do push bs; eval W b) else arms W r v
  | _, _ => stuck

def fn (W : World) : Rs → Option Fun
  | .cons (.clos ps b) .nil => .some (pure .unit, unlist ps, eval W b)
  | .cons d (.cons (.clos ps b) .nil) => .some (eval W d, unlist ps, eval W b)
  | _ => .none
end

/-! ## Functions -/

/-- How a call ended. -/
inductive Done
  | gave (v : Val)
  | panicked
  | never
  | stuck
  deriving Repr, Inhabited

def names : Rs → Option (List String)
  | .nil => .some []
  | .cons (.param (.var x) _) r => (names r).map (x :: ·)
  | _ => .none

/-- The return type is a `Result`. -/
def fallible : Rs → Bool
  | .ty "async" (.cons (.ty "Result" _) .nil) | .ty "Result" _ => true
  | _ => false

/-- What a function gives. A list where the type is a `Result` can only come from `collect`. -/
def finish (t : Rs) (v : Val) : Done :=
  if fallible t then match v with
    | .list l => match gather l with | .some v => .gave v | .none => .stuck
    | v => .gave v
  else .gave v

def run (W : World) (f : Rs) (vs : List Val) : Done :=
  match f with
  | .fn _ ps t body => match names ps with
    | .some xs => if xs.length ≠ vs.length then .stuck else
      match eval W body { env := (xs.zip vs).reverse } with
      | .ok v _ | .ret v _ => finish t v
      | .panic => .panicked
      | .never => .never
      | .stuck => .stuck
    | .none => .stuck
  | _ => .stuck

/-- The value of a call of a function that is not `async`. -/
def Done.value : Done → Option Val | .gave v => .some v | _ => .none
/-- The future that a call of an `async fn` makes. -/
def Done.future : Done → Option Val | .gave v => .some (.ready v) | .panicked => .some .panicking | .never => .some .pending | .stuck => .none

def constant : Rs → Option Val
  | .const _ _ (.int n _) => .some (.int n)
  | _ => .none

end OuterSource
