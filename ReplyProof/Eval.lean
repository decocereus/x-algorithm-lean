import Bridge.Syntax

/-!
An evaluator for the bodies of `ThunderSource` and `FollowingRepliedUsersHydrator`.

It adds what the evaluators of the other files lack: one `OnceLock` cell that outlives the call, `HashMap::entry`,
`values_mut`, sorting, and `filter_map`. The cell is part of the state, so a body that fails or never returns still says
what it left there. Anything outside the fragment is `stuck`, and every theorem about a body shows that it is not.

This is a definition. `checks/ReplyContext.py` compares it with rustc. It is not proved to match Rust.
-/
namespace ReplyProof
open Bridge (Rs)

inductive Val
  | unit
  | bool (b : Bool)
  /-- An integer of any type. A cast to `u64` or `usize` reduces it modulo 2^64. -/
  | int (n : Int)
  | str (s : String)
  | none
  | some (v : Val)
  | ok (v : Val)
  | err (v : Val)
  /-- A `Vec`, a slice, a set or an iterator. -/
  | list (vs : List Val)
  /-- A struct. A field that is not listed cannot be read. -/
  | struct (name : String) (fields : List (String × Val))
  /-- A constant or a variant without data. -/
  | tag (name : String)
  /-- `HashMap<u64, _>`, in the order of insertion. -/
  | map (kvs : List (Int × Val))
  /-- The result of a library function that is only passed on. -/
  | app (f : String) (args : List Val)
  /-- `query.in_network_replies`, the cell in the state. -/
  | cell
  deriving Repr, Inhabited

/-- How a remote call ends. -/
inductive Remote
  | posts (ps : List Val)
  | refused (e : Val)
  | panics
  | never

/-- What the two bodies ask from outside. Each is any function. -/
structure World where
  /-- `query.params.get(P)` -/
  param : String → Option Val := fun _ => .none
  /-- Constants of the file, and functions of the same `impl`. -/
  const : String → Option Val := fun _ => .none
  own : String → List Val → Option Val := fun _ _ => .none
  /-- `query.decider`, where there is one. -/
  decides : String → Bool := fun _ => false
  /-- `quality_factor::apply` -/
  quality : Val → Val := id
  /-- `get_random_channel` found a channel. -/
  channel : Bool := true
  /-- `get_in_network_posts`, by the client it is asked through. -/
  rpc : Val → Val → Remote := fun _ _ => .never

abbrev Env := List (String × Val)

/-- `cell` is the content of the `OnceLock`. The last `outer` variables belong to the function around a closure. Rust
would let some closures change them, and here that is `stuck`. -/
structure St where
  env : Env := []
  outer : Nat := 0
  cell : Option Val := .none

inductive Out (α : Type)
  | ok (a : α) (s : St)
  /-- The function returned early. -/
  | ret (v : Val) (s : St)
  | cont (s : St)
  | panic (s : St)
  | never (s : St)
  | stuck

def M (α : Type) := St → Out α

namespace M
def pure {α : Type} (a : α) : M α := fun s => .ok a s
def bind {α β : Type} (m : M α) (f : α → M β) : M β := fun s => match m s with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .cont s => .cont s
  | .panic s => .panic s
  | .never s => .never s
  | .stuck => .stuck
instance : Monad M where
  pure := M.pure
  bind := M.bind
end M

def stuck {α : Type} : M α := fun _ => .stuck
def lift {α : Type} : Option α → M α | .some a => pure a | .none => stuck

/-! ## Values -/

def two64 : Int := 18446744073709551616

/-- `x as u64` for an `i64`, and `x as usize` on a 64-bit machine. -/
def u64 (n : Int) : Int := n % two64

def insertSorted (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

def sortInts (as : List Int) : List Int := as.foldr insertSorted []

/-- `Vec::dedup`: one of each run of equal neighbours stays. -/
def dedup : List Int → List Int
  | [] => []
  | a :: as => match dedup as with
    | b :: bs => if a = b then b :: bs else a :: b :: bs
    | [] => [a]

def asInt : Val → Option Int | .int n => .some n | _ => .none
def asInts (vs : List Val) : Option (List Int) := vs.mapM asInt
def ints (ns : List Int) : Val := .list (ns.map .int)

def lookup {α β : Type} [DecidableEq α] (a : α) : List (α × β) → Option β
  | [] => .none
  | (b, v) :: r => if a = b then .some v else lookup a r

def store {β : Type} (k : Int) (v : β) : List (Int × β) → List (Int × β)
  | [] => [(k, v)]
  | (l, w) :: r => if k = l then (l, v) :: r else (l, w) :: store k v r

/-! ## Variables -/

def get (x : String) : M Val := fun s => match lookup x s.env with | .some v => .ok v s | .none => .stuck

def setIn (x : String) (v : Val) : Env → Nat → Option Env
  | [], _ => .none
  | (y, w) :: r, outer => if x = y then (if outer ≤ r.length then .some ((y, v) :: r) else .none) else (setIn x v r outer).map ((y, w) :: ·)

/-- A struct with a new value in one field. -/
def withField (f : String) (v : Val) : List (String × Val) → List (String × Val)
  | [] => [(f, v)]
  | (g, w) :: r => if f = g then (g, v) :: r else (g, w) :: withField f v r

def set (x : String) (v : Val) : M Unit := fun s => match setIn x v s.env s.outer with
  | .some env => .ok () { s with env }
  | .none => .stuck

/-- `none`: the pattern is outside the fragment. `some none`: it does not match. -/
def bindPat : Rs → Val → Option (Option Env)
  | .var x, v | .bindMut x, v => .some (.some [(x, v)])
  | .wild, _ => .some (.some [])
  | .call (.path p) (.cons q .nil), v => if p = "Some" then
      match v with | .some w => bindPat q w | .none => .some .none | _ => .none
      else .none
  | _, _ => .none

/-- Leave a block, whichever way: its variables go. -/
def inBlock {α : Type} (m : M α) : M α := fun s =>
  let trim (s' : St) : St := { s' with env := s'.env.drop (s'.env.length - s.env.length) }
  match m s with
  | .ok a s => .ok a (trim s)
  | .ret v s => .ret v (trim s)
  | .cont s => .cont (trim s)
  | .panic s => .panic (trim s)
  | .never s => .never (trim s)
  | .stuck => .stuck

def push (b : Env) : M Unit := fun s => .ok () { s with env := b ++ s.env }

/-- A `let` without `else`, whose pattern must match. -/
def bindTo (p : Rs) (v : Val) : M Unit := match bindPat p v with
  | .some (.some b) => push b
  | _ => stuck

/-- The value of a closure for these arguments. It can read the variables around it. A closure that returns early or
changes something outside is `stuck`. -/
def closure (ps : List Rs) (body : M Val) (vs : List Val) : M Val := fun s =>
  match (ps.zip vs).mapM fun (p, v) => (bindPat p v).join with
  | .none => .stuck
  | .some bs => if ps.length ≠ vs.length then .stuck else
    match body { s with env := bs.flatten ++ s.env, outer := s.env.length } with
    | .ok v _ => .ok v s
    | .panic _ => .panic s
    | _ => .stuck

/-- `for`. `continue` ends the body of one round. -/
def loop {α : Type} (body : α → M Unit) : List α → M Unit
  | [] => pure ()
  | a :: as => fun s => match inBlock (body a) s with
    | .ok _ s | .cont s => loop body as s
    | .ret v s => .ret v s
    | .panic s => .panic s
    | .never s => .never s
    | .stuck => .stuck

def each {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: as => do let b ← f a; let bs ← each f as; pure (b :: bs)

/-! ## The library -/

/-- Functions, and `format!`, whose text is kept as its pattern and arguments. -/
def function (W : World) (f : String) (vs : List Val) : Option Val :=
  match f, vs with
  | "HashMap::new", [] => .some (.map [])
  | "Vec::new", [] => .some (.list [])
  | "Vec::with_capacity", [_] => .some (.list [])
  | "u64::try_from", [.int n] => .some (if 0 ≤ n ∧ n < two64 then .ok (.int n) else .err (.tag "TryFromIntError"))
  | "quality_factor::apply", [v] => .some (W.quality v)
  | "InNetworkPostsServiceClient::new", [v] => .some (.app "client" [v])
  | "RetrievalSource::from_served_type", [v] => .some (.app "RetrievalSource::from_served_type" [v])
  | "format!", vs => .some (.app "format!" vs)
  | f, vs => W.own f vs

/-- Methods that take values and change nothing. References and iterators are the value itself. -/
def method (W : World) (m : String) (v : Val) (vs : List Val) : Option Val :=
  match m, v, vs with
  | "iter", .list l, [] | "into_iter", .list l, [] | "to_vec", .list l, [] | "collect", .list l, [] | "copied", .list l, [] =>
    .some (.list l)
  | "chain", .list l, [.list r] => .some (.list (l ++ r))
  | "take", .list l, [.int n] => .some (.list (l.take n.toNat))
  | "len", .list l, [] => .some (.int l.length)
  | "contains", .list l, [.int n] => (asInts l).map fun ns => .bool (ns.contains n)
  | "clone", v, [] => .some v
  | "to_string", .str s, [] => .some (.str s)
  | "max", .int a, [.int b] => .some (.int (max a b))
  | "as_ref", .some v, [] => .some (.some v)
  | "as_ref", .none, [] => .some .none
  | "is_none", .some _, [] => .some (.bool false)
  | "is_none", .none, [] => .some (.bool true)
  | "unwrap_or", .some v, [_] => .some v
  | "unwrap_or", .none, [v] => .some v
  | "unwrap_or_default", .some (.list l), [] => .some (.list l)
  | "unwrap_or_default", .none, [] => .some (.list [])
  | "ok", .ok v, [] => .some (.some v)
  | "ok", .err _, [] => .some .none
  | "into_inner", .app "Response" [v], [] => .some v
  | "get", .tag "params", [.tag p] => W.param p
  | "get", .map kvs, [.int k] => .some (match lookup k kvs with | .some v => .some v | .none => .none)
  | "enabled", .tag "decider", [.str d] => .some (.bool (W.decides d))
  | "get_random_channel", .tag "thunder_client", [] => .some (if W.channel then .some (.tag "channel") else .none)
  | "get_in_network_posts", .tag "capi", [r] => .some (.app "future" [.tag "capi", r])
  | "get_in_network_posts", .app "client" vs, [r] => .some (.app "future" [.app "client" vs, r])
  | _, _, _ => .none

/-- `OnceLock::get` and `OnceLock::set`. Only the first `set` counts. A later one gives its argument back. -/
def cellMethod (m : String) (vs : List Val) : M Val := fun s =>
  match m, vs with
  | "get", [] => .ok (match s.cell with | .some v => .some v | .none => .none) s
  | "set", [v] => if s.outer ≠ 0 then .stuck else match s.cell with
    | .none => .ok (.ok .unit) { s with cell := .some v }
    | .some _ => .ok (.err v) s
  | _, _ => .stuck

/-- Methods that take a closure. `Option` and iterators have some of the same names. -/
def higher (m : String) (v : Val) (f : List Val → M Val) : M Val :=
  match m, v with
  | "map", .some x => do let y ← f [x]; pure (.some y)
  | "map", .none => pure .none
  | "map", .list l => do let ys ← each (fun x => f [x]) l; pure (.list ys)
  | "filter_map", .list l => do
    let ys ← each (fun x => do
      match ← f [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) l
    pure (.list ys.flatten)
  | "filter", .some x => do
    match ← f [x] with | .bool true => pure (.some x) | .bool false => pure .none | _ => stuck
  | "filter", .none => pure .none
  | "filter", .list l => do
    let ys ← each (fun x => do
      match ← f [x] with | .bool true => pure [x] | .bool false => pure [] | _ => stuck) l
    pure (.list ys.flatten)
  | "and_then", .some x => f [x]
  | "and_then", .none => pure .none
  | "is_some_and", .some x => f [x]
  | "is_some_and", .none => pure (.bool false)
  | "map_err", .ok x => pure (.ok x)
  | "map_err", .err e => do let e ← f [e]; pure (.err e)
  | "ok_or_else", .some x => pure (.ok x)
  | "ok_or_else", .none => do let e ← f []; pure (.err e)
  | _, _ => stuck

/-- `.await`. A dropped request is one whose `await` never comes back. -/
def await (W : World) : Val → M Val
  | .app "future" [who, r] => fun s => match W.rpc who r with
    | .posts ps =>
      let reply := Val.struct "GetInNetworkPostsResponse" [("posts", .list ps)]
      .ok (.ok (match who with | .app "client" _ => .app "Response" [reply] | _ => reply)) s
    | .refused e => .ok (.err e) s
    | .panics => .panic s
    | .never => .never s
  | _ => stuck

/-- Methods that change the place they are called on. -/
def change (m : String) (v : Val) (vs : List Val) : Option Val :=
  match m, v, vs with
  | "push", .list l, [x] => .some (.list (l ++ [x]))
  | "sort_unstable", .list l, [] => (asInts l).map fun ns => ints (sortInts ns)
  | "dedup", .list l, [] => (asInts l).map fun ns => ints (dedup ns)
  | _, _, _ => .none

def changes (m : String) : Bool := m = "push" ∨ m = "sort_unstable" ∨ m = "dedup"

/-- A place: a variable, or the value of a key in a map that is a variable. -/
inductive Place
  | var (x : String)
  /-- `x.entry(k)` -/
  | entry (x : String) (k : Int)
  /-- `x.entry(k).or_default()`, for a map of vectors -/
  | slot (x : String) (k : Int)

def changeAt (m : String) (vs : List Val) : Place → M Val
  | .var x => do let v ← get x; let v ← lift (change m v vs); set x v; pure .unit
  | .slot x k => do
    match ← get x with
    | .map kvs => let v ← lift (change m ((lookup k kvs).getD (.list [])) vs); set x (.map (store k v kvs)); pure .unit
    | _ => stuck
  | .entry _ _ => stuck

/-! ## Expressions -/

def binary (op : String) (a b : Val) : Option Val :=
  match op, a, b with
  | "!=", .int a, .int b => .some (.bool (a != b))
  | "==", .int a, .int b => .some (.bool (a == b))
  | ">=", .int a, .int b => .some (.bool (decide (b ≤ a)))
  | "<", .int a, .int b => .some (.bool (decide (a < b)))
  | _, _, _ => .none

def castTo (ty : String) (v : Val) : Option Val :=
  match v with
  | .int n => if ty = "u64" ∨ ty = "usize" then .some (.int (u64 n)) else .none
  | _ => .none

/-- `?` in a function that returns a `Result`. In a closure it is `stuck`. -/
def question : Val → M Val
  | .ok v => pure v
  | .err e => fun s => if s.outer = 0 then .ret (.err e) s else .stuck
  | _ => stuck

/-- `continue`. It cannot leave a closure. -/
def goOn : M Val := fun s => if s.outer = 0 then .cont s else .stuck

def truth : Val → M Bool | .bool b => pure b | _ => stuck

/-- `for x in m.values_mut()`: the body runs once for each value and may change it. -/
def loopValues (x : String) (body : M Unit) : List (Int × Val) → M (List (Int × Val))
  | [] => pure []
  | (k, v) :: r => do
    let w ← inBlock do push [(x, v)]; body; get x
    let r ← loopValues x body r
    pure ((k, w) :: r)

/-- A closure as an argument: its parameters and its body. -/
abbrev Fun := List Rs × M Val

def unlist : Rs → List Rs
  | .cons a b => a :: unlist b
  | _ => []

mutual
/-- `if let` is an `if` whose condition binds variables. They live until the end of the `if`. -/
def eval (W : World) : Rs → M Val
  | .int n _ => pure (.int n)
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .tup .nil => pure .unit
  | .var x => get x
  | .path p => if p = "None" then pure .none else pure ((W.const p).getD (.tag p))
  | .addr e | .deref e => eval W e
  | .field e f => do
    let v ← eval W e
    if f = "await" then await W v else match v with
      | .struct _ fs => lift (lookup f fs)
      | _ => stuck
  | .not e => do let b ← eval W e; let b ← truth b; pure (.bool !b)
  | .and a b => do let v ← eval W a; if ← truth v then eval W b else pure (.bool false)
  | .bin op a b => do let v ← eval W a; let w ← eval W b; lift (binary op v w)
  | .cast e (.ty t .nil) => do let v ← eval W e; lift (castTo t v)
  | .tryE e => do let v ← eval W e; question v
  | .arr es => do let vs ← args W es; pure (.list vs)
  | .struct n fs b => do
    let fs ← inits W fs
    match b with
    | .nil => pure (.struct n fs)
    | .call (.var d) .nil => if d = "Default::default" then pure (.struct n fs) else stuck
    | _ => stuck
  | .call (.path p) as => do
    match p, ← args W as with
    | "Some", [v] => pure (.some v)
    | "Ok", [v] => pure (.ok v)
    | "Err", [v] => pure (.err v)
    | _, _ => stuck
  | .call (.var f) as => do let vs ← args W as; lift (function W f vs)
  | .mcall r m _ as =>
    if changes m then do
      let p ← place W r; let vs ← args W as; changeAt m vs p
    else if m = "values_mut" then do
      match ← place W r with | .var x => pure (.app "values_mut" [.str x]) | _ => stuck
    else do
      let v ← eval W r
      match v, fn W as with
      | .cell, _ => do let vs ← args W as; cellMethod m vs
      | v, .some (ps, body) => higher m v (closure ps body)
      | v, .none => do let vs ← args W as; lift (method W m v vs)
  | .letS p _ e .nil => do let v ← eval W e; bindTo p v; pure .unit
  | .semi e => do let _ ← eval W e; pure .unit
  | .blk ss => inBlock (seq W ss)
  | .letc p e => do
    let v ← eval W e
    match bindPat p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck
  | .ite c t f => inBlock do let v ← eval W c; if ← truth v then eval W t else eval W f
  | .opAssign op (.var x) e => do
    let w ← eval W e
    match op, ← get x, w with
    | "+", .int a, .int b => if a + b < two64 then do set x (.int (a + b)); pure .unit else stuck
    | _, _, _ => stuck
  | .assign (.field (.var x) f) e => do
    let w ← eval W e
    match ← get x with | .struct n fs => do set x (.struct n (withField f w fs)); pure .unit | _ => stuck
  | .cont => goOn
  | .forE p it body => do
    match ← eval W it with
    | .list l => do loop (fun v => do bindTo p v; let _ ← eval W body; pure ()) l; pure .unit
    | .app "values_mut" [.str m] => match p with
      | .var x => do
        match ← get m with
        | .map kvs => do let kvs ← loopValues x (do let _ ← eval W body; pure ()) kvs; set m (.map kvs); pure .unit
        | _ => stuck
      | _ => stuck
    | _ => stuck
  | _ => stuck

/-- The statements of a block. Its value is that of the last one. -/
def seq (W : World) : Rs → M Val
  | .nil => pure .unit
  | .cons e .nil => eval W e
  | .cons e r => do let _ ← eval W e; seq W r
  | _ => stuck

def args (W : World) : Rs → M (List Val)
  | .nil => pure []
  | .cons e r => do let v ← eval W e; let vs ← args W r; pure (v :: vs)
  | _ => stuck

def inits (W : World) : Rs → M (List (String × Val))
  | .nil => pure []
  | .cons (.init f e) r => do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)
  | _ => stuck

def fn (W : World) : Rs → Option Fun
  | .cons (.clos ps b) .nil => .some (unlist ps, eval W b)
  | _ => .none

def place (W : World) : Rs → M Place
  | .var x => pure (.var x)
  | .mcall r "entry" .nil (.cons k .nil) => do
    match ← place W r, ← eval W k with | .var x, .int k => pure (.entry x k) | _, _ => stuck
  | .mcall r "or_default" .nil .nil => do
    match ← place W r with | .entry x k => pure (.slot x k) | _ => stuck
  | _ => stuck
end

/-! ## Functions -/

/-- How a call ended, with the cell as it was then. -/
inductive Done
  | gave (v : Val) (cell : Option Val)
  | panicked (cell : Option Val)
  /-- It never came back, or the task was dropped while it waited. -/
  | never (cell : Option Val)
  | stuck
  deriving Repr, Inhabited

def names : Rs → Option (List String)
  | .nil => .some []
  | .cons (.param (.var x) _) r => (names r).map (x :: ·)
  | _ => .none

/-- Run a function on these arguments with this cell. -/
def run (W : World) (f : Rs) (vs : List Val) (cell : Option Val) : Done :=
  match f with
  | .fn _ ps _ body => match names ps with
    | .some xs => if xs.length ≠ vs.length then .stuck else
      match eval W body { env := (xs.zip vs).reverse, cell } with
      | .ok v s | .ret v s => .gave v s.cell
      | .panic s => .panicked s.cell
      | .never s => .never s.cell
      | _ => .stuck
    | .none => .stuck
  | _ => .stuck

/-- What a method `f(&self, x: &mut T, y: T)` makes of `x`. -/
def updated (W : World) (f : Rs) (self x y : Val) : Option Val :=
  match f with
  | .fn _ (.cons _ (.cons (.param (.var a) _) (.cons (.param (.var b) _) .nil))) _ body =>
    match eval W body { env := [(b, y), (a, x), ("self", self)] } with
    | .ok _ s => lookup a s.env
    | _ => .none
  | _ => .none

end ReplyProof
