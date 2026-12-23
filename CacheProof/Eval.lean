import CacheProof.Source
import NetworkProof.Cache
import SideEffects

/-!
An evaluator for the bodies of `RedisPostCandidateCacheSideEffect`, `CachedPostsQueryHydrator` and
`InNetworkCandidateHydrator`.

It adds what the evaluators of the other files lack: sorting with a closure, `partition`, bytes, `tokio::task::spawn_blocking`,
and a list of the commands that went to Redis. A candidate is a value of any type `C`. What its fields are is up to the
`World`. Anything outside the fragment is `stuck`, and every theorem about a body shows that it is not.

This is a definition. `checks/PostCache.py` compares it with rustc. It is not proved to match Rust.
-/
namespace CacheProof
open Bridge (Rs)
open XFilters (F64)
open NetworkProof (KeyOf)

/-- Bytes are numbers. Those that `u64::to_le_bytes` gives are below 256. -/
abbrev Bytes := List Nat

/-- One call of the Redis client. -/
inductive Cmd
  | get (key : String)
  /-- `set_ex`, with the time to live in seconds. -/
  | set (key : String) (value : Bytes) (ttl : Int)
  | del (key : String)
  deriving DecidableEq, Repr

inductive Val (C : Type)
  | unit
  | bool (b : Bool)
  /-- An integer of any type. -/
  | int (n : Int)
  | num (x : F64)
  | str (s : String)
  | bytes (b : Bytes)
  | ord (o : Ordering)
  | none
  | some (v : Val C)
  | ok (v : Val C)
  | err (v : Val C)
  | pair (v w : Val C)
  /-- A `Vec`, a slice, a set or an iterator. -/
  | list (vs : List (Val C))
  /-- A struct. A field that is not listed cannot be read. -/
  | struct (name : String) (fields : List (String × Val C))
  /-- A constant or a variant without data, or the result of a library function that is only passed on. -/
  | tag (name : String)
  /-- `PostCandidate` -/
  | cand (c : C)
  /-- Futures: a call of the client, `tokio::time::timeout` around one, `spawn_blocking`, and an `async` block with the
  variables around it. -/
  | cmd (c : Cmd)
  | timed (c : Cmd)
  | blocking (v : Val C)
  | task (body : Rs) (env : List (String × Val C))
  deriving Repr, Inhabited

abbrev Env (C : Type) := List (String × Val C)

/-- How a `GET` ends. `silent` is no answer. -/
inductive Read
  | gave (b : Bytes)
  | failed (e : String)
  | silent
  deriving DecidableEq, Repr

/-- How a `SET` or a `DEL` ends for the caller. After `failed` and `silent` Redis may still have done it. -/
inductive Wrote
  | done
  | failed (e : String)
  | silent
  deriving DecidableEq, Repr

/-- `sent` are the commands of this call so far. The last `outer` variables belong to the function around a closure. Rust would
let some closures change them, and here that is `stuck`. -/
structure St (C : Type) where
  env : Env C := []
  outer : Nat := 0
  sent : List Cmd := []

inductive Out (C α : Type)
  | ok (a : α) (s : St C)
  /-- The function, or the `async` block, returned early. -/
  | ret (v : Val C) (s : St C)
  | panic (s : St C)
  | never (s : St C)
  | stuck

def M (C α : Type) := St C → Out C α

namespace M
variable {C α β : Type}
def pure (a : α) : M C α := fun s => .ok a s
def bind (m : M C α) (f : α → M C β) : M C β := fun s => match m s with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .panic s => .panic s
  | .never s => .never s
  | .stuck => .stuck
instance : Monad (M C) where
  pure := M.pure
  bind := M.bind
end M

/-- What the bodies ask from outside. Each is any function. -/
structure World (C : Type) where
  /-- The fields of a candidate, and assignment to one. -/
  field : C → String → Option (Val C) := fun _ _ => .none
  assign : C → String → Val C → Option C := fun _ _ _ => .none
  /-- Constants of the file, and functions of the release. -/
  const : String → Option (Val C) := fun _ => .none
  own : String → List (Val C) → Option (Val C) := fun _ _ => .none
  /-- `redis_client::cached_posts_key`, which is not in the release. -/
  key : KeyOf → String := fun _ => ""
  /-- `CarouselScoring::rank` for the query of `from_query`. -/
  rank : C → C → Ordering := fun _ _ => .eq
  /-- `serde_json` for a list of candidates, and zstd. -/
  encode : List C → Except String Bytes := fun _ => .error ""
  decode : Bytes → Except String (List C) := fun _ => .error ""
  zip : Bytes → Except String Bytes := .ok
  unzip : Bytes → Except String Bytes := .ok
  /-- The task of `spawn_blocking` was cancelled or panicked. -/
  dies : Bool := false
  /-- Redis, by the commands of this call before. -/
  reads : List Cmd → String → Read := fun _ _ => .silent
  writes : List Cmd → Cmd → Wrote := fun _ _ => .silent
  /-- An `async` block that is awaited. -/
  task : Rs → Env C → M C (Val C) := fun _ _ _ => .stuck

variable {C α β : Type}

def stuck : M C α := fun _ => .stuck
def lift : Option α → M C α | .some a => pure a | .none => stuck

/-! ## Values -/

/-- `x as u64` for an `i64`. -/
def u64 (n : Int) : Int := n % 18446744073709551616

def lookup {β : Type} (a : String) : List (String × β) → Option β
  | [] => .none
  | (b, v) :: r => if a = b then .some v else lookup a r

/-- `f64::partial_cmp` -/
def partialCmp (a b : F64) : Option Ordering :=
  if a = .nan ∨ b = .nan then .none else .some (if a.lt b then .lt else if b.lt a then .gt else .eq)

/-- The value of a literal with a decimal point. -/
def literal (m : Nat) (e : Nat) : F64 := .fin ((m : Rat) / (10 ^ e : Nat))

def toLe (n : Nat) : Bytes := (List.range 8).map fun i => n / 256 ^ i % 256
def fromLe (b : Bytes) : Nat := b.foldr (fun x n => x + 256 * n) 0

/-- Insert `x` in front of the first element that is not less by `cmp`. -/
def place (cmp : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if cmp x y = .gt then y :: place cmp x ys else x :: y :: ys

/-- `slice::sort_by`: equal elements keep their order. Rust promises this result only if `cmp` is a total order. -/
def sortBy (cmp : α → α → Ordering) (xs : List α) : List α := xs.foldr (place cmp) []

/-! ## `format!` -/

inductive Piece
  | text (s : String)
  | hole (x : String)
  deriving DecidableEq, Repr

/-- The pieces of a pattern. `{}` is `hole ""`, and `{x}` is `hole "x"`. A format after `:` is not read. -/
def pieces : List Char → List Char → Bool → List Piece
  | [], acc, _ => [.text (.ofList acc.reverse)]
  | '{' :: r, acc, false => .text (.ofList acc.reverse) :: pieces r [] true
  | '}' :: r, acc, true => .hole (.ofList acc.reverse) :: pieces r [] false
  | c :: r, acc, b => pieces r (c :: acc) b

def piecesOf (p : String) : List Piece := pieces p.toList [] false

def shown : Val C → Option String
  | .str s => .some s
  | .int n => .some (toString n)
  | _ => .none

def fill (env : Env C) : List Piece → List (Val C) → Option String
  | [], [] => .some ""
  | .text s :: r, vs => (fill env r vs).map (s ++ ·)
  | .hole x :: r, vs => if x = "" then match vs with
      | v :: vs => do let s ← shown v; let t ← fill env r vs; pure (s ++ t)
      | [] => .none
    else do let v ← lookup x env; let s ← shown v; let t ← fill env r vs; pure (s ++ t)
  | _, _ => .none

/-! ## Variables -/

def get (x : String) : M C (Val C) := fun s => match lookup x s.env with | .some v => .ok v s | .none => .stuck

def setIn (x : String) (v : Val C) : Env C → Nat → Option (Env C)
  | [], _ => .none
  | (y, w) :: r, outer => if x = y then (if outer ≤ r.length then .some ((y, v) :: r) else .none) else (setIn x v r outer).map ((y, w) :: ·)

def set (x : String) (v : Val C) : M C Unit := fun s => match setIn x v s.env s.outer with
  | .some env => .ok () { s with env }
  | .none => .stuck

/-- `none`: the pattern is outside the fragment. `some none`: it does not match. -/
def bindPat : Rs → Val C → Option (Option (Env C))
  | .var x, v | .bindMut x, v => .some (.some [(x, v)])
  | .wild, _ => .some (.some [])
  | .tup .nil, .unit => .some (.some [])
  | .tup (.cons p (.cons q .nil)), .pair v w => do
    match ← bindPat p v, ← bindPat q w with
    | .some a, .some b => pure (.some (b ++ a))
    | _, _ => pure .none
  | .path p, v => if p = "None" then match v with | .none => .some (.some []) | .some _ => .some .none | _ => .none else .none
  | .call (.path p) (.cons q .nil), v => match p, v with
    | "Some", .some w | "Ok", .ok w | "Err", .err w => bindPat q w
    | "Some", .none | "Ok", .err _ | "Err", .ok _ => .some .none
    | _, _ => .none
  | _, _ => .none

/-- Leave a block, whichever way: its variables go. -/
def inBlock (m : M C α) : M C α := fun s =>
  let trim (s' : St C) : St C := { s' with env := s'.env.drop (s'.env.length - s.env.length) }
  match m s with
  | .ok a s => .ok a (trim s)
  | .ret v s => .ret v (trim s)
  | .panic s => .panic (trim s)
  | .never s => .never (trim s)
  | .stuck => .stuck

def push (b : Env C) : M C Unit := fun s => .ok () { s with env := b ++ s.env }

/-- A `let` without `else`, whose pattern must match. -/
def bindTo (p : Rs) (v : Val C) : M C Unit := match bindPat p v with
  | .some (.some b) => push b
  | _ => stuck

/-- The value of a closure for these arguments. It can read the variables around it. A closure that returns early, changes
something outside or calls Redis is `stuck`. -/
def closure (ps : List Rs) (body : M C (Val C)) (vs : List (Val C)) : M C (Val C) := fun s =>
  match (ps.zip vs).mapM fun (p, v) => (bindPat p v).join with
  | .none => .stuck
  | .some bs => if ps.length ≠ vs.length then .stuck else
    match body { s with env := bs.flatten ++ s.env, outer := s.env.length } with
    | .ok v t => if t.sent = s.sent then .ok v s else .stuck
    | .panic _ => .panic s
    | _ => .stuck

def each (f : α → M C β) : List α → M C (List β)
  | [] => pure []
  | a :: as => do let b ← f a; let bs ← each f as; pure (b :: bs)

def truth : Val C → M C Bool | .bool b => pure b | _ => stuck

/-- The body of a `for` that changes the elements, run once on each. The variables `xs a` belong to one round, and `x` is the
element afterwards. -/
def change (x : String) (xs : α → Env C) (body : M C Unit) : List α → M C (List (Val C))
  | [] => pure []
  | a :: as => do
    let w ← inBlock do push (xs a); body; get x
    let r ← change x xs body as
    pure (w :: r)

/-! ## The library -/

def asInts (vs : List (Val C)) : Option (List Int) := vs.mapM fun | .int n => .some n | _ => .none
def asCands (vs : List (Val C)) : Option (List C) := vs.mapM fun | .cand c => .some c | _ => .none

def result (e : Except String (Val C)) : Val C := match e with | .ok v => .ok v | .error e => .err (.str e)

/-- Functions. A logged line and a counter leave nothing behind. -/
def function (W : World C) (f : String) (vs : List (Val C)) : Option (Val C) :=
  match f, vs with
  | "tracing::debug!", _ | "tracing::warn!", _ | "record_ranker_vm_rank", _ => .some .unit
  | "Instant::now", [] => .some (.tag "instant")
  | "ScoredPostsQuery::default", [] => .some (.struct "ScoredPostsQuery" [])
  | "Vec::with_capacity", [_] => .some (.bytes [])
  | "u64::from_le_bytes", [.bytes b] => .some (.int (fromLe b))
  | "Bytes::copy_from_slice", [.bytes b] => .some (.bytes b)
  | "CarouselScoring::from_query", [_] => .some (.tag "scoring")
  | "redis_client::cached_posts_key", [.int u, .list ts, .bool a, .bool b] => (asInts ts).map fun ts => .str (W.key ⟨u.toNat, ts, a, b⟩)
  | "serde_json::to_vec", [.list cs] => (asCands cs).map fun cs => result ((W.encode cs).map .bytes)
  | "serde_json::from_slice", [.bytes b] => .some (result ((W.decode b).map fun cs => .list (cs.map .cand)))
  | "zstd::encode_all", [.bytes b, .int _] => .some (result ((W.zip b).map .bytes))
  | "zstd::decode_all", [.bytes b] => .some (result ((W.unzip b).map .bytes))
  | "time::timeout", [.int _, .cmd c] => .some (.timed c)
  | f, vs => W.own f vs

/-- Methods that take values and change nothing. References and iterators are the value itself. -/
def method (W : World C) (m : String) (v : Val C) (vs : List (Val C)) : Option (Val C) :=
  match m, v, vs with
  | "iter", .list l, [] | "collect", .list l, [] => .some (.list l)
  | "chain", .list l, [.list r] => .some (.list (l ++ r))
  | "len", .list l, [] | "count", .list l, [] => .some (.int l.length)
  | "contains", .list l, [.int n] => (asInts l).map fun ns => .bool (ns.contains n)
  | "clone", v, [] => .some v
  | "to_string", .str s, [] => .some (.str s)
  | "as_ref", .some v, [] => .some (.some v)
  | "as_ref", .none, [] => .some .none
  | "unwrap_or", .some v, [_] => .some v
  | "unwrap_or", .none, [v] => .some v
  | "ok", .ok v, [] => .some (.some v)
  | "ok", .err _, [] => .some .none
  | "len", .bytes b, [] => .some (.int b.length)
  | "is_empty", .bytes b, [] => .some (.bool b.isEmpty)
  | "as_slice", .bytes b, [] => .some (.bytes b)
  | "to_le_bytes", .int n, [] => .some (.bytes (toLe n.toNat))
  /- into `[u8; 8]`, the only array that these files convert to -/
  | "try_into", .bytes b, [] => .some (if b.length = 8 then .ok (.bytes b) else .err (.tag "TryFromSliceError"))
  | "partial_cmp", .num a, [.num b] => .some (match partialCmp a b with | .some o => .some (.ord o) | .none => .none)
  | "rank", .tag "scoring", [.cand a, .cand b] => .some (.ord (W.rank a b))
  | "get", .struct "params" ps, [.tag p] => lookup p ps
  | "get", .tag "redis", [.str k] => .some (.cmd (.get k))
  | "set_ex", .tag "redis", [.str k, .bytes b, .int t] => .some (.cmd (.set k b t))
  | "del", .tag "redis", [.str k] => .some (.cmd (.del k))
  | "elapsed", .tag "instant", [] => .some (.tag "elapsed")
  | "as_millis", .tag "elapsed", [] => .some (.tag "elapsed")
  | "as_millis", .int n, [] => .some (.int n)
  | _, _, _ => .none

/-- `find_map` calls the closure until one answer is not `None`. -/
def findMap (f : Val C → M C (Val C)) : List (Val C) → M C (Val C)
  | [] => pure .none
  | v :: vs => do match ← f v with | .some w => pure (.some w) | .none => findMap f vs | _ => stuck

/-- Methods that take a closure. `Option` and iterators have some of the same names. -/
def higher (m : String) (v : Val C) (f : List (Val C) → M C (Val C)) : M C (Val C) :=
  match m, v with
  | "map", .some x => do let y ← f [x]; pure (.some y)
  | "map", .none => pure .none
  | "map", .list l => do let ys ← each (fun x => f [x]) l; pure (.list ys)
  | "filter", .some x => do if ← truth (← f [x]) then pure (.some x) else pure .none
  | "filter", .none => pure .none
  | "filter", .list l => do
    let bs ← each (fun x => do truth (← f [x])) l
    pure (.list (((l.zip bs).filter (·.2)).map (·.1)))
  | "partition", .list l => do
    let bs ← each (fun x => do truth (← f [x])) l
    pure (.pair (.list (((l.zip bs).filter (·.2)).map (·.1))) (.list (((l.zip bs).filter (!·.2)).map (·.1))))
  | "find_map", .list l => findMap (fun x => f [x]) l
  | "is_some_and", .some x => f [x]
  | "is_some_and", .none => pure (.bool false)
  | "map_err", .ok x => pure (.ok x)
  | "map_err", .err e => do let e ← f [e]; pure (.err e)
  | _, _ => stuck

/-- `place` with a closure. -/
def placeM (f : List (Val C) → M C (Val C)) (x : Val C) : List (Val C) → M C (List (Val C))
  | [] => pure [x]
  | y :: ys => do match ← f [x, y] with
    | .ord o => if o = .gt then do let r ← placeM f x ys; pure (y :: r) else pure (x :: y :: ys)
    | _ => stuck

def sortM (f : List (Val C) → M C (Val C)) : List (Val C) → M C (List (Val C))
  | [] => pure []
  | x :: xs => do let r ← sortM f xs; placeM f x r

/-- Methods that change the variable they are called on. -/
def alter (m : String) (v : Val C) (vs : List (Val C)) : Option (Val C) :=
  match m, v, vs with
  | "truncate", .list l, [.int n] => .some (.list (l.take n.toNat))
  | "extend", .list l, [.list r] => .some (.list (l ++ r))
  | "extend_from_slice", .bytes l, [.bytes r] => .some (.bytes (l ++ r))
  | _, _, _ => .none

def alters (m : String) : Bool := m = "truncate" ∨ m = "extend" ∨ m = "extend_from_slice"

/-- One command. -/
def send (W : World C) (c : Cmd) : M C (Option (Val C)) := fun s =>
  let t := { s with sent := s.sent ++ [c] }
  match c with
  | .get k => match W.reads s.sent k with
    | .gave b => .ok (.some (.ok (.bytes b))) t
    | .failed e => .ok (.some (.err (.str e))) t
    | .silent => .ok .none t
  | c => match W.writes s.sent c with
    | .done => .ok (.some (.ok .unit)) t
    | .failed e => .ok (.some (.err (.str e))) t
    | .silent => .ok .none t

/-- `.await`. -/
def await (W : World C) : Val C → M C (Val C)
  | .cmd c => do match ← send W c with | .some v => pure v | .none => fun s => .never s
  | .timed c => do match ← send W c with | .some v => pure (.ok v) | .none => pure (.err (.tag "Elapsed"))
  | .blocking v => pure (if W.dies then .err (.str "JoinError") else .ok v)
  | .task b env => W.task b env
  | _ => stuck

/-- `tokio::join!` of two. The commands of both are sent even if the first gets no answer. Which one Redis gets first is not
said, and the theorems below do not use it. -/
def both (W : World C) (v w : Val C) : M C (Val C) := fun s => match await W v s with
  | .ok a s => match await W w s with | .ok b s => .ok (.pair a b) s | .ret _ _ => .stuck | r => r
  | .never s => match await W w s with | .ok _ s | .never s => .never s | .panic s => .panic s | _ => .stuck
  | .panic s => .panic s
  | _ => .stuck

/-! ## Expressions -/

def binary (op : String) (a b : Val C) : Option (Val C) :=
  match op, a, b with
  | "==", .int a, .int b => .some (.bool (decide (a = b)))
  | ">=", .int a, .int b => .some (.bool (decide (b ≤ a)))
  | "<=", .int a, .int b => .some (.bool (decide (a ≤ b)))
  | ">", .num a, .num b => .some (.bool (b.lt a))
  | "+", .int a, .int b => .some (.int (a + b))
  | _, _, _ => .none

/-- `?` in a function that returns a `Result` or an `Option`. In a closure it is `stuck`. -/
def question : Val C → M C (Val C)
  | .ok v | .some v => pure v
  | .err e => fun s => if s.outer = 0 then .ret (.err e) s else .stuck
  | .none => fun s => if s.outer = 0 then .ret .none s else .stuck
  | _ => stuck

/-- `return`. It cannot leave a closure. -/
def leave (v : Val C) : M C α := fun s => if s.outer = 0 then .ret v s else .stuck

/-- `v.unwrap()` -/
def unwrap : Val C → M C (Val C) | .some v => pure v | .none => fun s => .panic s | _ => stuck

/-- An `async` block runs when it is awaited. -/
def delay (body : Rs) : M C (Val C) := fun s => .ok (.task body s.env) s

def unlist : Rs → List Rs
  | .cons a b => a :: unlist b
  | _ => []

mutual
/-- `if let` is an `if` whose condition binds variables. They live until the end of the `if`. -/
def eval (W : World C) : Rs → M C (Val C)
  | .int n _ => pure (.int n)
  | .flt m e => pure (.num (literal m e))
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .tup .nil => pure .unit
  | .tup (.cons a (.cons b .nil)) => do let v ← eval W a; let w ← eval W b; pure (.pair v w)
  | .var x => get x
  | .path p => pure (if p = "None" then .none else if p = "Ordering::Equal" then .ord .eq else (W.const p).getD (.tag p))
  | .addr e => eval W e
  | .field e f => do
    let v ← eval W e
    if f = "await" then await W v else match v with
      | .struct _ fs => lift (lookup f fs)
      | .cand c => lift (W.field c f)
      | _ => stuck
  | .not e => do let b ← truth (← eval W e); pure (.bool !b)
  | .and a b => do if ← truth (← eval W a) then eval W b else pure (.bool false)
  | .or a b => do if ← truth (← eval W a) then pure (.bool true) else eval W b
  | .bin op a b => do let v ← eval W a; let w ← eval W b; lift (binary op v w)
  | .cast e (.ty "u64" .nil) => do match ← eval W e with | .int n => pure (.int (u64 n)) | _ => stuck
  | .tryE e => do let v ← eval W e; question v
  | .index e (.range .nil hi) => do
    match ← eval W e, ← eval W hi with | .bytes b, .int n => if n ≤ b.length then pure (.bytes (b.take n.toNat)) else fun s => .panic s | _, _ => stuck
  | .index e (.range lo .nil) => do
    match ← eval W e, ← eval W lo with | .bytes b, .int n => if n ≤ b.length then pure (.bytes (b.drop n.toNat)) else fun s => .panic s | _, _ => stuck
  | .struct n fs (.call (.var "Default::default") .nil) => do let fs ← inits W fs; pure (.struct n fs)
  | .call (.path p) as => do
    match p, ← args W as with
    | "Some", [v] => pure (.some v)
    | "Ok", [v] => pure (.ok v)
    | "Err", [v] => pure (.err v)
    | _, _ => stuck
  | .call (.var f) as =>
    if f = "async block" then delay as
    else if f = "%" then do let _ ← args W as; pure .unit
    else if f = "task::spawn_blocking" then do
      match fn W as with | .some (ps, body) => do let v ← closure ps body []; pure (.blocking v) | .none => stuck
    else do
      let vs ← args W as
      if f = "format!" then match vs with
        | .str p :: vs => fun s => lift ((fill s.env (piecesOf p) vs).map .str) s
        | _ => stuck
      else if f = "tokio::join!" then match vs with | [v, w] => both W v w | _ => stuck
      else lift (function W f vs)
  | .mcall r m _ as =>
    if alters m then match r with
      | .var x => do let vs ← args W as; let v ← get x; let v ← lift (alter m v vs); set x v; pure .unit
      | _ => stuck
    else if m = "sort_by" then match r, fn W as with
      | .var x, .some (ps, body) => do
        match ← get x with | .list l => do let l ← sortM (closure ps body) l; set x (.list l); pure .unit | _ => stuck
      | _, _ => stuck
    else do
      let v ← eval W r
      if m = "unwrap" then unwrap v else
      match fn W as with
      | .some (ps, body) => higher m v (closure ps body)
      | .none => do let vs ← args W as; lift (method W m v vs)
  | .letS p _ e .nil => do let v ← eval W e; bindTo p v; pure .unit
  | .semi e => do let _ ← eval W e; pure .unit
  | .blk ss => inBlock (seq W ss)
  | .letc p e => do
    let v ← eval W e
    match bindPat p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck
  | .ite c t f => inBlock do if ← truth (← eval W c) then eval W t else eval W f
  | .mtch e as => do let v ← eval W e; arms W v as
  | .ret e => do let v ← eval W e; leave v
  | .assign (.field (.var x) f) e => do
    let v ← eval W e
    match ← get x with | .cand c => do let c ← lift (W.assign c f v); set x (.cand c); pure .unit | _ => stuck
  | .forE (.var x) (.addrMut (.var m)) body => do
    match ← get m with
    | .list l => do let l ← change x (fun v => [(x, v)]) (do let _ ← eval W body; pure ()) l; set m (.list l); pure .unit
    | _ => stuck
  | .forE (.tup (.cons (.var x) (.cons (.var y) .nil))) (.mcall (.mcall (.var m) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil)) body => do
    match ← eval W e, ← get m with
    | .list r, .list l => do
      let new ← change x (fun (p : Val C × Val C) => [(y, p.2), (x, p.1)]) (do let _ ← eval W body; pure ()) (l.zip r)
      set m (.list (new ++ l.drop r.length)); pure .unit
    | _, _ => stuck
  | _ => stuck

/-- The statements of a block. Its value is that of the last one. -/
def seq (W : World C) : Rs → M C (Val C)
  | .nil => pure .unit
  | .cons e .nil => eval W e
  | .cons e r => do let _ ← eval W e; seq W r
  | _ => stuck

/-- An argument of a logging macro may have a name. -/
def args (W : World C) : Rs → M C (List (Val C))
  | .nil => pure []
  | .cons (.init _ e) r => do let v ← eval W e; let vs ← args W r; pure (v :: vs)
  | .cons e r => do let v ← eval W e; let vs ← args W r; pure (v :: vs)
  | _ => stuck

def inits (W : World C) : Rs → M C (List (String × Val C))
  | .nil => pure []
  | .cons (.init f e) r => do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)
  | _ => stuck

def arms (W : World C) (v : Val C) : Rs → M C (Val C)
  | .cons (.arm p g b) r => match bindPat p v with
    | .some (.some bs) => match g with
      | .nil => inBlock do push bs; eval W b
      | g => do
        let yes ← inBlock do push bs; truth (← eval W g)
        if yes then inBlock do push bs; eval W b else arms W v r
    | .some .none => arms W v r
    | .none => stuck
  | _ => stuck

def fn (W : World C) : Rs → Option (List Rs × M C (Val C))
  | .cons (.clos ps b) .nil => .some (unlist ps, eval W b)
  | _ => .none
end

/-! ## Functions -/

/-- How a call ended, with the commands that it sent. -/
inductive Done (C : Type)
  | gave (v : Val C) (sent : List Cmd)
  | panicked (sent : List Cmd)
  /-- It never came back. -/
  | never (sent : List Cmd)
  | stuck
  deriving Repr, Inhabited

def names : Rs → Option (List String)
  | .nil => .some []
  | .cons (.param (.var x) _) r => (names r).map (x :: ·)
  | _ => .none

/-- Run a function on these arguments. -/
def run (W : World C) (f : Rs) (vs : List (Val C)) : Done C :=
  match f with
  | .fn _ ps _ body => match names ps with
    | .some xs => if xs.length ≠ vs.length then .stuck else
      match eval W body { env := (xs.zip vs).reverse } with
      | .ok v s | .ret v s => .gave v s.sent
      | .panic s => .panicked s.sent
      | .never s => .never s.sent
      | .stuck => .stuck
    | .none => .stuck
  | _ => .stuck

/-- What `f(.., x: &mut [T], ..)` leaves in its parameter `x`. -/
def left (W : World C) (f : Rs) (vs : List (Val C)) (x : String) : Option (Val C) :=
  match f with
  | .fn _ ps _ body => do
    let xs ← names ps
    if xs.length ≠ vs.length then .none else
    match eval W body { env := (xs.zip vs).reverse } with | .ok _ s => lookup x s.env | _ => .none
  | _ => .none

/-- An `async` block: `return` ends it and not the function around it. Its variables go when it ends. -/
def block (W : World C) (body : Rs) (env : Env C) : M C (Val C) := fun s =>
  match eval W body { env := env, outer := 0, sent := s.sent } with
  | .ok v t | .ret v t => .ok v { s with sent := t.sent }
  | .panic t => .panic { s with sent := t.sent }
  | .never t => .never { s with sent := t.sent }
  | .stuck => .stuck

/-- The value of a constant of the release. -/
def constant : Rs → Option (Val C)
  | .const _ _ (.int n _) => .some (.int n)
  | .const _ _ (.call (.var "Duration::from_millis") (.cons (.int n _) .nil)) => .some (.int n)
  | _ => .none

/-- The names that the texts give to their constants. -/
def constants : String → Option (Val C)
  | "REDIS_TTL_SECONDS" => constant Src.ttl
  | "ZSTD_COMPRESSION_LEVEL" => constant Src.level
  | "MIN_CACHED_POSTS_THRESHOLD" => constant Src.threshold
  | "REDIS_GET_TIMEOUT" => constant Src.patience
  | _ => .none

/-- The functions of the release that the two bodies call, from their texts. -/
def owned (W : World C) (f : String) (vs : List (Val C)) : Option (Val C) :=
  let value := fun (text : Rs) => match run W text vs with | .gave v [] => some v | _ => none
  match f with
  | "Self::get_candidates_to_cache" => value Src.toCache
  | "cached_critic_key" => value Src.criticKey
  | "pack_cached_critic_entry" => value Src.pack
  | "unpack_cached_critic_entry" => value Src.unpack
  | _ => none

/-- The world of the texts: their constants, their functions and their `async` blocks. -/
def World.full (W : World C) : World C :=
  let W := { W with const := constants }
  let W := { W with own := owned W }
  { W with task := block W }

end CacheProof
