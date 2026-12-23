import OuterFilterProof.Source
import ServerProof.Services

/-!
An evaluator for the filters of For You.

A feed item is a value of `ServerProof.FeedItem`, whole. So a run can drop, copy and move items, but the only thing that it can write
into one is `position`. The evaluator adds what those of the other files lack: `while`, `Vec::remove` and `Vec::insert`, `iter_mut`, and
calls that write to a `&mut Vec`. Anything outside the fragment is `stuck`, and each theorem about a run shows that it is not.

Integers are unbounded. The texts subtract only unsigned numbers, so a negative difference panics. `as u64` and `as usize` are applied
to values of these two types only, so they change nothing. `as i32` wraps. The counters cannot overflow before 2^64 rounds.

This is a definition. `checks/OuterFilters.py` compares it with rustc. It is not proved to match Rust.
-/
namespace OuterFilter
open Bridge (Rs)
open ServerProof (FeedItem Item Query)
open ForYou

/-- What the filters read of an ad themselves. -/
structure Ad where
  postId : Int
  author : Int
  deriving Repr, DecidableEq

/-- What the texts ask from outside. Each is any function. -/
structure Reads (X : Type) where
  /-- `Item::Ad`. The other items are no ads. -/
  ad : X → Option Ad
  /-- `has_avoid` of `ads/util.rs` -/
  avoid : Entry.Post → Bool
  /-- `should_drop_bsr_low`, `should_drop_handle` and `should_drop_keyword` for one neighbour, by name -/
  refuses : String → X → Entry.Post → Bool
  /-- `query.params.get(P)` for a Boolean switch -/
  flag : Query X → String → Bool
  /-- `RequestContext::parse`, which is not in the release -/
  context : String → String

inductive Val (X : Type)
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | none
  | some (v : Val X)
  | ok (v : Val X)
  | err
  /-- A `Vec`, a slice, a set or an iterator. -/
  | list (vs : List (Val X))
  | tup (vs : List (Val X))
  | struct (name : String) (fields : List (String × Val X))
  /-- A constant or a variant without data. -/
  | tag (name : String)
  /-- A variant of `RequestContext`, as `Reads.context` names it. The enum is not in the release. -/
  | context (name : String)
  | query (q : Query X)
  | item (i : FeedItem X)
  /-- What is in `item.item`, if it is not `None`. -/
  | kind (i : Item X)
  | post (p : Entry.Post)
  | ad (x : X) (a : Ad)
  /-- The result of a function that is only passed on. -/
  | app (f : String) (args : List (Val X))

abbrev Env (X : Type) := List (String × Val X)

/-- The last `outer` variables belong to the function around a closure. A closure that writes to them is `stuck`. -/
structure St (X : Type) where
  env : Env X
  outer : Nat := 0

inductive Out (X α : Type)
  | ok (a : α) (s : St X)
  /-- The function returned early. -/
  | ret (v : Val X) (s : St X)
  | cont (s : St X)
  | panic
  /-- A `while` ran as often as was allowed and was not done. -/
  | tired
  | stuck

def M (X α : Type) := St X → Out X α

/-- How a call ends. `first` is its first argument afterwards, for a `&mut`. -/
inductive Ans (X : Type)
  | ok (v first : Val X)
  | panic
  | tired
  | stuck

structure World (X : Type) where
  reads : Reads X
  /-- How many rounds a `while` may take. -/
  rounds : Nat
  /-- The other functions of the file. -/
  own : String → List (Val X) → Ans X := fun _ _ => .stuck

variable {X : Type}

namespace M
def pure {α : Type} (a : α) : M X α := fun s => .ok a s
def bind {α β : Type} (m : M X α) (f : α → M X β) : M X β := fun s => match m s with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .cont s => .cont s
  | .panic => .panic
  | .tired => .tired
  | .stuck => .stuck
instance : Monad (M X) where
  pure := M.pure
  bind := M.bind
end M

def stuck {α : Type} : M X α := fun _ => .stuck
def panic {α : Type} : M X α := fun _ => .panic
def lift {α : Type} : Option α → M X α | .some a => pure a | .none => stuck

/-- `x as i32` -/
def i32 (n : Int) : Int := (n + 2147483648) % 4294967296 - 2147483648

/-- `u64::try_from(n)` succeeds. -/
def isU64 (n : Int) : Bool := decide (0 ≤ n ∧ n < 18446744073709551616)

/-! ## Variables and patterns -/

def lookup {α β : Type} [DecidableEq α] (a : α) : List (α × β) → Option β
  | [] => .none
  | (b, v) :: r => if a = b then .some v else lookup a r

def get (x : String) : M X (Val X) := fun s => match lookup x s.env with | .some v => .ok v s | .none => .stuck

def setIn (x : String) (v : Val X) : Env X → Nat → Option (Env X)
  | [], _ => .none
  | (y, w) :: r, outer => if x = y then (if outer ≤ r.length then .some ((y, v) :: r) else .none) else (setIn x v r outer).map ((y, w) :: ·)

def set (x : String) (v : Val X) : M X Unit := fun s => match setIn x v s.env s.outer with
  | .some env => .ok () { s with env }
  | .none => .stuck

/-- `RequestContext::V`, and not a constant of that type. -/
def isContext (p : String) : Bool := match ServerProof.halves [] p.toList with
  | .some (t, v) => t == "RequestContext".toList && v.any Char.isLower
  | .none => false

/-- A path as a pattern. It fails only if it is another variant of the same enum (`ServerProof.apart`). A constant, an alias or an imported name
is outside the fragment. -/
def isTag (p : String) : Val X → Option (Option (Env X))
  | .tag q => if p = q then .some (.some []) else if ServerProof.apart p q then .some .none else .none
  | .context q => if isContext p then .some (if p = q then .some [] else .none) else .none
  | _ => .none

mutual
/-- `none`: the pattern is outside the fragment. `some none`: it does not match. -/
def bindPat (R : Reads X) : Rs → Val X → Option (Option (Env X))
  | .var x, v | .bindMut x, v => .some (.some [(x, v)])
  | .wild, _ => .some (.some [])
  | .bool b, .bool c => .some (if b = c then .some [] else .none)
  | .path p, v => if p = "None" then match v with
      | .none => .some (.some [])
      | .some _ => .some .none
      | _ => .none
    else isTag p v
  | .alt p q, v => match bindPat R p v with
    | .some .none => bindPat R q v
    | r => r
  | .tup ps, .tup vs => bindPats R ps vs
  | .call (.path p) ps, v =>
    if p = "Some" then match v with
      | .some w => bindPats R ps [w]
      | .none => .some .none
      | _ => .none
    else if p = "Item::Post" then match v with
      | .kind (.post q) => bindPats R ps [.post q]
      | .kind _ => .some .none
      | _ => .none
    else if p = "Item::Ad" then match v with
      | .kind (.other x) => match R.ad x with
        | .some a => bindPats R ps [.ad x a]
        | .none => .some .none
      | .kind _ => .some .none
      | _ => .none
    else .none
  | _, _ => .none
def bindPats (R : Reads X) : Rs → List (Val X) → Option (Option (Env X))
  | .nil, [] => .some (.some [])
  | .cons p ps, v :: vs => match bindPat R p v, bindPats R ps vs with
    | .some (.some a), .some (.some b) => .some (.some (b ++ a))
    | .some _, .some _ => .some .none
    | _, _ => .none
  | _, _ => .none
end

/-- Leave a block, whichever way: its variables go. -/
def inBlock {α : Type} (m : M X α) : M X α := fun s =>
  let trim (s' : St X) : St X := { s' with env := s'.env.drop (s'.env.length - s.env.length) }
  match m s with
  | .ok a s => .ok a (trim s)
  | .ret v s => .ret v (trim s)
  | .cont s => .cont (trim s)
  | .panic => .panic
  | .tired => .tired
  | .stuck => .stuck

def push (b : Env X) : M X Unit := fun s => .ok () { s with env := b ++ s.env }

/-- A `let` without `else`, whose pattern must match. -/
def bindTo (R : Reads X) (p : Rs) (v : Val X) : M X Unit := match bindPat R p v with
  | .some (.some b) => push b
  | _ => stuck

/-- A closure can read the variables around it. One that returns early or writes to them is `stuck`. -/
def closure (R : Reads X) (ps : Rs) (body : M X (Val X)) (vs : List (Val X)) : M X (Val X) := fun s =>
  match bindPats R ps vs with
  | .some (.some b) => match body { env := b ++ s.env, outer := s.env.length } with
    | .ok v _ => .ok v s
    | .panic => .panic
    | .tired => .tired
    | _ => .stuck
  | _ => .stuck

/-! ## Loops -/

/-- `for`. `continue` ends the body of one round. -/
def loop {α : Type} (body : α → M X Unit) : List α → M X Unit
  | [] => pure ()
  | a :: as => fun s => match inBlock (body a) s with
    | .ok _ s | .cont s => loop body as s
    | .ret v s => .ret v s
    | .panic => .panic
    | .tired => .tired
    | .stuck => .stuck

/-- `while`. A round gives `false` if the condition did not hold. -/
def whileLoop (round : M X Bool) : Nat → M X (Val X)
  | 0 => fun _ => .tired
  | n+1 => fun s => match round s with
    | .ok true s | .cont s => whileLoop round n s
    | .ok false s => .ok .unit s
    | .ret v s => .ret v s
    | .panic => .panic
    | .tired => .tired
    | .stuck => .stuck

/-- `for (i, x) in v.iter_mut().enumerate()`: the body may change `x`. -/
def loopMut (i x : String) (body : M X Unit) : Nat → List (Val X) → M X (List (Val X))
  | _, [] => pure []
  | n, v :: r => do
    let w ← inBlock do push [(x, v), (i, .int n)]; body; get x
    let r ← loopMut i x body (n+1) r
    pure (w :: r)

abbrev Fun (X : Type) := List (Val X) → M X (Val X)

def truth : Val X → M X Bool | .bool b => pure b | _ => stuck

def each {α β : Type} (f : α → M X β) : List α → M X (List β)
  | [] => pure []
  | a :: as => do let b ← f a; let bs ← each f as; pure (b :: bs)

/-- `find` stops at the first hit. -/
def first (f : Fun X) : List (Val X) → M X (Val X)
  | [] => pure .none
  | v :: vs => do if ← truth (← f [v]) then pure (.some v) else first f vs

/-- What satisfies `f`, and the rest, both in order. Rust calls the predicate once for each element, in order. -/
def split (f : Fun X) : List (Val X) → M X (List (Val X) × List (Val X))
  | [] => pure ([], [])
  | v :: vs => do
    let b ← truth (← f [v])
    let r ← split f vs
    pure (if b then (v :: r.1, r.2) else (r.1, v :: r.2))

/-! ## The library -/

def hasInt (n : Int) (vs : List (Val X)) : Bool := vs.any fun | .int m => m == n | _ => false

def ints (ns : List Int) : Val X := .list (ns.map .int)

def pairs (vs : List (Val X)) : List (Val X) := vs.zipIdx.map fun x => .tup [.int (x.2 : Nat), x.1]

/-- `items[i]` and `items[i..]` -/
def index (v i : Val X) : M X (Val X) := match v, i with
  | .list l, .int n => match l[n.toNat]? with | .some v => pure v | .none => panic
  | .list l, .app ".." [.int n] => if n.toNat ≤ l.length then pure (.list (l.drop n.toNat)) else panic
  | _, _ => stuck

def opt : Option (Val X) → Val X | .some v => .some v | .none => .none

/-- Methods that take values and change nothing. References and iterators are the value itself. -/
def method (R : Reads X) (m : String) (v : Val X) (vs : List (Val X)) : M X (Val X) :=
  match m, v, vs with
  | "iter", .list l, [] | "into_iter", .list l, [] | "copied", .list l, [] | "collect", .list l, [] => pure (.list l)
  | "rev", .list l, [] => pure (.list l.reverse)
  | "enumerate", .list l, [] => pure (.list (pairs l))
  | "chain", .list l, [.list r] => pure (.list (l ++ r))
  | "count", .list l, [] | "len", .list l, [] => pure (.int l.length)
  | "is_empty", .list l, [] => pure (.bool l.isEmpty)
  | "first", .list l, [] => pure (opt l.head?)
  | "last", .list l, [] => pure (opt l.getLast?)
  | "get", .list l, [.int n] => pure (opt l[n.toNat]?)
  | "contains", .list l, [.int n] => pure (.bool (hasInt n l))
  | "checked_sub", .int a, [.int b] => pure (if b ≤ a then .some (.int (a - b)) else .none)
  | "saturating_sub", .int a, [.int b] => pure (.int (max (a - b) 0))
  | "unwrap_or", .some v, [_] => pure v
  | "unwrap_or", .none, [v] => pure v
  | "unwrap", .some v, [] => pure v
  | "unwrap", .none, [] => panic
  | "is_some", .some _, [] => pure (.bool true)
  | "is_some", .none, [] => pure (.bool false)
  | "ok", .ok v, [] => pure (.some v)
  | "ok", .err, [] => pure .none
  | "get", .app "params" [.query q], [.tag p] => pure (.bool (R.flag q p))
  -- `AdDrops::extend` writes to a log that no filter reads.
  | "extend", .app "ad_drops" [], [_] => pure .unit
  | _, _, _ => stuck

/-- Methods whose argument is a function. -/
def takesFn (m : String) : Bool :=
  m = "filter" ∨ m = "filter_map" ∨ m = "flat_map" ∨ m = "map" ∨ m = "find" ∨ m = "partition" ∨ m = "is_some_and" ∨ m = "is_none_or" ∨ m = "and_then"

def higher (m : String) (v : Val X) (f : Fun X) : M X (Val X) :=
  match m, v with
  | "map", .some x => do let y ← f [x]; pure (.some y)
  | "map", .none => pure .none
  | "map", .list l => do let ys ← each (fun x => f [x]) l; pure (.list ys)
  | "flat_map", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .list r => pure r | _ => stuck) l
    pure (.list ys.flatten)
  | "filter_map", .list l => do
    let ys ← each (fun x => do match ← f [x] with | .some y => pure [y] | .none => pure [] | _ => stuck) l
    pure (.list ys.flatten)
  | "filter", .list l => do let r ← split f l; pure (.list r.1)
  | "partition", .list l => do let r ← split f l; pure (.tup [.list r.1, .list r.2])
  | "find", .list l => first f l
  | "and_then", .some x => f [x]
  | "and_then", .none => pure .none
  | "is_some_and", .some x => f [x]
  | "is_some_and", .none => pure (.bool false)
  | "is_none_or", .some x => f [x]
  | "is_none_or", .none => pure (.bool true)
  | _, _ => stuck

/-- Methods of a `Vec` or set that is a variable. The first part of the result is its new value. -/
def change (m : String) (v : Val X) (vs : List (Val X)) : M X (Val X × Val X) :=
  match m, v, vs with
  | "push", .list l, [x] => pure (.list (l ++ [x]), .unit)
  | "extend", .list l, [.list r] => pure (.list (l ++ r), .unit)
  | "pop", .list l, [] => pure (.list l.dropLast, opt l.getLast?)
  | "remove", .list l, [.int n] => match l[n.toNat]? with
    | .some x => pure (.list (l.eraseIdx n.toNat), x)
    | .none => panic
  | "insert", .list l, [.int n, x] => if n.toNat ≤ l.length then pure (.list (l.insertIdx n.toNat x), .unit) else panic
  | "insert", .list l, [.int n] => pure (if hasInt n l then (.list l, .bool false) else (.list (l ++ [.int n]), .bool true))
  | _, _, _ => stuck

def changes (m : String) : Bool := m = "push" ∨ m = "extend" ∨ m = "pop" ∨ m = "remove" ∨ m = "insert"

def optInt : Option Nat → Val X | .some n => .some (.int n) | .none => .none

def field (f : String) : Val X → M X (Val X)
  | .struct _ fs => lift (lookup f fs)
  | .item i => match f, i.item with
    | "item", .unset => pure .none
    | "item", k => pure (.some (.kind k))
    | _, _ => stuck
  | .post p => match f with
    | "tweet_id" => pure (.int p.tweetId)
    | "author_id" => pure (.int p.authorId)
    | "retweeted_tweet_id" => pure (.int p.retweetedTweetId)
    | "retweeted_user_id" => pure (.int p.retweetedUserId)
    | "ancestor_users" => pure (.list (p.ancestorUsers.map fun (n : Nat) => .int n))
    | _ => stuck
  | .ad _ a => match f with
    | "post_id" => pure (.int a.postId)
    | "author_id" => pure (.int a.author)
    | _ => stuck
  | .query q => match f with
    | "served_ids" => pure (.list (q.servedIds.map fun (n : Nat) => .int n))
    | "push_to_home_post_id" => pure (optInt q.pushToHomePostId)
    | "is_bottom_request" => pure (.bool q.isBottomRequest)
    | "request_context" => pure (.str q.requestContext)
    | "params" => pure (.app "params" [.query q])
    | "ad_drops" => pure (.app "ad_drops" [])
    | _ => stuck
  | _ => stuck

/-- What the metric functions return goes to other metric functions only, and `blocked_ad` and `dropped_ad` go to the log. -/
def isMetric (f : String) : Bool :=
  f = "emit_feed_posts" ∨ f = "emit_unserved_bucket" ∨ f = "emit_ad_status" ∨ f = "emit_feed_status" ∨ f = "emit_swap_failure" ∨
    f = "emit_ad_outcome" ∨ f = "emit_action_metrics" ∨ f = "classify_swap_failure" ∨ f = "blocked_ad" ∨ f = "dropped_ad"

/-- A function of the file, on the values of its arguments. The second part is the first argument afterwards. -/
def ask (W : World X) (f : String) (vs : List (Val X)) : M X (Val X × Val X) := fun s => match W.own f vs with
  | .ok v w => .ok (v, w) s
  | .panic => .panic
  | .tired => .tired
  | .stuck => .stuck

def function (W : World X) (f : String) (vs : List (Val X)) : M X (Val X) :=
  if isMetric f then pure (.app f vs) else match f, vs with
  | "count_served_posts", vs => pure (.tup [.app "served" vs, .app "unserved" vs])
  | "Vec::new", [] | "HashSet::new", [] => pure (.list [])
  | "u64::try_from", [.int n] => pure (if isU64 n then .ok (.int n) else .err)
  | "RequestContext::parse", [.str s] => pure (.context (W.reads.context s))
  | "has_avoid", [.post p] => pure (.bool (W.reads.avoid p))
  | "should_drop_bsr_low", [.ad x _, .some (.post p), .none] | "should_drop_handle", [.ad x _, .some (.post p), .none]
  | "should_drop_keyword", [.ad x _, .some (.post p), .none] => pure (.bool (W.reads.refuses f x p))
  | f, vs => do let r ← ask W f vs; pure r.1

def binary (op : String) (a b : Val X) : M X (Val X) :=
  match op, a, b with
  | "+", .int a, .int b => pure (.int (a + b))
  | "-", .int a, .int b => if b ≤ a then pure (.int (a - b)) else panic
  | "!=", .int a, .int b => pure (.bool (a != b))
  | "==", .int a, .int b => pure (.bool (a == b))
  | ">=", .int a, .int b => pure (.bool (decide (b ≤ a)))
  | ">", .int a, .int b => pure (.bool (decide (b < a)))
  | "<", .int a, .int b => pure (.bool (decide (a < b)))
  | _, _, _ => stuck

def castTo (ty : String) (v : Val X) : M X (Val X) :=
  match ty, v with
  | "u64", .int n | "usize", .int n => pure (.int n)
  | "i32", .int n => pure (.int (i32 n))
  | _, _ => stuck

/-- `a..b` and `a..=b` on `usize` -/
def upTo (a b : Int) : Val X := .list ((List.range' a.toNat (b.toNat - a.toNat)).map fun (n : Nat) => .int n)

def fnBody : Rs → Rs | .fn _ _ _ (.blk ss) => ss | _ => .nil
def fnParams : Rs → List String
  | .fn _ ps _ _ => go ps
  | _ => []
where go : Rs → List String
  | .cons (.param (.var x) _) r => x :: go r
  | _ => []

/-! ## Expressions -/

/-- `return v` and `continue`. Neither can leave a closure. -/
def leave (v : Val X) : M X (Val X) := fun s => if s.outer = 0 then .ret v s else .stuck
def goOn : M X (Val X) := fun s => if s.outer = 0 then .cont s else .stuck

/-- `&mut x` -/
def refOf : Rs → Option String | .addrMut (.var x) => some x | _ => none
def varOf : Rs → Option String | .var x => some x | _ => none
/-- `(i, x) in v.iter_mut().enumerate()` -/
def mutOf : Rs → Rs → Option (String × String × String)
  | .tup (.cons (.var i) (.cons (.var x) .nil)), .mcall (.mcall (.var v) m _ .nil) e _ .nil => if m = "iter_mut" ∧ e = "enumerate" then some (v, i, x) else none
  | _, _ => none

/-- `f(a, r…)`. `g` is `r` as a function, and `to` is set if `a` is `&mut to`. -/
def callWith (W : World X) (f : String) (to : Option String) (a : M X (Val X)) (r : M X (List (Val X))) (g : Option (Fun X)) : M X (Val X) :=
  if f = "while" then whileLoop (inBlock do if ← truth (← a) then do let _ ← r; pure true else pure false) W.rounds
  else if f = "..=" then do match ← a, ← r with | .int a, [.int b] => pure (upTo a (b + 1)) | _, _ => stuck
  -- `Bridge.Filters2` runs the text of `partition`.
  else if f = "FilterResult::partition" then do
    match ← a, g with
    | .list l, .some g => do let r ← split g l; pure (.struct "FilterResult" [("kept", .list r.1), ("removed", .list r.2)])
    | _, _ => stuck
  else match to with
    | .some x => do let v ← get x; let vs ← r; let a ← ask W f (v :: vs); set x a.2; pure a.1
    | .none => do let v ← a; let vs ← r; function W f (v :: vs)

/-- `v.m(vs)`. `g` is the argument as a function, and `x` is set if `v` is a variable. -/
def methodWith (R : Reads X) (m : String) (x : Option String) (v : M X (Val X)) (vs : M X (List (Val X))) (g : Option (Fun X)) : M X (Val X) :=
  if takesFn m then do
    let v ← v
    match g with
    | .some f => higher m v f
    | .none => stuck
  else if changes m then match x with
    | .some x => do let vs ← vs; let v ← get x; let a ← change m v vs; set x a.1; pure a.2
    | .none => do let v ← v; let vs ← vs; method R m v vs
  else do let v ← v; let vs ← vs; method R m v vs

def forWith (R : Reads X) (p : Rs) (to : Option (String × String × String)) (it body : M X (Val X)) : M X (Val X) := match to with
  | .some (v, i, x) => do
    match ← get v with
    | .list l => do let l ← loopMut i x (do let _ ← body; pure ()) 0 l; set v (.list l); pure .unit
    | _ => stuck
  | .none => do
    match ← it with
    | .list l => do loop (fun v => do bindTo R p v; let _ ← body; pure ()) l; pure .unit
    | _ => stuck

mutual
/-- `if let` is an `if` whose condition binds variables. They live in the first branch only: `else` sees those from before, as in Rust. -/
def eval (W : World X) : Rs → M X (Val X)
  | .int n _ => pure (.int n)
  | .bool b => pure (.bool b)
  | .tup .nil => pure .unit
  | .tup es => do let vs ← args W es; pure (.tup vs)
  | .var x => get x
  | .path p => pure (if p = "None" then .none else if p = "u64::MAX" then .int 18446744073709551615 else .tag p)
  | .addr e | .deref e => eval W e
  | .field e f => do let v ← eval W e; field f v
  | .not e => do let b ← truth (← eval W e); pure (.bool !b)
  | .and a b => do if ← truth (← eval W a) then eval W b else pure (.bool false)
  | .or a b => do if ← truth (← eval W a) then pure (.bool true) else eval W b
  | .bin op a b => do let v ← eval W a; let w ← eval W b; binary op v w
  | .cast e (.ty t .nil) => do let v ← eval W e; castTo t v
  | .tryE e => do
    match ← eval W e with
    | .some v => pure v
    | .none => leave .none
    | _ => stuck
  | .arr es => do let vs ← args W es; pure (.list vs)
  | .index a i => do let v ← eval W a; let i ← eval W i; index v i
  | .range a .nil => do let v ← eval W a; pure (.app ".." [v])
  | .range a b => do match ← eval W a, ← eval W b with | .int a, .int b => pure (upTo a b) | _, _ => stuck
  | .struct n fs .nil => do let fs ← inits W fs; pure (.struct n fs)
  | .call (.path p) as => do
    match p, ← args W as with
    | "Some", [v] => pure (.some v)
    | _, _ => stuck
  | .call (.var f) .nil => function W f []
  | .call (.var f) (.cons a r) => callWith W f (refOf a) (eval W a) (args W r) (fn W r)
  | .mcall r m _ as => methodWith W.reads m (varOf r) (eval W r) (args W as) (fn W as)
  | .letS p _ e .nil => do let v ← eval W e; bindTo W.reads p v; pure .unit
  | .semi e => do let _ ← eval W e; pure .unit
  | .blk ss => inBlock (seq W ss)
  | .letc p e => do
    let v ← eval W e
    match bindPat W.reads p v with
    | .some (.some b) => do push b; pure (.bool true)
    | .some .none => pure (.bool false)
    | .none => stuck
  | .ite c t f => do
    match ← inBlock (do if ← truth (← eval W c) then do let v ← eval W t; pure (Option.some v) else pure Option.none) with
    | Option.some v => pure v
    | Option.none => eval W f
  | .mtch e as => do let v ← eval W e; arms W as v
  | .opAssign op (.var x) e => do let w ← eval W e; let v ← get x; let v ← binary op v w; set x v; pure .unit
  | .assign (.field (.var x) f) e => do
    let w ← eval W e
    match f, ← get x, w with
    | "position", .item i, .int n => do set x (.item { i with position := n }); pure .unit
    | _, _, _ => stuck
  | .cont => goOn
  | .ret e => do let v ← eval W e; leave v
  | .forE p it body => forWith W.reads p (mutOf p it) (eval W it) (eval W body)
  | _ => stuck

def seq (W : World X) : Rs → M X (Val X)
  | .nil => pure .unit
  | .cons e .nil => eval W e
  | .cons e r => do let _ ← eval W e; seq W r
  | _ => stuck

def args (W : World X) : Rs → M X (List (Val X))
  | .nil => pure []
  | .cons e r => do let v ← eval W e; let vs ← args W r; pure (v :: vs)
  | _ => stuck

def inits (W : World X) : Rs → M X (List (String × Val X))
  | .nil => pure []
  | .cons (.init f e) r => do let v ← eval W e; let vs ← inits W r; pure ((f, v) :: vs)
  | _ => stuck

/-- The arms of a `match`. None has a guard. -/
def arms (W : World X) : Rs → Val X → M X (Val X)
  | .cons (.arm p .nil b) r, v => match bindPat W.reads p v with
    | .some (.some e) => inBlock do push e; eval W b
    | .some .none => arms W r v
    | .none => stuck
  | _, _ => stuck

/-- One argument that is a function: a closure, or the name of a function of the file. -/
def fn (W : World X) : Rs → Option (Fun X)
  | .cons (.clos ps b) .nil => .some (closure W.reads ps (eval W b))
  | .cons (.var g) .nil => .some fun vs => do let a ← ask W g vs; pure a.1
  | _ => .none
end

/-! ## Calls -/

/-- Run a function on the values of its arguments. -/
def call (W : World X) (f : Rs) (vs : List (Val X)) : Ans X :=
  let ps := fnParams f
  if ps.length ≠ vs.length then .stuck else match seq W (fnBody f) { env := ps.zip vs } with
  | .ok v s | .ret v s => .ok v ((ps.head?.bind (lookup · (s.env.drop (s.env.length - ps.length)))).getD .unit)
  | .cont _ | .stuck => .stuck
  | .panic => .panic
  | .tired => .tired

/-- The texts of the file, by name. -/
abbrev Texts := String → Option Rs

/-- The functions that `ad_adjacent_served_filter.rs` calls to read and change the feed. -/
def file : Texts
  | "is_ad" => some Src.isAd
  | "as_ad" => some Src.asAd
  | "as_post" => some Src.asPost
  | "post_tweet_id" => some Src.postTweetId
  | "first_served_adjacency" => some Src.firstServedAdjacency
  | "is_eligible_neighbour" => some Src.isEligibleNeighbour
  | "is_ad_neighbour" => some Src.isAdNeighbour
  | "find_swap_in_candidate" => some Src.findSwapInCandidate
  | "insert_eligible_neighbour" => some Src.insertEligibleNeighbour
  | _ => none

/-- A world in which calls can be `n` deep. Three is enough here. -/
def linked (T : Texts) (R : Reads X) (rounds : Nat) : Nat → World X
  | 0 => { reads := R, rounds }
  | n+1 => { reads := R, rounds, own := fun f vs => match T f with
      | some text => call (linked T R rounds n) text vs
      | none => .stuck }

/-! ## A filter -/

def asItems : List (Val X) → Option (List (FeedItem X))
  | [] => some []
  | .item i :: r => (asItems r).map (i :: ·)
  | _ => none

/-- `FilterResult`, as the runner gets it: kept, removed. -/
def asResult : Val X → Option (List (FeedItem X) × List (FeedItem X))
  | .struct "FilterResult" [("kept", .list a), ("removed", .list b)] => do return (← asItems a, ← asItems b)
  | _ => none

inductive Ran (α : Type)
  | gives (a : α)
  | panics
  | tired
  | stuck
  deriving DecidableEq

def asRan : Ans X → Ran (List (FeedItem X) × List (FeedItem X))
  | .ok v _ => match asResult v with | some r => .gives r | none => .stuck
  | .panic => .panics
  | .tired => .tired
  | .stuck => .stuck

/-- **The text of `filter`** on a query and feed items, if a `while` may take `n` rounds. -/
def runFilter (T : Texts) (R : Reads X) (text : Rs) (n : Nat) (q : Query X) (cs : List (FeedItem X)) : Ran (List (FeedItem X) × List (FeedItem X)) :=
  asRan (call (linked T R n 3) text [.unit, .query q, .list (cs.map .item)])

/-- **The text of `enable`.** -/
def runEnable (R : Reads X) (text : Rs) (q : Query X) : Ran Bool :=
  match call { reads := R, rounds := 0 } text [.unit, .query q] with
  | .ok (.bool b) _ => .gives b
  | .panic => .panics
  | .tired => .tired
  | _ => .stuck

end OuterFilter
