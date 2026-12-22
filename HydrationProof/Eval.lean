import HydrationProof.Syntax

/-!
# A small evaluator for the async Rust of `candidate-pipeline`

`eval` runs the trees of `Syntax.lean`. It is generic in the query type `Q` and the candidate type `C`,
which stay opaque, as they are in the Rust.

**State.** A `let mut` variable or a `mut` parameter is a numbered cell. Other variables are values. A
`&mut` is the number of a cell, or of a cell and a position in the list it holds. A function starts with
fresh cells. A `&mut` argument is copied in and copied back when the function returns. Rust gives the
borrower exclusive access, so nobody can see the difference. `log` records effects outside the program,
such as cache traffic. Shared references, `Box`, `Arc` and `Cow` are transparent.

**Async.** A call of an async function gives a future that holds its outcome: a value, or a panic. `await`
yields the value or panics. Nothing here models time, so a program that never finishes has no meaning.
What runs at the same time is not decided by the evaluator either:

* `join_all` gives the outcomes in the order of its input, as the `futures` crate documents.
* `JoinSet::join_next` gives a task that `Sched.pick` chooses. `Sched.cancelled` says which tasks the
  runtime cancels. The theorems hold for every choice of both.
* Everything a component computes is a parameter of the theorems, so it may depend on anything.

**Dynamic types.** `Box<dyn Any>` keeps the declared type of the expression that was boxed. `downcast::<T>`
succeeds if that type is `T`.

**No answer.** `stuck` means that the evaluator gives no meaning. A theorem that states a result rules it
out. `usize` arithmetic panics when it leaves `0..2^64`. Logging, tracing and statistics do nothing.

This is a definition. `checks/Hydration.py` compares it with rustc on samples. It is not proved.
-/
namespace HydrationProof
open Bridge (Rs)

inductive Val (Q C : Type)
  | unit
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | none
  | some (v : Val Q C)
  /-- `Ok(v)` -/
  | good (v : Val Q C)
  /-- `Err(v)` -/
  | bad (v : Val Q C)
  /-- A `Vec`, a slice or an iterator. -/
  | list (vs : List (Val Q C))
  | tup (vs : List (Val Q C))
  | qry (q : Q)
  | cand (c : C)
  /-- `&mut` to a cell, or to one element of the list in a cell. -/
  | ref (cell : Nat) (elem : Option Nat)
  /-- A pipeline component, known only by its kind and its number. -/
  | obj (kind : String) (i : Nat)
  | ctor (name : String) (vs : List (Val Q C))
  /-- `Box<dyn Any>` around a value of the given type. -/
  | box (ty : Rs) (v : Val Q C)
  /-- A future that finishes with `v`. -/
  | fut (v : Val Q C)
  /-- A future that panics. -/
  | futPanic

variable {Q C : Type}

structure St (Q C : Type) where
  cells : List (Val Q C) := []
  log : List (String × List (Val Q C)) := []

inductive Slot (Q C : Type)
  | val (v : Val Q C)
  | cell (a : Nat)

abbrev Env (Q C : Type) := List (String × Slot Q C)

inductive Res (Q C α : Type)
  | ok (a : α) (s : St Q C)
  | ret (v : Val Q C) (s : St Q C)
  | brk (s : St Q C)
  | cont (s : St Q C)
  | panic
  | stuck (why : String)

def Res.bind {α β} : Res Q C α → (α → St Q C → Res Q C β) → Res Q C β
  | .ok a s, f => f a s
  | .ret v s, _ => .ret v s
  | .brk s, _ => .brk s
  | .cont s, _ => .cont s
  | .panic, _ => .panic
  | .stuck w, _ => .stuck w

/-- `return` and `?` in a closure leave the closure only. -/
def Res.unret : Res Q C (Val Q C) → Res Q C (Val Q C)
  | .ret v s => .ok v s
  | .brk _ | .cont _ => .stuck "loop control in closure"
  | r => r

def need {α} (o : Option α) (s : St Q C) (w : String) : Res Q C α :=
  match o with | some a => .ok a s | none => .stuck w

def orPanic {α} (o : Option α) (s : St Q C) : Res Q C α :=
  match o with | some a => .ok a s | none => .panic

/-! ## Cells -/

def look (x : String) : Env Q C → Option (Slot Q C)
  | [] => none
  | (y, v) :: t => if y = x then some v else look x t

abbrev Ptr := Nat × Option Nat

def load (p : Ptr) (s : St Q C) : Option (Val Q C) :=
  match p.2 with
  | none => s.cells[p.1]?
  | some i => match s.cells[p.1]? with
    | some (.list vs) => vs[i]?
    | _ => none

def store (p : Ptr) (v : Val Q C) (s : St Q C) : Option (St Q C) :=
  match p.2 with
  | none => if p.1 < s.cells.length then some { s with cells := s.cells.set p.1 v } else none
  | some i => match s.cells[p.1]? with
    | some (.list vs) => if i < vs.length then
        some { s with cells := s.cells.set p.1 (.list (vs.set i v)) } else none
    | _ => none

/-- Auto-dereference. -/
def rd (s : St Q C) : Val Q C → Option (Val Q C)
  | .ref a i => load (a, i) s
  | v => some v

/-! ## Patterns -/

/-- Each variable of a pattern, whether it is `mut`, and its value. `none`: undefined. `some none`: no match. -/
abbrev Match (Q C : Type) := Option (Option (List (String × Bool × Val Q C)))

def Match.seq (a b : Match Q C) : Match Q C :=
  match a, b with
  | some (some x), some (some y) => some (some (x ++ y))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

mutual
def bindPat : Rs → Val Q C → Match Q C
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, false, v)])
  | .bindMut x, v => some (some [(x, true, v)])
  | .tup ps, .tup vs => bindPats ps vs
  | .path p, v => if p = "None" then match v with
      | .none => some (some [])
      | .some _ => some none
      | _ => none
    else none
  | .call (.path p) ps, v => match v with
    | .none => if p = "Some" then some none else none
    | .some u => if p = "Some" then bindPats ps [u] else none
    | .good u => if p = "Ok" then bindPats ps [u] else if p = "Err" then some none else none
    | .bad u => if p = "Err" then bindPats ps [u] else if p = "Ok" then some none else none
    | _ => none
  | _, _ => none
def bindPats : Rs → List (Val Q C) → Match Q C
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
end

/-- Declare the variables of a pattern. -/
def enter : List (String × Bool × Val Q C) → Env Q C → St Q C → Env Q C × St Q C
  | [], ρ, s => (ρ, s)
  | (x, false, v) :: t, ρ, s => enter t ((x, .val v) :: ρ) s
  | (x, true, v) :: t, ρ, s =>
    enter t ((x, .cell s.cells.length) :: ρ) { s with cells := s.cells ++ [v] }

/-! ## Context -/

inductive Arg (Q C : Type)
  | val (v : Val Q C)
  | fn (f : List (Val Q C) → St Q C → Res Q C (Val Q C))

abbrev Fun (Q C : Type) := List (Val Q C) → St Q C → Res Q C (Val Q C)

/-- What the runtime and the library may choose. -/
structure Sched (Q C : Type) where
  /-- Which of the tasks still in a `JoinSet` finishes next. Taken modulo their number. -/
  pick : List (Nat × Val Q C) → Nat := fun _ => 0
  /-- Whether the runtime cancels the task that was spawned as number `k`. -/
  cancelled : Nat → Bool := fun _ => false
  /-- `sort_unstable_by_key` on pairs of a key and an element. -/
  unstable : List (Nat × Val Q C) → List (Nat × Val Q C) := fun l => l.mergeSort fun a b => a.1 ≤ b.1

/-- The documented contract of `sort_unstable_by_key`. -/
structure SortsByKey (f : List (Nat × Val Q C) → List (Nat × Val Q C)) : Prop where
  perm : ∀ l, (f l).Perm l
  sorted : ∀ l, (f l).Pairwise fun a b => a.1 ≤ b.1

/-- What a program is linked against. -/
structure Ctx (Q C : Type) where
  /-- Methods of components, by kind and name. The first argument is the number of the component. -/
  meth : String → String → Option (Nat → Fun Q C) := fun _ _ => none
  /-- The free function `checked_len`. -/
  checkedLen : Option (Fun Q C) := none
  /-- The declared return type of each async method that is boxed. -/
  ret : String → Rs := fun _ => .nil
  sched : Sched Q C := {}
  /-- Rounds of a `while` loop. A loop that needs more is stuck. -/
  fuel : Nat := 0

/-! ## Loops and closures -/

def forLoop (f : Val Q C → St Q C → Res Q C (Val Q C)) : List (Val Q C) → St Q C → Res Q C (Val Q C)
  | [], s => .ok .unit s
  | v :: vs, s => match f v s with
    | .ok _ s | .cont s => forLoop f vs s
    | .brk s => .ok .unit s
    | .ret v s => .ret v s
    | .panic => .panic
    | .stuck w => .stuck w

/-- One round gives `false` when the condition fails. -/
def whileLoop (f : St Q C → Res Q C Bool) : Nat → St Q C → Res Q C (Val Q C)
  | 0, _ => .stuck "rounds"
  | n+1, s => match f s with
    | .ok true s | .cont s => whileLoop f n s
    | .ok false s | .brk s => .ok .unit s
    | .ret v s => .ret v s
    | .panic => .panic
    | .stuck w => .stuck w

def mapF (f : Fun Q C) : List (Val Q C) → St Q C → Res Q C (List (Val Q C))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun u s => (mapF f vs s).bind fun us s => .ok (u :: us) s

def asBool (v : Val Q C) (s : St Q C) : Res Q C Bool :=
  match v with | .bool b => .ok b s | _ => .stuck "bool"

def filterF (f : Fun Q C) : List (Val Q C) → St Q C → Res Q C (List (Val Q C))
  | [], s => .ok [] s
  | v :: vs, s => (f [v] s).bind fun b s => (asBool b s).bind fun b s =>
      (filterF f vs s).bind fun us s => .ok (if b then v :: us else us) s

/-- `Iterator::flatten`, where an item is a list, an `Option` or a `Result`. -/
def flat : List (Val Q C) → Option (List (Val Q C))
  | [] => some []
  | .none :: t | .bad _ :: t => flat t
  | .some v :: t | .good v :: t => (flat t).map (v :: ·)
  | .list vs :: t => (flat t).map (vs ++ ·)
  | _ => none

def usize (n : Nat) (s : St Q C) : Res Q C (Val Q C) := if n < 2 ^ 64 then .ok (.nat n) s else .panic

def sumF : List (Val Q C) → St Q C → Res Q C (Val Q C)
  | [], s => .ok (.nat 0) s
  | .nat n :: t, s => (sumF t s).bind fun v s => match v with
    | .nat m => usize (n + m) s
    | _ => .stuck "sum"
  | _, _ => .stuck "sum"

def isEmptyV : Val Q C → Option Bool
  | .list vs => some vs.isEmpty
  | _ => none

/-! ## Library -/

/-- A value without content: statistics, spans, labels and contexts. -/
abbrev inert : Val Q C := .ctor "inert" []

/-- Library functions that give such a value or do nothing. -/
def inertFns : List String :=
  ["ComponentStats::begin", "StageStats::begin", "type_name_of_val", "current_deadline", "Span::current",
   "pipeline_summary::fork", "stat_cache", "warn!", "error!"]

/-- Methods of such a value that give another one. -/
def inertMeths : List String :=
  ["finish", "finish_failed", "finish_with_size", "finish_with_results", "finish_with_errors", "finish_source",
   "record_components", "record", "merge", "clone"]

def binop (op : String) (a b : Val Q C) (s : St Q C) : Res Q C (Val Q C) :=
  match a, b with
  | .nat x, .nat y =>
    if op = "==" then .ok (.bool (x == y)) s
    else if op = "!=" then .ok (.bool (x != y)) s
    else if op = "+" then usize (x + y) s
    else if op = "-" then if y ≤ x then .ok (.nat (x - y)) s else .panic
    else .stuck op
  | _, _ => .stuck op

/-- `Trait::method(self, ..)`, which is `self.method(..)`. -/
def ufcs (g : String) : Option String :=
  if g = "TwoPhaseHydrator::apply" then some "apply"
  else if g = "TwoPhaseHydrator::name" ∨ g = "CachedHydrator::name" then some "name"
  else if g = "CachedHydrator::update" then some "update"
  else none

def vals : List (Arg Q C) → Option (List (Val Q C))
  | [] => some []
  | .val v :: t => (vals t).map (v :: ·)
  | _ => none

/-- Functions of the libraries. -/
def lib (g : String) (as : List (Val Q C)) (s : St Q C) : Res Q C (Val Q C) :=
  if inertFns.contains g then .ok inert s
  else if g = "format!" then .ok (.str "message") s
  else if g = "Vec::new" ∨ g = "Vec::with_capacity" then .ok (.list []) s
  else if g = "Arc::new" ∨ g = "Arc::clone" ∨ g = "Arc::unwrap_or_clone" ∨ g = "Cow::Borrowed" ∨ g = "Cow::Owned" then
    match as with | [v] => .ok v s | _ => .stuck g
  else if g = "join_all" then match as with | [.list vs] => .ok (.ctor "join_all" vs) s | _ => .stuck g
  else if g = "JoinSet::new" then .ok (.ctor "JoinSet" []) s
  -- names a future for the statistics and returns it
  else if g = "xai_stats_receiver::with_scoped_metric_labels" then match as with | [_, v] => .ok v s | _ => .stuck g
  else if g = "panic::resume_unwind" then .panic
  else .stuck g

/-- The values of futures that all finish. `none`: one of them panics. -/
def outcomes : List (Val Q C) → Option (Option (List (Val Q C)))
  | [] => some (some [])
  | .fut v :: t => (outcomes t).map (·.map (v :: ·))
  | .futPanic :: t => (outcomes t).map fun _ => none
  | _ => none

/-- Methods that read their receiver. -/
def libMeth (m : String) (v : Val Q C) (as : List (Arg Q C)) (s : St Q C) : Res Q C (Val Q C) :=
  if m = "await" then match v with
    | .fut v => .ok v s
    | .futPanic => .panic
    | .ctor "join_all" vs => (need (outcomes vs) s m).bind fun o s => (orPanic o s).bind fun us s => .ok (.list us) s
    | _ => .stuck m
  else if m = "iter" ∨ m = "into_iter" ∨ m = "collect" ∨ m = "clone" ∨ m = "to_vec" ∨ m = "to_string" then .ok v s
  else if m = "len" then match v with | .list vs => .ok (.nat vs.length) s | _ => .stuck m
  else if m = "is_empty" then (need (isEmptyV v) s m).bind fun b s => .ok (.bool b) s
  else if m = "is_ok" then match v with
    | .good _ => .ok (.bool true) s | .bad _ => .ok (.bool false) s | _ => .stuck m
  else if m = "enumerate" then match v with
    | .list vs => .ok (.list (vs.zipIdx.map fun p => .tup [.nat p.2, p.1])) s | _ => .stuck m
  else if m = "zip" then match v, as with
    | .list vs, [.val (.list us)] => .ok (.list (List.zipWith (fun a b => .tup [a, b]) vs us)) s | _, _ => .stuck m
  else if m = "map" then match v, as with
    | .list vs, [.fn f] => (mapF f vs s).bind fun us s => .ok (.list us) s | _, _ => .stuck m
  else if m = "filter" then match v, as with
    | .list vs, [.fn f] => (filterF f vs s).bind fun us s => .ok (.list us) s | _, _ => .stuck m
  else if m = "flatten" then match v with
    | .list vs => (need (flat vs) s m).bind fun us s => .ok (.list us) s | _ => .stuck m
  else if m = "sum" then match v with | .list vs => sumF vs s | _ => .stuck m
  -- of an `Option<Vec<_>>`, the only use in the texts read here
  else if m = "unwrap_or_default" then match v with
    | .some v => .ok v s | .none => .ok (.list []) s | _ => .stuck m
  else if m = "unwrap_or_else" then match v, as with
    | .some v, _ => .ok v s | .none, [.fn f] => f [] s | _, _ => .stuck m
  else if m = "is_panic" then match v with | .ctor "JoinError" [b] => .ok b s | _ => .stuck m
  else if m = "into_panic" then match v with | .ctor "JoinError" [_] => .ok inert s | _ => .stuck m
  -- `CallContext::scope` and `Instrument::instrument` wrap a future and return it
  else if m = "scope" then match v, as with | .ctor "CallContext" _, [.val f] => .ok f s | _, _ => .stuck m
  else if m = "instrument" then match v with | .fut _ | .futPanic => .ok v s | _ => .stuck m
  -- `SummaryFork::capture` runs the future and adds a trace
  else if m = "capture" then match v, as with
    | .ctor "inert" [], [.val (.fut u)] => .ok (.fut (.tup [u, inert])) s
    | .ctor "inert" [], [.val .futPanic] => .ok .futPanic s
    | _, _ => .stuck m
  else if inertMeths.contains m then match v with | .ctor "inert" [] => .ok inert s | _ => .stuck m
  else .stuck m

def isMut (m : String) : Bool :=
  (["push", "extend", "reserve", "resize_with", "next", "spawn", "join_next", "sort_unstable_by_key"] : List String).contains m

/-- Number the tasks as they are spawned. -/
def tasksOf : List (Val Q C) → Option (List (Nat × Val Q C))
  | [] => some []
  | .tup [.nat k, v] :: t => (tasksOf t).map ((k, v) :: ·)
  | _ => none

def ofTasks (ts : List (Nat × Val Q C)) : List (Val Q C) := ts.map fun p => .tup [.nat p.1, p.2]

/-- What `join_next` reports for a task. -/
def joined (S : Sched Q C) (t : Nat × Val Q C) : Option (Val Q C) :=
  if S.cancelled t.1 then some (.bad (.ctor "JoinError" [.bool false])) else match t.2 with
    | .fut v => some (.good v)
    | .futPanic => some (.bad (.ctor "JoinError" [.bool true]))
    | _ => none

/-- Methods that change their receiver. They give its new value and their result. -/
def mutMeth (S : Sched Q C) (m : String) (v : Val Q C) (as : List (Arg Q C)) (s : St Q C) :
    Res Q C (Val Q C × Val Q C) :=
  if m = "push" then match v, as with
    | .list vs, [.val u] => .ok (.list (vs ++ [u]), .unit) s | _, _ => .stuck m
  else if m = "extend" then match v, as with
    | .list vs, [.val (.list us)] => .ok (.list (vs ++ us), .unit) s | _, _ => .stuck m
  else if m = "reserve" then match v, as with
    | .list vs, [.val (.nat _)] => .ok (.list vs, .unit) s | _, _ => .stuck m
  else if m = "resize_with" then match v, as with
    | .list vs, [.val (.nat n), .fn f] => (f [] s).bind fun u s =>
      .ok (.list (vs.take n ++ List.replicate (n - vs.length) u), .unit) s
    | _, _ => .stuck m
  else if m = "next" then match v with
    | .list [] => .ok (.list [], .none) s | .list (u :: us) => .ok (.list us, .some u) s | _ => .stuck m
  else if m = "spawn" then match v, as with
    | .ctor "JoinSet" ts, [.val f] => .ok (.ctor "JoinSet" (ts ++ [.tup [.nat ts.length, f]]), .unit) s | _, _ => .stuck m
  else if m = "join_next" then match v with
    | .ctor "JoinSet" vs => match tasksOf vs with
      | some [] => .ok (v, .fut .none) s
      | some (t :: ts) =>
        let i := S.pick (t :: ts) % (t :: ts).length
        (need ((t :: ts)[i]?.bind (joined S)) s m).bind fun r s =>
          .ok (.ctor "JoinSet" (ofTasks ((t :: ts).eraseIdx i)), .fut (.some r)) s
      | none => .stuck m
    | _ => .stuck m
  else if m = "sort_unstable_by_key" then match v, as with
    | .list vs, [.fn f] => (mapF f vs s).bind fun ks s => (need (keys ks) s m).bind fun ks s =>
      .ok (.list ((S.unstable (List.zip ks vs)).map (·.2)), .unit) s
    | _, _ => .stuck m
  else .stuck m
where
  keys : List (Val Q C) → Option (List Nat)
    | [] => some []
    | .nat n :: t => (keys t).map (n :: ·)
    | _ => none

/-- The declared type of an expression that is boxed: an awaited method call, or `()`. -/
def typeOf (G : Ctx Q C) : Rs → Option Rs
  | .mcall (.mcall _ m _ _) a _ _ => if a = "await" then some (G.ret m) else none
  | .tup .nil => some (.tup .nil)
  | _ => none

def field (v : Val Q C) (f : String) : Option (Val Q C) :=
  match v with
  | .ctor _ [v] => if f = "0" then some v else none
  | .tup (v :: _) => if f = "0" then some v else none
  | _ => none

/-! ## Evaluation -/

/-- The cell or element that an expression denotes. -/
def place (ρ : Env Q C) (s : St Q C) : Rs → Option Ptr
  | .var x => match look x ρ with
    | some (.cell a) => match s.cells[a]? with
      | some (.ref a i) => some (a, i)
      | some _ => some (a, none)
      | none => none
    | some (.val (.ref a i)) => some (a, i)
    | _ => none
  | .deref a => place ρ s a
  | _ => none

mutual
def eval (G : Ctx Q C) : Rs → Env Q C → St Q C → Res Q C (Val Q C)
  | .int n _, _, s => .ok (.nat n) s
  | .str t, _, s => .ok (.str t) s
  | .bool b, _, s => .ok (.bool b) s
  | .var x, ρ, s => match look x ρ with
    | some (.val v) => .ok v s
    | some (.cell a) => need s.cells[a]? s x
    | none => .stuck x
  | .path p, _, s => .ok (if p = "None" then .none else .ctor p []) s
  | .bin op a b, ρ, s => (eval G a ρ s).bind fun x s => (eval G b ρ s).bind fun y s => match rd s x, rd s y with
    | some x, some y => binop op x y s
    | _, _ => .stuck op
  | .not a, ρ, s => (eval G a ρ s).bind fun x s => (asBool x s).bind fun b s => .ok (.bool !b) s
  | .addr a, ρ, s => eval G a ρ s
  | .addrMut a, ρ, s => (need (place ρ s a) s "&mut").bind fun p s => .ok (.ref p.1 p.2) s
  | .deref a, ρ, s => (eval G a ρ s).bind fun v s => need (rd s v) s "*"
  | .field a f, ρ, s => (eval G a ρ s).bind fun v s => need ((rd s v).bind (field · f)) s f
  | .index a i, ρ, s => (eval G a ρ s).bind fun v s => (eval G i ρ s).bind fun j s => match rd s v, rd s j with
    | some (.list vs), some (.nat n) => orPanic vs[n]? s
    | _, _ => .stuck "index"
  | .call (.path p) as, ρ, s => (args G as ρ s).bind fun as s => (need (vals as) s p).bind fun vs s => match vs with
    | [v] => .ok (if p = "Some" then .some v else if p = "Ok" then .good v else if p = "Err" then .bad v
        else if p = "Cow::Borrowed" ∨ p = "Cow::Owned" then v else .ctor p [v]) s
    | _ => .stuck p
  | .call (.var g) as, ρ, s =>
    if g = "async" then match as with
      -- the body runs at once, and a panic waits for the `await`
      | .cons (.clos .nil b) .nil => match eval G b ρ s with
        | .ok v s | .ret v s => .ok (.fut v) s
        | .panic => .ok .futPanic s
        | .stuck w => .stuck w
        | _ => .stuck "loop control in async"
      | _ => .stuck g
    else if g = "Box::new" then match as with
      | .cons a .nil => (need (typeOf G a) s g).bind fun t s => (eval G a ρ s).bind fun v s => .ok (.box t v) s
      | _ => .stuck g
    else (args G as ρ s).bind fun as s => (need (vals as) s g).bind fun vs s =>
      if (ufcs g).isSome then match ufcs g, vs with
        | some m, .obj k i :: vs => match G.meth k m with
          | some f => f i vs s
          | none => .stuck g
        | _, _ => .stuck g
      else if g = "checked_len" then match G.checkedLen with
        | some f => f vs s
        | none => .stuck g
      else lib g vs s
  | .mcall r m ts as, ρ, s =>
    if m = "downcast" then (eval G r ρ s).bind fun v s => match v, ts with
      | .box t v, .cons u .nil => .ok (if t = u then .good v else .bad (.box t v)) s
      | _, _ => .stuck m
    else if m = "iter_mut" then (eval G r ρ s).bind fun v s => match v, rd s v with
      | .ref a none, some (.list vs) => .ok (.list ((List.range vs.length).map fun i => .ref a (some i))) s
      | _, _ => .stuck m
    else if isMut m then (need (place ρ s r) s m).bind fun p s => (args G as ρ s).bind fun as s =>
      (need (load p s) s m).bind fun v s => (mutMeth G.sched m v as s).bind fun r s =>
        (need (store p r.1 s) s m).bind fun s' _ => .ok r.2 s'
    else (eval G r ρ s).bind fun v s => (args G as ρ s).bind fun as s => match v with
      | .obj k i => match G.meth k m with
        | some f => (need (vals as) s m).bind fun vs s => f i vs s
        | none => .stuck m
      | v => (need (rd s v) s m).bind fun v s => libMeth m v as s
  | .ite (.letc p e) t f, ρ, s => (eval G e ρ s).bind fun v s => match bindPat p v with
    | some (some bs) => eval G t (enter bs ρ s).1 (enter bs ρ s).2
    | some none => eval G f ρ s
    | none => .stuck "if let"
  | .ite (.and (.letc p e) (.letc p' e')) t f, ρ, s => (eval G e ρ s).bind fun v s => match bindPat p v with
    | some (some bs) => (eval G e' (enter bs ρ s).1 (enter bs ρ s).2).bind fun v' s' => match bindPat p' v' with
      | some (some bs') => eval G t (enter bs' (enter bs ρ s).1 s').1 (enter bs' (enter bs ρ s).1 s').2
      | some none => eval G f ρ s'
      | none => .stuck "if let"
    | some none => eval G f ρ s
    | none => .stuck "if let"
  | .ite c t f, ρ, s => (eval G c ρ s).bind fun x s => (asBool x s).bind fun b s =>
      if b then eval G t ρ s else eval G f ρ s
  | .mtch e as, ρ, s => (eval G e ρ s).bind fun v s => arms G as v ρ s
  | .blk ss, ρ, s => stmts G ss ρ s
  | .semi e, ρ, s => (eval G e ρ s).bind fun _ s => .ok .unit s
  | .forE (.path w) (.letc p e) b, ρ, s =>
    if w = "while" then whileLoop (fun s => (eval G e ρ s).bind fun v s => match bindPat p v with
      | some (some bs) => (eval G b (enter bs ρ s).1 (enter bs ρ s).2).bind fun _ s => .ok true s
      | some none => .ok false s
      | none => .stuck "while let") G.fuel s
    else .stuck "for"
  | .forE p it b, ρ, s => (eval G it ρ s).bind fun v s => match rd s v with
    | some (.list vs) => forLoop (fun v s => match bindPat p v with
        | some (some bs) => eval G b (enter bs ρ s).1 (enter bs ρ s).2
        | _ => .stuck "for") vs s
    | _ => .stuck "for"
  | .ret e, ρ, s => (eval G e ρ s).bind fun v s => .ret v s
  | .brk, _, s => .brk s
  | .cont, _, s => .cont s
  | .assign (.index a i) e, ρ, s => (eval G e ρ s).bind fun v s => (eval G i ρ s).bind fun j s =>
    match place ρ s a, j with
    | some (a, none), .nat n => match s.cells[a]? with
      | some (.list vs) => if n < vs.length then (need (store (a, some n) v s) s "=").bind fun s' _ => .ok .unit s'
        else .panic
      | _ => .stuck "="
    | _, _ => .stuck "="
  | .opAssign op a e, ρ, s => (eval G e ρ s).bind fun v s => (need (place ρ s a) s op).bind fun p s =>
    (need (load p s) s op).bind fun u s => (binop op u v s).bind fun w s =>
      (need (store p w s) s op).bind fun s' _ => .ok .unit s'
  | .struct n _ .nil, _, s => .ok (.ctor n []) s
  | .tup .nil, _, s => .ok .unit s
  | .tup es, ρ, s => (args G es ρ s).bind fun as s => (need (vals as) s "tuple").bind fun vs s => .ok (.tup vs) s
  | .arr es, ρ, s => (args G es ρ s).bind fun as s => (need (vals as) s "array").bind fun vs s => .ok (.list vs) s
  | .rep e n, ρ, s => (eval G e ρ s).bind fun v s => (eval G n ρ s).bind fun k s => match k with
    | .nat k => .ok (.list (List.replicate k v)) s
    | _ => .stuck "vec!"
  | _, _, _ => .stuck "syntax"

def args (G : Ctx Q C) : Rs → Env Q C → St Q C → Res Q C (List (Arg Q C))
  | .nil, _, s => .ok [] s
  | .cons (.clos ps b) t, ρ, s => (args G t ρ s).bind fun as s =>
    .ok (.fn (fun vs s => match bindPats ps vs with
      | some (some bs) => (eval G b (enter bs ρ s).1 (enter bs ρ s).2).unret
      | _ => .stuck "closure") :: as) s
  -- a function or a constructor passed by name
  | .cons (.var x) t, ρ, s => match look x ρ with
    | none => if x = "Vec::len" then (args G t ρ s).bind fun as s =>
        .ok (.fn (fun vs s => match vs with | [v] => libMeth "len" v [] s | _ => .stuck x) :: as) s else .stuck x
    | some _ => (eval G (.var x) ρ s).bind fun v s => (args G t ρ s).bind fun as s => .ok (.val v :: as) s
  | .cons (.path p) t, ρ, s =>
    if p = "Ok" then (args G t ρ s).bind fun as s =>
      .ok (.fn (fun vs s => match vs with | [v] => .ok (.good v) s | _ => .stuck p) :: as) s
    else (args G t ρ s).bind fun as s => .ok (.val (if p = "None" then .none else .ctor p []) :: as) s
  | .cons h t, ρ, s => (eval G h ρ s).bind fun v s => (args G t ρ s).bind fun as s => .ok (.val v :: as) s
  | _, _, _ => .stuck "arguments"

def arms (G : Ctx Q C) : Rs → Val Q C → Env Q C → St Q C → Res Q C (Val Q C)
  | .cons (.arm p .nil b) t, v, ρ, s => match bindPat p v with
    | some (some bs) => eval G b (enter bs ρ s).1 (enter bs ρ s).2
    | some none => arms G t v ρ s
    | none => .stuck "match"
  | .cons (.arm p g b) t, v, ρ, s => match bindPat p v with
    | some (some bs) => (eval G g (enter bs ρ s).1 (enter bs ρ s).2).bind fun x s' => (asBool x s').bind fun x s' =>
      if x then eval G b (enter bs ρ s).1 s' else arms G t v ρ s'
    | some none => arms G t v ρ s
    | none => .stuck "match"
  | _, _, _, _ => .stuck "match"

def stmts (G : Ctx Q C) : Rs → Env Q C → St Q C → Res Q C (Val Q C)
  | .nil, _, s => .ok .unit s
  | .cons (.letS p _ e els) t, ρ, s => (eval G e ρ s).bind fun v s => match bindPat p v with
    | some (some bs) => stmts G t (enter bs ρ s).1 (enter bs ρ s).2
    | some none => (eval G els ρ s).bind fun _ _ => .stuck "let else"
    | none => .stuck "let"
  | .cons h .nil, ρ, s => eval G h ρ s
  | .cons h t, ρ, s => (eval G h ρ s).bind fun _ s => stmts G t ρ s
  | _, _, _ => .stuck "statements"
end

/-! ## Calls -/

/-- Declare the parameters. A `&mut` argument is copied into a new cell, whose origin is returned. -/
def frame (s : St Q C) : Rs → List (Val Q C) → List (Val Q C) → Option (Env Q C × List (Val Q C) × List (Nat × Ptr))
  | .nil, [], cs => some ([], cs, [])
  | .cons (.param p _) ps, v :: vs, cs => match p, v with
    | .var x, .ref a i => (load (a, i) s).bind fun u =>
      (frame s ps vs (cs ++ [u])).map fun r => ((x, .val (.ref cs.length none)) :: r.1, r.2.1, (cs.length, (a, i)) :: r.2.2)
    | .var x, v => (frame s ps vs cs).map fun r => ((x, .val v) :: r.1, r.2.1, r.2.2)
    | .bindMut x, v => (frame s ps vs (cs ++ [v])).map fun r => ((x, .cell cs.length) :: r.1, r.2.1, r.2.2)
    | _, _ => none
  | _, _, _ => none

/-- Copy the `&mut` arguments back. -/
def copyBack (cells : List (Val Q C)) : List (Nat × Ptr) → St Q C → Option (St Q C)
  | [], s => some s
  | (j, p) :: t, s => cells[j]?.bind fun v => (store p v s).bind (copyBack cells t)

def isAsync : Rs → Bool
  | .ty n _ => n = "async"
  | _ => false

/-- The meaning of a function. -/
def callFn (G : Ctx Q C) (f : Rs) : Fun Q C := fun vs s => match f with
  | .fn _ ps rt body => match frame s ps vs [] with
    | none => .stuck "parameters"
    | some (ρ, cs, back) => match eval G body ρ { cells := cs, log := s.log } with
      | .ok v s' | .ret v s' => (need (copyBack s'.cells back { s with log := s'.log }) s "return").bind fun s _ =>
        .ok (if isAsync rt then .fut v else v) s
      | .panic => if isAsync rt then .ok .futPanic s else .panic
      | .stuck w => .stuck w
      | _ => .stuck "loop control"
  | _ => .stuck "not a function"

/-- The declared return type, without `async`. -/
def retOf : Rs → Rs
  | .fn _ _ (.ty n (.cons t .nil)) _ => if n = "async" then t else .nil
  | _ => .nil

hyd_eqns eval args arms stmts bindPat bindPats Match.seq enter look rd need orPanic asBool Res.bind Res.unret
  vals typeOf field frame copyBack isAsync retOf callFn isEmptyV forLoop
attribute [hyd] load store place libMeth lib isMut inertFns inertMeths binop ufcs mutMeth

end HydrationProof
