import StageProof.Syntax

/-!
What the parsed stage runner does, as a sequence of calls.

`eval` runs the straight-line Rust of `StageProof/Source.lean`: `let`, blocks, `if`, `for` over components,
`.await`, struct and tuple patterns, and a few library methods on vectors and iterators. Every other call leaves the
evaluator. It is recorded as an `Event` and answered by a parameter `G`, so a theorem that holds for every
`G` holds whatever the called code does.

* **Order.** Operands run left to right, a receiver before its arguments. The two methods that change their
  receiver read it after the arguments, as Rust's two-phase borrows do.
* **`async`.** Calling an `async fn` records nothing and gives a future. Only `.await` runs it. A future that
  nobody awaits therefore never runs. `isAsync` lists the methods, and the check compares it with upstream.
* **Four outcomes.** `ok`, `panic`, `never` (the call does not come back: it runs for ever, or the request was
  dropped while it waited) and `stuck`, which means that this file gives the program no meaning. The first
  three keep the calls that had been made.
* **History.** `G` sees all calls made so far. Two calls with equal arguments may get different answers, so
  services with state, clocks and random failures are all included.

Values are what the types of the source say, without addresses. `&x`, `*x` and `x.clone()` are `x`. The text
is assumed to have passed `rustc`, which excludes uses after a move and writes to borrowed data.
-/
namespace StageProof
open Bridge (Rs)

/-- The component traits whose methods the parsed functions call. -/
inductive Kind | filter | scorer | selector | effect | source
  deriving DecidableEq, Repr

/-- `Q` is the query, `C` a candidate and `K` a component. -/
inductive Val (Q C K : Type)
  | unit
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  /-- An enum variant without data, such as `PipelineStage::Filter`. -/
  | tag (s : String)
  | query (q : Q)
  /-- `Vec<C>` or `&[C]`. -/
  | cands (cs : List C)
  /-- `Vec<Result<C, String>>`. `none` is an `Err`. The message is dropped. -/
  | results (rs : List (Option C))
  /-- `Vec<Result<Vec<C>, String>>` or an iterator over it: what the sources gave. `none` is an `Err`. -/
  | fetched (rs : List (Option (List C)))
  /-- An iterator over `Vec<C>`. -/
  | batches (bs : List (List C))
  /-- `Option<Vec<C>>`. -/
  | batch (b : Option (List C))
  /-- An iterator over `usize`. -/
  | nats (ns : List Nat)
  | comp (kind : Kind) (k : K)
  /-- A slice, vector or iterator of components. -/
  | comps (kind : Kind) (ks : List K)
  | self
  | arc (v : Val Q C K)
  | list (vs : List (Val Q C K))
  | tup (vs : List (Val Q C K))
  | struct (name : String) (fields : List (String × Val Q C K))
  /-- A call of an `async` function that has not started. -/
  | fut (who : Val Q C K) (name : String) (args : List (Val Q C K))
  /-- `async move { body }` with the variables it took. -/
  | task (body : Rs) (env : List (String × Val Q C K))
  /-- Something that only telemetry reads, named after the call that made it. -/
  | handle (s : String)

/-- A call: receiver, name and arguments. A free function has the receiver `unit`. -/
structure Event (Q C K : Type) where
  who : Val Q C K
  name : String
  args : List (Val Q C K)

section
variable {Q C K α β : Type}

abbrev Trace (Q C K : Type) := List (Event Q C K)

/-- An outcome and the calls that were made to reach it. -/
inductive Out (Q C K α : Type)
  | ok (a : α) (t : Trace Q C K)
  | panic (t : Trace Q C K)
  | never (t : Trace Q C K)
  | stuck

/-- A computation. It receives the calls made before it. -/
def M (Q C K α : Type) := Trace Q C K → Out Q C K α

/-- Put earlier calls in front. -/
def Out.after (t : Trace Q C K) : Out Q C K α → Out Q C K α
  | .ok a u => .ok a (t ++ u)
  | .panic u => .panic (t ++ u)
  | .never u => .never (t ++ u)
  | .stuck => .stuck

def M.bind (m : M Q C K α) (f : α → M Q C K β) : M Q C K β := fun h =>
  match m h with
  | .ok a t => (f a (h ++ t)).after t
  | .panic t => .panic t
  | .never t => .never t
  | .stuck => .stuck

instance : Monad (M Q C K) where
  pure a := fun _ => .ok a []
  bind := M.bind

def stuck : M Q C K α := fun _ => .stuck
def panic : M Q C K α := fun _ => .panic []

/-- Record a call, then run it. -/
def call (e : Event Q C K) (m : M Q C K α) : M Q C K α := fun h => (m (h ++ [e])).after [e]

abbrev Env (Q C K : Type) := List (String × Val Q C K)

/-- What the outside does with a call: its result and the new values of the `&mut` arguments, in order. -/
abbrev World (Q C K : Type) := Event Q C K → M Q C K (Val Q C K × List (Val Q C K))

/-! ## Variables -/

/-- `Vec::len` is a function passed by name. No variable has such a name. -/
def get (x : String) : Env Q C K → M Q C K (Val Q C K)
  | [] => if x = "Vec::len" then pure (.tag x) else stuck
  | (y, v) :: r => if y = x then pure v else get x r

def set (x : String) (v : Val Q C K) : Env Q C K → Env Q C K
  | [] => []
  | (y, u) :: r => if y = x then (y, v) :: r else (y, u) :: set x v r

def defined (x : String) (env : Env Q C K) : Bool := env.any fun p => p.1 == x

/-- Leave a block: forget the variables above height `n`. -/
def leave (n : Nat) (env : Env Q C K) : Env Q C K := env.drop (env.length - n)

/-- Write back what a call did to its `&mut` arguments. -/
def writeBack : List String → List (Val Q C K) → Env Q C K → M Q C K (Env Q C K)
  | [], [], env => pure env
  | x :: xs, v :: vs, env => writeBack xs vs (set x v env)
  | _, _, _ => stuck

def fieldOf (f : String) : List (String × Val Q C K) → M Q C K (Val Q C K)
  | [] => stuck
  | (g, v) :: r => if g = f then pure v else fieldOf f r

/-- Field access goes through `Arc` and references. -/
def field (f : String) : Val Q C K → M Q C K (Val Q C K)
  | .arc v => field f v
  | .struct _ fs => fieldOf f fs
  | _ => stuck

/-- Bind a pattern. Only patterns that cannot fail have a meaning here. -/
def bindPat : Rs → Val Q C K → Env Q C K → M Q C K (Env Q C K)
  | .wild, _, env => pure env
  | .var x, v, env => pure ((x, v) :: env)
  | .bindMut x, v, env => pure ((x, v) :: env)
  | .tup ps, .tup vs, env => bindAll ps vs env
  | .struct n fs .nil, .struct m vs, env => if n = m then bindFields fs vs vs.length env else stuck
  | _, _, _ => stuck
where
  bindAll : Rs → List (Val Q C K) → Env Q C K → M Q C K (Env Q C K)
    | .nil, [], env => pure env
    | .cons p ps, v :: vs, env => do bindAll ps vs (← bindPat p v env)
    | _, _, _ => stuck
  /-- Without `..` a struct pattern names every field, which the count confirms. -/
  bindFields : Rs → List (String × Val Q C K) → Nat → Env Q C K → M Q C K (Env Q C K)
    | .nil, _, 0, env => pure env
    | .cons (.init f p) r, vs, n+1, env => do bindFields r vs n (← bindPat p (← fieldOf f vs) env)
    | _, _, _, _ => stuck

/-! ## Calls -/

/-- The `async` methods that the parsed functions call. `run` is one for scorers, side effects and sources only. -/
def isAsync (who : Val Q C K) (m : String) : Bool :=
  match who with
  | .self => m == "hydrate_query" || m == "hydrate_dependent_query" || m == "fetch_candidates" ||
    m == "hydrate" || m == "score" || m == "hydrate_post_selection"
  | .comp .scorer _ | .comp .effect _ | .comp .source _ => m == "run"
  | _ => false

/-- The new receiver and the result. `split_off` panics past the end. `reserve` only touches the capacity. -/
def change (m : String) (v : Val Q C K) (as : List (Val Q C K)) : M Q C K (Val Q C K × Val Q C K) :=
  match v, as with
  | .cands cs, [.cands ds] => if m = "extend" then pure (.cands (cs ++ ds), .unit) else stuck
  | .cands cs, [.nat n] => if m = "split_off" then
      (if n ≤ cs.length then pure (.cands (cs.take n), .cands (cs.drop n)) else panic)
      else if m = "reserve" then pure (v, .unit) else stuck
  | .batches bs, [] => if m = "next" then pure (.batches bs.tail, .batch bs.head?) else stuck
  | _, _ => stuck

/-- Library methods that only read. -/
def libMethod (m : String) (v : Val Q C K) (as : List (Val Q C K)) : M Q C K (Val Q C K) :=
  if m = "clone" then (match as with | [] => pure v | _ => stuck)
  else if m = "len" then (match v, as with
    | .cands cs, [] => pure (.nat cs.length)
    | .comps _ ks, [] => pure (.nat ks.length)
    | _, _ => stuck)
  else if m = "min" then (match v, as with
    | .nat a, [.nat b] => pure (.nat (min a b))
    | _, _ => stuck)
  else if m = "iter" then (match v, as with
    | .comps k ks, [] => pure (.comps k ks)
    | .arc (.comps k ks), [] => pure (.comps k ks)
    | .fetched rs, [] => pure (.fetched rs)
    | _, _ => stuck)
  else if m = "into_iter" then (match v, as with
    | .fetched rs, [] => pure (.fetched rs)
    | _, _ => stuck)
  -- `Result` is an iterator over its `Ok` value, so `flatten` drops each `Err`.
  else if m = "flatten" then (match v, as with
    | .fetched rs, [] => pure (.batches (rs.filterMap id))
    | _, _ => stuck)
  else if m = "map" then (match v, as with
    | .batches bs, [.tag f] => if f = "Vec::len" then pure (.nats (bs.map List.length)) else stuck
    | _, _ => stuck)
  else if m = "is_empty" then (match v, as with
    | .cands cs, [] => pure (.bool cs.isEmpty)
    | _, _ => stuck)
  else if m = "unwrap_or_default" then (match v, as with
    | .batch b, [] => pure (.cands (b.getD []))
    | _, _ => stuck)
  else if m = "collect" then (match v, as with
    | .comps k ks, [] => pure (.comps k ks)
    | _, _ => stuck)
  else if m = "to_string" then (match v, as with
    | .str s, [] => pure (.str s)
    | .handle s, [] => pure (.handle s)
    | _, _ => stuck)
  else stuck

/-- Calls that telemetry handles answer. -/
def isHandle : Val Q C K → Bool
  | .handle _ => true
  | _ => false

def noMuts (xs : List String) (m : M Q C K α) : M Q C K α := if xs = [] then m else stuck

/-- Leave the evaluator. -/
def ask (G : World Q C K) (e : Event Q C K) (muts : List String) (env : Env Q C K) :
    M Q C K (Val Q C K × Env Q C K) := do
  let (v, outs) ← call e (G e)
  return (v, ← writeBack muts outs env)

/-- A method with receiver value `v`. -/
def method (G : World Q C K) (v : Val Q C K) (m : String) (as : List (Val Q C K)) (muts : List String)
    (env : Env Q C K) : M Q C K (Val Q C K × Env Q C K) :=
  if isAsync v m then noMuts muts (pure (.fut v m as, env))
  else match v with
    | .self => ask G ⟨v, m, as⟩ muts env
    | .comp .. => ask G ⟨v, m, as⟩ muts env
    | v => if isHandle v && m != "to_string" then ask G ⟨v, m, as⟩ muts env
      else noMuts muts do return (← libMethod m v as, env)

/-- A free function. The labels wrapper returns the future it is given. -/
def function (G : World Q C K) (f : String) (as : List (Val Q C K)) (muts : List String)
    (env : Env Q C K) : M Q C K (Val Q C K × Env Q C K) :=
  if f = "Arc::new" then noMuts muts (match as with | [v] => pure (.arc v, env) | _ => stuck)
  else if f = "Vec::new" then noMuts muts (match as with | [] => pure (.cands [], env) | _ => stuck)
  else if f = "join_all" then noMuts muts (pure (.fut .unit f as, env))
  else if f = "xai_stats_receiver::with_scoped_metric_labels" then
    noMuts muts (match as with | [_, v] => pure (v, env) | _ => stuck)
  else ask G ⟨.unit, f, as⟩ muts env

/-- `.await` starts the call and waits for it. -/
def await (G : World Q C K) : Val Q C K → M Q C K (Val Q C K)
  | .fut who m as => do
    let (v, outs) ← call ⟨who, m, as⟩ (G ⟨who, m, as⟩)
    match outs with | [] => pure v | _ => stuck
  | _ => stuck

def asBool : Val Q C K → M Q C K Bool
  | .bool b => pure b
  | _ => stuck

/-! ## Iterators -/

/-- `iter().filter(f)`, with `f` called once per component in order. -/
def keep (f : β → M Q C K Bool) : List β → M Q C K (List β)
  | [] => pure []
  | k :: ks => do
    let b ← f k
    let r ← keep f ks
    return if b then k :: r else r

def each (f : β → M Q C K α) : List β → M Q C K (List α)
  | [] => pure []
  | k :: ks => do
    let v ← f k
    let r ← each f ks
    return v :: r

/-- A closure of `map` may make futures but no calls. Rust interleaves the closures of a chain, which
cannot be told apart from running them one after another as long as this holds. -/
def silent (m : M Q C K α) : M Q C K α := fun h =>
  match m h with
  | .ok a [] => .ok a []
  | _ => .stuck

def loop (f : β → Env Q C K → M Q C K (Env Q C K)) : List β → Env Q C K → M Q C K (Env Q C K)
  | [], env => pure env
  | k :: ks, env => do loop f ks (← f k env)

/-! ## The evaluator -/

mutual
/-- An expression or statement. `let` extends the environment. -/
def eval (G : World Q C K) : Rs → Env Q C K → M Q C K (Val Q C K × Env Q C K)
  | .var x, env => do return (← get x env, env)
  | .path p, env => pure (.tag p, env)
  | .str s, env => pure (.str s, env)
  | .bool b, env => pure (.bool b, env)
  | .int n _, env => pure (.nat n, env)
  | .addr a, env => eval G a env
  | .semi a, env => do let (_, env) ← eval G a env; return (.unit, env)
  | .tup as, env => do let (vs, muts, env) ← args G as env; noMuts muts (pure (.tup vs, env))
  | .arr as, env => do
    let (vs, muts, env) ← args G as env
    -- Every empty `vec![]` in the parsed functions is a `Vec<C>`.
    noMuts muts (pure (match vs with | [] => .cands [] | vs => .list vs, env))
  | .field a f, env => do
    let (v, env) ← eval G a env
    if f = "await" then return (← await G v, env) else return (← field f v, env)
  | .not a, env => do
    let (v, env) ← eval G a env
    return (.bool (!(← asBool v)), env)
  | .bin op a b, env => do
    let (v, env) ← eval G a env
    let (w, env) ← eval G b env
    match v, w with
    -- Below zero, `usize` panics or wraps, depending on how the crate is built.
    | .nat m, .nat n => if op = "-" ∧ n ≤ m then pure (.nat (m - n), env) else stuck
    | _, _ => stuck
  | .cast a (.ty t .nil), env => do
    let (v, env) ← eval G a env
    match v with
    | .bool b => if t = "usize" then pure (.nat b.toNat, env) else stuck
    | _ => stuck
  | .struct n fs .nil, env => do let (vs, env) ← inits G fs env; return (.struct n vs, env)
  | .ite c t e, env => do
    let (v, env) ← eval G c env
    if ← asBool v then eval G t env else eval G e env
  | .assign (.var x) e, env => do
    let (v, env) ← eval G e env
    if defined x env then return (.unit, set x v env) else stuck
  | .letS p _ i .nil, env => do
    let (v, env) ← eval G i env
    return (.unit, ← bindPat p v env)
  | .blk ss, env => do
    let (v, env') ← seq G ss env
    return (v, leave env.length env')
  | .forE (.var x) it b, env => do
    let (v, env) ← eval G it env
    match v with
    | .comps kind ks => do
      let env ← loop (fun k env => do
        let (_, env') ← eval G b ((x, .comp kind k) :: env)
        return leave env.length env') ks env
      return (.unit, env)
    | .batches bs => do
      let env ← loop (fun cs env => do
        let (_, env') ← eval G b ((x, .cands cs) :: env)
        return leave env.length env') bs env
      return (.unit, env)
    | _ => stuck
  | .call (.var f) (.blk ss), env => if f = "async move" then pure (.task (.blk ss) env, env) else stuck
  | .call (.var f) as, env => do
    -- A local name would hide the function.
    if defined f env then stuck else
    let (vs, muts, env) ← args G as env
    function G f vs muts env
  | .mcall r m .nil (.cons (.clos (.cons (.var x) .nil) b) .nil), env => do
    let (v, env) ← eval G r env
    let run := fun kind k => do
      let (v, _) ← eval G b ((x, .comp kind k) :: env)
      return v
    match v with
    | .comps kind ks =>
      if m = "filter" then return (.comps kind (← keep (fun k => do asBool (← run kind k)) ks), env)
      else if m = "map" then return (.list (← each (fun k => silent (run kind k)) ks), env)
      else stuck
    | .batches bs =>
      -- This iterator may be stored, so its closure must do nothing that shows when it runs.
      if m = "filter" then
        return (.batches (← keep (fun cs => silent do
          let (v, _) ← eval G b ((x, .cands cs) :: env)
          asBool v) bs), env)
      else stuck
    | _ => stuck
  | .mcall r m (.cons (.ty t .nil) .nil) .nil, env => do
    let (v, env) ← eval G r env
    match v with
    | .nats ns => if m = "sum" ∧ t = "usize" then pure (.nat ns.sum, env) else stuck
    | _ => stuck
  | .mcall r m .nil as, env =>
    if changes m then match r with
      | .var x => do
        let (vs, muts, env) ← args G as env
        noMuts muts do
          let (v, u) ← change m (← get x env) vs
          return (u, set x v env)
      | _ => stuck
    else do
      let (v, env) ← eval G r env
      let (vs, muts, env) ← args G as env
      method G v m vs muts env
  | _, _ => stuck
/-- The statements of a block. The value is that of the last one. -/
def seq (G : World Q C K) : Rs → Env Q C K → M Q C K (Val Q C K × Env Q C K)
  | .nil, env => pure (.unit, env)
  | .cons s r, env => do
    let (v, env) ← eval G s env
    if r = .nil then return (v, env) else seq G r env
  | _, _ => stuck
/-- Arguments, left to right, and the names of the variables passed as `&mut`. -/
def args (G : World Q C K) : Rs → Env Q C K → M Q C K (List (Val Q C K) × List String × Env Q C K)
  | .nil, env => pure ([], [], env)
  | .cons (.addrMut (.var x)) r, env => do
    let v ← get x env
    let (vs, muts, env) ← args G r env
    return (v :: vs, x :: muts, env)
  | .cons a r, env => do
    let (v, env) ← eval G a env
    let (vs, muts, env) ← args G r env
    return (v :: vs, muts, env)
  | _, _ => stuck
/-- The fields of a struct expression, in the order they are written. -/
def inits (G : World Q C K) : Rs → Env Q C K → M Q C K (List (String × Val Q C K) × Env Q C K)
  | .nil, env => pure ([], env)
  | .cons (.init f e) r, env => do
    let (v, env) ← eval G e env
    let (vs, env) ← inits G r env
    return ((f, v) :: vs, env)
  | _, _ => stuck
end

/-! ## Functions -/

def params : Rs → List (Val Q C K) → Option (Env Q C K)
  | .nil, [] => some []
  | .cons (.param (.var x) _) r, v :: vs => (params r vs).map ((x, v) :: ·)
  | .cons (.param (.bindMut x) _) r, v :: vs => (params r vs).map ((x, v) :: ·)
  | _, _ => none

/-- The parameters of type `&mut T`. -/
def mutParams : Rs → List String
  | .cons (.param (.var x) (.addrMut _)) r => x :: mutParams r
  | .cons _ r => mutParams r
  | _ => []

def getAll (env : Env Q C K) : List String → M Q C K (List (Val Q C K))
  | [] => pure []
  | x :: xs => do
    let v ← get x env
    let vs ← getAll env xs
    return v :: vs

/-- Call a parsed function. The first argument is `self`. For an `async fn` this is what `.await` runs. -/
def run (G : World Q C K) (f : Rs) (as : List (Val Q C K)) : M Q C K (Val Q C K × List (Val Q C K)) :=
  match f with
  | .fn _ ps _ b => match params ps as with
    | some env => do
      let (v, env) ← eval G b env
      return (v, ← getAll env (mutParams ps))
    | none => stuck
  | _ => stuck

/-- Run the body of a spawned task to its end. -/
def runTask (G : World Q C K) : Val Q C K → M Q C K (Val Q C K)
  | .task b env => do
    let (v, _) ← eval G b env
    return v
  | _ => stuck

end
end StageProof
