import Entry
import StageProof.Semantics
import ServerProof.Syntax

/-!
What the parsed request path does, as a sequence of outside calls.

`eval` runs the Rust of `ServerProof/Source.lean`. Whatever is not in that text leaves the evaluator and is answered
by a `World`: remote services, clocks, IDs and the candidate pipeline. A theorem that holds for every world holds
whatever those do.

* **Calls.** A call is recorded with its arguments. The answer may depend on every earlier call.
* **Time.** A remote call answers after some milliseconds, never, or panics. `.await` waits for ever.
  `tokio::time::timeout(d, call)` gives `Ok` if the answer is there before `d`. One that comes later may be used or
  lost, because tokio polls the call before the timer. The world decides.
* **Outcomes.** `ok`, `panic`, `never` (the request is not answered) and `stuck`, which means that this file gives
  the program no meaning. `ret` is an early exit by `return` or `?`. It stops at the function or `async` block.
* **`async`.** Calling an `async fn` only makes a future. An `async { .. }` block borrows its variables: it runs where
  it is awaited, on the variables that existed where it was written.
* **`&mut`.** An argument `&mut x` is written back when the call returns. `if let P(y) = &mut place` binds `y` to a
  place, and an assignment to `y.f` changes that place.
* **Patterns.** An arm or an `else` is left out only if the value certainly fails its pattern. A pattern that this file
  cannot compare with the value, such as a constant or a name imported from an enum, is `stuck`.
* **Joins.** `join!` and `join_all` run their futures one after another. The world sees one history and may give any
  answers, so this loses no combination of results. It says nothing about how the calls overlap. If the first future
  of a `join!` never answers, the second still runs, and a panic there ends the request (`beside`). `join_all` needs no
  such rule, because each of its futures has a limit. After a panic, calls that other futures made are not recorded.
-/
namespace ServerProof
open Bridge (Rs)
open ForYou

/-- A step from a value to a part of it. -/
inductive Step
  | field (f : String)
  | index (n : Nat)
  /-- The payload of an enum variant. -/
  | payload

/-- `X` holds what unpublished crates define: switch values, deciders, trace data. -/
inductive V (X : Type)
  | unit
  | bool (b : Bool)
  /-- Unsigned integers and literals. -/
  | nat (n : Nat)
  /-- Signed integers. -/
  | int (i : Int)
  | str (s : String)
  /-- An enum variant without data, or a constant that only its user interprets. -/
  | tag (s : String)
  | none
  | some (v : V X)
  | ok (v : V X)
  | err (v : V X)
  | list (vs : List (V X))
  | tup (vs : List (V X))
  | struct (name : String) (fields : List (String × V X))
  /-- An enum variant with one payload. -/
  | con (name : String) (v : V X)
  /-- A client or the candidate pipeline. -/
  | obj (name : String)
  | ext (x : X)
  /-- `pb::ScoredPost`. -/
  | post (p : Entry.Post)
  /-- Something that only logs, statistics and tracing read. -/
  | handle (s : String)
  | dur (ms : Nat)
  /-- `Instant::now()`, taken when the calls that use it start. -/
  | instant
  /-- That instant plus a duration. -/
  | deadline (ms : Nat)
  /-- A call of an `async` function that has not started, and the names of its `&mut` arguments. -/
  | fut (who : V X) (name : String) (args : List (V X)) (muts : List String)
  /-- `timeout` around a future. -/
  | timed (ms : Nat) (f : V X)
  /-- `async { body }`, written when there were `height` variables. -/
  | block (body : Rs) (height : Nat)
  | clos (ps body : Rs)
  /-- A mutable borrow of a part of the variable `x`. -/
  | loc (x : String) (path : List Step)

/-- A call of something outside the text. A free function has the receiver `unit`. -/
structure Call (X : Type) where
  who : V X
  name : String
  args : List (V X)

/-! ## Computations -/

/-- An outcome and the events up to it. `R` is what an early exit carries. -/
inductive Out (E R α : Type)
  | ok (a : α) (t : List E)
  | ret (r : R) (t : List E)
  | panic (t : List E)
  | never (t : List E)
  | stuck

/-- A computation. It receives the events before it. -/
def M (E R α : Type) := List E → Out E R α

section
variable {E R R' α β γ : Type}

def Out.after (t : List E) : Out E R α → Out E R α
  | .ok a u => .ok a (t ++ u)
  | .ret r u => .ret r (t ++ u)
  | .panic u => .panic (t ++ u)
  | .never u => .never (t ++ u)
  | .stuck => .stuck

def M.bind (m : M E R α) (f : α → M E R β) : M E R β := fun h =>
  match m h with
  | .ok a t => (f a (h ++ t)).after t
  | .ret r t => .ret r t
  | .panic t => .panic t
  | .never t => .never t
  | .stuck => .stuck

instance : Monad (M E R) where
  pure a := fun _ => .ok a []
  bind := M.bind

def stuck : M E R α := fun _ => .stuck
def panic : M E R α := fun _ => .panic []
def never : M E R α := fun _ => .never []
/-- `return r`. -/
def exit (r : R) : M E R α := fun _ => .ret r []

/-- A computation without early exits, inside one that may have them. -/
def lift (m : M E Empty α) : M E R α := fun h =>
  match m h with
  | .ok a t => .ok a t
  | .panic t => .panic t
  | .never t => .never t
  | .ret r _ => nomatch r
  | .stuck => .stuck

/-- Where `return` and `?` stop. -/
def catching (m : M E R R) : M E R' R := fun h =>
  match m h with
  | .ok a t | .ret a t => .ok a t
  | .panic t => .panic t
  | .never t => .never t
  | .stuck => .stuck

/-- Record an event, then go on. -/
def record (e : E) (m : M E R α) : M E R α := fun h => (m (h ++ [e])).after [e]

/-- `a`, joined with `b`. If `a` never answers, `b` still runs beside it, and a panic in `b` ends both. If `a` answers
or panics, this is `a`, and the caller runs `b` next. -/
def beside (a : M E R α) (b : M E R β) : M E R α := fun h =>
  match a h with
  | .never t => match b (h ++ t) with
    | .panic u => .panic (t ++ u)
    | .stuck => .stuck
    | .ok _ u | .ret _ u | .never u => .never (t ++ u)
  | r => r

def orStuck : Option α → M E R α
  | .some a => pure a
  | .none => stuck
end

/-! ## Patterns and places -/

/-- `pb::Frame` and `Frame` are one type. The parser keeps the last two segments of a path. -/
def structName (n : String) : String :=
  if n = "pb::Frame" then "Frame" else if n = "pb::FeedItem" then "FeedItem"
  else if n = "query::DeviceState" then "DeviceState"
  -- `Self { .. }` occurs once, in `ScoredPostsQuery::new`.
  else if n = "Self" then "ScoredPostsQuery" else n

section
variable {X : Type}

abbrev Env (X : Type) := List (String × V X)

def lookup {α : Type} (x : String) : List (String × α) → Option α
  | [] => .none
  | (y, v) :: r => if y = x then .some v else lookup x r

/-- Replace the first `x`. -/
def replace {α : Type} (x : String) (v : α) : List (String × α) → Option (List (String × α))
  | [] => .none
  | (y, u) :: r => if y = x then .some ((y, v) :: r) else (replace x v r).map ((y, u) :: ·)

def payload (c : String) : V X → Option (V X)
  | .some v => if c = "Some" then .some v else .none
  | .ok v => if c = "Ok" then .some v else .none
  | .err v => if c = "Err" then .some v else .none
  | .con n v => if c = n then .some v else .none
  | _ => .none

/-- What `matchPat` is asked. With `place`, names are bound to parts of the variable `x`. With `fails`, the question is
whether the value certainly does not match. -/
inductive PatAsk
  | place (x : String) (path : List Step)
  | fails

/-- What a name is bound to: the value, or the place it was matched in. -/
def bound (a : Option PatAsk) (v : V X) : V X :=
  match a with
  | .some (.place x p) => .loc x p
  | _ => v

def deeper (a : Option PatAsk) (s : Step) : Option PatAsk :=
  match a with
  | .some (.place x p) => .some (.place x (p ++ [s]))
  | a => a

/-- `T::V` as its type and its last part. -/
def halves : List Char → List Char → Option (List Char × List Char)
  | t, ':' :: ':' :: v => .some (t.reverse, v)
  | t, c :: r => halves (c :: t) r
  | _, [] => .none

/-- `T::V` and `T::W` are two variants of one enum. A name without a lower case letter may be a constant, and two
constants can be equal. An imported name, an alias or `Self` beside the full name has another first part. -/
def apart (p q : String) : Bool :=
  match halves [] p.toList, halves [] q.toList with
  | .some (t, v), .some (u, w) => t == u && v != w && v.any Char.isLower && w.any Char.isLower
  | _, _ => false

/-- The number of patterns in a list. -/
def arity : Rs → Nat
  | .cons _ r => arity r + 1
  | _ => 0

/-- What a pattern without names answers: `yes` if the value matches, `no` if it certainly does not. A macro, because
the tactics that run the evaluator unfold `matchPat` by name. -/
local macro "answer " yes:term:max no:term:max a:term:max : term =>
  `(match $a:term with
    | Option.some PatAsk.fails => if $no then Option.some [] else Option.none
    | _ => if $yes then Option.some [] else Option.none)

/-- The variables that a pattern binds, latest first. `none` alone does not mean that the pattern fails: it may be one
that this file cannot read. The value fails it for certain if the answer to `.some .fails` is not `none` (`Refused.fails_sound`).
The evaluator goes on to the next arm or to `else` only then. -/
def matchPat : Rs → V X → Option PatAsk → Option (Env X)
  | .wild, _, a => match a with | .some .fails => .none | _ => .some []
  | .var x, v, a | .bindMut x, v, a => match a with | .some .fails => .none | a => .some [(x, bound a v)]
  | .bool b, .bool c, a => answer (b = c) (b ≠ c) a
  | .str s, .str t, a => answer (s = t) (s ≠ t) a
  | .int n _, .nat m, a => answer (n = m) (n ≠ m) a
  | .int n _, .int i, a => answer ((n : Int) = i) ((n : Int) ≠ i) a
  | .path p, .none, a => answer (p = "None") False a
  | .path p, .some _, a => answer False (p = "None") a
  | .path p, .tag t, a => answer (p = t) (apart p t) a
  | .path p, .con t _, a => answer False (apart p t) a
  | .call (.path c) (.cons p .nil), v, a =>
    match payload c v with
    | .some w => matchPat p w (deeper a .payload)
    | .none => match v with
      | .none => answer False (c = "Some") a
      | .ok _ => answer False (c = "Err") a
      | .err _ => answer False (c = "Ok") a
      | .tag t | .con t _ => answer False (apart c t) a
      | _ => .none
  | .call (.path c) _, .tag t, a | .call (.path c) _, .con t _, a => answer False (apart c t) a
  | .tup .nil, .unit, a => answer True False a
  | .tup ps, .tup vs, a => match a with
    | .none => matchAll ps vs .none
    | .some .fails => if arity ps = vs.length then matchAll ps vs a else .none
    | _ => .none
  | .alt p q, v, a => match a with
    | .some .fails => match matchPat p v a, matchPat q v a with | .some _, .some _ => .some [] | _, _ => .none
    | a => match matchPat p v a, matchPat p v (.some .fails) with
      | .some b, _ => .some b
      | .none, .some _ => matchPat q v a
      | .none, .none => .none
  | .struct n fs .nil, .struct m vs, a => if n = m then (match a with
      | .none => matchFields fs vs vs.length .none
      | .some .fails => if arity fs = vs.length then matchFields fs vs vs.length a else .none
      | _ => .none) else answer False (apart n m) a
  | .struct n _ .nil, .tag t, a | .struct n _ .nil, .con t _, a => answer False (apart n t) a
  | _, _, _ => .none
where
  /-- A list fails if one of its values does. -/
  matchAll : Rs → List (V X) → Option PatAsk → Option (Env X)
    | .nil, [], a => answer True False a
    | .cons p ps, v :: vs, a => match a with
      | .some .fails => match matchPat p v a with
        | .some _ => .some []
        | .none => matchAll ps vs a
      | _ => match matchPat p v .none, matchAll ps vs .none with
        | .some b, .some c => .some (c ++ b)
        | _, _ => .none
    | _, _, _ => .none
  /-- Without `..` a struct pattern names every field, which the count confirms. -/
  matchFields : Rs → List (String × V X) → Nat → Option PatAsk → Option (Env X)
    | .nil, _, 0, a => answer True False a
    | .cons (.init f p) r, vs, n+1, a => match lookup f vs with
      | .some v => match a with
        | .some .fails => match matchPat p v a with
          | .some _ => .some []
          | .none => matchFields r vs n a
        | _ => match matchPat p v .none, matchFields r vs n .none with
          | .some b, .some c => .some (c ++ b)
          | _, _ => .none
      | .none => .none
    | _, _, _, _ => .none

/-- `pb::Frame`. -/
def frameV (f : Entry.Frame) : V X := .struct "Frame"
  [("payload", .str f.payload), ("height", .int f.height), ("is_dismissible", .bool f.dismissible),
   ("placement_id", .int f.placementId), ("route", .str f.route), ("occurrence", .nat f.occurrence),
   ("fetch_route", .str f.fetchRoute)]

def asFrame : V X → Option Entry.Frame
  | .struct _ [(_, .str p), (_, .int h), (_, .bool d), (_, .int i), (_, .str r), (_, .nat o), (_, .str g)] =>
    .some ⟨p, h, d, i, r, o, g⟩
  | _ => .none

/-- The parser does not type literals. These are the signed fields that the text sets to one. -/
def signed (f : String) (v : V X) : V X :=
  if f = "position" ∨ f = "height" ∨ f = "placement_id" then (match v with | .nat n => .int n | v => v) else v

def fieldOf (f : String) : V X → Option (V X)
  | .struct _ fs => lookup f fs
  | _ => .none

/-- The order of fields in a struct expression has no meaning. `ForYouFeedOutput` is written in two orders, so its fields
are put in the order of its declaration. -/
def inOrder (n : String) (vs : List (String × V X)) : List (String × V X) :=
  if n = "ForYouFeedOutput" then (match lookup "items" vs, lookup "pipeline_trace" vs with
    | .some a, .some b => [("items", a), ("pipeline_trace", b)]
    | _, _ => vs)
  else vs

/-- Assign to a field. Of a post, the text only assigns `supplementary_frame`. -/
def withField (f : String) (new : V X) : V X → Option (V X)
  | .struct n fs => (replace f new fs).map (.struct n)
  | .post p => if f = "supplementary_frame" then (match new with
      | .some v => (asFrame v).map fun fr => .post { p with supplementaryFrame := .some fr }
      | _ => .none) else .none
  | _ => .none

def readAt : List Step → V X → Option (V X)
  | [], v => .some v
  | .field f :: s, v => (fieldOf f v).bind (readAt s)
  | .index n :: s, .list vs => vs[n]?.bind (readAt s)
  | .payload :: s, .some v | .payload :: s, .con _ v => readAt s v
  | _, _ => .none

def writeAt : List Step → V X → V X → Option (V X)
  | [], new, _ => .some new
  | [.field f], new, v => withField f new v
  | .field f :: s, new, v => (fieldOf f v).bind fun w => (writeAt s new w).bind fun w => withField f w v
  | .index n :: s, new, .list vs => vs[n]?.bind fun w => (writeAt s new w).map fun w => .list (vs.set n w)
  | .payload :: s, new, .some v => (writeAt s new v).map .some
  | .payload :: s, new, .con c v => (writeAt s new v).map (.con c)
  | _, _, _ => .none

/-! ## Library -/

/-- `==` on the types that the text compares. -/
def eqV : V X → V X → Option Bool
  | .none, .none => .some true
  | .none, .some _ | .some _, .none => .some false
  | .some a, .some b => eqV a b
  | .bool a, .bool b => .some (a == b)
  | .nat a, .nat b => .some (a == b)
  | .str a, .str b => .some (a == b)
  | .tag a, .tag b => .some (a == b)
  | _, _ => .none

/-- `x as i64` for an unsigned `x`. -/
def wrap64 (n : Nat) : Int := (n : Int).bmod (2 ^ 64)

/-- The derived `strum::Display` of `RequestType`. -/
def shown (t : String) : Option String :=
  if t = "RequestType::ForYou" then .some "ForYou"
  else if t = "RequestType::RankedFollowing" then .some "RankedFollowing"
  else if t = "RequestType::Following" then .some "Following"
  else if t = "RequestType::ScoredPosts" then .some "ScoredPosts"
  else if t = "RequestType::PhoenixScores" then .some "PhoenixScores" else .none

def enumerate (i : Nat) : List (V X) → List (V X)
  | [] => []
  | v :: vs => .tup [.nat i, v] :: enumerate (i + 1) vs

def isNat (n : Nat) : V X → Bool
  | .nat m => m == n
  | _ => false

/-- Methods of the standard library and of tokio that only read. `Arc`, `&` and `Box` are transparent. -/
def libMethod (m : String) (v : V X) (as : List (V X)) : Option (V X) :=
  if m = "clone" ∨ m = "as_ref" ∨ m = "iter" ∨ m = "into_iter" ∨ m = "peekable" then
    (match as with | [] => .some v | _ => .none)
  else if m = "to_string" then (match v, as with
    | .str s, [] => .some (.str s)
    | .tag t, [] => (shown t).map .str
    | .handle s, [] => .some (.handle s)
    | _, _ => .none)
  else if m = "is_empty" then (match v, as with
    | .list vs, [] => .some (.bool vs.isEmpty)
    | .str s, [] => .some (.bool (s == ""))
    | _, _ => .none)
  else if m = "len" then (match v, as with
    | .list vs, [] => .some (.nat vs.length)
    | _, _ => .none)
  else if m = "contains" then (match v, as with
    | .list vs, [.nat n] => .some (.bool (vs.any (isNat n)))
    | _, _ => .none)
  else if m = "enumerate" then (match v, as with
    | .list vs, [] => .some (.list (enumerate 0 vs))
    | _, _ => .none)
  else if m = "zip" then (match v, as with
    | .list vs, [.list ws] => .some (.list (List.zipWith (fun a b => .tup [a, b]) vs ws))
    | _, _ => .none)
  else if m = "then_some" then (match v, as with
    | .bool b, [w] => .some (if b then .some w else .none)
    | _, _ => .none)
  -- A log span around a future.
  else if m = "instrument" then (match v, as with
    | .fut .., [_] => .some v
    | _, _ => .none)
  -- Clocks. `SystemTime::now()` is `ok` of the time since the epoch, or `err` before it.
  else if m = "duration_since" then (match v, as with
    | .ok (.dur _), [.tag e] => if e = "time::UNIX_EPOCH" ∨ e = "UNIX_EPOCH" then .some v else .none
    | .err (.dur _), [.tag e] => if e = "time::UNIX_EPOCH" ∨ e = "UNIX_EPOCH" then .some v else .none
    | _, _ => .none)
  else if m = "as_millis" then (match v, as with
    | .dur t, [] => .some (.nat t)
    | _, _ => .none)
  else .none

/-- `x.unwrap_or_default()`. What the default is depends on the type, which the evaluator does not have. `from` is
the field or method that `x` came from. -/
def unwrapDefault (default : String → Option (V X)) (from_ : String) : V X → Option (V X)
  | .some v | .ok v => .some v
  | .none | .err _ => default from_
  | _ => .none

def origin : Rs → String
  | .field _ f => f
  | .mcall _ m _ _ => m
  | .call (.var f) _ => f
  | _ => ""

/-- Methods that change the variable they are called on: the new value and the result. -/
def change (m : String) (v : V X) (as : List (V X)) : Option (V X × V X) :=
  if m = "push" then (match v, as with
    | .list vs, [w] => .some (.list (vs ++ [w]), .unit)
    | _, _ => .none)
  else if m = "insert" then (match v, as with
    -- An index beyond the end panics in Rust. The text has none.
    | .list vs, [.nat n, w] => if n ≤ vs.length then .some (.list (vs.take n ++ w :: vs.drop n), .unit) else .none
    | _, _ => .none)
  else if m = "get_or_insert" then (match v, as with
    | .none, [w] => .some (.some w, .unit)
    | .some w, [_] => .some (.some w, .unit)
    | _, _ => .none)
  else .none

def changes (m : String) : Bool :=
  m == "push" || m == "insert" || m == "get_or_insert" || m == "override_fs" || m == "force_sample"

/-! ## The world -/

/-- What a remote service does with one call. `late` says that an answer after a limit is still picked up. -/
inductive Remote (α : Type)
  | returns (ms : Nat) (late : Bool) (a : α)
  | panics (ms : Nat) (late : Bool)
  | hangs

/-- What is outside the evaluator. `E` is the type of events. -/
structure World (X E : Type) where
  /-- Calls that give a value at once, and awaited calls of other parsed functions. The answer is the result and the
  new values of the `&mut` arguments. -/
  call : Call X → M E Empty (V X × List (V X))
  /-- Calls of a remote service. -/
  remote : Call X → Option (M E Empty (Remote (V X)))
  /-- Functions without effects, and logging. -/
  pure : V X → String → List (V X) → Option (V X)
  /-- The same for methods that change their receiver. -/
  mutating : V X → String → List (V X) → Option (V X)
  /-- The default of an unpublished type, named after where it is used. -/
  default : String → Option (V X)
  const : String → Option (V X)

variable {E : Type}

/-- Methods and functions whose call makes a future. -/
def isAsync (who : V X) (m : String) : Bool :=
  match who with
  | .struct n _ => if n = "QueryBuilder" then m == "build" || m == "fetch_viewer_data" || m == "fetch_resurrection_time"
    else n == "ForYouFeedServer" && (m == "get_for_you_feed" || m == "get_for_you_feed_urt")
  | .obj n => if n = "GizmoduckClient" then m == "get_viewer_data_with_fields"
    else if n = "ResurrectionDateClient" then m == "fetch"
    else if n = "JetfuelClient" then m == "post_frame"
    else n == "ForYouCandidatePipeline" && (m == "execute" || m == "execute_traced" || m == "execute_instrumented" ||
      m == "execute_stages")
  | .unit => m == "pipeline_summary::scope" || m == "under_the_hood::trace_frame" || m == "heads_card::add_cards" ||
    m == "join_all"
  | _ => false

abbrev Ev (X E : Type) := M E (V X × Env X)

/-- Write back what a call did to its `&mut` arguments. -/
def writeBack : List String → List (V X) → Env X → Option (Env X)
  | [], [], env => .some env
  | x :: xs, v :: vs, env => (replace x v env).bind (writeBack xs vs)
  | _, _, _ => .none

/-- `.await` on a call. A remote call is waited for without a limit. -/
def awaitCall (G : World X E) (c : Call X) (muts : List String) (env : Env X) : Ev X E (V X × Env X) :=
  match G.remote c with
  | .some r => do
    match ← lift r with
    | .returns _ _ v => return (v, env)
    | .panics _ _ => panic
    | .hangs => never
  | .none => do
    let (v, outs) ← lift (G.call c)
    return (v, ← orStuck (writeBack muts outs env))

/-- `.await` on a `timeout`. Only remote calls have one in the text. -/
def awaitTimed (G : World X E) (limit : Nat) (c : Call X) : Ev X E (V X) :=
  match G.remote c with
  | .some r => do
    match ← lift r with
    | .returns ms late v => return if ms < limit ∨ late = true then .ok v else .err (.handle "Elapsed")
    | .panics ms late => if ms < limit ∨ late = true then panic else return .err (.handle "Elapsed")
    | .hangs => return .err (.handle "Elapsed")
  | .none => stuck

/-- Each future of a `join_all`. -/
def awaitEach (G : World X E) : List (V X) → Ev X E (List (V X))
  | [] => pure []
  | .timed n (.fut who m as []) :: fs => do
    let v ← awaitTimed G n ⟨who, m, as⟩
    let vs ← awaitEach G fs
    return v :: vs
  | _ => stuck

/-- `.await`. `deep` runs a stored `async` block on the variables that existed where it was written. -/
def await (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (v : V X) (env : Env X) :
    Ev X E (V X × Env X) :=
  match v with
  | .fut who m as muts => if m = "join_all" then (match as with
      | [.list fs] => do return (.list (← awaitEach G fs), env)
      | _ => stuck)
    else awaitCall G ⟨who, m, as⟩ muts env
  | .timed n (.fut who m as []) => do return (← awaitTimed G n ⟨who, m, as⟩, env)
  | .block b n => do
    let (v, inner) ← catching (deep b (env.drop (env.length - n)))
    return (v, env.take (env.length - n) ++ inner.drop (inner.length - n))
  | _ => stuck

/-- A method that does not change its receiver. -/
def method (G : World X E) (v : V X) (m : String) (as : List (V X)) (muts : List String) (env : Env X) :
    Ev X E (V X × Env X) :=
  if isAsync v m then pure (.fut v m as muts, env)
  else match G.pure v m as with
    | .some w => if muts = [] then pure (w, env) else stuck
    | .none => match libMethod m v as with
      | .some w => if muts = [] then pure (w, env) else stuck
      | .none => do
        let (w, outs) ← lift (G.call ⟨v, m, as⟩)
        return (w, ← orStuck (writeBack muts outs env))

/-- Library functions. The labels wrapper returns the future it is given. -/
def function (G : World X E) (f : String) (as : List (V X)) (muts : List String) (env : Env X) :
    Ev X E (V X × Env X) :=
  if f = "Arc::new" ∨ f = "RefCell::new" then (match as, muts with | [v], [] => pure (v, env) | _, _ => stuck)
  else if f = "Vec::new" then (match as, muts with | [], [] => pure (.list [], env) | _, _ => stuck)
  else if f = "Vec::with_capacity" then (match as, muts with | [.nat _], [] => pure (.list [], env) | _, _ => stuck)
  else if f = "String::new" then (match as, muts with | [], [] => pure (.str "", env) | _, _ => stuck)
  else if f = "Duration::from_millis" then (match as, muts with | [.nat n], [] => pure (.dur n, env) | _, _ => stuck)
  else if f = "Instant::now" then (match as, muts with | [], [] => pure (.instant, env) | _, _ => stuck)
  else if f = "time::timeout" then (match as, muts with | [.dur n, v], [] => pure (.timed n v, env) | _, _ => stuck)
  else if f = "time::timeout_at" then (match as, muts with | [.deadline n, v], [] => pure (.timed n v, env) | _, _ => stuck)
  else if f = "xai_stats_receiver::with_scoped_metric_labels" then
    (match as, muts with | [_, v], [] => pure (v, env) | _, _ => stuck)
  else method G .unit f as muts env

/-- Macros of `tracing`. Their arguments are only read and printed. -/
def isLog (f : String) : Bool :=
  f == "tracing::info!" || f == "tracing::warn!" || f == "info_span!" || f == "format!"

def loop (f : V X → Env X → Ev X E (Env X)) : List (V X) → Env X → Ev X E (Env X)
  | [], env => pure env
  | v :: vs, env => do loop f vs (← f v env)

def each (f : V X → Ev X E (V X)) : List (V X) → Ev X E (List (V X))
  | [] => pure []
  | v :: vs => do
    let w ← f v
    let ws ← each f vs
    return w :: ws

/-- Leave a block: forget the variables above height `n`. -/
def leave (n : Nat) (env : Env X) : Env X := env.drop (env.length - n)

/-- Methods that take a closure. `k` runs it. -/
def withClosure (m : String) (v : V X) (k : List (V X) → Ev X E (V X)) : Ev X E (V X) :=
  if m = "map" then (match v with
    | .some w => do return .some (← k [w])
    | .none => pure .none
    | .list vs => do return .list (← each (fun w => k [w]) vs)
    | _ => stuck)
  else if m = "filter" then (match v with
    | .some w => do match ← k [w] with | .bool b => return (if b then .some w else .none) | _ => stuck
    | .none => pure .none
    | _ => stuck)
  else if m = "ok_or_else" then (match v with
    | .some w => pure (.ok w)
    | .none => do return .err (← k [])
    | _ => stuck)
  else if m = "map_err" then (match v with
    | .ok w => pure (.ok w)
    | .err w => do return .err (← k [w])
    | _ => stuck)
  else stuck

def bindParams : Rs → List (V X) → Option (Env X)
  | .nil, [] => .some []
  | .cons p ps, v :: vs => match matchPat p v .none, bindParams ps vs with
    | .some b, .some c => .some (c ++ b)
    | _, _ => .none
  | _, _ => .none

/-- The place that `&mut a` borrows. Indices must be known variables. -/
def placeOf (env : Env X) : Rs → Option (String × List Step)
  | .var x => .some (x, [])
  | .field a f => (placeOf env a).map fun (x, p) => (x, p ++ [.field f])
  | .index a (.var i) => match placeOf env a, lookup i env with
    | .some (x, p), .some (.nat n) => .some (x, p ++ [.index n])
    | _, _ => .none
  | _ => .none

/-! ## The evaluator -/

mutual
/-- An expression or statement. `let` extends the environment. -/
def eval (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) : Rs → Env X → Ev X E (V X × Env X)
  | .var x, env => do return (← orStuck (lookup x env), env)
  | .path p, env => match G.const p with
    | .some v => pure (v, env)
    | .none => pure (if p = "None" then .none else .tag p, env)
  | .str s, env => pure (.str s, env)
  | .bool b, env => pure (.bool b, env)
  | .int n _, env => pure (.nat n, env)
  | .addr a, env => eval G deep a env
  | .semi a, env => do let (_, env) ← eval G deep a env; return (.unit, env)
  | .tup as, env => do
    let (vs, muts, env) ← args G deep as env
    if muts = [] then return (match vs with | [] => .unit | vs => .tup vs, env) else stuck
  | .arr as, env => do
    let (vs, muts, env) ← args G deep as env
    if muts = [] then return (.list vs, env) else stuck
  | .field a f, env => do
    let (v, env) ← eval G deep a env
    if f = "await" then await G deep v env else return (← orStuck (fieldOf f v), env)
  | .not a, env => do
    let (v, env) ← eval G deep a env
    match v with | .bool b => return (.bool (!b), env) | _ => stuck
  | .and a b, env => do
    let (v, env) ← eval G deep a env
    match v with | .bool x => if x then eval G deep b env else return (.bool false, env) | _ => stuck
  | .or a b, env => do
    let (v, env) ← eval G deep a env
    match v with | .bool x => if x then return (.bool true, env) else eval G deep b env | _ => stuck
  | .bin op a b, env => do
    let (v, env) ← eval G deep a env
    let (w, env) ← eval G deep b env
    if op = "==" then return (.bool (← orStuck (eqV v w)), env)
    else if op = "!=" then return (.bool (!(← orStuck (eqV v w))), env)
    else if op = "+" then (match v, w with
      | .nat m, .nat n => return (.nat (m + n), env)
      | .instant, .dur n => return (.deadline n, env)
      | _, _ => stuck)
    else stuck
  | .cast a (.ty t .nil), env => do
    let (v, env) ← eval G deep a env
    if t = "i64" then (match v with
      | .nat n => return (.int (wrap64 n), env)
      -- `i32` to `i64` keeps the number.
      | .int i => return (.int i, env)
      | _ => stuck)
    else stuck
  | .struct n fs base, env => do
    let (vs, env) ← inits G deep fs env
    if base = .nil then return (.struct (structName n) (inOrder n vs), env)
    -- `..Default::default()`
    else if base = .call (.var "Default::default") .nil then
      match G.default n with
      | .some (.struct m gs) =>
        if m = structName n then
          return (.struct m (← orStuck (vs.foldl (fun gs p => gs.bind (replace p.1 p.2)) (.some gs))), env)
        else stuck
      | _ => stuck
    else stuck
  | .ite (.letc p e) t f, env => match e with
    | .addrMut a => match placeOf env a with
      | .some (x, path) => do
        let v ← orStuck ((lookup x env).bind (readAt path))
        match matchPat p v (.some (.place x path)) with
        | .some b => do let (w, env') ← eval G deep t (b ++ env); return (w, leave env.length env')
        | .none => do let _ ← orStuck (matchPat p v (.some .fails)); eval G deep f env
      | .none => stuck
    | e => do
      let (v, env) ← eval G deep e env
      match matchPat p v .none with
      | .some b => do let (w, env') ← eval G deep t (b ++ env); return (w, leave env.length env')
      | .none => do let _ ← orStuck (matchPat p v (.some .fails)); eval G deep f env
  | .ite c t f, env => do
    let (v, env) ← eval G deep c env
    match v with | .bool x => if x then eval G deep t env else eval G deep f env | _ => stuck
  | .mtch e as, env => do
    let (v, env) ← eval G deep e env
    arms G deep v as env
  | .tryE a, env => do
    let (v, env) ← eval G deep a env
    match v with
    | .some w | .ok w => return (w, env)
    | .none => exit (.none, env)
    | .err w => exit (.err w, env)
    | _ => stuck
  | .ret a, env => do
    let r ← eval G deep a env
    exit r
  | .assign a e, env => do
    let (v, env) ← eval G deep e env
    match a with
    | .deref (.var x) => return (.unit, ← orStuck (replace x v env))
    | .field (.var x) f => match lookup x env with
      | .some (.loc y path) => do
        let w ← orStuck ((lookup y env).bind (writeAt (path ++ [.field f]) v))
        return (.unit, ← orStuck (replace y w env))
      | .some w => do return (.unit, ← orStuck ((withField f v w).bind fun w => replace x w env))
      | .none => stuck
    | _ => stuck
  | .opAssign op (.var x) e, env => do
    let (v, env) ← eval G deep e env
    match lookup x env, v with
    | .some (.nat m), .nat n => if op = "+" then return (.unit, ← orStuck (replace x (.nat (m + n)) env)) else stuck
    | _, _ => stuck
  | .letS p _ i .nil, env => do
    let (v, env) ← eval G deep i env
    return (.unit, (← orStuck (matchPat p v .none)) ++ env)
  | .blk ss, env => do
    let (v, env') ← seq G deep ss env
    return (v, leave env.length env')
  | .forE p it b, env => do
    let (v, env) ← eval G deep it env
    match v with
    | .list vs => do
      let env ← loop (fun v env => do
        let b' ← orStuck (matchPat p v .none)
        let (_, env') ← eval G deep b (b' ++ env)
        return leave env.length env') vs env
      return (.unit, env)
    | _ => stuck
  | .clos ps b, env => pure (.clos ps b, env)
  | .call (.path c) (.cons a .nil), env => do
    let (v, env) ← eval G deep a env
    if c = "Some" then return (.some v, env)
    else if c = "Ok" then return (.ok v, env)
    else if c = "Err" then return (.err v, env)
    else return (.con c v, env)
  | .call (.var f) as, env =>
    -- A local name would hide the function.
    if (lookup f env).isSome then stuck
    else if f = "async block" then (match as with | .blk b => pure (.block (.blk b) env.length, env) | _ => stuck)
    else if isLog f then pure (.handle f, env)
    else if f = "mem::take" then (match as with
      | .cons (.var x) .nil => match lookup x env with
        | .some (.list vs) => do return (.list vs, ← orStuck (replace x (.list []) env))
        | _ => stuck
      | _ => stuck)
    else do
      let (vs, muts, env) ← args G deep as env
      if f = "tokio::join!" then
        match vs, muts with
        | [a, b], [] => do
          let (v, env) ← beside (await G deep a env) (await G deep b env)
          let (w, env) ← await G deep b env
          return (.tup [v, w], env)
        | _, _ => stuck
      else function G f vs muts env
  | .mcall r m .nil (.cons (.clos ps b) .nil), env => do
    let run := fun env (vs : List (V X)) => do
      let b' ← orStuck (bindParams ps vs)
      let (v, _) ← eval G deep b (b' ++ env)
      return v
    if m = "next_if" then
      match r with
      | .var x => match lookup x env with
        | .some (.list []) => return (.none, env)
        | .some (.list (v :: vs)) => do
          match ← run env [v] with
          | .bool true => return (.some v, ← orStuck (replace x (.list vs) env))
          | .bool false => return (.none, env)
          | _ => stuck
        | _ => stuck
      | _ => stuck
    else do
      let (v, env) ← eval G deep r env
      match v with
      -- The task-local that holds the trace. Its closures only touch the trace.
      | .tag t => method G (.tag t) m [.clos ps b] [] env
      | v => do return (← withClosure m v (run env), env)
  | .mcall r m .nil as, env =>
    if m = "map" then
      -- `x.map(f)` with a function by name
      match as with
      | .cons (.var f) .nil => do
        let (v, env) ← eval G deep r env
        match v with
        | .some w => do return (.some (← orStuck (G.pure .unit f [w])), env)
        | .none => return (.none, env)
        | _ => stuck
      | _ => stuck
    else if m = "unwrap_or_default" then do
      let (v, env) ← eval G deep r env
      return (← orStuck (unwrapDefault G.default (origin r) v), env)
    else if changes m then match r with
      | .var x => do
        let (vs, muts, env) ← args G deep as env
        let v ← orStuck (lookup x env)
        if muts = [] then
          match change m v vs with
          | .some (v, u) => return (u, ← orStuck (replace x v env))
          | .none => return (.unit, ← orStuck ((G.mutating v m vs).bind fun v => replace x v env))
        else stuck
      | _ => stuck
    else do
      let (v, env) ← eval G deep r env
      let (vs, muts, env) ← args G deep as env
      match v, vs with
      -- `ACTIVE.scope(cell, future)` runs the future.
      | .tag t, [_, .block b n] => if t = "ACTIVE" ∧ m = "scope" then return (.block b n, env) else stuck
      | v, vs => method G v m vs muts env
  | _, _ => stuck
/-- The statements of a block. The value is that of the last one. -/
def seq (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) : Rs → Env X → Ev X E (V X × Env X)
  | .nil, env => pure (.unit, env)
  | .cons s r, env => do
    let (v, env) ← eval G deep s env
    if r = .nil then return (v, env) else seq G deep r env
  | _, _ => stuck
/-- Arguments, left to right, and the names of the variables passed as `&mut`. -/
def args (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) :
    Rs → Env X → Ev X E (List (V X) × List String × Env X)
  | .nil, env => pure ([], [], env)
  | .cons (.addrMut (.var x)) r, env => do
    let v ← orStuck (lookup x env)
    let (vs, muts, env) ← args G deep r env
    return (v :: vs, x :: muts, env)
  | .cons a r, env => do
    let (v, env) ← eval G deep a env
    let (vs, muts, env) ← args G deep r env
    return (v :: vs, muts, env)
  | _, _ => stuck
/-- The fields of a struct expression, in the order they are written. `Default::default()` is that of the field. -/
def inits (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) :
    Rs → Env X → Ev X E (List (String × V X) × Env X)
  | .nil, env => pure ([], env)
  | .cons (.init f e) r, env => do
    let (v, env) ← (if e = .call (.var "Default::default") .nil then do
        let d ← orStuck (G.default f)
        return (d, env)
      else eval G deep e env : Ev X E (V X × Env X))
    let (vs, env) ← inits G deep r env
    return ((f, signed f v) :: vs, env)
  | _, _ => stuck
def arms (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (v : V X) : Rs → Env X → Ev X E (V X × Env X)
  | .cons (.arm p .nil b) r, env => match matchPat p v .none with
    | .some b' => do let (w, env') ← eval G deep b (b' ++ env); return (w, leave env.length env')
    | .none => do let _ ← orStuck (matchPat p v (.some .fails)); arms G deep v r env
  | _, _ => stuck
end

/-- `n` bounds how deep `async` blocks are nested. The text needs one level. -/
def evalN (G : World X E) : Nat → Rs → Env X → Ev X E (V X × Env X)
  | 0 => fun _ _ => stuck
  | n+1 => eval G (evalN G n)

/-! ## Functions -/

def params : Rs → List (V X) → Option (Env X)
  | .nil, [] => .some []
  | .cons (.param p _) r, v :: vs => match matchPat p v .none, params r vs with
    | .some b, .some c => .some (b ++ c)
    | _, _ => .none
  | _, _ => .none

/-- The parameters of type `&mut T`. -/
def mutParams : Rs → List String
  | .cons (.param (.var x) (.addrMut _)) r => x :: mutParams r
  | .cons _ r => mutParams r
  | _ => []

/-- Call a parsed function. For an `async fn` this is what `.await` runs. The first argument of a method is `self`. -/
def run (G : World X E) (f : Rs) (as : List (V X)) : M E Empty (V X × List (V X)) :=
  match f with
  | .fn _ ps _ b => match params ps as with
    | .some env => do
      let (v, env') ← catching (evalN G 2 b env)
      return (v, ← orStuck ((mutParams ps).mapM fun x => lookup x (leave env.length env')))
    | .none => stuck
  | _ => stuck

/-- The value of a parsed constant. -/
def constant (G : World X E) : Rs → M E Empty (V X)
  | .const _ _ e => do
    let (v, _) ← catching (evalN G 1 e [])
    return v
  | _ => stuck

end
end ServerProof
