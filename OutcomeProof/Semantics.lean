import OutcomeProof.Attr
import OutcomeProof.Source
import ColdProof.Semantics

/-!
# A small evaluator for `vm_ranker.rs` and `Scorer::run`

Values, integer types and the abstract `f64` are those of `Bridge`, so that the parsed cold start of `ColdProof` can be
called from here. New are remote calls.

* **Calls that leave.** A call of a service, of a function outside the parsed texts that may fail, or of a metric is an
  `Event`. `World.ask` answers it, and may use all earlier events. An answer is a value, a panic, or `silent`: the call never
  comes back. So a theorem for every `World` covers services with state, errors, timeouts that the client turns into errors,
  and calls that hang.
* **`async`.** A call of an `async fn` gives a future and does nothing else. `.await` runs it. `tokio::join!` runs its first
  block and then its second. If either never ends, so does the join. A panic in the second block wins over a first block that
  hangs. The real order of the two blocks is not modelled.
* **Closures.** All closures of a chain run at once, one over all elements and then the next. That is what Rust does only
  if they have no effect, so one that has is `stuck`.
* **`Default::default()`.** As the base of `PostCandidate { .. }` it is `World.blank`. For any other struct the fields that
  were not written cannot be read.
* **`collect`** builds a list. A `let` with a type turns it into an `Option` of a list or into a map.
* **Text and casts.** `format!` keeps its pattern and arguments and is not a string. `as i64` and `as f32` keep their
  argument. No theorem looks inside, and the evaluator cannot read them either.

`stuck` means that this file gives no meaning. References are the values they point to. The text is assumed to have passed
`rustc`. This is a definition: `checks/RankerOutcome.py` compares it with rustc on samples, and it is not proved against Rust.
-/
namespace OutcomeProof
open Bridge (Rs Val FloatModel assoc setAssoc)
variable {F α β : Type}

/-! ## Outcomes -/

structure Event (F : Type) where
  name : String
  args : List (Val F)

/-- What has happened: the calls that left, oldest first, and the tick of `ColdProof`. -/
structure Past (F : Type) where
  calls : List (Event F) := []
  tick : Nat := 0

inductive Out (F α : Type)
  | ok (a : α) (h : Past F)
  | panic (h : Past F)
  | never (h : Past F)
  | stuck (why : String)

def M (F α : Type) := Past F → Out F α

namespace M
def pure (a : α) : M F α := fun h => .ok a h
def bind (m : M F α) (f : α → M F β) : M F β := fun h => match m h with
  | .ok a h => f a h
  | .panic h => .panic h
  | .never h => .never h
  | .stuck w => .stuck w
end M

instance : Monad (M F) where
  pure := M.pure
  bind := M.bind

theorem M.pure_eq (a : α) (h : Past F) : (Pure.pure a : M F α) h = .ok a h := rfl
theorem M.bind_eq (m : M F α) (f : α → M F β) (h : Past F) : (m >>= f) h = match m h with
  | .ok a h => f a h | .panic h => .panic h | .never h => .never h | .stuck w => .stuck w := rfl

instance : LawfulMonad (M F) := LawfulMonad.mk'
  (id_map := fun m => by funext h; show M.bind m (fun a => M.pure a) h = _; unfold M.bind M.pure; cases m h <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun m f g => by
    funext h
    show M.bind (M.bind m f) g h = M.bind m (fun a => M.bind (f a) g) h
    unfold M.bind; cases m h <;> rfl)

def stuck (w : String) : M F α := fun _ => .stuck w
def panic : M F α := fun h => .panic h
def need (w : String) : Option α → M F α
  | some a => pure a
  | none => stuck w

@[simp] theorem stuck_bind (w : String) (f : α → M F β) : (stuck w >>= f) = stuck w := rfl
@[simp] theorem panic_bind (f : α → M F β) : (panic >>= f) = panic := rfl

/-- How a call ended. -/
inductive Reply (α : Type)
  | gave (a : α)
  | panics
  | silent
  deriving DecidableEq, Repr

def Reply.map (f : α → β) : Reply α → Reply β
  | .gave a => .gave (f a)
  | .panics => .panics
  | .silent => .silent

/-- Record a call and take its answer. -/
def call (e : Event F) (answer : List (Event F) → Reply α) : M F α := fun h =>
  let h' := { h with calls := h.calls ++ [e] }
  match answer h.calls with
  | .gave a => .ok a h'
  | .panics => .panic h'
  | .silent => .never h'

abbrev Fn (F : Type) := List (Val F) → M F (Val F)

/-- What the texts are linked against. -/
structure World (F : Type) where
  fm : FloatModel F
  /-- `PostCandidate::default()` -/
  blank : Val F
  /-- Functions and methods with a parsed text, or with a meaning proved elsewhere. A receiver is the first argument. -/
  fns : List (String × Fn F) := []
  /-- Functions and methods that always return, and whose answer depends on the arguments only. -/
  pures : String → List (Val F) → Option (Val F) := fun _ _ => none
  /-- All other calls. -/
  ask : String → List (Val F) → Option (List (Event F) → Reply (Val F)) := fun _ _ => none

/-! ## Values -/

abbrev Env (F : Type) := List (String × Val F)

def usz (n : Nat) : Val F := .int .usize (n : Int)
def u64 (n : Nat) : Val F := .int .u64 (n : Int)
def okV (v : Val F) : Val F := .ctor "Ok" [v]
def errV (v : Val F) : Val F := .ctor "Err" [v]
def optV (e : α → Val F) : Option α → Val F
  | none => .none
  | some a => .some (e a)

def store (x : String) (v : Val F) : Env F → Option (Env F)
  | [] => none
  | (y, u) :: s => if y = x then some ((y, v) :: s) else (store x v s).map ((y, u) :: ·)

def leave (n : Nat) (s : Env F) : Env F := s.drop (s.length - n)

def truth : Val F → M F Bool
  | .bool b => pure b
  | _ => stuck "bool"

/-! ### Maps with `u64` keys -/

/-- The entry for `k`. -/
def mapFind (k : Int) : List (Val F × Val F) → Option (Val F)
  | [] => none
  | (.int _ a, v) :: r => if a = k then some v else mapFind k r
  | _ :: r => mapFind k r

def mapDrop (k : Int) : List (Val F × Val F) → List (Val F × Val F)
  | [] => []
  | (.int t a, v) :: r => if a = k then mapDrop k r else (.int t a, v) :: mapDrop k r
  | p :: r => p :: mapDrop k r

/-- `collect` into a map: a later pair replaces an earlier one with the same key. -/
def mapFrom : List (Val F) → List (Val F × Val F) → Option (List (Val F × Val F))
  | [], m => some m
  | .tup [.int .u64 k, v] :: r, m => mapFrom r ((.int .u64 k, v) :: mapDrop k m)
  | _, _ => none

/-- `collect` into an `Option`: `None` if one element is `None`. -/
def allSome : List (Val F) → Option (Option (List (Val F)))
  | [] => some (some [])
  | .none :: _ => some none
  | .some v :: r => (allSome r).map (Option.map (v :: ·))
  | _ => none

/-- What a `let` with this type makes of a collected list. -/
def coerce : Rs → Val F → M F (Val F)
  | .nil, v => pure v
  | .ty n _, v =>
    if n = "Vec" then match v with | .list _ => pure v | _ => stuck "Vec"
    else if n = "Option" then match v with
      | .list vs => need "collect" ((allSome vs).map (optV .list))
      | _ => stuck "Option"
    else if n = "FxHashMap" then match v with
      | .list vs => need "collect" ((mapFrom vs []).map .map)
      | _ => stuck "map"
    else stuck "type"
  | _, _ => stuck "type"

/-! ### Operators -/

def binary (fm : FloatModel F) (op : String) : Val F → Val F → Option (Val F)
  | .int a x, .int b y => (Bridge.unify a b).bind fun _ =>
      if op = ">" then some (.bool (decide (y < x))) else if op = "==" then some (.bool (decide (x = y))) else none
  | .flt x, .flt y => if op = ">" then some (.bool (fm.lt y x)) else none
  | _, _ => none

/-- `a |= b` on `bool`, and `+=` on a counter. A counter here goes up once for each element of a slice, so it fits. -/
def update (op : String) : Val F → Val F → Option (Val F)
  | .bool a, .bool b => if op = "|" then some (.bool (a || b)) else none
  | .int a x, .int b y => (Bridge.unify a b).bind fun t => if op = "+" then some (.int t (x + y)) else none
  | _, _ => none

/-- `vs[i]` -/
def index : Val F → Val F → M F (Val F)
  | .list vs, .int .usize i => match vs[i.toNat]? with | some v => pure v | none => panic
  | _, _ => stuck "index"

/-! ### Patterns -/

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
  | .tup ps, .tup vs => bindPats ps vs
  | .path p, v => if p = "None" then match v with
      | .none => some (some [])
      | .some _ => some none
      | _ => none
    else none
  | .call (.path p) ps, v =>
    if p = "Some" then match v with
      | .none => some none
      | .some u => bindPats ps [u]
      | _ => none
    else if p = "Ok" ∨ p = "Err" then match v with
      | .ctor q vs => if q = p then bindPats ps vs else if q = "Ok" ∨ q = "Err" then some none else none
      | _ => none
    else none
  | _, _ => none
def bindPats : Rs → List (Val F) → Match F
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
end

/-! ## Closures -/

inductive Arg (F : Type)
  | val (v : Val F)
  | fn (f : Fn F)

/-- A closure may read and may panic. If it does more it is `stuck`. -/
def silent (m : M F α) : M F α := fun h => match m h with
  | .ok a h' => if h'.calls.length = h.calls.length ∧ h'.tick = h.tick then .ok a h else .stuck "effect in a closure"
  | .panic _ => .panic h
  | .never _ => .stuck "effect in a closure"
  | .stuck w => .stuck w

def mapF (f : Fn F) : List (Val F) → M F (List (Val F))
  | [] => pure []
  | v :: vs => do let u ← f [v]; let us ← mapF f vs; pure (u :: us)

/-! ## The library -/

abbrev Meth (F : Type) := Val F → List (Arg F) → M F (Val F)

namespace Lib
/-- Borrows, copies and iterators are the value itself. -/
def same : Meth F
  | v, [] => pure v
  | _, _ => stuck "arguments"
/-- `Option::iter` too. -/
def iter : Meth F
  | .list vs, [] => pure (.list vs)
  | .some v, [] => pure (.list [v])
  | .none, [] => pure (.list [])
  | _, _ => stuck "iter"
def first : Meth F
  | .list vs, [] => pure (optV id vs.head?)
  | _, _ => stuck "first"
def len : Meth F
  | .list vs, [] => pure (usz vs.length)
  | _, _ => stuck "len"
def isEmpty : Meth F
  | .list vs, [] => pure (.bool vs.isEmpty)
  | .str s, [] => pure (.bool (decide (s = "")))
  | _, _ => stuck "is_empty"
def isSome : Meth F
  | .some _, [] => pure (.bool true)
  | .none, [] => pure (.bool false)
  | _, _ => stuck "is_some"
def expect : Meth F
  | .some v, [.val _] => pure v
  | .none, [.val _] => panic
  | _, _ => stuck "expect"
def or : Meth F
  | .some v, [.val _] => pure (.some v)
  | .none, [.val v] => pure v
  | _, _ => stuck "or"
def orElse : Meth F
  | .some v, [.fn _] => pure (.some v)
  | .none, [.fn f] => f []
  | _, _ => stuck "or_else"
def andThen : Meth F
  | .some v, [.fn f] => f [v]
  | .none, [.fn _] => pure .none
  | _, _ => stuck "and_then"
/-- `bool::then` -/
def then_ : Meth F
  | .bool b, [.fn f] => if b then do let v ← f []; pure (.some v) else pure .none
  | _, _ => stuck "then"
/-- `Option::flatten`. What is inside has to be an `Option`, so a list there was collected into one. -/
def flatten : Meth F
  | .none, [] => pure .none
  | .some (.list vs), [] => need "collect" ((allSome vs).map (optV .list))
  | _, _ => stuck "flatten"
def map : Meth F
  | .some v, [.fn f] => do let v ← f [v]; pure (.some v)
  | .none, [.fn _] => pure .none
  | .list vs, [.fn f] => do let vs ← mapF f vs; pure (.list vs)
  | _, _ => stuck "map"
def mapErr : Meth F
  | .ctor n vs, [.fn f] => if n = "Ok" then pure (.ctor n vs) else if n = "Err" then do let e ← f vs; pure (errV e) else stuck "map_err"
  | _, _ => stuck "map_err"
/-- `Option::filter` -/
def filter : Meth F
  | .some v, [.fn f] => do let b ← f [v]; let b ← truth b; pure (if b then .some v else .none)
  | .none, [.fn _] => pure .none
  | _, _ => stuck "filter"
end Lib

def methods : List (String × Meth F) :=
  [("iter", Lib.iter), ("into_iter", Lib.iter), ("collect", Lib.same), ("cloned", Lib.same), ("copied", Lib.same),
   ("clone", Lib.same), ("as_ref", Lib.same), ("as_deref", Lib.same), ("into", Lib.same), ("first", Lib.first), ("len", Lib.len),
   ("is_empty", Lib.isEmpty), ("is_some", Lib.isSome), ("expect", Lib.expect), ("or", Lib.or), ("or_else", Lib.orElse),
   ("and_then", Lib.andThen), ("then", Lib.then_), ("flatten", Lib.flatten), ("map", Lib.map), ("map_err", Lib.mapErr),
   ("filter", Lib.filter)]

/-- Functions of the library, `format!` and the log. -/
def builtin (g : String) (vs : List (Val F)) : Option (Val F) :=
  if g = "tracing::warn!" then some (.tup [])
  else if g = "format!" then some (.ctor "format!" vs)
  else if g = "%" then some (.tup vs)
  else if g = "Vec::new" then some (.list [])
  else if g = "Box::new" then vs.head?
  else none

/-- The `async` methods that the texts call. `checks/RankerOutcome.py` confirms the markers. -/
def asyncs : List String := ["rank", "rank_with_cached_critic", "predict", "candidate_topics", "post_labels", "score"]

/-- A call that was made and not awaited. -/
def future (m : String) (vs : List (Val F)) : Val F := .ctor "future" (.str m :: vs)

/-- A linked function, a function that only computes, or a call that leaves. -/
def dispatch (W : World F) (own : Bool) (g : String) (vs : List (Val F)) : M F (Val F) :=
  match if own then assoc g W.fns else none with
  | some f => f vs
  | none => match W.pures g vs with
    | some v => pure v
    | none => match W.ask g vs with
      | some answer => call ⟨g, vs⟩ answer
      | none => stuck g

/-- `self.rank(..)` is the parsed `rank`. `client.rank(..)` is a service. -/
def ours : List (Val F) → Bool
  | .ctor "client" _ :: _ => false
  | _ => true

def await (W : World F) : Val F → M F (Val F)
  | .ctor "future" (.str m :: vs) => dispatch W (ours vs) m vs
  | _ => stuck "await"

/-- `tokio::join!`: see the head of this file. -/
def both (a b : M F (Val F)) : M F (Val F) := fun h => match a h with
  | .ok v h => match b h with
    | .ok w h => .ok (.tup [v, w]) h
    | .panic h => .panic h
    | .never h => .never h
    | .stuck w => .stuck w
  | .panic h => .panic h
  | .never h => match b h with
    | .ok _ h | .never h => .never h
    | .panic h => .panic h
    | .stuck w => .stuck w
  | .stuck w => .stuck w

/-! ## Evaluation -/

/-- The function goes on with these variables, or has returned. -/
inductive Flow (F α : Type)
  | val (a : α) (s : Env F)
  | ret (v : Val F)

def go (a : α) (s : Env F) : M F (Flow F α) := pure (.val a s)

def next (m : M F (Flow F α)) (f : α → Env F → M F (Flow F β)) : M F (Flow F β) :=
  m >>= fun | .val a s => f a s | .ret v => pure (.ret v)

/-- Leave a block. -/
def Flow.pop (n : Nat) : Flow F α → Flow F α
  | .val a s => .val a (leave n s)
  | .ret v => .ret v

def within (s : Env F) (m : M F (Flow F α)) : M F (Flow F α) := m >>= fun r => pure (r.pop s.length)

/-- The value of an `async` block or a closure. `return` is not used in them. -/
def alone (m : M F (Flow F (Val F))) : M F (Val F) := m >>= fun | .val v _ => pure v | .ret _ => stuck "return"

def enclose (ps : Rs) (run : Env F → M F (Flow F (Val F))) (s : Env F) : Fn F := fun vs =>
  match bindPats ps vs with
  | some (some bs) => silent (alone (run (bs ++ s)))
  | _ => stuck "closure"

/-- One round of a loop. `x` names the element `o`, which the body may change, and `p` takes `b`. -/
def lap (x : String) (p : Rs) (run : Env F → M F (Flow F (Val F))) (o b : Val F) (s : Env F) : M F (Flow F (Val F)) :=
  match bindPat p b with
  | some (some bs) => next (run (bs ++ (x, o) :: s)) fun _ t => match assoc x t with
    | some o => go o (leave s.length t)
    | none => stuck "for"
  | _ => stuck "for"

/-- `for` over `xs.iter_mut()` zipped with a list. It gives the new elements. -/
def loop (x : String) (p : Rs) (run : Env F → M F (Flow F (Val F))) : List (Val F × Val F) → Env F → M F (Flow F (List (Val F)))
  | [], s => go [] s
  | (o, b) :: r, s => next (lap x p run o b s) fun o s => next (loop x p run r s) fun os s => go (o :: os) s

/-- The field of a struct. -/
def fieldOf (f : String) : Val F → Option (Val F)
  | .struct _ fs => assoc f fs
  | _ => none

def setField (f : String) (v : Val F) : Val F → Option (Val F)
  | .struct n fs => (setAssoc f v fs).map (.struct n)
  | _ => none

/-- `S { fs, ..Default::default() }` -/
def rest (W : World F) (n : String) (fs : List (String × Val F)) : Option (Val F) :=
  if n = "PostCandidate" then fs.foldlM (fun v p => setField p.1 p.2 v) W.blank else some (.struct n fs)

/-- `Params::get` -/
def param (p : String) : Val F → Option (Val F)
  | .struct "Params" fs => assoc p fs
  | _ => none

def ints : Val F → Val F → Option (Val F)
  | .int _ a, .int .usize b => some (.list ((List.range (b.toNat - a.toNat)).map fun i => usz (a.toNat + i)))
  | _, _ => none

abbrev Tasks (F : Type) := List (String × M F (Val F))

def vals : List (Arg F) → Option (List (Val F))
  | [] => some []
  | .val v :: r => (vals r).map (v :: ·)
  | _ => none

mutual
def eval (W : World F) : Rs → Env F → M F (Flow F (Val F))
  | .int n suf, s => if suf = "" then go (.int .lit n) s else stuck "suffix"
  | .flt m e, s => go (.flt (W.fm.lit m e)) s
  | .str x, s => go (.str x) s
  | .bool b, s => go (.bool b) s
  | .var x, s => need x (assoc x s) >>= fun v => go v s
  | .path p, s => if p = "None" then go .none s else stuck p
  | .addr a, s => eval W a s
  | .semi a, s => next (eval W a s) fun _ s => go (.tup []) s
  | .not a, s => next (eval W a s) fun v s => truth v >>= fun b => go (.bool !b) s
  | .and a b, s => next (eval W a s) fun v s => truth v >>= fun x => if x then eval W b s else go (.bool false) s
  | .or a b, s => next (eval W a s) fun v s => truth v >>= fun x => if x then go (.bool true) s else eval W b s
  | .bin op a b, s => next (eval W a s) fun v s => next (eval W b s) fun w s => need op (binary W.fm op v w) >>= fun v => go v s
  | .cast a (.ty t .nil), s => if t = "i64" ∨ t = "f32" then next (eval W a s) fun v s => go (.ctor "as" [.str t, v]) s else stuck "as"
  | .field a f, s => next (eval W a s) fun v s =>
      if f = "await" then await W v >>= fun v => go v s else need f (fieldOf f v) >>= fun v => go v s
  | .index a i, s => next (eval W a s) fun v s => next (eval W i s) fun i s => index v i >>= fun v => go v s
  | .range a b, s => next (eval W a s) fun a s => next (eval W b s) fun b s => need "range" (ints a b) >>= fun v => go v s
  | .tup es, s => next (args W es s) fun as s => need "tuple" (vals as) >>= fun vs => go (.tup vs) s
  | .rep e n, s => next (eval W e s) fun v s => next (eval W n s) fun n s => match n with
      | .int .usize n => go (.list (List.replicate n.toNat v)) s
      | _ => stuck "vec!"
  | .struct n fs .nil, s => next (inits W fs s) fun fs s => go (.struct n fs) s
  | .struct n fs (.call (.var "Default::default") .nil), s => next (inits W fs s) fun fs s => need n (rest W n fs) >>= fun v => go v s
  | .call (.path p) as, s => next (args W as s) fun as s => match vals as with
      | some [v] => if p = "Some" then go (.some v) s else if p = "Ok" then go (okV v) s else if p = "Err" then go (errV v) s else stuck p
      | _ => stuck p
  | .call (.var g) as, s => next (args W as s) fun as s => need g (vals as) >>= fun vs => match builtin g vs with
      | some v => go v s
      | none => dispatch W true g vs >>= fun v => go v s
  | .mcall r m _ as, s =>
      if m = "get" then match as with
        | .cons (.path p) .nil => next (eval W r s) fun v s => need p (param p v) >>= fun v => go v s
        | _ => stuck "get"
      -- `HashMap::remove` changes the variable
      else if m = "remove" then match r with
        | .var x => next (args W as s) fun as s => match assoc x s, as with
          | some (.map es), [.val (.int .u64 k)] => need x (store x (.map (mapDrop k es)) s) >>= fun s => go (optV id (mapFind k es)) s
          | _, _ => stuck "remove"
        | _ => stuck "remove"
      -- `self.update(&mut *x, e)`: the linked function gives the new value of `x`
      else if m = "update" then match as with
        | .cons (.var x) (.cons e .nil) => next (eval W r s) fun o s => next (eval W e s) fun v s =>
            need x (assoc x s) >>= fun c => dispatch W true m [o, c, v] >>= fun c => need x (store x c s) >>= fun s => go (.tup []) s
        | _ => stuck "update"
      else next (eval W r s) fun v s => next (args W as s) fun as s => match assoc m methods with
        | some f => f v as >>= fun v => go v s
        | none => need m (vals as) >>= fun vs =>
          if asyncs.contains m then go (future m (v :: vs)) s else dispatch W true m (v :: vs) >>= fun v => go v s
  | .letc p e, s => next (eval W e s) fun v s => match bindPat p v with
      | some (some bs) => go (.bool true) (bs ++ s)
      | some none => go (.bool false) s
      | none => stuck "if let"
  | .ite c a b, s => within s (next (eval W c s) fun v s => truth v >>= fun x => if x then eval W a s else eval W b s)
  | .mtch e as, s => next (eval W e s) fun v s => arms W as v s
  | .blk ss, s => within s (seq W ss [] s)
  | .ret e, s => next (eval W e s) fun v _ => pure (.ret v)
  | .assign (.field (.var x) f) e, s => next (eval W e s) fun v s =>
      need f ((assoc x s).bind (setField f v)) >>= fun o => need x (store x o s) >>= fun s => go (.tup []) s
  | .opAssign op (.field (.var x) f) e, s => next (eval W e s) fun v s =>
      need f ((assoc x s).bind fun o => (fieldOf f o).bind fun u => (update op u v).bind fun u => setField f u o) >>= fun o =>
        need x (store x o s) >>= fun s => go (.tup []) s
  | .opAssign op (.var x) e, s => next (eval W e s) fun v s =>
      need x ((assoc x s).bind fun u => (update op u v).bind fun u => store x u s) >>= fun s => go (.tup []) s
  | .forE (.tup (.cons p (.cons q .nil))) (.mcall a "zip" _ (.cons b .nil)) body, s =>
      match a, b, p, q with
      -- `for (x, p) in xs.iter_mut().zip(b)`
      | .mcall (.var xs) "iter_mut" _ .nil, b, .var x, q => next (eval W b s) fun v s => match assoc xs s, v with
        | some (.list os), .list vs => next (loop x q (eval W body) (os.zip vs) s) fun new s =>
            need xs (store xs (.list (new ++ os.drop vs.length)) s) >>= fun s => go (.tup []) s
        | _, _ => stuck "for"
      -- `for (p, x) in a.zip(xs.iter_mut())`
      | a, .mcall (.var xs) "iter_mut" _ .nil, p, .var x => next (eval W a s) fun v s => match assoc xs s, v with
        | some (.list os), .list vs => next (loop x p (eval W body) (os.zip vs) s) fun new s =>
            need xs (store xs (.list (new ++ os.drop vs.length)) s) >>= fun s => go (.tup []) s
        | _, _ => stuck "for"
      | _, _, _, _ => stuck "for"
  | _, _ => stuck "syntax"

def args (W : World F) : Rs → Env F → M F (Flow F (List (Arg F)))
  | .nil, s => go [] s
  | .cons h r, s => match h with
    | .clos ps b => next (args W r s) fun as s => go (.fn (enclose ps (eval W b) s) :: as) s
    -- `map(Ok)`
    | .path "Ok" => next (args W r s) fun as s => go (.fn (fun | [v] => pure (okV v) | _ => stuck "Ok") :: as) s
    -- a named argument of a log line
    | .init _ e => next (eval W e s) fun v s => next (args W r s) fun as s => go (.val v :: as) s
    | h => next (eval W h s) fun v s => next (args W r s) fun as s => go (.val v :: as) s
  | _, _ => stuck "arguments"

def inits (W : World F) : Rs → Env F → M F (Flow F (List (String × Val F)))
  | .nil, s => go [] s
  | .cons (.init f e) r, s => next (eval W e s) fun v s => next (inits W r s) fun fs s => go ((f, v) :: fs) s
  | _, _ => stuck "fields"

def arms (W : World F) : Rs → Val F → Env F → M F (Flow F (Val F))
  | .cons (.arm p g b) r, v, s => match bindPat p v with
    | some (some bs) => match g with
      | .nil => within s (eval W b (bs ++ s))
      | g => next (within s (eval W g (bs ++ s))) fun x s => truth x >>= fun x => if x then within s (eval W b (bs ++ s)) else arms W r v s
    | some none => arms W r v s
    | none => stuck "match"
  | _, _, _ => stuck "match"

/-- The statements of a block. `T` are its `async` blocks, each with the variables from where it was written. -/
def seq (W : World F) : Rs → Tasks F → Env F → M F (Flow F (Val F))
  | .nil, _, s => go (.tup []) s
  | .cons (.letS p ty i els) r, T, s => match i with
    | .call (.var "async block") b => match p with
      | .var x => seq W r ((x, alone (eval W b s)) :: T) s
      | _ => stuck "async"
    | .call (.var "tokio::join!") (.cons (.var a) (.cons (.var b) .nil)) => match assoc a T, assoc b T with
      | some a, some b => both a b >>= fun v => match bindPat p v with
        | some (some bs) => seq W r T (bs ++ s)
        | _ => stuck "let"
      | _, _ => stuck "join!"
    | i => next (eval W i s) fun v s => coerce ty v >>= fun v => match bindPat p v with
      | some (some bs) => seq W r T (bs ++ s)
      -- `else` of a `let` has to leave the function
      | some none => next (eval W els s) fun _ _ => stuck "let else"
      | none => stuck "let"
  | .cons h .nil, _, s => eval W h s
  | .cons h r, T, s => next (eval W h s) fun _ s => seq W r T s
  | _, _, _ => stuck "statements"
end

/-! ## Functions -/

def frame : Rs → List (Val F) → Option (Env F)
  | .nil, [] => some []
  | .cons (.param (.var x) _) ps, v :: vs => (frame ps vs).map ((x, v) :: ·)
  | _, _ => none

/-- A function gives the value of its body, or what it returned. -/
def done (m : M F (Flow F (Val F))) : M F (Val F) := m >>= fun | .val v _ | .ret v => pure v

/-- The last value of the variable `x`. Used for functions without `return`. -/
def last (x : String) (m : M F (Flow F (Val F))) : M F (Val F) := m >>= fun | .val _ s => need x (assoc x s) | .ret _ => stuck "return"

/-- The meaning of a parsed function. For an `async fn` this is what `.await` runs. -/
def callFn (W : World F) (f : Rs) : Fn F := fun vs => match f with
  | .fn _ ps _ body => match frame ps vs with
    | some e => done (eval W body e.reverse)
    | none => stuck "parameters"
  | _ => stuck "not a function"

/-- What a parsed function leaves in its parameter `x : &mut T`. -/
def leaves (W : World F) (f : Rs) (x : String) : Fn F := fun vs => match f with
  | .fn _ ps _ body => match frame ps vs with
    | some e => last x (eval W body e.reverse)
    | none => stuck "parameters"
  | _ => stuck "not a function"

open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `outcome` simp set. -/
elab "outcome_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [outcome] $(mkIdent (`_root_ ++ e))))

end OutcomeProof
