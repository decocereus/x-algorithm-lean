import TimelineProof.Syntax
import TimelineProof.Attr

/-!
# A small evaluator for the visibility rules and hydrators

**Values.** An enum value is `ctor` with its name and data. That includes `Option` and `Result`. A
`HashMap` is a list of entries with ID keys, and a lookup takes the first entry for a key. Only
lookups and `extend` are defined on it, so nothing can depend on its iteration order. References are
the values they point to. IDs are `Nat`, because the code only copies and compares them.

**Futures.** Calling an `async fn`, or `VfClient::get_result`, gives a `fut`: the value it will
produce and the client calls it will make. `.await` yields the value and appends the calls to the
log. A future that nobody awaits leaves no entry, as in Rust. `join` lists the calls of its first
future first. Their real order in time is not fixed, and no theorem uses it.

**Writes.** A write goes to a variable or to a field of one. `&mut e` as an expression is stuck. A
loop over `x.iter_mut().zip(e)` copies each element into the loop variable and back, and `zip` leaves
the rest of `x` alone. A closure that writes is stuck.

**No answer.** `stuck` means that the evaluator gives no meaning, so a theorem that states a result
excludes it. Unknown names, methods and operators are stuck. Types are ignored.

This is a definition. It is compared with rustc on samples and not proved against it.
-/
namespace TimelineProof
open Bridge (Rs)

inductive Val
  | nat (n : Nat)
  | bool (b : Bool)
  | str (s : String)
  | list (vs : List Val)
  | tup (vs : List Val)
  | map (es : List (Nat × Val))
  | ctor (n : String) (vs : List Val)
  | struct (n : String) (fs : List (String × Val))
  | fut (v : Val) (calls : List Val)
  deriving Repr

abbrev Env := List (String × Val)

abbrev unit : Val := .tup []
abbrev Val.none : Val := .ctor "None" []
abbrev Val.some (v : Val) : Val := .ctor "Some" [v]

/-- `l` is the log of client calls. `next` is `continue`. -/
inductive Res (α : Type)
  | ok (a : α) (s : Env) (l : List Val)
  | ret (v : Val) (s : Env) (l : List Val)
  | next (s : Env) (l : List Val)
  | stuck (why : String)
  deriving Repr

def Res.bind {α β} : Res α → (α → Env → List Val → Res β) → Res β
  | .ok a s l, f => f a s l
  | .ret v s l, _ => .ret v s l
  | .next s l, _ => .next s l
  | .stuck w, _ => .stuck w

/-- Leave a block: forget the variables above height `n`. -/
def Res.pop {α} (n : Nat) : Res α → Res α
  | .ok a s l => .ok a (s.drop (s.length - n)) l
  | .ret v s l => .ret v (s.drop (s.length - n)) l
  | .next s l => .next (s.drop (s.length - n)) l
  | .stuck w => .stuck w

def need {α} (o : Option α) (s : Env) (l : List Val) (w : String) : Res α :=
  match o with | some a => .ok a s l | none => .stuck w

def assoc {α} (k : String) : List (String × α) → Option α
  | [] => none
  | (x, v) :: t => if x = k then some v else assoc k t

/-- Replace the first entry for `k`. -/
def put {α} (k : String) (v : α) : List (String × α) → Option (List (String × α))
  | [] => none
  | (x, u) :: t => if x = k then some ((x, v) :: t) else (put k v t).map ((x, u) :: ·)

def mapGet (k : Nat) : List (Nat × Val) → Option Val
  | [] => none
  | (x, v) :: t => if x = k then some v else mapGet k t

/-! ## Places -/

/-- A variable and at most one field. -/
def store (p : Rs) (v : Val) (s : Env) : Option Env :=
  match p with
  | .var x => put x v s
  | .field (.var x) f => match assoc x s with
    | some (.struct n fs) => (put f v fs).bind fun fs => put x (.struct n fs) s
    | _ => none
  | _ => none

/-! ## Programs -/

abbrev Fn := List Val → Option Val

/-- What a program is linked against. -/
structure Ctx where
  consts : List (String × Val) := []
  /-- Enums whose variants may be written `Enum::Variant`. -/
  enums : List String := []
  /-- Variants imported by name, with their full names. -/
  imported : List (String × String) := []
  fns : List (String × Fn) := []
  meths : List (String × (Val → Fn)) := []
  /-- `..Default::default()`. -/
  dflt : String → List (String × Val) := fun _ => []

/-- `Enum` of `Enum::Variant`. -/
def enumOf (p : String) : String := String.ofList (p.toList.takeWhile (· != ':'))

/-- The full name of a variant. -/
def Ctx.variant (G : Ctx) (p : String) : Option String :=
  if ["None", "Some", "Ok", "Err"].contains p then some p
  else match assoc p G.imported with
    | some q => some q
    | none => if G.enums.contains (enumOf p) then some p else none

def Ctx.path (G : Ctx) (p : String) : Option Val :=
  match assoc p G.consts with
  | some v => some v
  | none => (G.variant p).map (.ctor · [])

/-! ## Patterns -/

/-- `none`: undefined. `some none`: no match. Otherwise the new variables. -/
abbrev Match := Option (Option Env)

def Match.seq (a b : Match) : Match :=
  match a, b with
  | some (some x), some (some y) => some (some (y ++ x))
  | some none, some _ => some none
  | some _, some none => some none
  | _, _ => none

/-- Whether two variant names are of one enum. -/
def sameEnum (p q : String) : Bool :=
  if p = "None" ∨ p = "Some" then q = "None" ∨ q = "Some"
  else if p = "Ok" ∨ p = "Err" then q = "Ok" ∨ q = "Err"
  else enumOf p = enumOf q

mutual
/-- A path in a pattern is a full variant name. A pattern that names an imported variant or a
constant is undefined. So is one that names the enum otherwise than the value does, such as
`Self::A` for `E::A`: it could be the same variant. -/
def bindPat : Rs → Val → Match
  | .wild, _ => some (some [])
  | .var x, v => some (some [(x, v)])
  | .bindMut x, v => some (some [(x, v)])
  | .tup ps, .tup vs => bindPats ps vs
  | .path p, .ctor q vs =>
    if p = "None" ∨ enumOf p ≠ p then
      if sameEnum p q then some (if p = q ∧ vs = [] then some [] else none) else none else none
  | .call (.path p) ps, .ctor q vs =>
    if p = "Some" ∨ p = "Ok" ∨ p = "Err" ∨ enumOf p ≠ p then
      if p = q then bindPats ps vs else if sameEnum p q then some none else none
    else none
  | .alt p q, v => match bindPat p v with
    | some none => bindPat q v
    | r => r
  | _, _ => none
def bindPats : Rs → List Val → Match
  | .nil, [] => some (some [])
  | .cons p ps, v :: vs => (bindPat p v).seq (bindPats ps vs)
  | _, _ => none
end

/-! ## Methods -/

def insertSorted (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertSorted i js
/-- `sort_unstable` on integers. Equal integers cannot be told apart. -/
def sorted (is : List Nat) : List Nat := is.foldr insertSorted []
/-- `dedup`: drops an element equal to the one before it. -/
def dedup : List Nat → List Nat
  | [] => []
  | i :: is => match dedup is with
    | [] => [i]
    | j :: js => if i = j then j :: js else i :: j :: js

def nats : List Val → Option (List Nat)
  | [] => some []
  | .nat n :: t => (nats t).map (n :: ·)
  | _ => none

/-- Methods that replace their receiver, which must be a variable. -/
def writeMeth (m : String) (v : Val) (as : List Val) : Option Val :=
  if m = "push" then match v, as with
    | .list vs, [a] => some (.list (vs ++ [a]))
    | _, _ => none
  else if m = "extend" then match v, as with
    | .list vs, [.list us] => some (.list (vs ++ us))
    -- a later insert replaces an earlier one
    | .map es, [.map fs] => some (.map (fs ++ es))
    | _, _ => none
  else if m = "sort_unstable" then match v, as with
    | .list vs, [] => (nats vs).map fun is => .list ((sorted is).map .nat)
    | _, _ => none
  else if m = "dedup" then match v, as with
    | .list vs, [] => (nats vs).map fun is => .list ((dedup is).map .nat)
    | _, _ => none
  else none

def writers : List String := ["push", "extend", "sort_unstable", "dedup"]

/-- `Option<&V>` from a lookup. -/
def optVal : Option Val → Val
  | some v => .some v
  | none => .none

def concat : List Val → Option (List Val)
  | [] => some []
  | .list vs :: t => (concat t).map (vs ++ ·)
  | _ => none

/-- Whether an ID occurs in a list of IDs. -/
def hasId (n : Nat) : List Val → Option Bool
  | [] => some false
  | .nat k :: t => if k = n then some true else hasId n t
  | _ => none

/-- Library methods that only read. -/
def readMeth (m : String) (v : Val) (as : List Val) : Option Val :=
  match as with
  | [] =>
    if m = "iter" ∨ m = "copied" ∨ m = "collect" ∨ m = "concat" then match v with
      | .list vs => if m = "concat" then (concat vs).map .list else some v
      | _ => none
    else if m = "clone" then some v
    else if m = "len" then match v with | .list vs => some (.nat vs.length) | _ => none
    else if m = "is_empty" then match v with | .list vs => some (.bool vs.isEmpty) | _ => none
    else none
  | [a] =>
    if m = "unwrap_or" then match v with
      | .ctor "Some" [u] => some u
      | .ctor "None" [] => some a
      | _ => none
    else if m = "contains" then match v, a with
      | .list vs, .nat n => (hasId n vs).map .bool
      | _, _ => none
    else if m = "get" then match v, a with
      | .map es, .nat n => some (optVal (mapGet n es))
      | _, _ => none
    else none
  | _ => none

/-- Library functions. -/
def lib (g : String) (as : List Val) : Option Val :=
  if g = "Vec::new" then match as with | [] => some (.list []) | _ => none
  else if g = "Vec::with_capacity" then match as with | [.nat _] => some (.list []) | _ => none
  else if g = "HashMap::new" then match as with | [] => some (.map []) | _ => none
  else if g = "join" then match as with
    | [.fut a k, .fut b k'] => some (.fut (.tup [a, b]) (k ++ k'))
    | _ => none
  else none

/-! ## Closures -/

/-- No write anywhere in `e`. -/
def pure : Rs → Bool
  | .assign .. | .opAssign .. | .addrMut _ => false
  | .mcall r m _ as => !(writers.contains m) && pure r && pure as
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .range a b | .rep a b | .letc a b
  | .clos a b | .cast a b | .mtch a b | .struct _ a b | .call a b => pure a && pure b
  | .not a | .neg a | .addr a | .deref a | .field a _ | .tryE a | .semi a
  | .ret a | .tup a | .arr a | .blk a | .init _ a => pure a
  | .ite a b c | .arm a b c | .forE a b c => pure a && pure b && pure c
  | .letS a b c d => pure a && pure b && pure c && pure d
  | _ => true

/-- A call of a closure. It may return and must not await. -/
def enclose (ps : Rs) (run : Env → List Val → Res Val) (s : Env) (v : Val) : Option Val :=
  match bindPat ps v with
  | some (some bs) => match run (bs ++ s) [] with
    | .ok u _ [] | .ret u _ [] => some u
    | _ => none
  | _ => none

def mapVals (f : Val → Option Val) : List Val → Option (List Val)
  | [] => some []
  | v :: vs => match f v, mapVals f vs with
    | some u, some us => some (u :: us)
    | _, _ => none

/-- Methods that take a closure. -/
def closMeth (m : String) (f : Val → Option Val) (v : Val) : Option Val :=
  if m = "map" then match v with
    | .list vs => (mapVals f vs).map .list
    | _ => none
  else if m = "flat_map" then match v with
    | .list vs => ((mapVals f vs).bind concat).map .list
    | _ => none
  else none

/-! ## Loops -/

def loop (f : Val → Env → List Val → Res Val) : List Val → Env → List Val → Res Val
  | [], s, l => .ok unit s l
  | v :: vs, s, l => match f v s l with
    | .ok _ s l | .next s l => loop f vs s l
    | .ret v s l => .ret v s l
    | .stuck w => .stuck w

/-- One round of an ordinary loop. -/
def round (p : Rs) (run : Env → List Val → Res Val) (v : Val) (s : Env) (l : List Val) : Res Val :=
  match bindPat p v with
  | some (some bs) => Res.pop s.length (run (bs ++ s) l)
  | _ => .stuck "for"

/-- `for (a, q) in x.iter_mut().zip(us)`. The result is the new `x`. -/
def loopMut (a : String) (q : Rs) (run : Env → List Val → Res Val) :
    List Val → List Val → Env → List Val → Res (List Val)
  | v :: vs, u :: us, s, l => match bindPat q u with
    | some (some bs) => match run (bs ++ (a, v) :: s) l with
      | .ok _ s' l => match s'.drop (s'.length - (s.length + 1)) with
        | (_, v') :: s => (loopMut a q run vs us s l).bind fun vs s l => .ok (v' :: vs) s l
        | [] => .stuck "for"
      | _ => .stuck "for over &mut"
    | _ => .stuck "for"
  | vs, _, s, l => .ok vs s l

/-! ## Evaluation -/

def asBool : Val → Env → List Val → Res Bool
  | .bool b, s, l => .ok b s l
  | _, _, _ => .stuck "bool"

mutual
def eval (G : Ctx) : Rs → Env → List Val → Res Val
  | .int n _, s, l => .ok (.nat n) s l
  | .str t, s, l => .ok (.str t) s l
  | .bool b, s, l => .ok (.bool b) s l
  | .var x, s, l => need (assoc x s) s l x
  | .path p, s, l => need (G.path p) s l p
  | .and a b, s, l => (eval G a s l).bind fun x s l => (asBool x s l).bind fun x s l =>
      if x then eval G b s l else .ok (.bool false) s l
  | .not a, s, l => (eval G a s l).bind fun x s l => (asBool x s l).bind fun x s l =>
      .ok (.bool !x) s l
  | .addr a, s, l => eval G a s l
  | .field a f, s, l => (eval G a s l).bind fun v s l =>
      if f = "await" then match v with
        | .fut v k => .ok v s (l ++ k)
        | _ => .stuck f
      else match v with
        | .struct _ fs => need (assoc f fs) s l f
        | _ => .stuck f
  | .call f as, s, l => (args G as s l).bind fun vs s l => match f with
      | .path p => need ((G.variant p).map (.ctor · vs)) s l p
      | .var g => need (match assoc g G.fns with | some f => f vs | none => lib g vs) s l g
      | _ => .stuck "call"
  | .mcall r m _ as, s, l =>
      if writers.contains m then match r with
        | .var x => (args G as s l).bind fun vs s l =>
            need (((assoc x s).bind (writeMeth m · vs)).bind (put x · s)) s l m |>.bind
              fun s' _ l => .ok unit s' l
        | _ => .stuck m
      else (eval G r s l).bind fun v s l => match as with
        | .cons (.clos ps b) .nil =>
          if pure b then match ps with
            | .cons p .nil => need (closMeth m (enclose p (eval G b) s) v) s l m
            | _ => .stuck m
          else .stuck "a closure that writes"
        | as => (args G as s l).bind fun vs s l =>
          need ((readMeth m v vs).or ((assoc m G.meths).bind fun f => f v vs)) s l m
  | .ite c t e, s, l => Res.pop s.length <| (eval G c s l).bind fun x s' l =>
      (asBool x s' l).bind fun x s' l =>
        if x then eval G t s' l else eval G e (s'.drop (s'.length - s.length)) l
  | .letc p e, s, l => (eval G e s l).bind fun v s l => match bindPat p v with
      | some (some bs) => .ok (.bool true) (bs ++ s) l
      | some none => .ok (.bool false) s l
      | none => .stuck "let"
  | .mtch e as, s, l => (eval G e s l).bind fun v s l => arms G as v s l
  | .blk ss, s, l => Res.pop s.length (stmts G ss s l)
  | .semi e, s, l => (eval G e s l).bind fun _ s l => .ok unit s l
  | .ret e, s, l => (eval G e s l).bind fun v s l => .ret v s l
  | .cont, s, l => .next s l
  | .forE p it b, s, l => match it with
      | .mcall (.mcall (.var x) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil) =>
        (eval G e s l).bind fun us s l => match p, assoc x s, us with
          | .tup (.cons (.var a) (.cons q .nil)), some (.list vs), .list us =>
            (loopMut a q (eval G b) vs us s l).bind fun vs s l =>
              (need (put x (.list vs) s) s l "for").bind fun s' _ l => .ok unit s' l
          | _, _, _ => .stuck "for"
      | it => (eval G it s l).bind fun v s l => match v with
          | .list vs => loop (round p (eval G b)) vs s l
          | _ => .stuck "for"
  | .assign p e, s, l => (eval G e s l).bind fun v s l =>
      (need (store p v s) s l "=").bind fun s' _ l => .ok unit s' l
  | .struct n fs base, s, l => (inits G fs s l).bind fun fs s l => match base with
      | .nil => .ok (.struct n fs) s l
      | .call (.var "Default::default") .nil => .ok (.struct n (fs ++ G.dflt n)) s l
      | _ => .stuck n
  | .tup es, s, l => (args G es s l).bind fun vs s l => .ok (.tup vs) s l
  | .arr es, s, l => (args G es s l).bind fun vs s l => .ok (.list vs) s l
  | _, _, _ => .stuck "syntax"

def args (G : Ctx) : Rs → Env → List Val → Res (List Val)
  | .nil, s, l => .ok [] s l
  | .cons h t, s, l => (eval G h s l).bind fun v s l => (args G t s l).bind fun vs s l =>
      .ok (v :: vs) s l
  | _, _, _ => .stuck "arguments"

def inits (G : Ctx) : Rs → Env → List Val → Res (List (String × Val))
  | .nil, s, l => .ok [] s l
  | .cons (.init f e) t, s, l => (eval G e s l).bind fun v s l =>
      (inits G t s l).bind fun fs s l => .ok ((f, v) :: fs) s l
  | _, _, _ => .stuck "fields"

def arms (G : Ctx) : Rs → Val → Env → List Val → Res Val
  | .cons (.arm p g b) t, v, s, l => match g, bindPat p v with
    | .nil, some (some bs) => Res.pop s.length (eval G b (bs ++ s) l)
    | .nil, some none => arms G t v s l
    | _, _ => .stuck "match"
  | _, _, _, _ => .stuck "match"

def stmts (G : Ctx) : Rs → Env → List Val → Res Val
  | .nil, s, l => .ok unit s l
  | .cons h t, s, l => match h with
    | .letS p _ i els => match els with
      | .nil => (eval G i s l).bind fun v s l => match bindPat p v with
        | some (some bs) => stmts G t (bs ++ s) l
        | _ => .stuck "let"
      | _ => .stuck "let else"
    | h => match t with
      | .nil => eval G h s l
      | t => (eval G h s l).bind fun _ s l => stmts G t s l
  | _, _, _ => .stuck "statements"
end

/-! ## Functions -/

/-- Parameters, first at the bottom of the stack. -/
def frame : Rs → List Val → Env → Option Env
  | .nil, [], s => some s
  | .cons (.param (.var x) _) ps, v :: vs, s => frame ps vs ((x, v) :: s)
  | _, _, _ => none

/-- The result of a call, the client calls it made, and its parameters as it left them. -/
def run (G : Ctx) (f : Rs) (vs : List Val) : Option (Val × List Val × Env) :=
  match f with
  | .fn _ ps _ body => match frame ps vs [] with
    | none => none
    | some s => match eval G body s [] with
      | .ok v s l | .ret v s l => some (v, l, s)
      | _ => none
  | _ => none

/-- An ordinary function. It makes no client call. -/
def fnOf (G : Ctx) (f : Rs) : Fn := fun vs =>
  match run G f vs with
  | some (v, [], _) => some v
  | _ => none

/-- An `async fn`. -/
def asyncOf (G : Ctx) (f : Rs) : Fn := fun vs =>
  match f with
  | .init "async" f => (run G f vs).map fun r => .fut r.1 r.2.1
  | _ => none

/-- The value of a constant. -/
def constOf (G : Ctx) (c : Rs) : Option (String × Val) :=
  match c with
  | .const n _ e => match eval G e [] [] with
    | .ok v _ [] => some (n, v)
    | _ => none
  | _ => none

/-- The constants of a list of items, each evaluated with the ones before it in scope. -/
def link (G : Ctx) : List Rs → Option Ctx
  | [] => some G
  | c :: cs => match constOf G c with
    | some v => link { G with consts := v :: G.consts } cs
    | none => none

tl_eqns Res.bind Res.pop need assoc put store Match.seq sameEnum bindPat bindPats optVal readMeth writeMeth lib pure
  closMeth asBool eval args inits arms stmts frame Ctx.path Ctx.variant

end TimelineProof
