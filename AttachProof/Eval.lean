import AttachProof.Attr
import AttachProof.Source
import OutcomeProof.Laws

/-!
# The evaluator for the two Phoenix scorers

Outcomes, calls, values, patterns and control flow are those of `OutcomeProof/Semantics.lean`, so the parsed `Scorer::run`, `update_all`
and `VMRanker::score` can be run on the same values after the scorers of this folder. That evaluator is closed, and it is stuck on most
of what these texts write. So this is a second one. The differences are:

* **Closures** are values of the text. `let f = |..| b;` puts `f` among the functions of the rest of the block. It is `stuck` if the rest
  gives `f` another meaning. `return` and `?` in a closure leave the closure.
* **Effects in closures.** `Option::map`, `bool::then` and their like call their closure at once, so it may make calls. A closure of an
  iterator may not. Rust interleaves the closures of a chain, and here one runs over all elements before the next. If it makes a call it is
  `stuck`.
* **`as`** wraps between integer types. `f64 as f32` keeps its argument: `.ctor "as" [.str "f32", x]`. `E::A as usize` is given by the
  world, because the enums are not published.
* **`S { fs, ..e }`** takes the other fields from `e`. `Default::default()` is `World.blank` for `PostCandidate` and `stuck` for others.
* **Maps** have integer keys. In `collect` a later pair replaces an earlier one with the same key. That is documented for `HashMap` and
  `BTreeMap`: both extend by `insert`. Nothing here iterates over a map.
* **`for x in xs`** runs over a list. `c.update_all(&mut xs, e)` gives the new value of `xs`.

`stuck` means that this file gives no meaning. The text is assumed to have passed `rustc`. This is a definition. `checks/PredictionAttach.py`
compares it with rustc on samples, and it is not proved against Rust.
-/
namespace AttachProof
open Bridge (Rs Val FloatModel assoc setAssoc)
open OutcomeProof (M Fn Past Event Reply Env Flow Out need stuck go next within call truth bindPat bindPats index store usz u64 okV errV
  optV fieldOf setField param mapFind mapDrop mapF silent future)
variable {F α β : Type}

/-- What the texts are linked against. `consts` are the constants of the crate. -/
structure World (F : Type) extends OutcomeProof.World F where
  consts : List (String × Val F) := []

/-- Unit variants that the texts name. -/
def enums : List String := ["ProductSurface::HomeTimelineRankedFollowing", "ProductSurface::HomeTimelineRanking", "RequestType::ForYou",
  "ContinuousActionName::HomeVideoContinuationSecs", "ContinuousActionName::HomeProfileVisitSecs", "PipelineStage::Scorer"]

/-! ## Operators -/

def binary (fm : FloatModel F) (op : String) (a b : Val F) : Option (Val F) :=
  if op = "==" then (Bridge.valEq fm a b).map .bool
  else if op = "!=" then (Bridge.valEq fm a b).map fun r => .bool !r
  else match a, b with
    | .int t x, .int u y => (Bridge.unify t u).bind fun _ =>
      if op = ">" then some (.bool (decide (y < x))) else if op = "<=" then some (.bool (decide (x ≤ y))) else none
    | .flt x, .flt y => if op = "*" then some (.flt (fm.mul x y)) else none
    | _, _ => none

def cast (W : World F) (t : String) : Val F → Option (Val F)
  | .int _ n => (Bridge.intTyOf t).map fun t => .int t (Bridge.wrap t n)
  | .flt x => if t = "f32" then some (.ctor "as" [.str t, .flt x]) else none
  | .ctor c [] => if t = "usize" then W.pures "as usize" [.ctor c []] else none
  | _ => none

/-- `collect` into a map. -/
def mapFrom : List (Val F) → List (Val F × Val F) → Option (List (Val F × Val F))
  | [], m => some m
  | .tup [.int t k, v] :: r, m => mapFrom r ((.int t k, v) :: mapDrop k m)
  | _, _ => none

/-- What a declared type makes of a collected list. Other types change nothing. -/
def shaped (ty : Rs) (v : Val F) : M F (Val F) := match ty with
  | .ty n _ => if n = "HashMap" ∨ n = "BTreeMap" then match v with
      | .list vs => need "collect" ((mapFrom vs []).map .map)
      | _ => stuck "map"
    else pure v
  | _ => pure v

/-! ## The library -/

inductive Arg (F : Type)
  | val (v : Val F)
  | fn (f : Fn F)

abbrev Meth (F : Type) := Val F → List (Arg F) → M F (Val F)

/-- A closure of an iterator. -/
def quiet (f : Fn F) : Fn F := fun vs => silent (f vs)

/-- `Iterator::filter` -/
def keepF (f : Fn F) : List (Val F) → M F (List (Val F))
  | [] => pure []
  | v :: vs => do let b ← f [v]; let b ← truth b; let r ← keepF f vs; pure (if b then v :: r else r)

/-- `Iterator::filter_map` -/
def pickF (f : Fn F) : List (Val F) → M F (List (Val F))
  | [] => pure []
  | v :: vs => do
    let u ← f [v]
    let r ← pickF f vs
    match u with
    | .none => pure r
    | .some w => pure (w :: r)
    | _ => stuck "filter_map"

namespace Lib
/-- Borrows, copies, iterators and `Box` are the value itself. -/
def same : Meth F
  | v, [] => pure v
  | _, _ => stuck "arguments"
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
def isNone : Meth F
  | .some _, [] => pure (.bool false)
  | .none, [] => pure (.bool true)
  | _, _ => stuck "is_none"
def isSomeAnd : Meth F
  | .some v, [.fn f] => f [v]
  | .none, [.fn _] => pure (.bool false)
  | _, _ => stuck "is_some_and"
def isNoneOr : Meth F
  | .some v, [.fn f] => f [v]
  | .none, [.fn _] => pure (.bool true)
  | _, _ => stuck "is_none_or"
def unwrapOr : Meth F
  | .some v, [.val _] => pure v
  | .none, [.val d] => pure d
  | _, _ => stuck "unwrap_or"
def mapOr : Meth F
  | .some v, [.val _, .fn f] => f [v]
  | .none, [.val d, .fn _] => pure d
  | _, _ => stuck "map_or"
def andThen : Meth F
  | .some v, [.fn f] => f [v]
  | .none, [.fn _] => pure .none
  | _, _ => stuck "and_then"
def then_ : Meth F
  | .bool b, [.fn f] => if b then do let v ← f []; pure (.some v) else pure .none
  | _, _ => stuck "then"
def flatten : Meth F
  | .none, [] => pure .none
  | .some .none, [] => pure .none
  | .some (.some v), [] => pure (.some v)
  | _, _ => stuck "flatten"
def ok : Meth F
  | .ctor n [v], [] => if n = "Ok" then pure (.some v) else if n = "Err" then pure .none else stuck "ok"
  | _, _ => stuck "ok"
def mapErr : Meth F
  | .ctor n vs, [.fn f] => if n = "Ok" then pure (.ctor n vs) else if n = "Err" then do let e ← f vs; pure (errV e) else stuck "map_err"
  | _, _ => stuck "map_err"
def map : Meth F
  | .some v, [.fn f] => do let v ← f [v]; pure (.some v)
  | .none, [.fn _] => pure .none
  | .list vs, [.fn f] => do let vs ← mapF (quiet f) vs; pure (.list vs)
  | _, _ => stuck "map"
def filter : Meth F
  | .list vs, [.fn f] => do let vs ← keepF (quiet f) vs; pure (.list vs)
  | _, _ => stuck "filter"
def filterMap : Meth F
  | .list vs, [.fn f] => do let vs ← pickF (quiet f) vs; pure (.list vs)
  | _, _ => stuck "filter_map"
def enumerate : Meth F
  | .list vs, [] => pure (.list (vs.mapIdx fun i v => .tup [usz i, v]))
  | _, _ => stuck "enumerate"
end Lib

def methods : List (String × Meth F) :=
  [("iter", Lib.same), ("collect", Lib.same), ("clone", Lib.same), ("as_ref", Lib.same), ("len", Lib.len), ("is_empty", Lib.isEmpty),
   ("is_some", Lib.isSome), ("is_none", Lib.isNone), ("is_some_and", Lib.isSomeAnd), ("is_none_or", Lib.isNoneOr), ("unwrap_or", Lib.unwrapOr),
   ("map_or", Lib.mapOr), ("and_then", Lib.andThen), ("then", Lib.then_), ("flatten", Lib.flatten), ("ok", Lib.ok), ("map_err", Lib.mapErr),
   ("map", Lib.map), ("filter", Lib.filter), ("filter_map", Lib.filterMap), ("enumerate", Lib.enumerate)]

/-- `i32::try_from(x)` for an unsigned `x`. -/
def toI32 : Val F → Option (Val F)
  | .int .u64 n => some (if n < 2 ^ 31 then okV (.int .i32 n) else errV (.ctor "TryFromIntError" []))
  | _ => none

/-- Functions of the library, and `PostCandidate::default()`. -/
def builtin (W : World F) (g : String) (vs : List (Val F)) : Option (Val F) :=
  if g = "format!" then some (.ctor "format!" vs)
  else if g = "Box::new" then vs.head?
  else if g = "Arc::new" then vs.head?
  else if g = "PostCandidate::default" then some W.blank
  else if g = "i32::try_from" then vs.head?.bind toI32
  else none

/-- The `async` methods that the texts call. `checks/PredictionAttach.py` confirms the markers. -/
def asyncs : List String := ["predict", "run"]

/-! ## Evaluation -/

/-- The value of a closure. `return` leaves only the closure. -/
def closed (m : M F (Flow F (Val F))) : M F (Val F) := m >>= fun | .val v _ | .ret v => pure v

def enclose (ps : Rs) (run : Env F → M F (Flow F (Val F))) (s : Env F) : Fn F := fun vs =>
  match bindPats ps vs with
  | some (some bs) => closed (run (bs ++ s))
  | _ => stuck "closure"

/-- `for` over a list. -/
def each (run : Val F → Env F → M F (Flow F (Val F))) : List (Val F) → Env F → M F (Flow F (Val F))
  | [], s => go (.tup []) s
  | v :: vs, s => next (run v s) fun _ s => each run vs s

/-- `HashMap::get` -/
def lookup : Val F → List (Arg F) → Option (Val F)
  | .map es, [.val (.int _ k)] => some (optV id (mapFind k es))
  | _, _ => none

/-- `vec![v; n]` -/
def fill (v : Val F) : Val F → Option (Val F)
  | .int .usize n => some (.list (List.replicate n.toNat v))
  | _ => none

/-- `S { fs, ..base }` -/
def over (base : Val F) (fs : List (String × Val F)) : Option (Val F) := fs.foldlM (fun v p => setField p.1 p.2 v) base

def vals : List (Arg F) → Option (List (Val F))
  | [] => some []
  | .val v :: r => (vals r).map (v :: ·)
  | _ => none

/-- Whether a pattern or a `let` in the rest of a block uses the name `x` again. -/
def rebinds (x : String) : Rs → Bool
  | .letS p _ i e => named p || rebinds x i || rebinds x e
  | .clos ps b => named ps || rebinds x b
  | .arm p g b => named p || rebinds x g || rebinds x b
  | .letc p e => named p || rebinds x e
  | .forE p a b => named p || rebinds x a || rebinds x b
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .mtch a b | .struct _ a b | .assign a b | .opAssign _ a b
  | .range a b | .rep a b => rebinds x a || rebinds x b
  | .mcall a _ _ b => rebinds x a || rebinds x b
  | .ite a b c => rebinds x a || rebinds x b || rebinds x c
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a | .ret a | .init _ a | .tup a | .arr a | .cast a _ =>
    rebinds x a
  | _ => false
where
  named : Rs → Bool
    | .var y | .bindMut y => x == y
    | .cons a b | .alt a b | .call a b => named a || named b
    | .tup a | .arr a | .struct _ a _ | .init _ a => named a
    | _ => false

mutual
def eval : Rs → World F → Env F → M F (Flow F (Val F))
  | .int n suf, _, s => if suf = "" then go (.int .lit n) s else stuck "suffix"
  | .flt m e, W, s => go (.flt (W.fm.lit m e)) s
  | .str x, _, s => go (.str x) s
  | .bool b, _, s => go (.bool b) s
  | .var x, _, s => need x (assoc x s) >>= fun v => go v s
  | .path p, W, s =>
      if p = "None" then go .none s
      else match assoc p W.consts with
        | some v => go v s
        | none => if enums.contains p then go (.ctor p []) s else stuck p
  | .addr a, W, s => eval a W s
  | .semi a, W, s => next (eval a W s) fun _ s => go (.tup []) s
  | .not a, W, s => next (eval a W s) fun v s => truth v >>= fun b => go (.bool !b) s
  | .and a b, W, s => next (eval a W s) fun v s => truth v >>= fun x => if x then eval b W s else go (.bool false) s
  | .or a b, W, s => next (eval a W s) fun v s => truth v >>= fun x => if x then go (.bool true) s else eval b W s
  | .bin op a b, W, s => next (eval a W s) fun v s => next (eval b W s) fun w s => need op (binary W.fm op v w) >>= fun v => go v s
  | .cast a (.ty t .nil), W, s => next (eval a W s) fun v s => need "as" (cast W t v) >>= fun v => go v s
  | .tryE a, W, s => next (eval a W s) fun v s => match v with
      | .some v => go v s
      | .none => pure (.ret .none)
      | _ => stuck "?"
  | .field a f, W, s => next (eval a W s) fun v s =>
      if f = "await" then OutcomeProof.await W.toWorld v >>= fun v => go v s else need f (fieldOf f v) >>= fun v => go v s
  | .index a i, W, s => next (eval a W s) fun v s => next (eval i W s) fun i s => (match i with
      | .int .lit i => index v (.int .usize i)
      | i => index v i) >>= fun v => go v s
  | .tup es, W, s => next (args es W s) fun as s => need "tuple" (vals as) >>= fun vs => go (.tup vs) s
  | .rep e n, W, s => next (eval e W s) fun v s => next (eval n W s) fun n s => need "vec!" (fill v n) >>= fun v => go v s
  | .struct n fs .nil, W, s => next (inits fs W s) fun fs s => go (.struct n fs) s
  | .struct n fs (.call (.var "Default::default") .nil), W, s => next (inits fs W s) fun fs s =>
      if n = "PostCandidate" then need n (over W.blank fs) >>= fun v => go v s else stuck "default"
  | .struct n fs b, W, s => next (inits fs W s) fun fs s => next (eval b W s) fun b s => need n (over b fs) >>= fun v => go v s
  | .call (.path p) as, W, s => next (args as W s) fun as s => match vals as with
      | some [v] => if p = "Some" then go (.some v) s else if p = "Ok" then go (okV v) s else if p = "Err" then go (errV v) s else stuck p
      | _ => stuck p
  | .call (.var g) as, W, s => next (args as W s) fun as s => need g (vals as) >>= fun vs => match builtin W g vs with
      | some v => go v s
      | none => OutcomeProof.dispatch W.toWorld true g vs >>= fun v => go v s
  | .mcall r m _ as, W, s =>
      if m = "get" then match as with
        -- `Params::get`
        | .cons (.path p) .nil => next (eval r W s) fun v s => need p (param p v) >>= fun v => go v s
        -- `HashMap::get`
        | as => next (eval r W s) fun v s => next (args as W s) fun as s => need "get" (lookup v as) >>= fun v => go v s
      -- `scorer.update_all(&mut x, e)`: the linked function gives the new value of `x`
      else if m = "update_all" then match as with
        | .cons (.addrMut (.var x)) (.cons e .nil) => next (eval r W s) fun o s => next (eval e W s) fun v s =>
            need x (assoc x s) >>= fun c => OutcomeProof.dispatch W.toWorld true m [o, c, v] >>= fun c =>
              need x (store x c s) >>= fun s => go (.tup []) s
        | _ => stuck "update_all"
      else next (eval r W s) fun v s => next (args as W s) fun as s => match assoc m methods with
        | some f => f v as >>= fun v => go v s
        | none => need m (vals as) >>= fun vs =>
          if asyncs.contains m then go (future m (v :: vs)) s else OutcomeProof.dispatch W.toWorld true m (v :: vs) >>= fun v => go v s
  | .letc p e, W, s => next (eval e W s) fun v s => match bindPat p v with
      | some (some bs) => go (.bool true) (bs ++ s)
      | some none => go (.bool false) s
      | none => stuck "if let"
  | .ite c a b, W, s => within s (next (eval c W s) fun v s => truth v >>= fun x => if x then eval a W s else eval b W s)
  | .mtch e as, W, s => next (eval e W s) fun v s => arms as v W s
  | .blk ss, W, s => within s (seq ss W s)
  | .ret e, W, s => next (eval e W s) fun v _ => pure (.ret v)
  | .assign (.field (.var x) f) e, W, s => next (eval e W s) fun v s =>
      need f ((assoc x s).bind (setField f v)) >>= fun o => need x (store x o s) >>= fun s => go (.tup []) s
  | .forE (.var x) it b, W, s => next (eval it W s) fun v s => match v with
      | .list vs => each (fun v s => within s (eval b W ((x, v) :: s))) vs s
      | _ => stuck "for"
  | _, _, _ => stuck "syntax"

def args : Rs → World F → Env F → M F (Flow F (List (Arg F)))
  | .nil, _, s => go [] s
  | .cons h r, W, s => match h with
    | .clos ps b => next (args r W s) fun as s => go (.fn (enclose ps (eval b W) s) :: as) s
    -- `map(Ok)` and `map(Box::new)`
    | .path "Ok" => next (args r W s) fun as s => go (.fn (fun | [v] => pure (okV v) | _ => stuck "Ok") :: as) s
    | .var "Box::new" => next (args r W s) fun as s => go (.fn (fun | [v] => pure v | _ => stuck "Box::new") :: as) s
    | h => next (eval h W s) fun v s => next (args r W s) fun as s => go (.val v :: as) s
  | _, _, _ => stuck "arguments"

def inits : Rs → World F → Env F → M F (Flow F (List (String × Val F)))
  | .nil, _, s => go [] s
  | .cons (.init f e) r, W, s => next (eval e W s) fun v s => next (inits r W s) fun fs s => go ((f, v) :: fs) s
  | _, _, _ => stuck "fields"

def arms : Rs → Val F → World F → Env F → M F (Flow F (Val F))
  | .cons (.arm p g b) r, v, W, s => match bindPat p v with
    | some (some bs) => match g with
      | .nil => within s (eval b W (bs ++ s))
      | g => next (within s (eval g W (bs ++ s))) fun x s => truth x >>= fun x => if x then within s (eval b W (bs ++ s)) else arms r v W s
    | some none => arms r v W s
    | none => stuck "match"
  | _, _, _, _ => stuck "match"

/-- The statements of a block. -/
def seq : Rs → World F → Env F → M F (Flow F (Val F))
  | .nil, _, s => go (.tup []) s
  | .cons (.letS p ty i els) r, W, s => match i with
    | .clos ps b => match p with
      | .var f => if rebinds f r then stuck "closure name" else seq r { W with fns := (f, enclose ps (eval b W) s) :: W.fns } s
      | _ => stuck "let"
    | i => next (eval i W s) fun v s => shaped ty v >>= fun v => match bindPat p v with
      | some (some bs) => seq r W (bs ++ s)
      -- `else` of a `let` has to leave the function
      | some none => next (eval els W s) fun _ _ => stuck "let else"
      | none => stuck "let"
  | .cons h .nil, W, s => eval h W s
  | .cons h r, W, s => next (eval h W s) fun _ s => seq r W s
  | _, _, _ => stuck "statements"
end

/-! ## Functions -/

def frame : Rs → List (Val F) → Option (Env F)
  | .nil, [] => some []
  | .cons (.param (.var x) _) ps, v :: vs => (frame ps vs).map ((x, v) :: ·)
  | .cons (.param (.bindMut x) _) ps, v :: vs => (frame ps vs).map ((x, v) :: ·)
  | _, _ => none

/-- The meaning of a parsed function. For an `async fn` this is what `.await` runs. -/
def callFn (W : World F) (f : Rs) : Fn F := fun vs => match f with
  | .fn _ ps ty body => match frame ps vs with
    | some e => closed (eval body W e.reverse) >>= shaped ty
    | none => stuck "parameters"
  | _ => stuck "not a function"

/-- The value of a parsed `const` with a literal. -/
def constV (fm : FloatModel F) : Rs → String × Val F
  | .const n (.ty t _) (.int k _) => (n, match Bridge.intTyOf t with | some t => .int t k | none => .ctor "no type" [])
  | .const n _ (.flt m e) => (n, .flt (fm.lit m e))
  | .const n _ (.str x) => (n, .str x)
  | _ => ("", .ctor "no constant" [])

open Lean Meta Elab Term in
/-- `rest% f "x"`: the statements of the text `f` from `let x` on. The kernel sees the statements themselves. -/
elab "rest% " f:ident x:str : term => do
  let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload f) | throwError "no text"
  let some e := d.value.find? fun e => e.isAppOfArity ``Bridge.Rs.cons 2 && (e.getArg! 0).isAppOfArity ``Bridge.Rs.letS 4 &&
    ((e.getArg! 0).getArg! 0).isApp && ((e.getArg! 0).getArg! 0).appArg! == mkStrLit x.getString | throwError "no let {x}"
  return e

open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `attach` simp set. -/
elab "attach_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [attach] $(mkIdent (`_root_ ++ e))))

end AttachProof
