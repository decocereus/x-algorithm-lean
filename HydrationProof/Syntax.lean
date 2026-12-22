import Bridge.Syntax

/-- Unfolds the evaluator of `HydrationProof/Eval.lean` on concrete syntax. -/
register_simp_attr hyd

/-!
Reads the async Rust of `candidate-pipeline`.

The lexer, the grammar and the syntax trees are those of `Bridge/Syntax.lean`. `readItem` adds what
that grammar lacks. Each addition keeps the construct visible in the tree, under a name that no Rust
program can write, so nothing is dropped without a trace:

* `async fn f() -> T` has the return type `async<T>`. `async move { b }` is `async(|| { b })`.
* `x.await` is a call of a method `await`, which is a keyword in Rust.
* `while c { b }` is `for while in c { b }`. `while` is a keyword.
* `format!(..)`, `warn!(..)` and `error!(..)` are calls under those names. `%x` is read as `x`.

Two token rules lose nothing that matters here. `ref x` in a pattern is read as `x`, and in `Cow<'_, T>`
the comma that follows the dropped lifetime goes with it.

`readItem` is the grammar alone. It does not apply `Bridge.accepts`, whose rules are about another evaluator.
`parseItem` applies the rules of this one. The proofs use `parseItem`, and `Inventory/Audit.lean` lists it.

## Restrictions

`eval` is stuck on most of what it does not know, and a theorem about its result then fails. On a few forms it
would give an answer, and a wrong one. `Rules.fits` refuses those:

* **A future that nobody awaits.** `eval` runs an async call at once. Rust never runs it. So a future is awaited
  where it is made, or made in a `map` that the next statement passes to `join_all`, or is an `async move` block
  that the next statement spawns.
* **An iterator that runs later.** `eval` runs the closures of `map` and `filter` at once. So such an iterator is
  collected or summed where it is made, or joined by the next statement. A stored one may only have one
  `filter`, whose closure reads its own parameters.
* **Hidden writes.** A closure, an `async` block and the arguments of a log line change no variable. `&mut x` is
  passed only to a method that writes it back.
* **Types that the tree of a call does not show.** `collect` makes a `Vec` and `sum` a `usize`. Numbers are
  `usize` wherever there is arithmetic. `unwrap_or_default` makes a `Vec`, which is then extended.
* **What `eval` leaves out.** The fields of a struct are not evaluated, so the only struct is
  `CallContext { deadline: current_deadline() }`. `resize_with` is refused, because `eval` calls its closure once.
* **Names.** A local variable may not hide a library function that `eval` knows.

`HydrationProof/Refused.lean` shows a program that breaks each rule beside one that does not. The rules are
syntactic and refuse harmless programs too. They are not proved to be all that is needed.
-/
namespace HydrationProof
open Bridge

/-- The token rules. `await` becomes `await()`. -/
def prepare : List Tok → List Tok
  | .p '.' ' ' :: .id "await" :: r =>
    .p '.' ' ' :: .id "await" :: .p '(' ' ' :: .p ')' ' ' :: prepare r
  | .p '<' ' ' :: .p ',' ' ' :: r => .p '<' ' ' :: prepare r
  | .kw 24 :: .id x :: r => .id x :: prepare r
  | t :: r => t :: prepare r
  | [] => []

/-- `while c b` -/
def whileTree (c b : Rs) : Rs := .forE (.path "while") c b

/-- `Bridge.step` with the added forms. -/
def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts =>
  match m, ts with
  | .unary _, .id "format" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let as ← self (.exprs ')'); self (.post (.call (.var "format!") as))) r
  | .unary _, .id "warn" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let as ← self (.exprs ')'); return Rs.call (.var "warn!") as) r
  | .unary _, .id "error" :: .p '!' ' ' :: .p '(' ' ' :: r =>
    (do let as ← self (.exprs ')'); return Rs.call (.var "error!") as) r
  | .unary _, .p '%' ' ' :: .id x :: r => .ok (.var x) r
  | .unary _, .kw 26 :: .kw 18 :: r =>
    (do let b ← self .block; return Rs.call (.var "async") (.cons (.clos .nil b) .nil)) r
  | .stmts, .kw 21 :: r =>
    (do let c ← self (.expr 1 true); let b ← self .block
        let rest ← self .stmts; return Rs.cons (whileTree c b) rest) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- An item, whose return type records `async`. -/
def readAsync (self : Mode → P Rs) : P Rs := fun ts => match skipVis ts with
  | .kw 26 :: r => match item self r with
    | .ok (.fn n ps rt b) r => .ok (.fn n ps (.ty "async" (.cons rt .nil)) b) r
    | .ok _ r => .err r
    | .err r => .err r
  | ts => item self ts

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def readItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match readAsync (parse fuel) (prepare ts) with
    | .ok r [] => some r
    | _ => none

/-! ## The rules -/

namespace Rules

/-- `p` holds at every node of `e`. -/
def every (p : Rs → Bool) (e : Rs) : Bool := (gather (fun e => if p e then [] else [()]) e).isEmpty

/-- Methods whose call gives a future in `HydrationProof/Link.lean` and `Model.lean`, and those of the runtime. -/
def asyncNames : List String :=
  ["hydrate", "hydrate_for_stage", "run", "fetch", "fetch_for_stage", "fetch_output", "run_fetch", "fetch_values",
   "fetch_cached", "hydrate_cached", "run_cached", "run_hydrators", "run_spawned_hydrators", "source", "get", "insert",
   "capture", "join_next"]

/-- The futures that may run at the same time. Cache traffic is not among them, because its order is recorded. -/
def joinable : Rs → Bool
  | .mcall _ m _ _ => asyncNames.contains m && !(["get", "insert", "capture", "join_next"] : List String).contains m
  | _ => false

/-- Methods that change their receiver. -/
def writers : List String :=
  ["push", "extend", "reserve", "resize_with", "next", "spawn", "join_next", "sort_unstable_by_key"]

/-- Component methods with a `&mut` parameter. They write it back. -/
def takesMut : List String := ["update", "update_all", "apply", "apply_output"]

/-- Changes no variable. -/
def quiet : Rs → Bool := every fun
  | .assign .. | .opAssign .. | .addrMut _ => false
  | .mcall _ m _ _ => !writers.contains m && !takesMut.contains m
  | _ => true

/-- Reads variables. It calls nothing that could be seen. -/
def reads : Rs → Bool := every fun
  | .var _ | .str _ | .int .. | .bool _ | .path _ | .addr _ | .deref _ | .not _ | .field .. | .index ..
  | .bin .. | .nil | .cons .. | .wild | .tup _ => true
  | .mcall _ m .nil .nil => (["len", "is_empty", "name", "clone", "to_string"] : List String).contains m
  | _ => false

/-- The variables of `e` are among `xs`. -/
def within (xs : List String) : Rs → Bool := every fun
  | .var x => xs.contains x
  | _ => true

/-- An iterator with closures that have not run. -/
def isLazy : Rs → Bool
  | .mcall r m _ as => m == "map" || m == "filter" ||
    ((["iter", "into_iter", "flatten", "enumerate", "zip"] : List String).contains m && (isLazy r || isLazy as))
  | .cons a b => isLazy a || isLazy b
  | _ => false

/-- The next statement is `let _ = join_all(x).await`. -/
def joinsNext (x : String) : Rs → Bool
  | .cons (.letS _ .nil (.mcall (.call (.var g) (.cons (.var y) .nil)) m .nil .nil) .nil) _ =>
    g == "join_all" && m == "await" && x == y
  | _ => false

/-- `e` is the future `x` inside the wrappers that return it. -/
def carries (x : String) : Rs → Bool
  | .var y => x == y
  | .mcall r m .nil (.cons a .nil) =>
    m == "scope" && quiet r && carries x a || m == "instrument" && quiet a && carries x r
  | .call (.var g) (.cons l (.cons a .nil)) =>
    g == "xai_stats_receiver::with_scoped_metric_labels" && quiet l && carries x a
  | _ => false

/-- The next statement is `tasks.spawn(x)`. -/
def spawnsNext (x : String) : Rs → Bool
  | .cons (.semi (.mcall (.var _) m .nil (.cons a .nil))) _ => m == "spawn" && carries x a
  | _ => false

/-- `c` is extended somewhere in the rest of the body, so it is a `Vec`. -/
def extended (c : String) (t : Rs) : Bool := !every (fun
  | .mcall (.var y) m _ _ => !(m == "extend" && c == y)
  | _ => true) t

/-- What becomes of a value. -/
inductive Use
  | value
  /-- It is awaited at once. -/
  | future
  /-- An iterator that is consumed at once. -/
  | iter
  /-- It is stored in a variable of type `Vec`. -/
  | vec
  deriving DecidableEq

def isVec : Rs → Bool
  | .ty n _ => n == "Vec"
  | _ => false

/-- The body of a function. -/
def ok (u : Use) : Rs → Bool
  -- statements that come in pairs, and variables whose type matters
  | .cons (.letS (.var x) .nil (.mcall r m .nil (.cons (.clos ps b) .nil)) .nil) t =>
    m == "map" && joinsNext x t && joinable b && quiet b && ok .future b && every (fun | .var y => y != x | _ => true) ps &&
      !isLazy r && ok .value r && ok .value t
  | .cons (.letS (.var x) .nil (.call (.var g) (.cons (.clos .nil b) .nil)) .nil) t =>
    g == "async" && spawnsNext x t && quiet b && ok .value b && ok .value t
  | .cons (.letS (.bindMut _) .nil (.mcall r m .nil (.cons (.clos ps b) .nil)) .nil) t =>
    m == "filter" && !isLazy r && ok .value r && reads b && within (patVars ps) b && ok .value t
  | .cons (.letS (.bindMut c) .nil (.mcall r m .nil .nil) .nil) t =>
    (if m == "unwrap_or_default" then extended c t else !asyncNames.contains m &&
      !(["await", "collect", "sum", "map", "filter", "resize_with", "downcast"] : List String).contains m) &&
      !isLazy r && ok .value r && ok .value t
  | .cons (.letS _ ty e els) t =>
    (ty == .nil || isVec ty) && ok (if isVec ty then .vec else .value) e && ok .value els && ok .value t
  | .cons h t => ok .value h && ok .value t
  | .mcall r m ts as =>
    if m == "await" then ts == .nil && as == .nil && ok .future r
    else if asyncNames.contains m then u == .future && ts == .nil && !isLazy r && ok .value r &&
      (if m == "capture" then (match as with | .cons f .nil => joinable f && ok .future f | _ => false) else ok .value as)
    else if m == "map" || m == "filter" then
      -- of two closures in a row, only the first may call a component
      u == .iter && ts == .nil && (match as with
        | .cons (.clos _ b) .nil => (if isLazy r then reads b else quiet b) && ok .value b
        | .cons (.var f) .nil => f == "Vec::len"
        | _ => false) && ok (if isLazy r then .iter else .value) r
    else if m == "collect" then u == .vec && ts == .nil && as == .nil && ok .iter r
    else if m == "sum" then ts == .cons (.ty "usize" .nil) .nil && as == .nil && ok .iter r
    else if m == "downcast" then as == .nil && ok .value r
    else if m == "resize_with" || m == "unwrap_or_default" then false
    else ts == .nil && !isLazy as && (!isLazy r || u == .iter && isLazy (.mcall r m ts as)) &&
      ok (if isLazy r then .iter else .value) r &&
      (if takesMut.contains m then argsMut as else ok .value as)
  | .call (.var g) as =>
    if g == "async" then false
    else if g == "join_all" then u == .future && (match as with | .cons (.var _) .nil => true | _ => false)
    else if g == "warn!" || g == "error!" || g == "format!" then reads as
    else if g == "TwoPhaseHydrator::apply" || g == "CachedHydrator::update" then argsMut as
    else ok .value as
  | .call f as => ok .value f && ok .value as
  -- a closure that is not an argument of `map` or `filter`
  | .clos _ b => quiet b && ok .value b
  | .struct n fs b => n == "CallContext" && fs == .cons (.init "deadline" (.call (.var "current_deadline") .nil)) .nil && b == .nil
  | .addrMut _ => false
  | .int _ suf => suf == "" || suf == "usize"
  | .ite c a b => ok .value c && ok .value a && ok .value b
  | .arm _ g b => ok .value g && ok .value b
  | .forE _ i b => ok .value i && ok .value b
  | .letS _ _ a b => ok .value a && ok .value b
  | .bin _ a b | .and a b | .or a b | .index a b | .mtch a b | .assign a b | .opAssign _ a b | .range a b | .rep a b =>
    ok .value a && ok .value b
  | .letc _ a | .not a | .neg a | .addr a | .deref a | .field a _ | .cast a _ | .tryE a | .blk a | .semi a | .ret a
  | .init _ a | .tup a | .arr a => ok .value a
  | _ => true
where
  /-- Arguments of a method that writes its `&mut` parameters back. -/
  argsMut : Rs → Bool
    | .cons (.addrMut (.var _)) t => argsMut t
    | .cons h t => ok .value h && argsMut t
    | _ => true

/-- Library functions that `eval` knows by one bare name. -/
def bareNames : List String := ["join_all", "checked_len", "stat_cache", "type_name_of_val", "current_deadline"]

/-- Number types other than `usize`. -/
def otherNumber : Rs → Bool
  | .ty n as => (["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64"] : List String).contains n ||
    otherNumber as
  | .cons a b | .param a b | .rep a b => otherNumber a || otherNumber b
  | .addr a | .addrMut a | .tup a | .arr a => otherNumber a
  | _ => false

def paramTys : Rs → Rs
  | .cons (.param _ t) r => .cons t (paramTys r)
  | _ => .nil

def isArith : Rs → Bool
  | .opAssign .. => true
  | .bin op .. => op == "+" || op == "-"
  | _ => false

/-- A function that `eval` does not misread. -/
def fits : Rs → Bool
  | .fn _ ps rt b =>
    let tys := paramTys ps
    allOf (!nestsMutRef ·) tys && !hasMutRef rt &&
    (every (!isArith ·) b || !otherNumber tys) &&
    (binders b ++ (patVars ps).map (·, false)).all (fun x => !bareNames.contains x.1) &&
    ok .value b
  | _ => false

end Rules

/-- Parse one Rust function. `none` if anything is outside the fragment or breaks a rule. -/
def parseItem (s : String) : Option Rs :=
  match readItem s with
  | some r => if Rules.fits r then some r else none
  | none => none

/-- `parseItem` refuses more than `readItem` and gives the same trees. -/
theorem readItem_of_parseItem {s : String} {r : Rs} (h : parseItem s = some r) : readItem s = some r := by
  unfold parseItem at h
  split at h
  · split at h
    · rename_i e _; rw [e, h]
    · cases h
  · cases h

open Lean Elab Command Term Meta in
/-- `read_item f "…"` adds `f.src`, the tree `f`, `f.parses : parseItem f.src = some f` and
`f.reads : readItem f.src = some f`. The kernel runs the parser to check `f.parses`. The other follows from it. -/
elab "read_item " n:ident s:str : command => do
  let some r := readItem s.getString | throwError "{n.getId}: outside the Rust fragment"
  unless Rules.fits r do throwError "{n.getId}: a restriction in `Rules.fits`"
  let n := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit s.getString, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Rs
      value := toExpr r, hints := .abbrev, safety := .safe }
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    let says (p : Name) := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst p) (mkConst (n ++ `src))) some'
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := [], type := says ``parseItem
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }
    addDecl <| .thmDecl {
      name := n ++ `reads, levelParams := [], type := says ``readItem
      value := mkApp3 (mkConst ``readItem_of_parseItem) (mkConst (n ++ `src)) (mkConst n) (mkConst (n ++ `parses)) }

open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `hyd` simp set. -/
elab "hyd_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [hyd] $(mkIdent (`_root_ ++ e))))

end HydrationProof
