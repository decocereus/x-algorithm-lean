import Bridge.Syntax

/-!
The parser of `Bridge/Syntax.lean` with the Rust that the visibility rules and the two visibility
hydrators need on top of it. The lexer, the grammar and the syntax trees are Bridge's. Every case
below is new, and everything else goes to `Bridge.step`.

* `all![…]` and `any![…]`. They are macros of `rule_spec/rule.rs`, and `conds` below expands them as
  that file defines them: an operand `e` becomes `e.leaf()`, an operand `!e` becomes
  `RuleCond::Not(&e.leaf())`, and the list goes to `RuleCond::All(&[…])` or `RuleCond::Any(&[…])`.
* `async fn`. The tree is `.init "async" f`, so a program that treats it as an ordinary function
  gets stuck.
* `const fn`, read as `fn`.
* `dyn A + B`. The bounds stay in the tree. The evaluator ignores types.
* `enum` declarations.
* struct patterns, `P { x, y: q, .. }`.

`Bridge.parseItem` also refuses programs that `Bridge.eval` would misread. That check is about another
evaluator, so `parseItem` here has its own: `faithful`. The evaluator in `TimelineProof/Semantics.lean`
is stuck on what it does not know. `faithful` refuses what it would run and get wrong.
-/
namespace TimelineProof
open Bridge (Rs Tok Mode P PR fail eat ident opt peek pathTail mkPath isUpper lex fuel skipVis skipTo)

/-- `conds!`: `e.leaf()` for an operand and `RuleCond::Not(&e.leaf())` for a negated one. -/
def conds : Rs → Rs
  | .cons (.not e) t =>
    .cons (.call (.path "RuleCond::Not") (.cons (.addr (.mcall e "leaf" .nil .nil)) .nil)) (conds t)
  | .cons e t => .cons (.mcall e "leaf" .nil .nil) (conds t)
  | r => r

/-- The expansion of `all!` or `any!`. -/
def group (con : String) (es : Rs) : Rs :=
  match es with
  | .arr es => .call (.path con) (.cons (.addr (.arr (conds es))) .nil)
  | _ => .wild

/-- Fields of a struct pattern. `..` is `.init ".." .wild`. -/
def fieldPats (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '}' ' ') then return Rs.nil
    if ← opt (.p '.' '.') then eat (.p '}' ' '); return Rs.cons (.init ".." .wild) .nil
    let f ← ident
    let p ← (do if ← opt (.p ':' ' ') then self .pat else return Rs.var f)
    if ← opt (.p ',' ' ') then let r ← fieldPats self n; return Rs.cons (.init f p) r
    eat (.p '}' ' ')
    return Rs.cons (.init f p) .nil

/-- Bounds after `dyn T`. -/
def bounds (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => do
    if ← opt (.p '+' ' ') then
      let t ← self .ty; let r ← bounds self n; return Rs.cons t r
    return Rs.nil

def step (self : Mode → P Rs) (m : Mode) : P Rs := fun ts => match m, ts with
  | .unary _, .id x :: .p '!' ' ' :: .p '[' ' ' :: r =>
    if x = "all" then (do let es ← self (.exprs ']'); return group "RuleCond::All" es) r
    else if x = "any" then (do let es ← self (.exprs ']'); return group "RuleCond::Any" es) r
    else Bridge.step self m ts
  | .ty, .kw 23 :: r =>
    (do let t ← self .ty; let bs ← bounds self 8; return Rs.ty "dyn" (.cons t bs)) r
  | .patAlt .nil, .id x :: r =>
    if x = "_" then .ok .wild r else
      (do let p ← pathTail 8 none x
          if isUpper p.2 then
            if ← opt (.p '{' ' ') then
              let fs ← fieldPats self 32
              return Rs.struct p.1 fs .nil
          if ← opt (.p '(' ' ') then
            let ps ← self (.pats ')')
            return Rs.call (mkPath p) ps
          return mkPath p) r
  | m, ts => Bridge.step self m ts

def parse : Nat → Mode → P Rs
  | 0 => fun _ => .err
  | n+1 => step (parse n)

/-- Variants of an `enum`. A variant with data keeps the types. An attribute is refused, since `cfg`
could remove the variant. -/
def variants (self : Mode → P Rs) : Nat → P Rs
  | 0 => fail
  | n+1 => fun ts => match ts with
    | .p '}' ' ' :: r => .ok .nil r
    | ts =>
      (do let v ← ident
          let t ← (do if ← opt (.p '(' ' ') then self (.tys ')') else return Rs.nil)
          if ← opt (.p ',' ' ') then
            let r ← variants self n; return Rs.cons (.param (.path v) t) r
          eat (.p '}' ' '); return Rs.cons (.param (.path v) t) .nil) ts

def item (self : Mode → P Rs) : P Rs := fun ts => match skipVis ts with
  | .kw 26 :: .kw 11 :: r => (do let f ← Bridge.item self; return Rs.init "async" f) (.kw 11 :: r)
  | .kw 14 :: .kw 11 :: r => Bridge.item self (.kw 11 :: r)
  | .id "enum" :: .id name :: .p '{' ' ' :: r =>
    (do let vs ← variants self 200; return Rs.structDecl ("enum " ++ name) vs) r
  | ts => Bridge.item self ts

/-! ## What the evaluator would misread

**`&mut` parameters.** The evaluator holds one by value and writes to it by name. A copy under another
name, or in a call, would lose its writes. So such a parameter `x` may occur only as `x.f`, as the
target `x.f = e`, or as `for (a, q) in x.iter_mut().zip(e)`, which makes `a` one more such name.

**`collect`.** The evaluator always builds a list. Rust builds what the type says. So the type must be
visible and a `Vec`.

**Calls of variables.** A name in front of `(..)` is looked up among functions, never among variables. -/

/-- No use of the names `ms`, which hold a `&mut`, beyond those above, and no other write to a field. -/
def ownWrites (ms : List String) : Rs → Bool
  | .var x => !ms.contains x
  | .field (.var _) _ => true
  | .assign (.field (.var x) _) e => ms.contains x && ownWrites ms e
  | .assign (.var x) e => !ms.contains x && ownWrites ms e
  | .assign .. | .opAssign .. => false
  | .forE (.tup (.cons (.var a) (.cons _ .nil)))
      (.mcall (.mcall (.var x) "iter_mut" .nil .nil) "zip" .nil (.cons e .nil)) b =>
    ms.contains x && ownWrites ms e && ownWrites (a :: ms) b
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .call a b | .clos a b | .cast a b
  | .letc a b | .mtch a b | .struct _ a b | .range a b | .rep a b | .alt a b =>
    ownWrites ms a && ownWrites ms b
  | .not a | .neg a | .addr a | .addrMut a | .deref a | .field a _ | .tryE a | .blk a | .semi a
  | .ret a | .init _ a | .tup a | .arr a => ownWrites ms a
  | .mcall a _ _ b => ownWrites ms a && ownWrites ms b
  | .ite a b d | .arm a b d | .forE a b d => ownWrites ms a && ownWrites ms b && ownWrites ms d
  | .letS a _ b d => ownWrites ms a && ownWrites ms b && ownWrites ms d
  | _ => true

def isCollect : Rs → Bool
  | .mcall _ "collect" .nil .nil => true
  | _ => false

/-- Struct fields that are a `Vec`. `checks/TimelineRules.py` compares the declaration. -/
def vecFields : List (String × String) := [("LevelLists", "post")]

/-- The last expression of a body. -/
def tailOf : Rs → Rs
  | .blk b => tailOf b
  | .cons h .nil => h
  | .cons _ t => tailOf t
  | r => r

/-- Each `collect` fills a field of `vecFields`, or is `Ok(it.collect())` at the end of a function that
returns `Result<Vec<_>, _>`. -/
def collectsVecs (ret body : Rs) : Bool :=
  let all := Bridge.gather (fun | .mcall _ "collect" _ _ => [()] | _ => []) body
  let fields := Bridge.gather (fun
    | .struct n fs _ => Bridge.gather (fun
      | .init f e => if vecFields.contains (n, f) && isCollect e then [()] else []
      | _ => []) fs
    | _ => []) body
  let last := match ret, tailOf body with
    | .ty "Result" (.cons (.ty "Vec" _) _), .call (.path "Ok") (.cons e .nil) => if isCollect e then 1 else 0
    | _, _ => 0
  all.length == fields.length + last

def faithful : Rs → Bool
  | .init "async" f => faithful f
  | .fn _ ps t b =>
    let bound := Bridge.namesOf (fun _ => true) ps ++ (Bridge.binders b).map (·.1)
    let called := Bridge.gather (fun | .call (.var g) _ => [g] | _ => []) b
    Bridge.allOf (fun | .param _ t => !Bridge.nestsMutRef t | _ => true) ps && !Bridge.hasMutRef t &&
      ownWrites (Bridge.namesOf Bridge.isMutRef ps) b && collectsVecs t b && !called.any bound.contains
  | .const _ _ e => collectsVecs .nil e
  | _ => true

/-- Parse one Rust item. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if faithful r then some r else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `timeline_item f "…"` adds `f.src`, its syntax tree `f` and
`f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "timeline_item " id:ident s:str : command => do
  let src := s.getString
  let some r := parseItem src | throwError "{id}: outside the Rust fragment"
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `src, levelParams := [], type := mkConst ``String
      value := mkStrLit src, hints := .abbrev, safety := .safe }
    addAndCompile <| .defnDecl {
      name := n, levelParams := [], type := mkConst ``Rs
      value := toExpr r, hints := .abbrev, safety := .safe }
    enableRealizationsForConst n
    let some' := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Rs) (mkConst n)
    let opt := mkApp (mkConst ``Option [0]) (mkConst ``Rs)
    addDecl <| .thmDecl {
      name := n ++ `parses, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``parseItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

end TimelineProof
