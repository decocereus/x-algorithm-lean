import Bridge.Semantics
import TopicFilterProof.Reader

/-!
# The reader for the topic hydrator

`hydration_item` reads a function with the grammar of `Bridge`. It adds no syntax. `Bridge.eval` has no meaning for two forms of these texts, so `norm` rewrites them, and the
theorems run the rewritten tree:

| Rust | Read as |
| --- | --- |
| `let f = \|x\| b;` and later `f(a)` | `{ let x = a; b }` where `f(a)` was |
| the arm `TopicFilteringExperiment::X => b` | the arm `it' if it' == TopicFilteringExperiment::X => b`. No name in Rust is `it'` |

The first is done only if `b` has no effect and no `return` or `?`, if `f` is only called, with one argument, and if no name in `b` is bound again after the `let`. Rust
refuses to change what `b` borrows as long as `f` is still called. The second is right for an enum without fields whose `PartialEq` is derived. `checks/TopicHydration.py`
compares the declaration of the enum and its `derive` with upstream.

`Bridge.accepts` checks the rewritten tree with two kinds of name changed. The theorems do not run those changes.

* It refuses `Self::X`, because `Bridge.eval` cannot look it up. Here a context gives every `Self::X` a value. The check sees `Own::X`.
* It refuses a call of a name that the body binds. `let g = g(..);` as the very first statement calls the function `g`, since no local `g` exists yet. The check sees `g'(..)` there.
  A later call of `g` is refused as before.

`accepts` does not know `iter_mut`. `onlyWritten` allows it only in `for (x, ..) in y.iter_mut().zip(..)`, and there `x` may only be used as in `x.f = ..`. So no `&mut` is
copied or stored.
-/
namespace TopicHydration
open Bridge
open TopKProof (rewrite)

/-! ## Rewriting -/

/-- A variant of the enum. -/
def isKind (p : String) : Bool := "TopicFilteringExperiment::".toList.isPrefixOf p.toList

def variantArm : Rs → Rs
  | .arm (.path p) .nil b => if isKind p then .arm (.var "it'") (.bin "==" (.var "it'") (.path p)) b else .arm (.path p) .nil b
  | r => r

/-- No `return` and no `?`. -/
def stays (e : Rs) : Bool := (gather (fun
  | .ret _ => [()]
  | .tryE _ => [()]
  | _ => []) e).isEmpty

/-- Every variable that is read in `e`. -/
def reads : Rs → List String := gather fun
  | .var x => [x]
  | _ => []

/-- How often `f` is called with one argument. -/
def callsOf (f : String) (e : Rs) : Nat := (gather (fun
  | .call (.var g) (.cons _ .nil) => if g == f then [()] else []
  | _ => []) e).length

/-- `f(a)` becomes `{ let x = a; b }`. -/
def put (f x : String) (b : Rs) : Rs → Rs := rewrite fun
  | .call (.var g) (.cons a .nil) => if g == f then .blk (.cons (.letS (.var x) .nil a .nil) (.cons b .nil)) else .call (.var g) (.cons a .nil)
  | r => r

/-- `let f = |x| b;` and the rest of its block. -/
def inline : Rs → Rs := rewrite fun
  | .cons (.letS (.var f) .nil (.clos (.cons (.var x) .nil) b) .nil) r =>
    let later := (binders r).map (·.1)
    if isPure b && stays b && TopicFilter.uses f r == callsOf f r && !later.contains f && (reads b).all (!later.contains ·) then put f x b r
    else .cons (.letS (.var f) .nil (.clos (.cons (.var x) .nil) b) .nil) r
  | r => r

def norm : Rs → Rs
  | .fn n ps t b => .fn n ps t (rewrite variantArm (inline b))
  | r => r

/-! ## The check -/

def ownPath : Rs → Rs
  | .path p => .path (if okPath p then p else "Own::" ++ p)
  | r => r

/-- `let g = g(..);` as the first statement, where `g` is no parameter. -/
def firstCall (ps : Rs) : Rs → Rs
  | .blk (.cons (.letS (.var x) .nil (.call (.var g) as) .nil) r) =>
    .blk (.cons (.letS (.var x) .nil (.call (.var (if x == g && !(namesOf (fun _ => true) ps).contains g then g ++ "'" else g)) as) .nil) r)
  | b => b

/-- What `Bridge.accepts` is shown. -/
def shown : Rs → Rs
  | .fn n ps t b => .fn n ps t (rewrite ownPath (firstCall ps b))
  | r => r

/-- The names `x` of `for (x, ..) in y.iter_mut().zip(..)`. -/
def lentNames : Rs → List String := gather fun
  | .forE (.tup (.cons (.var x) _)) (.mcall (.mcall (.var _) m .nil .nil) z .nil _) _ => if m == "iter_mut" && z == "zip" then [x] else []
  | _ => []

/-- How often `iter_mut` is called. -/
def iterMuts (e : Rs) : Nat := (gather (fun
  | .mcall _ m _ _ => if m == "iter_mut" then [()] else []
  | _ => []) e).length

/-- How often `x` is used as in `x.f = ..`. -/
def fieldWrites (x : String) (e : Rs) : Nat := (gather (fun
  | .assign (.field (.var y) _) _ => if y == x then [()] else []
  | _ => []) e).length

/-- `iter_mut` is only used in such a loop, and its elements are only written to. The one other use is the name in the pattern. -/
def onlyWritten : Rs → Bool
  | .fn _ _ _ b => iterMuts b == (lentNames b).length && (lentNames b).all fun x => TopicFilter.uses x b == fieldWrites x b + 1
  | _ => true

/-- Parse one Rust function. `none` if anything is outside the fragment. -/
def parseItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) ts with
    | .ok r [] => if onlyWritten (norm r) && accepts (shown (norm r)) then some (norm r) else none
    | _ => none

open Lean Elab Command Term Meta in
/-- `hydration_item f "…"` adds `f.src`, its syntax tree `f` and `f.parses : parseItem f.src = some f`. The proof is `rfl`, so the kernel runs the parser. -/
elab "hydration_item " id:ident s:str : command => do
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

end TopicHydration
