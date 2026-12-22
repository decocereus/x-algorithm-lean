import Bridge.Syntax

/-- Unfolds the evaluator of `ScoringInputProof/Semantics.lean` on concrete syntax. -/
register_simp_attr sir

/-!
Reads the Rust items that build the inputs of the value model.

The lexer, the grammar and the syntax trees are those of `Bridge/Syntax.lean`.
`Bridge.parseItem` also refuses trees that `Bridge.eval` could misread, such as a
loop over a `&mut` slice or a call of a local closure. `readItem` skips that filter, because its trees are run
by the evaluator in `Semantics.lean`, which has its own rules. `readItem` is an
ordinary Lean function and the kernel runs it.
-/
namespace ScoringInputs
open Bridge

/-- The grammar has no `>>`. Rust defines `a >> b` as `Shr::shr(a, b)`, so the
exact form `(a >> b)` on two names is read as `(a.shr(b))`. No other form is. -/
def shifts : List Tok → List Tok
  | .p '(' ' ' :: .id a :: .p '>' ' ' :: .p '>' ' ' :: .id b :: .p ')' ' ' :: r =>
    .p '(' ' ' :: .id a :: .p '.' ' ' :: .id "shr" :: .p '(' ' ' :: .id b :: .p ')' ' ' :: .p ')' ' ' :: shifts r
  | t :: r => t :: shifts r
  | [] => []

/-- Parse one Rust item, without the restrictions of `Bridge.accepts`. -/
def readItem (s : String) : Option Rs :=
  match lex (4 * fuel) false s.toList with
  | none => none
  | some ts => match item (parse fuel) (shifts ts) with
    | .ok r [] => some r
    | _ => none

open Lean Elab Command Term Meta in
/-- `read_item f "…"` adds `f.src`, the tree `f` and `f.reads : readItem f.src = some f`. -/
elab "read_item " n:ident s:str : command => do
  let some r := readItem s.getString | throwError "{n.getId}: outside the Rust fragment"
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
    addDecl <| .thmDecl {
      name := n ++ `reads, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) opt (mkApp (mkConst ``readItem) (mkConst (n ++ `src))) some'
      value := mkApp2 (mkConst ``Eq.refl [1]) opt some' }

open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `sir` simp set. -/
elab "sir_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [sir] $(mkIdent (`_root_ ++ e))))

end ScoringInputs
