import Lean

/-- Unfolds the evaluator of `TimelineProof/Semantics.lean` on concrete syntax. -/
register_simp_attr tl

namespace TimelineProof
open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `tl` simp set. -/
elab "tl_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [tl] $(mkIdent (`_root_ ++ e))))

open Lean Elab Command Term Meta in
/-- `kernel_eq h : a = b` adds the theorem with proof `Eq.refl b`. Only the kernel evaluates `a`,
which is faster than the elaborator's `rfl` and checks the same thing. -/
elab "kernel_eq " id:ident " : " p:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let e ← elabTerm p (mkSort 0)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let some (t, _, b) := e.eq? | throwError "not an equation"
    addDecl <| .thmDecl {
      name := n, levelParams := [], type := e
      value := mkApp2 (mkConst ``Eq.refl [← getLevel t]) t b }

end TimelineProof
