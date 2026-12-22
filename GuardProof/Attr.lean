import Lean

/-- Unfolds the evaluator of `GuardProof/Semantics.lean` on concrete syntax. -/
register_simp_attr gd

namespace GuardProof
open Lean Elab Command Term Meta in
/-- Adds the defining equations of each function to the `gd` simp set. -/
elab "gd_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [gd] $(mkIdent (`_root_ ++ e))))

open Lean Elab Command Term Meta in
/-- `kernel_eq h : a = b` adds the theorem with proof `Eq.refl b`. Only the kernel evaluates `a`. -/
elab "kernel_eq " id:ident " : " p:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let e ← elabTerm p (mkSort 0)
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let some (t, _, b) := e.eq? | throwError "not an equation"
    addDecl <| .thmDecl {
      name := n, levelParams := [], type := e
      value := mkApp2 (Lean.mkConst ``Eq.refl [← getLevel t]) t b }

open Lean Elab Command Term Meta in
/-- `name_of f T "P"` defines `f : T → String`, which maps the constructor `X` to `P::X`, or to `X` if `P` is empty. -/
elab "name_of " f:ident ty:ident pre:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload ty
  let .inductInfo i ← getConstInfo n | throwError "{n}: not an inductive type"
  let mut ps := #[]
  let mut es := #[]
  for c in i.ctors do
    let k := (← getConstInfoCtor c).numFields
    let hs := Array.replicate k (← `(_))
    ps := ps.push (← `($(mkIdent (`_root_ ++ c)) $hs*))
    es := es.push (quote <| if pre.getString.isEmpty then c.getString! else s!"{pre.getString}::{c.getString!}")
  elabCommand (← `(def $f (x : $(mkIdent (`_root_ ++ n))) : String := match x with $[| $ps => $es]*))

open Lean Elab Command Term Meta in
/-- `literal f := e` defines `f` as the normal form of `e` and proves `f_eq : e = f`. -/
elab "literal " id:ident " := " e:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let e ← elabTerm e none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let t ← inferType e
    let v ← withTransparency .all <| reduce e
    addAndCompile <| .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
    let u ← getLevel t
    let c := Lean.mkConst n
    addDecl <| .thmDecl {
      name := n.appendAfter "_eq", levelParams := [], type := mkApp3 (Lean.mkConst ``Eq [u]) t e c
      value := mkApp2 (Lean.mkConst ``Eq.refl [u]) t c }

open Lean Elab Tactic Meta in
/-- Closes `a = b` with `Eq.refl b`. Only the kernel compares the two sides. -/
elab "krfl" : tactic => withMainContext do
  let g ← getMainGoal
  let e ← instantiateMVars (← g.getType)
  let some (t, _, b) := e.consumeMData.eq? | throwError "not an equation"
  g.assign (mkApp2 (Lean.mkConst ``Eq.refl [← getLevel t]) t b)

open Lean Elab Tactic Meta in
/-- `krfl` that fails at once if the kernel finds a difference. -/
elab "krfl?" : tactic => withMainContext do
  let g ← getMainGoal
  let e ← instantiateMVars (← g.getType)
  let some (t, a, b) := e.consumeMData.eq? | throwError "not an equation"
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b) do throwError "the sides differ"
  g.assign (mkApp2 (Lean.mkConst ``Eq.refl [← getLevel t]) t b)

open Lean Elab Tactic Meta in
/-- The same, by way of the normal form of `b`. This is faster if `b` computes a number. -/
elab "krfl!" : tactic => withMainContext do
  let g ← getMainGoal
  let e ← instantiateMVars (← g.getType)
  let some (t, a, b) := e.consumeMData.eq? | throwError "not an equation"
  let u ← getLevel t
  let c ← withTransparency .all <| reduce b
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [u]) t c
  let left ← mkExpectedTypeHint refl (← mkEq a c)
  let right ← mkExpectedTypeHint refl (← mkEq c b)
  g.assign (← mkEqTrans left right)

end GuardProof
