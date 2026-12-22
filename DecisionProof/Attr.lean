import DecisionProof.Engine

/-- Runs the evaluator of `DecisionProof/Semantics.lean` on concrete syntax. -/
register_simp_attr de
/-- What the functions of the engine return, by name. -/
register_simp_attr runs

namespace DecisionProof
open Lean Meta Elab Command Term

/-- Adds the defining equations of each function to the `de` simp set. -/
elab "de_eqns " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverload n
    let eqs ← liftTermElabM <| getEqnsFor? c
    for e in eqs.getD #[] do
      elabCommand (← `(attribute [de] $(mkIdent (`_root_ ++ e))))

/-- The literal that a closed term of type `String`, `Nat`, `Bool`, or an `Option`, `List` or pair of them
evaluates to. The kernel does the evaluation. `none` if there is no such literal. -/
def literal : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | n+1, e => do
    let kernel (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
    let number (e : Expr) : MetaM (Option Nat) := return (← kernel e).rawNatLit?
    let t ← kernel (← inferType e)
    if t.isConstOf ``String then
      let mut l ← kernel (mkApp (mkConst ``String.toList) e)
      let mut cs := #[]
      while l.isAppOfArity ``List.cons 3 do
        let some c ← number (mkApp (mkConst ``Char.toNat) l.appFn!.appArg!) | return none
        cs := cs.push (Char.ofNat c)
        l ← kernel l.appArg!
      return some (mkStrLit (String.ofList cs.toList))
    if t.isConstOf ``Nat then return (← number e).map mkNatLit
    let v ← kernel e
    let .const c us := v.getAppFn | return none
    let some (.ctorInfo i) := (← getEnv).find? c | return none
    let args := v.getAppArgs
    let mut out := args.extract 0 i.numParams
    for a in args.extract i.numParams args.size do
      let some a ← literal n a | return none
      out := out.push a
    return some (mkAppN (.const c us) out)

/-- Evaluates a call whose arguments are literals. The proof is `Eq.refl`, so the kernel checks the
result again. -/
def groundStep (e : Expr) : Simp.SimpM Simp.Step := do
  if e.hasFVar || e.hasMVar then return .continue
  let some v ← literal 100 e | return .continue
  return .done { expr := v, proof? := some (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e v)) }

end DecisionProof
