import PageProof.Source

/-! The rewritten trees, written out so that `simp` need not run `norm`. Each `f.norm_eq` is `rfl`, checked by the kernel. -/
namespace PageProof
open Lean Elab Command Term Meta Bridge

/-- A closed tree, written out. The kernel reduces each node. -/
partial def written (e : Expr) : MetaM Expr := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  let args ← e.getAppArgs.mapM fun a => do if ← isDefEq (← inferType a) (mkConst ``Rs) then written a else pure (← ofExceptKernelException (Kernel.whnf (← getEnv) {} a))
  return mkAppN e.getAppFn args

/-- `normal f` adds `f.tree`, the value of `norm f`, and `f.norm_eq : norm f = f.tree`. -/
elab "normal " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let r ← liftTermElabM <| written (mkApp (mkConst ``norm) (mkConst n))
  liftTermElabM do
    addAndCompile <| .defnDecl {
      name := n ++ `tree, levelParams := [], type := mkConst ``Rs
      value := r, hints := .abbrev, safety := .safe }
    enableRealizationsForConst (n ++ `tree)
    addDecl <| .thmDecl {
      name := n ++ `norm_eq, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Rs) (mkApp (mkConst ``norm) (mkConst n)) (mkConst (n ++ `tree))
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Rs) (mkConst (n ++ `tree)) }

set_option maxRecDepth 100000
normal Src.byScoreDesc
normal Src.decodedOnTop
normal Src.recordRerank
normal Src.decodeScore
normal Src.samplePlackettLuce
normal Src.topKByScore
normal Src.exploreTopK
normal Src.recordRequest
normal Src.exploreScore

end PageProof
