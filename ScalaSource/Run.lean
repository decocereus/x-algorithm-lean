import ScalaSource.Semantics

/-!
Tactics that run the evaluator inside a proof of `eval … = r`.

They compute with the kernel's own reducer and record nothing but definitional
equalities, which the kernel checks again when it accepts the theorem. A wrong step
makes the theorem fail. Nothing here is trusted.

* `krfl` closes `a = b` when both sides compute to the same term.
* `run_end` first uses hypotheses `c = true` or `c = false` to decide what they can.
* `run_split h` stops at the first undecided `Bool`, and splits on it as `h`. A
  hypothesis `c = true` or `c = false` in the context decides `c`.
* `run_rw e` stops at the first unknown term `t` and rewrites it with `e : t = u`.
  Arguments of `e` left as `_` are read off from `t`. Undetermined premises become goals.
  `e` may also say `∃ x …, t = u`.
* `run_call e` does the same for `e : f a = u` before `f a` is computed. It is how one
  member uses the theorem about another.
* `run_show` reports where the computation stops.
-/
namespace ScalaSource
open Lean Meta Elab Tactic

private def locals : MetaM LocalContext := do instantiateLCtxMVars (← getLCtx)

private def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← locals) (← instantiateMVars e) with
  | .ok e => return e
  | .error _ => throwError "cannot compute{indentExpr e}"

/-- The unknown that blocks `e`, and `e` with a hole in its place. The search ends early
at a term that `stop` accepts. -/
private partial def blocked (e : Expr) (stop : Expr → MetaM Bool := fun _ => return false) :
    MetaM (Expr × (Expr → Expr)) := do
  if ← stop e then return (e, id)
  let e ← kwhnf e
  let f := e.getAppFn
  if let .const c _ := f then
    if let some (.recInfo i) := (← getEnv).find? c then
      let args := e.getAppArgs
      if h : i.getMajorIdx < args.size then
        let m := args[i.getMajorIdx]
        let (t, k) ← blocked m stop
        -- A `match` with a default case passes on facts about the term it splits.
        let after := i.getMajorIdx + 1
        return (t, fun x =>
          let r := k x
          mkAppN (mkAppN f ((args.take after).set! i.getMajorIdx r))
            ((args.drop after).map (·.replace fun e => if e == m then some r else none)))
  if let .proj s n b := f then
    unless b.getAppFn.isConst || b.isFVar do
      let b' ← kwhnf b
      unless b'.isFVar || b'.getAppFn matches .proj .. do
        let (t, k) ← blocked b stop
        return (t, fun x => mkAppN (.proj s n (k x)) e.getAppArgs)
  return (e, id)

private def sides (g : MVarId) : MetaM (Expr × Expr × Expr) := do
  let some r := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "not an equality"
  return r

elab "krfl" : tactic => do
  let g ← getMainGoal
  let (α, a, b) ← sides g
  match Kernel.isDefEq (← getEnv) (← g.withContext locals) a b with
  | .ok true => pure ()
  | .ok false => throwError "the two sides compute to different terms"
  | .error e => throwError e.toMessageData {}
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)

/-- `exact`, with the types compared by computation. -/
elab "kexact " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← elabTermEnsuringType e none
    match Kernel.isDefEq (← getEnv) (← locals) (← instantiateMVars (← inferType e))
        (← instantiateMVars (← g.getType)) with
    | .ok true => g.assign e
    | _ => throwError "type mismatch"

/-- A hypothesis that fixes the Boolean `c`. -/
private def decided (c : Expr) : MetaM (Option (Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if b.isConstOf ``true || b.isConstOf ``false then
        if let .ok true := Kernel.isDefEq (← getEnv) (← locals) a c then
          return some (b, d.toExpr)
  return none

/-- From `h : t = v`, reduce the goal `k t = b` to `k v = b`. -/
private def replace (g : MVarId) (t v h : Expr) (k : Expr → Expr) : MetaM MVarId := g.withContext do
  let (α, _, b) ← sides g
  let u ← getLevel α
  let T ← inferType t
  let goal x := mkApp3 (mkConst ``Eq [u]) α (k x) b
  let g' ← mkFreshExprSyntheticOpaqueMVar (goal v)
  let motive ← withLocalDeclD `x T fun x => mkLambdaFVars #[x] (goal x)
  let e := mkApp6 (mkConst ``congrArg [← getLevel T, 1]) T (mkSort 0) t v motive h
  g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (goal t) (goal v) e g')
  return g'.mvarId!

/-- Decide what the context decides. Then `none` if the left side is finished. -/
private partial def advance (g : MVarId) : MetaM (MVarId × Option (Expr × (Expr → Expr))) :=
  g.withContext do
    let (_, a, _) ← sides g
    let (t, k) ← blocked a
    if let .const c _ := t.getAppFn then
      if ((← getEnv).find? c).any (· matches .ctorInfo _) then return (g, none)
    if (← kwhnf (← inferType t)).isConstOf ``Bool then
      if let some (v, h) ← decided t then return ← advance (← replace g t v h k)
    return (g, some (t, k))

private def swap (g : MVarId) : MetaM MVarId := g.withContext do
  let (α, a, b) ← sides g
  let u ← getLevel α
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [u]) α b a)
  g.assign (mkApp4 (mkConst ``Eq.symm [u]) α b a g')
  return g'.mvarId!

/-- Runs the right side too, if that is what is left. -/
private def advanceBoth (g : MVarId) : MetaM (MVarId × Option (Expr × (Expr → Expr))) := do
  match ← advance g with
  | (g, some r) => return (g, some r)
  | (g, none) => match ← advance (← swap g) with
    | (g, some r) => return (g, some r)
    | (g, none) => return (← swap g, none)

elab "run_show" : tactic => do
  let (g, r) ← advanceBoth (← getMainGoal)
  replaceMainGoal [g]
  g.withContext do match r with
    | none => logInfo "finished"
    | some (t, _) => logInfo m!"{t.getAppFn}\n{t.getAppArgs.toList.drop 1}"

elab "run_end" : tactic => do
  let (g, r) ← advanceBoth (← getMainGoal)
  if let some (t, _) := r then g.withContext do throwError "blocked on{indentExpr t}"
  replaceMainGoal [g]
  evalTactic (← `(tactic| krfl))

/-- `e` with every copy of the Boolean `t` as a hole. Copies are found by computation. -/
private def holes (e t : Expr) : MetaM (Expr → Expr) := do
  let env ← getEnv
  let lctx ← locals
  let seen : IO.Ref (Array Expr) ← IO.mkRef #[]
  let rec visit (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    if !e.hasLooseBVars && (e.isApp || e.isProj) then
      if let .ok ty := Kernel.whnf env lctx (← inferType e) then
        if ty.isConstOf ``Bool then
          if let .ok true := Kernel.isDefEq env lctx e t then
            seen.modify (·.push e); return
    match e with
    | .app f a => visit f; visit a
    | .lam _ d b _ | .forallE _ d b _ => visit d; visit b
    | .letE _ d v b _ => visit d; visit v; visit b
    | .proj _ _ b | .mdata _ b => visit b
    | _ => pure ()
  (visit (← instantiateMVars e)).run' {}
  let cs ← seen.get
  return fun x => if cs.isEmpty then e else e.replace fun u => if cs.contains u then some x else none

elab "run_split " h:ident : tactic => do
  let (g, r) ← advanceBoth (← getMainGoal)
  replaceMainGoal [g]
  let some (t, k) := r | throwError "finished"
  g.withContext do
    unless (← kwhnf (← inferType t)).isConstOf ``Bool do throwError "blocked on{indentExpr t}"
    let (α, _, b) ← sides g
    let u ← getLevel α
    let bool := mkConst ``Bool
    let hyp x := mkApp3 (mkConst ``Eq [1]) bool t x
    let r ← holes b t
    let goal x := mkApp3 (mkConst ``Eq [u]) α (k x) (r x)
    let side (v : Name) := do
      let m ← mkFreshExprSyntheticOpaqueMVar (.forallE h.getId (hyp (mkConst v)) (goal (mkConst v)) .default)
      let (_, m') ← m.mvarId!.intro h.getId
      return (m, m')
    let (f, f') ← side ``false
    let (t', t'') ← side ``true
    let motive ← withLocalDeclD `x bool fun x => do
      mkLambdaFVars #[x] (.forallE h.getId (hyp x) (goal x) .default)
    g.assign (.app (mkApp4 (mkConst ``Bool.rec [0]) motive f t' t) (mkApp2 (mkConst ``Eq.refl [1]) bool t))
    replaceMainGoal [t'', f']

private partial def body (e : Expr) : Expr :=
  if e.isAppOfArity ``Exists 2 then
    match e.appArg! with
    | .lam _ _ b _ => body b
    | b => b
  else e

/-- Names the witnesses of `e : ∃ x …, a = v`. -/
private partial def witness (g : MVarId) (e : Expr) : MetaM (MVarId × Expr × Expr) :=
  g.withContext do
    let ty ← instantiateMVars (← whnfR (← inferType e))
    if ty.isAppOf ``Exists then
      let (h, g) ← (← g.assert `h ty e).intro1P
      let #[s] ← g.cases h | throwError "unexpected cases"
      witness s.mvarId s.fields.back!
    else
      let some (_, _, v) := ty.eq? | throwError "not an equality{indentExpr ty}"
      return (g, e, v)

elab "run_rw " e:term : tactic => do
  let (g, r) ← advanceBoth (← getMainGoal)
  replaceMainGoal [g]
  let some (t, k) := r | throwError "finished"
  g.withContext do
    let (e, _) ← elabTermWithHoles e none `run_rw (allowNaturalHoles := true)
    let (ms, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType e))
    let e := mkAppN e ms
    let some (_, a, v) := (body ty).eq? | throwError "not an equality{indentExpr ty}"
    let as := a.getAppArgs.reverse
    let ts := t.getAppArgs.reverse
    for x in as, y in ts do
      let x ← instantiateMVars x
      if x.isMVar then
        unless ← x.mvarId!.isAssigned do x.mvarId!.assign y
      else if x.hasExprMVar then discard <| isDefEq x y
    let v ← instantiateMVars v
    if v.hasExprMVar && !ty.isAppOf ``Exists then throwError "undetermined{indentExpr v}\nblocked on{indentExpr t}"
    let e ← instantiateMVars e
    match Kernel.isDefEq (← getEnv) (← locals) (← instantiateMVars a) t with
    | .ok true => pure ()
    | _ => throwError "does not apply{indentExpr (← instantiateMVars a)}\nblocked on{indentExpr t}"
    let rest ← getMVarsNoDelayed e
    let (g, e, v) ← witness g e
    let g' ← g.withContext <| replace g t v e k
    replaceMainGoal (g' :: rest.toList)

elab "run_call " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← elabTermEnsuringType e none
    let e ← instantiateMVars e
    let some (α, a, _) := (body (← instantiateMVars (← inferType e))).eq?
      | throwError "not an equality{indentExpr (← inferType e)}"
    let env ← getEnv
    let lctx ← locals
    let same x y := Kernel.isDefEq env lctx x y matches .ok true
    let α ← kwhnf α
    let stop x := do
      if x.hasLooseBVars then return false
      let β ← kwhnf (← inferType x)
      return α.getAppFn == β.getAppFn && same β α && same x a
    let find (g : MVarId) := do
      let (_, l, _) ← sides g
      let (t, k) ← blocked l stop
      return (t, k, ← stop t)
    let mut g := g
    let mut (t, k, found) ← find g
    unless found do
      g := (← advance g).1
      replaceMainGoal [g]
      (t, k, found) ← find g
    unless found do throwError "no such call. Blocked on{indentExpr t}"
    let (g2, e, v) ← witness g e
    let g' ← g2.withContext <| replace g2 t v e k
    replaceMainGoal [g']

end ScalaSource
