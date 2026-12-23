import OuterSourceProof.Inputs

/-!
How the bodies are run in proofs.

The syntax is concrete, so the kernel can run a body whose inputs are variables, up to a loop over a list that is a variable. `by_kernel` closes a
goal that holds by such a run. `resume e` runs the left side up to the point where it waits for the left side of `e`, and puts the right side
there. Both only build a term. The kernel checks it like any other, so a mistake in these tactics cannot prove anything false.
-/
namespace OuterSource
open Bridge (Rs)

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl`. -/
elab "by_kernel" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType')
    let some (α, a, _) := t.eq? | throwError "not an equation"
    g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)

open Lean Meta in
/-- `t` may be `call`: the same function, and no argument is another constant. -/
def fits (call t : Expr) : Bool :=
  t.getAppFn.constName?.isSome && t.getAppFn.constName? == call.getAppFn.constName? && t.getAppNumArgs == call.getAppNumArgs &&
    (t.getAppArgs.zip call.getAppArgs).all fun (x, y) => !(x.isConst && y.isConst && x != y)

open Lean Meta in
/-- Where the run of `t` waits for `call`: the term around it, with `x` in the place of the call, and the call as it stands there. It looks `depth` matches deep. -/
def waits (call x : Expr) (depth : Nat) (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let depth + 1 := depth | return none
  let t := t.headBeta
  if fits call t then return some (x, t)
  let w ← ofExceptKernelException (Kernel.whnf (← getEnv) (← instantiateLCtxMVars (← getLCtx)) t)
  match w.getAppFn with
  | .proj n i e =>
    let some (b, c) ← waits call x depth e | return none
    return some (mkAppN (.proj n i b) w.getAppArgs, c)
  | .const name _ =>
    let some (.recInfo r) := (← getEnv).find? name | return none
    let args := w.getAppArgs
    let some major := args[r.getMajorIdx]? | return none
    let some (b, c) ← waits call x depth major | return none
    return some (mkAppN w.getAppFn (args.map (·.replace fun e => if e == major then some b else none)), c)
  | _ => return none

open Lean Elab Tactic Meta in
/-- `resume e` for `e : call = value` puts `value` wherever the call stands. Or `e : ∀ s, call s = value s` with the state `s` that the run has there. -/
elab "resume " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← instantiateMVars (← Tactic.elabTerm e none)
    let type ← instantiateMVars (← whnfR (← inferType e))
    let some (β, call, _) := type.getForallBody.eq? | throwError "not an equation"
    let t ← instantiateMVars (← g.getType')
    let some (α, a, b) := t.eq? | throwError "the goal is not an equation"
    let (around, found) ← withLocalDeclD `x β fun x => do
      let some (t, found) ← waits call x 10000 a | throwError "the run does not wait for {call}"
      return (← mkLambdaFVars #[x] (t.replace fun e => if e == found then some x else none), found)
    let e := if type.isForall then mkApp e found.appArg! else e
    let some (_, call, value) := (← instantiateMVars (← whnfR (← inferType e))).eq? | throwError "not an equation"
    let next := around.beta #[value]
    let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [← getLevel α]) α next b) (← g.getTag)
    let step := mkAppN (mkConst ``congrArg [← getLevel β, ← getLevel α]) #[β, α, call, value, around, e]
    g.assign (mkAppN (mkConst ``Eq.trans [← getLevel α]) #[α, a, next, b, step, rest])
    replaceMainGoal [rest.mvarId!]

/-! ## Loops over lists -/

variable {α β γ : Type}

theorem pure_run (a : α) (s : St) : (pure a : M α) s = .ok a s := rfl
theorem bind_run (m : M α) (f : α → M β) (s : St) : (m >>= f) s = match m s with
  | .ok a s => f a s | .ret v s => .ret v s | .panic => .panic | .never => .never | .stuck => .stuck := rfl

/-- A `map` over the values of `cs`, whose closure comes back. -/
theorem eachAt_run {k : γ → α} {f : α → M β} {g : Nat → γ → β} {s : St} (cs : List γ) (i : Nat)
    (h : ∀ i, ∀ c ∈ cs, f (k c) { s with turn := i } = .ok (g i c) { s with turn := i }) :
    eachAt f i (cs.map k) s = .ok (cs.mapIdx fun j c => g (i + j) c) s := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have a : atTurn i (f (k c)) s = .ok (g i c) s := by simp only [atTurn, h i c List.mem_cons_self]
    simp only [List.map_cons, eachAt, bind_run, a, ih (i + 1) fun i b m => h i b (List.mem_cons_of_mem _ m), pure_run, List.mapIdx_cons, Nat.add_zero]
    simp only [Nat.add_assoc, Nat.add_comm 1]

theorem eachAt_same {k : γ → α} {f : α → M β} {g : γ → β} {s : St} (cs : List γ) (i : Nat)
    (h : ∀ i, ∀ c ∈ cs, f (k c) { s with turn := i } = .ok (g c) { s with turn := i }) : eachAt f i (cs.map k) s = .ok (cs.map g) s := by
  rw [eachAt_run cs i (g := fun _ c => g c) h, List.mapIdx_eq_zipIdx_map]
  congr 1
  exact (List.map_map (l := cs.zipIdx) (f := Prod.fst) (g := g)).symm.trans (by rw [List.zipIdx_map_fst])

theorem each_run {k : γ → α} {f : α → M β} {g : γ → β} {s : St} (cs : List γ) (h : ∀ c ∈ cs, f (k c) s = .ok (g c) s) :
    each f (cs.map k) s = .ok (cs.map g) s := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, each, bind_run, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m), pure_run]

/-- The closures of a text, outer ones first. -/
def closures : Rs → List (List Rs × Rs)
  | .clos ps b => (unlist ps, b) :: closures b
  | .cons a b | .bin _ a b | .and a b | .or a b | .index a b | .arm a .nil b | .init _ (.cons a b) | .range a b | .assign a b => closures a ++ closures b
  | .mcall r _ _ as => closures r ++ closures as
  | .call f as => closures f ++ closures as
  | .fn _ _ _ b | .not b | .neg b | .addr b | .deref b | .field b _ | .cast b _ | .tryE b | .semi b | .ret b | .blk b | .tup b | .arr b | .init _ b => closures b
  | .letS _ _ e f => closures e ++ closures f
  | .letc _ e => closures e
  | .mtch e as => closures e ++ closures as
  | .arm _ g b => closures g ++ closures b
  | .ite c t e => closures c ++ closures t ++ closures e
  | .forE _ i b => closures i ++ closures b
  | .struct _ fs b => closures fs ++ closures b
  | _ => []

/-- The closure of the text `f` at place `n`, run in the world `W`. -/
def closureAt (W : World) (f : Rs) (n : Nat) (vs : List Val) : M Val :=
  match (closures f)[n]? with
  | some (ps, b) => closure ps (eval W b) vs
  | none => stuck

/-- The loops of a text, outer ones first: the pattern and the body. -/
def loops : Rs → List (Rs × Rs)
  | .forE p _ b => (p, b) :: loops b
  | .cons a b => loops a ++ loops b
  | .fn _ _ _ b | .semi b | .blk b => loops b
  | .ite _ t e => loops t ++ loops e
  | _ => []

/-- One round of the loop of the text `f` at place `n`. -/
def loopAt (W : World) (f : Rs) (n : Nat) (v : Val) : M Unit :=
  match (loops f)[n]? with
  | some (p, b) => do bindTo p v; let _ ← eval W b; pure ()
  | none => stuck

/-- A loop whose rounds take the state `env a` to `env (step a c)`. -/
theorem loop_run {σ : Type} {k : γ → α} {body : α → M Unit} (env : σ → St) (step : σ → γ → σ) (cs : List γ)
    (h : ∀ a, ∀ c ∈ cs, inBlock (body (k c)) (env a) = .ok () (env (step a c))) (a : σ) : loop body (cs.map k) (env a) = .ok () (env (cs.foldl step a)) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, loop, bind_run, h a c List.mem_cons_self, List.foldl_cons]; exact ih (fun a c m => h a c (List.mem_cons_of_mem _ m)) _

end OuterSource
