import Lean.Elab.Tactic
import ServerProof.Services

/-! Computations of `ServerProof.M` form a lawful monad. `lift`, `catching` and `record` move through a sequence. -/
namespace ServerProof
open Bridge (Rs)
variable {E R R' α β γ : Type}

theorem after_after (t u : List E) (o : Out E R α) : (o.after u).after t = o.after (t ++ u) := by
  cases o <;> simp [Out.after]

@[simp] theorem after_ok (t u : List E) (a : α) : (Out.ok a u : Out E R α).after t = .ok a (t ++ u) := rfl
@[simp] theorem after_nil (o : Out E R α) : o.after [] = o := by cases o <;> simp [Out.after]

theorem bind_def (m : M E R α) (f : α → M E R β) : (m >>= f) = m.bind f := rfl
theorem pure_def (a : α) : (pure a : M E R α) = fun _ => .ok a [] := rfl

theorem M.assoc (m : M E R α) (f : α → M E R β) (g : β → M E R γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext h
  simp only [bind_def, M.bind]
  cases m h with
  | ok a t =>
    simp only
    cases f a (h ++ t) with
    | ok b u => simp [after_after, List.append_assoc]
    | _ => rfl
  | _ => rfl

instance : LawfulMonad (M E R) := LawfulMonad.mk'
  (id_map := fun m => by
    funext h
    show M.bind m (fun a => pure (id a)) h = m h
    simp only [M.bind]
    cases m h <;> simp [pure_def, Out.after])
  (pure_bind := fun a f => by
    funext h
    show (f a (h ++ [])).after [] = f a h
    simp)
  (bind_assoc := M.assoc)
  (bind_pure_comp := fun _ _ => rfl)
  (bind_map := fun _ _ => rfl)

theorem stuck_bind (f : α → M E R β) : (stuck >>= f) = stuck := rfl
theorem panic_bind (f : α → M E R β) : (panic >>= f) = panic := rfl
theorem never_bind (f : α → M E R β) : (never >>= f) = never := rfl
theorem exit_bind (r : R) (f : α → M E R β) : (exit r >>= f) = exit r := rfl

theorem lift_pure (a : α) : (lift (pure a) : M E R α) = pure a := rfl
theorem lift_panic : (lift panic : M E R α) = panic := rfl
theorem lift_never : (lift never : M E R α) = never := rfl
theorem lift_stuck : (lift stuck : M E R α) = stuck := rfl

theorem lift_bind (m : M E Empty α) (f : α → M E Empty β) : (lift (m >>= f) : M E R β) = lift m >>= fun a => lift (f a) := by
  funext h
  simp only [lift, bind_def, M.bind]
  cases m h with
  | ok a t =>
    simp only
    cases f a (h ++ t) with
    | ret r => exact nomatch r
    | _ => rfl
  | ret r => exact nomatch r
  | _ => rfl

theorem catching_pure (a : R) : (catching (pure a) : M E R' R) = pure a := rfl
theorem catching_exit (a : R) : (catching (exit a) : M E R' R) = pure a := rfl
theorem catching_panic : (catching panic : M E R' R) = panic := rfl
theorem catching_never : (catching never : M E R' R) = never := rfl
theorem catching_stuck : (catching stuck : M E R' R) = stuck := rfl

/-- An outside call has no early exit, so it moves out of `catching`. -/
theorem catching_lift (m : M E Empty α) (f : α → M E R R) :
    (catching (lift m >>= f) : M E R' R) = lift m >>= fun a => catching (f a) := by
  funext h
  simp only [catching, lift, bind_def, M.bind]
  cases m h with
  | ok a t =>
    simp only
    cases f a (h ++ t) <;> rfl
  | ret r => exact nomatch r
  | _ => rfl

theorem catching_ite (c : Prop) [Decidable c] (a b : M E R R) :
    (catching (if c then a else b) : M E R' R) = if c then catching a else catching b := by split <;> rfl

theorem lift_ite (c : Prop) [Decidable c] (a b : M E Empty α) :
    (lift (if c then a else b) : M E R α) = if c then lift a else lift b := by split <;> rfl

theorem ite_bind (c : Prop) [Decidable c] (a b : M E R α) (f : α → M E R β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl

theorem lift_self (m : M E Empty α) : (lift m : M E Empty α) = m := by
  funext h
  simp only [lift]
  cases m h with
  | ret r => exact nomatch r
  | _ => rfl

theorem lift_lift (m : M E Empty α) : (lift (lift m : M E Empty α) : M E R α) = lift m := by rw [lift_self]

theorem record_bind (e : E) (m : M E R α) (f : α → M E R β) : record e (m >>= f) = record e m >>= f := by
  funext h
  simp only [record, bind_def, M.bind]
  cases m (h ++ [e]) with
  | ok a t => simp [after_after]
  | _ => rfl

/-! ### Joined futures -/

/-- What is done with the answer of the first future does not matter for the second. -/
theorem beside_map {δ : Type} (a : M E R α) (g : α → δ) (b : M E R β) :
    beside (a >>= fun x => pure (g x)) b = beside a b >>= fun x => pure (g x) := by
  funext h
  simp only [beside, bind_def, M.bind]
  cases a h with
  | never t => simp only; cases b (h ++ t) <;> rfl
  | _ => rfl

/-- The answer of the second does not matter for the first. -/
theorem beside_answer {δ : Type} (a : M E R α) (b : M E R β) (g : β → δ) :
    beside a (b >>= fun x => pure (g x)) = beside a b := by
  funext h
  simp only [beside, bind_def, M.bind]
  cases a h with
  | never t => simp only; cases b (h ++ t) <;> simp [pure_def, Out.after]
  | _ => rfl

theorem beside_lift (a : M E Empty α) (b : M E Empty β) : (beside (lift a) (lift b) : M E R α) = lift (beside a b) := by
  funext h
  simp only [beside, lift]
  cases a h with
  | never t =>
    simp only
    cases b (h ++ t) with
    | ret r => exact nomatch r
    | _ => rfl
  | ret r => exact nomatch r
  | _ => rfl

/-- A future with a limit always answers or panics, so it can be run first. -/
theorem beside_ends {a : M E R α} (b : M E R β) (ends : ∀ h t, a h ≠ .never t) : beside a b = a := by
  funext h
  simp only [beside]
  cases e : a h with
  | never t => exact absurd e (ends h t)
  | _ => rfl

theorem beside_ok {a : M E R α} {b : M E R β} {h t : List E} {x : α} : beside a b h = .ok x t ↔ a h = .ok x t := by
  simp only [beside]
  cases a h with
  | never u => simp only; cases b (h ++ u) <;> simp
  | _ => simp

theorem orStuck_some (a : α) : (orStuck (.some a) : M E R α) = pure a := rfl

/-- Two sequences agree if their first steps do and the rest agrees for every value. -/
theorem step_congr {m m' : M E R α} {f g : α → M E R β} (h : m = m') (k : ∀ a, f a = g a) : m >>= f = m' >>= g := by
  subst h
  exact bind_congr k

/-- The conversion of an answer can be left for later. -/
theorem observed_congr {X K α β γ : Type} {c : Call X} {f : α → β} {g : History X K → α} {k : β → M (Event X K) Empty γ}
    {k' : α → M (Event X K) Empty γ} (h : ∀ a, k (f a) = k' a) : observed c f g >>= k = observed c id g >>= k' := by
  have : k' = fun a => k (f a) := funext fun a => (h a).symm
  subst this
  rfl

theorem lift_observed_congr {X K R α β γ : Type} {c : Call X} {f : α → β} {g : History X K → α} {k : β → M (Event X K) R γ}
    {k' : α → M (Event X K) R γ} (h : ∀ a, k (f a) = k' a) : lift (observed c f g) >>= k = lift (observed c id g) >>= k' := by
  have : k' = fun a => k (f a) := funext fun a => (h a).symm
  subst this
  rfl

/-- A loop that turns the variables `env a` into `env (f a b)` for each element is a fold. -/
theorem loop_eq {X E α β : Type} {body : V X → Env X → Ev X E (Env X)} (env : α → Env X) (g : β → V X) (f : α → β → α)
    (h : ∀ a b, body (g b) (env a) = pure (env (f a b))) (bs : List β) (a : α) :
    loop body (bs.map g) (env a) = pure (env (bs.foldl f a)) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, loop, h, pure_bind, ih, List.foldl_cons]

/-- The same for a loop that changes only the latest variable. -/
theorem loop_head {X E α β : Type} {body : V X → Env X → Ev X E (Env X)} (y : String) (rest : Env X) (mk : α → V X)
    (g : β → V X) (f : α → β → α) (bs : List β) (a : α)
    (h : ∀ a b, body (g b) ((y, mk a) :: rest) = pure ((y, mk (f a b)) :: rest)) :
    loop body (bs.map g) ((y, mk a) :: rest) = pure ((y, mk (bs.foldl f a)) :: rest) :=
  loop_eq (fun a => (y, mk a) :: rest) g f h bs a

/-! ## Conditions -/

theorem and_pure {X E : Type} (a b : Bool) (env : Env X) :
    (if a = true then pure (.bool b, env) else pure (.bool false, env) : Ev X E (V X × Env X)) = pure (.bool (a && b), env) := by
  cases a <;> rfl

theorem or_pure {X E : Type} (a b : Bool) (env : Env X) :
    (if a = true then pure (.bool true, env) else pure (.bool b, env) : Ev X E (V X × Env X)) = pure (.bool (a || b), env) := by
  cases a <;> rfl

/-! ## Long struct expressions -/

/-- The first `n` elements of a syntax list, and the rest. -/
def front : Nat → Rs → Rs
  | n+1, .cons a r => .cons a (front n r)
  | _, _ => .nil

def back : Nat → Rs → Rs
  | n+1, .cons _ r => back n r
  | _+1, _ => .wild
  | 0, r => r

/-- The fields of a struct expression can be evaluated in two parts. -/
theorem inits_split {X E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (n : Nat) (fs : Rs) (env : Env X)
    (len : (back n fs) ≠ .wild) :
    inits G deep fs env = do
      let (vs, env) ← inits G deep (front n fs) env
      let (ws, env) ← inits G deep (back n fs) env
      return (vs ++ ws, env) := by
  induction n generalizing fs env with
  | zero => simp [front, back, inits]
  | succ n ih =>
    cases fs with
    | cons a r =>
      cases a with
      | init f e => simp only [front, back, inits, bind_assoc, pure_bind, ih _ _ len, List.cons_append]
      | _ => rfl
    | _ => exact absurd rfl len

/-- A block can be run in two parts. -/
theorem seq_split {X E : Type} (G : World X E) (deep : Rs → Env X → Ev X E (V X × Env X)) (n : Nat) (ss : Rs) (env : Env X)
    (len : back n ss ≠ .wild) (more : back n ss ≠ .nil) (some_ : n ≠ 0) :
    seq G deep ss env = seq G deep (front n ss) env >>= fun r => seq G deep (back n ss) r.2 := by
  induction n generalizing ss env with
  | zero => exact absurd rfl some_
  | succ n ih =>
    cases ss with
    | cons a r =>
      have r' : r ≠ .nil := by
        rintro rfl
        cases n with
        | zero => exact more rfl
        | succ n => exact len rfl
      cases n with
      | zero => simp only [front, back, seq, r', ite_false, ite_true, bind_assoc, pure_bind]
      | succ n =>
        have f' : front (n + 1) r ≠ .nil := by
          cases r with
          | cons => simp [front]
          | nil => exact absurd rfl r'
          | _ => exact absurd rfl len
        rw [seq, front, seq]
        simp only [r', f', ite_false, bind_assoc, back, ih r _ len more (by simp)]
    | _ => exact absurd rfl len

/-! ## Reading the typed values -/

variable {X K : Type}

theorem enc_nat (n : Nat) : (enc n : V X) = .nat n := rfl
theorem enc_int (n : Int) : (enc n : V X) = .int n := rfl
theorem enc_bool (b : Bool) : (enc b : V X) = .bool b := rfl
theorem enc_str (s : String) : (enc s : V X) = .str s := rfl
theorem enc_some {α : Type} [Rep X α] (a : α) : (enc (some a) : V X) = .some (enc a) := rfl
theorem enc_none {α : Type} [Rep X α] : (enc (none : Option α) : V X) = .none := rfl

open Lean Elab Tactic Meta in
/-- `rfl` that only the kernel checks. -/
elab "computes" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (← mkEqRefl a)

/-- Unfold the evaluator on concrete syntax and bring the result to a flat sequence of calls. -/
macro "runs" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) (maxSteps := 10000000) only [run, params, mutParams, List.mapM_nil, List.mapM_cons, evalN, eval, seq, args, inits, arms,
    lookup, replace, leave, payload, bound, deeper, matchPat, matchPat.matchAll, matchPat.matchFields, fieldOf, withField, structName, inOrder, signed,
    eqV, libMethod, unwrapDefault, origin, change, changes, isAsync, writeBack, await, awaitCall, awaitTimed, method,
    function, isLog, withClosure, bindParams, Services.base, Services.const,
    Option.isSome_some, Option.isSome_none, Option.isNone_none, Option.map_some, Option.map_none, Option.bind_some, Option.bind_none,
    Option.bind_eq_bind, Option.pure_def,
    List.append_nil, List.nil_append, List.cons_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.take_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.add_sub_cancel_left,
    Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, Bool.not_true, Bool.not_false, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or,
    ite_true, ite_false, bind_assoc, pure_bind, stuck_bind, panic_bind, never_bind, exit_bind, orStuck_some,
    lift_pure, lift_bind, lift_self, lift_lift, lift_panic, lift_never, lift_stuck, catching_pure, catching_exit, catching_panic,
    catching_never, catching_stuck, catching_lift, beside_map, beside_answer, beside_lift, enc_nat, enc_int, enc_bool, enc_str, enc_some, enc_none, $ls,*])

/-- Forget the variables of a block above an environment of unknown length. -/
macro "pops" : tactic => `(tactic|
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_add_left, Nat.reduceSub, List.drop_succ_cons, List.drop_zero,
    List.append_assoc, List.cons_append, List.nil_append] <;> try rfl)

end ServerProof
