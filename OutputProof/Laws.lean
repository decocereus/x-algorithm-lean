import OutputProof.Semantics

/-! Equations that turn a run of `OutputProof.eval` into its result. -/
namespace OutputProof
open Bridge (Rs)
open ServerProof (V lookup replace leave wrap64)

variable {X α β : Type}

@[simp] theorem ok_bind (a : α) (env : Env X) (f : α → Env X → Res X β) : (Res.ok a env).bind f = f a env := rfl
@[simp] theorem ret_bind (v : V X) (env : Env X) (f : α → Env X → Res X β) : (Res.ret v env : Res X α).bind f = .ret v env := rfl
@[simp] theorem panic_bind (f : α → Env X → Res X β) : (Res.panic : Res X α).bind f = .panic := rfl
@[simp] theorem stuck_bind (f : α → Env X → Res X β) : (Res.stuck : Res X α).bind f = .stuck := rfl
@[simp] theorem ok_close (n : Nat) (v : V X) (env : Env X) : (Res.ok v env).close n = .ok v (leave n env) := rfl
@[simp] theorem ret_close (n : Nat) (v : V X) (env : Env X) : (Res.ret v env).close n = .ok v (leave n env) := rfl
@[simp] theorem ok_drop (n : Nat) (v : V X) (env : Env X) : (Res.ok v env).drop n = .ok v (leave n env) := rfl
@[simp] theorem ret_drop (n : Nat) (v : V X) (env : Env X) : (Res.ret v env).drop n = .ret v env := rfl
@[simp] theorem ok_res (v : V X) (env : Env X) : (Ans.ok v).res env = .ok v env := rfl
@[simp] theorem panic_res (env : Env X) : (Ans.panic : Ans X).res env = .panic := rfl
@[simp] theorem orStuck_some (a : α) (env : Env X) : orStuck (.some a) env = .ok a env := rfl

/-! `simp` runs a program from the front: what comes later stays closed until its input is known. -/

@[congr] theorem bind_front {a b : Res X α} (h : a = b) (f : α → Env X → Res X β) : a.bind f = b.bind f := by rw [h]
@[congr] theorem on_front {a b : Option (Option (Env X))} (h : a = b) (yes : Env X → Res X (V X)) (no : Res X (V X)) :
    onMatch a yes no = onMatch b yes no := by rw [h]
@[congr] theorem each_front {f : V X → Env X → Res X (V X)} {vs ws : List (V X)} {e e' : Env X} (h : vs = ws) (h' : e = e') :
    each f vs e = each f ws e' := by rw [h, h']
@[congr] theorem eachSome_front {f : V X → Env X → Res X (V X)} {vs ws : List (V X)} {e e' : Env X} (h : vs = ws) (h' : e = e') :
    eachSome f vs e = eachSome f ws e' := by rw [h, h']

@[congr] theorem withFn_front {m : String} {v w : V X} {k : Fn X} {e e' : Env X} (h : v = w) (h' : e = e') :
    withFn m v k e = withFn m w k e' := by rw [h, h']

theorem run_fn (W : World X) (n : String) (ps t b : Rs) (as : List (V X)) : run W (.fn n ps t b) as =
    (match params ps as with
      | .some env => (match (evalN W 3 b env).close 0 with | .ok v _ => .ok v | .panic => .panic | _ => .stuck)
      | .none => .stuck) := rfl

theorem fieldOf_struct (f n : String) (fs : List (String × V X)) : fieldOf f (.struct n fs) = lookup f fs := rfl
theorem withField_struct (f n : String) (new : V X) (fs : List (String × V X)) : withField f new (.struct n fs) = (replace f new fs).map (.struct n) := rfl
theorem fieldOf_post (f : String) (p : ForYou.Entry.Post) : fieldOf (X := X) f (.post p) = fieldOf f (postV p) := rfl

/-! ## Optional values -/

theorem elim_opt (f : α → V X) (o : Option α) (no : β) (yes : V X → β) (s : β) :
    elim (optV f o) no yes s = o.elim no fun a => yes (f a) := by cases o <;> rfl

@[simp] theorem elim_none (no : β) (yes : V X → β) (s : β) : elim .none no yes s = no := rfl
@[simp] theorem elim_some (v : V X) (no : β) (yes : V X → β) (s : β) : elim (.some v) no yes s = yes v := rfl

/-- `unwrap_or` -/
theorem elim_or (f : α → V X) (o : Option α) (d : α) (s : Ans X) :
    elim (optV f o) (.ok (f d)) .ok s = .ok (f (o.getD d)) := by cases o <;> rfl

theorem elim_else (f : α → V X) (o : Option α) (w : V X) (s : Ans X) : elim (optV f o) (.ok w) .ok s = .ok (o.elim w f) := by cases o <;> rfl
theorem ite_opt (c : Prop) [Decidable c] (v : V X) : (if c then .some v else .none : V X) = optV (fun _ => v) (if c then some () else none) := by
  split <;> rfl

theorem elim_or_env (f : α → V X) (o : Option α) (d : α) (env : Env X) (s : Res X (V X)) :
    elim (optV f o) (.ok (f d) env) (fun w => .ok w env) s = .ok (f (o.getD d)) env := by cases o <;> rfl

theorem opt_ok (f : α → V X) (o : Option α) (d : α) (env : Env X) :
    (o.elim (.ok (f d) env) fun a => .ok (f a) env : Res X (V X)) = .ok (f (o.getD d)) env := by cases o <;> rfl

theorem opt_back (o : Option α) (g : α → V X) : (o.elim .none fun a => .some (g a) : V X) = optV g o := by cases o <;> rfl

theorem opt_filter_back (o : Option α) (g : α → V X) (p : α → Bool) :
    (o.elim .none fun a => if p a = true then .some (g a) else .none : V X) = optV g (o.filter p) := by
  cases o with
  | none => rfl
  | some a => cases h : p a <;> simp [Option.filter, h, optV]

/-! `if let`, `match` and `?` on an optional value -/

theorem on_some (yes : Env X → Res X (V X)) (no : Res X (V X)) (b : Env X) : onMatch (.some (.some b)) yes no = yes b := rfl
theorem on_none (yes : Env X → Res X (V X)) (no : Res X (V X)) : onMatch (.some .none) yes no = no := rfl
theorem on_ite (c : Prop) [Decidable c] (b : Env X) (yes : Env X → Res X (V X)) (no : Res X (V X)) :
    onMatch (.some (if c then .some b else .none)) yes no = if c then yes b else no := by split <;> rfl
theorem on_opt (p : Rs) (f : α → V X) (o : Option α) (yes : Env X → Res X (V X)) (no : Res X (V X)) :
    onMatch (matchPat (.call (.path "Some") (.cons p .nil)) (optV f o)) yes no = o.elim no fun a => onMatch (matchPat p (f a)) yes no := by
  cases o <;> rfl
theorem on_opt_none (f : α → V X) (o : Option α) (yes : Env X → Res X (V X)) (no : Res X (V X)) :
    onMatch (matchPat (.path "None") (optV f o)) yes no = o.elim (yes []) fun _ => no := by cases o <;> rfl
theorem attempt_opt (f : α → V X) (o : Option α) (env : Env X) :
    attempt (optV f o) env = o.elim (.ret .none env) fun a => .ok (f a) env := by cases o <;> rfl

theorem attempt_none (env : Env X) : attempt .none env = .ret .none env := rfl
theorem attempt_some (v : V X) (env : Env X) : attempt (.some v) env = .ok v env := rfl
theorem attempt_ok (v : V X) (env : Env X) : attempt (.ok v) env = .ok v env := rfl
theorem attempt_err (v : V X) (env : Env X) : attempt (.err v) env = .ret (.err v) env := rfl
theorem opt_twice (o : Option α) (x : β) (f g : α → β) : o.elim (o.elim x f) g = o.elim x g := by cases o <;> rfl
theorem opt_str (o : Option String) (d : String) : (o.elim (.str d) .str : V X) = .str (o.getD d) := by cases o <;> rfl

/-- Two ends with the same variables are one. -/
theorem opt_float (o : Option α) (b : β) (g : α → β) (env : Env X) :
    (o.elim (.ok b env) fun a => .ok (g a) env : Res X β) = .ok (o.elim b g) env := by cases o <;> rfl
theorem opt_ret_bind (o : Option α) (v : V X) (env : Env X) (g : α → Res X β) {γ : Type} (f : β → Env X → Res X γ) :
    (o.elim (.ret v env) g).bind f = o.elim (.ret v env) fun a => (g a).bind f := by cases o <;> rfl
theorem opt_ret_close (n : Nat) (o : Option α) (v : V X) (env : Env X) (g : α → Res X (V X)) :
    (o.elim (.ret v env) g).close n = o.elim (.ok v (leave n env)) fun a => (g a).close n := by cases o <;> rfl
theorem opt_ret_drop (n : Nat) (o : Option α) (v : V X) (env : Env X) (g : α → Res X (V X)) :
    (o.elim (.ret v env) g).drop n = o.elim (.ret v env) fun a => (g a).drop n := by cases o <;> rfl

theorem opt_id (o : Option (V X)) : (optV id o) = (match o with | .some v => .some v | .none => .none) := by cases o <;> rfl

/-- Bring a choice between two ends inside. -/
theorem ite_ok (c : Prop) [Decidable c] (a b : α) (env : Env X) :
    (if c then .ok a env else .ok b env : Res X α) = .ok (if c then a else b) env := by split <;> rfl

/-! ## Methods with a function -/

section
variable (k : Fn X) (env : Env X) (f : α → V X) (o : Option α)
theorem map_list (vs : List (V X)) : withFn "map" (.list vs) k env = (each (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env := rfl
theorem map_none : withFn "map" .none k env = .ok .none env := rfl
theorem map_some (v : V X) : withFn "map" (.some v) k env = (k [v] env).bind fun u env => .ok (.some u) env := rfl
theorem map_opt : withFn "map" (optV f o) k env = o.elim (.ok .none env) fun a => (k [f a] env).bind fun u env => .ok (.some u) env := by
  cases o <;> rfl
theorem filter_list (vs : List (V X)) :
    withFn "filter" (.list vs) k env = (eachKept (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env := rfl
theorem filter_opt : withFn "filter" (optV f o) k env = o.elim (.ok .none env) fun a => (k [f a] env).bind fun u env =>
    match u with | .bool b => .ok (if b then .some (f a) else .none) env | _ => .stuck := by cases o <;> rfl
theorem filterMap_list (vs : List (V X)) :
    withFn "filter_map" (.list vs) k env = (eachSome (fun w => k [w]) vs env).bind fun ws env => .ok (.list ws) env := rfl
theorem andThen_opt : withFn "and_then" (optV f o) k env = o.elim (.ok .none env) fun a => k [f a] env := by cases o <;> rfl
theorem orElse_opt : withFn "unwrap_or_else" (optV f o) k env = o.elim (k [] env) fun a => .ok (f a) env := by cases o <;> rfl
theorem isSome_none : withFn "is_some_and" .none k env = .ok (.bool false) env := rfl
theorem isSome_some (v : V X) : withFn "is_some_and" (.some v) k env = k [v] env := rfl
theorem isSome_opt : withFn "is_some_and" (optV f o) k env = o.elim (.ok (.bool false) env) fun a => k [f a] env := by cases o <;> rfl
theorem then_bool (b : Bool) : withFn "then" (.bool b) k env =
    if b then (k [] env).bind fun u env => .ok (.some u) env else .ok .none env := rfl
theorem mapErr_ok (v : V X) : withFn "map_err" (.ok v) k env = .ok (.ok v) env := rfl
theorem mapErr_err (v : V X) : withFn "map_err" (.err v) k env = (k [v] env).bind fun u env => .ok (.err u) env := rfl
end

theorem chained_list (vs ws : List (V X)) : chained (.list vs) (.list ws) = .ok (.list (vs ++ ws)) := rfl
theorem chained_opt (f : α → V X) (o : Option α) (ws : List (V X)) : chained (optV f o) (.list ws) = .ok (.list (o.toList.map f ++ ws)) := by
  cases o <;> rfl
theorem optV_id_map (f : α → V X) (o : Option α) : optV id (o.map f) = optV f o := by cases o <;> rfl

theorem same_nat (a b : Nat) : same (X := X) (.nat a) (.nat b) = .some (Decidable.decide (a = b)) := by
  show some ((a : Int) == b) = _
  congr 1
  by_cases h : a = b
  · subst h; simp
  · have : (a : Int) ≠ b := by omega
    simp [h, this]
theorem same_int (a b : Int) : same (X := X) (.int a) (.int b) = .some (Decidable.decide (a = b)) := rfl
theorem greater_nat (a b : Nat) : greater (X := X) (.nat a) (.nat b) = .some (Decidable.decide (b < a)) := by
  show some (Decidable.decide ((b : Int) < a)) = _
  simp

theorem among_map (f : α → V X) (v : V X) (p : α → Bool) (h : ∀ a, same v (f a) = .some (p a)) (as : List α) :
    among (as.map f) v = as.any p := by
  simp only [among, List.any_map]
  congr 1
  funext a
  simp [h]

theorem display_str (s : String) : display (X := X) "" (.str s) = .some s := rfl
theorem display_nat (n : Nat) : display (X := X) "" (.nat n) = .some (toString n) := rfl
theorem display_int (i : Int) : display (X := X) "" (.int i) = .some (toString i) := rfl

theorem ite_bool (c : Prop) [Decidable c] (a b : Bool) : (if c then .bool a else .bool b : V X) = .bool (if c then a else b) := by split <;> rfl

/-! ## Loops -/

theorem each_exists (P : V X → Prop) (f : V X → Env X → Res X (V X)) (g : α → V X) (env : Env X) (as : List α)
    (step : ∀ a ∈ as, ∃ b, f (g a) env = .ok b env ∧ P b) : ∃ bs, each f (as.map g) env = .ok bs env ∧ ∀ b ∈ bs, P b := by
  induction as with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a as ih =>
    obtain ⟨b, h, hb⟩ := step a (List.mem_cons_self ..)
    obtain ⟨bs, h', hbs⟩ := ih fun c hc => step c (List.mem_cons_of_mem _ hc)
    exact ⟨b :: bs, by simp only [List.map_cons, each, h, ok_bind, h'], by simpa [hb] using hbs⟩

/-- `each_exists` for a loop inside a goal. -/
theorem each_exists' {P : V X → Prop} {f : V X → Env X → Res X (V X)} {g : α → V X} {env : Env X} {as : List α} {r : Res X (List (V X))}
    (h : each f (as.map g) env = r) (step : ∀ a ∈ as, ∃ b, f (g a) env = .ok b env ∧ P b) : ∃ bs, r = .ok bs env ∧ ∀ b ∈ bs, P b := by
  subst h; exact each_exists P f g env as step

/-- `map(|&id| id as i64)` -/
theorem each_ids (f : V X → Env X → Res X (V X)) (env : Env X) (as : List Nat)
    (step : ∀ n env, f (.nat n) env = .ok (.int (wrap64 n)) env) : each f (as.map .nat) env = .ok (as.map fun n => .int (wrap64 n)) env := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, each, step, ok_bind, ih]

theorem each_map (f : V X → Env X → Res X (V X)) (g : α → V X) (h : α → V X) (env : Env X) (as : List α)
    (step : ∀ a ∈ as, f (g a) env = .ok (h a) env) : each f (as.map g) env = .ok (as.map h) env := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, each, step a (List.mem_cons_self ..), ok_bind, ih fun b hb => step b (List.mem_cons_of_mem _ hb)]

theorem eachSome_map (f : V X → Env X → Res X (V X)) (g : α → V X) (h : β → V X) (k : α → Option β) (env : Env X) (as : List α)
    (step : ∀ a ∈ as, f (g a) env = .ok (optV h (k a)) env) : eachSome f (as.map g) env = .ok ((as.filterMap k).map h) env := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, eachSome, step a (List.mem_cons_self ..), ok_bind, ih fun b hb => step b (List.mem_cons_of_mem _ hb)]
    cases e : k a <;> simp [optV, e]

theorem eachKept_map (f : V X → Env X → Res X (V X)) (g : α → V X) (p : α → Bool) (env : Env X) (as : List α)
    (step : ∀ a ∈ as, f (g a) env = .ok (.bool (p a)) env) : eachKept f (as.map g) env = .ok ((as.filter p).map g) env := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, eachKept, step a (List.mem_cons_self ..), ok_bind, ih fun b hb => step b (List.mem_cons_of_mem _ hb)]
    cases e : p a <;> simp [e]

/-! ## Parts of a block -/

/-- The first `n` statements, and the rest. -/
def front : Nat → Rs → Rs
  | n+1, .cons a r => .cons a (front n r)
  | _, _ => .nil
def back : Nat → Rs → Rs
  | n+1, .cons _ r => back n r
  | _+1, _ => .wild
  | 0, r => r

theorem seq_split (W : World X) (deep : Rs → Env X → Res X (V X)) (n : Nat) (ss : Rs) (env : Env X) (len : back n ss ≠ .wild) (more : back n ss ≠ .nil)
    (some_ : n ≠ 0) : seq W deep ss env = (seq W deep (front n ss) env).bind fun _ env => seq W deep (back n ss) env := by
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
      | zero =>
        simp only [front, back, seq, r', ite_false, ite_true]
        cases eval W deep a env <;> rfl
      | succ n =>
        have f' : front (n + 1) r ≠ .nil := by
          cases r with
          | cons => exact fun h => by cases h
          | _ => exact absurd rfl len
        simp only [front, back, seq, r', ite_false] at len more ⊢
        simp only [f', ite_false]
        cases eval W deep a env <;> simp only [ok_bind, ret_bind, panic_bind, stuck_bind]
        exact ih r _ len more (by omega)
    | _ => exact absurd rfl len

open Lean Meta in
/-- `different` on two names. Its value is computed, and the kernel checks it. -/
dsimproc_decl different_eq (different _ _) := fun e => do
  let_expr different p t := e | return .continue
  let (.lit (.strVal p), .lit (.strVal t)) := (p, t) | return .continue
  return .done (toExpr (different p t))

/-- Unfold the evaluator on concrete syntax. A step whose start is known goes on (`↓`) before `simp` looks at what comes later: a
congruence law that finds nothing to do would let it in. -/
macro "steps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) (implicitDefEqProofs := false) (maxSteps := 10000000) only [↓reduceIte, ↓ok_bind, ↓ret_bind, ↓panic_bind, ↓stuck_bind, ↓on_some, ↓on_none, run_fn, params, evalN, eval, seq, args, inits, arms, text, lookup, replace, leave, matchPat,
    fieldOf_struct, withField_struct, alias, different_eq, Option.join_some, lib, change, changes, takesFn, map_list, map_none, map_some, map_opt, filter_list, filter_opt, filterMap_list, andThen_opt, orElse_opt,
    then_bool, mapErr_ok, mapErr_err, elim_or, elim_or_env, opt_ok, opt_back, opt_filter_back, ite_ok, bindParams, isSome_none, isSome_some, isSome_opt, chained_list, chained_opt, optV_id_map, same_nat, same_int, greater_nat, decide_eq_true_eq, ite_bool,
    on_some, on_none, on_ite, on_opt, on_opt_none, attempt_opt, attempt_none, attempt_some, attempt_ok, attempt_err, opt_twice, opt_str, id_eq, opt_float, opt_ret_bind, opt_ret_close, opt_ret_drop, construct, func, found, named, castTo, defaultOf, display_str, display_nat, display_int,
    ok_bind, ret_bind, panic_bind, stuck_bind, ok_close, ret_close, ok_drop, ret_drop, ok_res, panic_res, orStuck_some,
    elim_none, elim_some, Option.elim_none, Option.elim_some,
    Option.map_some, Option.map_none, Option.bind_some, Option.bind_none, List.foldl_cons, List.foldl_nil,
    List.append_nil, List.nil_append, List.cons_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.take_zero, List.take_succ_cons, Nat.reduceAdd, Nat.reduceSub, Nat.sub_self, Nat.add_sub_cancel_left,
    Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.not_not, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or,
    ite_true, ite_false, imp_false, not_false_eq_true, not_true_eq_false, false_implies, implies_true, reduceCtorEq, $ls,*])

end OutputProof
