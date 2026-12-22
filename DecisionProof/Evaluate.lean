import DecisionProof.RoundLeave
import DecisionProof.RoundKeep

/-!
# `evaluate` and `evaluate_rule`

On a value that `TimelineProof.decodeCond` reads as `c`, the parsed `evaluate` returns `Cond.eval` of
`Visibility.lean`. On a rule, `evaluate_rule` returns `Rule.truth`.
-/
namespace DecisionProof
open Bridge (Rs)
open TimelineProof (Val Env assoc plainCtor decodeCond decodeConds decodeRule unit)
open Visibility (Hydrators Truth Leaf Cond)
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {W : World} {q : Req} {b : Bool} {c : Visibility.Ctx} (R : Reads W) (S : Sees W (q.ctx b c.failed) c)

theorem groupOf_nil (t : Leaf → Truth) (all : Bool) (acc : Truth) : groupOf t all acc [] = acc := by
  cases all <;> rfl
theorem groupOf_cons (t : Leaf → Truth) (all : Bool) (acc : Truth) (d : Cond) (ds : List Cond) :
    groupOf t all acc (d :: ds) = if d.eval t = unitOf !all then unitOf !all
      else groupOf t all (if all then acc.and (d.eval t) else acc.or (d.eval t)) ds := by
  cases all <;> rfl

include R S in
/-- The loop returns early with the absorbing value, or ends with the combined one. -/
theorem group_loop {n : Nat} (us : List Val) (all : Bool) : (vs : List Val) → (cs : List Cond) →
    decodeConds vs = some cs →
    (∀ v ∈ vs, ∀ d, decodeCond v = some d → Evals W (n+4) (q.ctx b c.failed) c.truth v d) → (acc : Truth) →
    let run := loop (round (ctxOf (program W (n+4)) "") (.var "child")
      (eval (ctxOf (program W (n+4)) "") groupBody)) vs (groupEnv q b c.failed us all acc)
    let out := groupOf c.truth all acc cs
    run = .ok unit (groupEnv q b c.failed us all out) ∨
      ∃ a, run = .ret (truthVal out) (groupEnv q b c.failed us all a)
  | [], cs, h, _, acc => by
    cases conds_nil h; exact .inl (by simp only [loop, groupOf_nil])
  | v :: vs, cs, h, E, acc => by
    obtain ⟨d, ds, rfl, hd, hs⟩ := conds_cons h
    have Ev := E v (List.mem_cons_self ..) d hd
    simp only [loop, groupOf_cons]
    by_cases e : d.eval c.truth = unitOf !all
    · rw [round_leave R S us all acc hd Ev e]; exact .inr ⟨acc, by simp only [e, ite_true]⟩
    · rw [round_keep R S us all acc hd Ev e]
      simp only [e, ite_false]
      exact group_loop us all vs ds hs (fun v m => E v (List.mem_cons_of_mem _ m)) _

include R S in
theorem run_group {n : Nat} (all : Bool) {vs : List Val} {cs : List Cond} (h : decodeConds vs = some cs)
    (E : ∀ v ∈ vs, ∀ d, decodeCond v = some d → Evals W (n+4) (q.ctx b c.failed) c.truth v d) :
    call W (n+5) "group" [.list vs, q.ctx b c.failed, truthVal (unitOf all), truthVal (unitOf !all), fnVal (comb all)] =
      .ok (truthVal (groupOf c.truth all (unitOf all) cs)) [] := by
  have L := group_loop (n := n) R S vs all vs cs h E (unitOf all)
  rw [call_eq _ rfl]
  cases all <;> simp only [groupBody, Src.group, groupEnv, comb, fnVal, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false] at L ⊢ <;>
    rcases L with L | ⟨a, L⟩ <;> simp only [de, L]


include R S in
theorem run_evaluate : (m : Nat) → (v : Val) → sizeOf v ≤ m → (d : Cond) → decodeCond v = some d → (n : Nat) →
    call W (n + 2*m + 4) "evaluate" [v, q.ctx b c.failed] = .ok (truthVal (d.eval c.truth)) []
  | 0, v, z, d, _, _ => by cases v <;> simp at z
  | m+1, v, z, d, h, n => by
    have up : n + 2*(m+1) + 4 = (n + 2*m + 5) + 1 := by omega
    have IH := fun v z d h => run_evaluate m v z d h (n+1)
    have down : n + 1 + 2*m + 4 = n + 2*m + 5 := by omega
    simp only [down] at IH
    rw [up, call_eq _ rfl]
    cases condV h with
    | leaf l => simp only [de, runs, Src.evaluate, run_truthOf (n + 2*m + 2) R S l, asRef_leaf l, Cond.eval]
    | no h' =>
      have := IH _ (by simp at z; omega) _ h'
      simp only [de, runs, Src.evaluate, this, asRef_cond h', Cond.eval]
    | named h' =>
      have := IH _ (by simp at z; omega) _ h'
      simp only [de, runs, Src.evaluate, this, asRef_cond h']
    | @all vs cs h' =>
      have G := run_group (n := n + 2*m) R S true h' fun v i d e =>
        run_evaluate m v (by have := List.sizeOf_lt_of_mem i; simp at z; omega) d e n
      simp only [Bool.not_true, unitOf, comb, fnVal, ite_true, ite_false, Bool.false_eq_true, val_yes, val_no] at G
      simp only [de, runs, Src.evaluate, G]; rfl
    | @any vs cs h' =>
      have G := run_group (n := n + 2*m) R S false h' fun v i d e =>
        run_evaluate m v (by have := List.sizeOf_lt_of_mem i; simp at z; omega) d e n
      simp only [Bool.not_false, unitOf, comb, fnVal, ite_true, ite_false, Bool.false_eq_true, val_yes, val_no] at G
      simp only [de, runs, Src.evaluate, G]; rfl

/-! ### `evaluate_rule` -/

def audienceVal : Visibility.Audience → Val
  | .Everyone => .ctor "RuleCond::All" [.list []]
  | .NonAuthors => nonAuthors
  | .NonFollowers => nonFollowers
  | .OnlyAuthor => leafCond "UserLeaf::ViewerIsAuthor"
theorem audience_names {a : String} {x : Visibility.Audience}
    (h : plainCtor TimelineProof.audiences (.ctor a []) = some x) :
    (a = "Audience::Everyone" ∧ x = .Everyone) ∨ (a = "Audience::NonAuthors" ∧ x = .NonAuthors) ∨
    (a = "Audience::NonFollowers" ∧ x = .NonFollowers) ∨ (a = "Audience::OnlyAuthor" ∧ x = .OnlyAuthor) := by
  have m := assoc_mem (k := a) (l := TimelineProof.audiences) h
  simpa only [TimelineProof.audiences, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using m
section
variable (W : World) (n : Nat)
@[runs] theorem run_leaf : call W (n+1) "UserLeaf::leaf" [.ctor "UserLeaf::ViewerIsAuthor" []] =
    .ok (leafCond "UserLeaf::ViewerIsAuthor") [] := rfl
theorem run_everyone : call W (n+2) "Audience::condition" [.ctor "Audience::Everyone" []] =
    .ok (audienceVal .Everyone) [] := by rw [call_eq _ rfl]; simp only [de, Src.condition, audienceVal]
theorem run_nonAuthors : call W (n+2) "Audience::condition" [.ctor "Audience::NonAuthors" []] =
    .ok (audienceVal .NonAuthors) [] := by rw [call_eq _ rfl]; simp only [de, Src.condition, audienceVal, nonAuthors]
theorem run_nonFollowers : call W (n+2) "Audience::condition" [.ctor "Audience::NonFollowers" []] =
    .ok (audienceVal .NonFollowers) [] := by rw [call_eq _ rfl]; simp only [de, Src.condition, audienceVal, nonFollowers]
theorem run_onlyAuthor : call W (n+2) "Audience::condition" [.ctor "Audience::OnlyAuthor" []] =
    .ok (audienceVal .OnlyAuthor) [] := by
  rw [call_eq _ rfl]; simp only [de, runs, Src.condition, audienceVal, leafCond]
end
theorem audience_decodes (x : Visibility.Audience) : decodeCond (audienceVal x) = some x.cond := by
  cases x <;> rfl

/-- The depth of calls that a condition needs. -/
noncomputable def depth (w : Val) : Nat := 2 * (sizeOf w + sizeOf nonFollowers) + 6

/-- The value of a rule that `TimelineProof.decodeRule` reads. -/
def ruleVal (i a : String) (w x : Val) : Val :=
  .struct "Rule" [("id", .ctor i []), ("audience", .ctor a []), ("when", w), ("action", x)]

include R S in
theorem run_evaluateRule (n : Nat) {i a : String} {w x : Val} {r : Visibility.Rule}
    (ha : plainCtor TimelineProof.audiences (.ctor a []) = some r.audience) (hw : decodeCond w = some r.cond) :
    call W (n + depth w) "observed::evaluate_rule" [ruleVal i a w x, q.ctx b c.failed] =
      .ok (truthVal (r.truth c)) [] := by
  have up : n + depth w = (n + 2 * (sizeOf w + sizeOf nonFollowers) + 5) + 1 := by unfold depth; omega
  have V := run_evaluate R S (sizeOf w + sizeOf nonFollowers) w (by omega) _ hw (n+1)
  have F := run_evaluate R S (sizeOf w + sizeOf nonFollowers) nonFollowers (by omega) _
    (audience_decodes .NonFollowers) (n+1)
  have L := run_truthOf (n + 2 * (sizeOf w + sizeOf nonFollowers) + 2) R S
    (v := .ctor "Predicate::User" [.ctor "UserLeaf::ViewerIsAuthor" []]) (l := .user .ViewerIsAuthor) (.user rfl)
  have down : n + 1 + 2 * (sizeOf w + sizeOf nonFollowers) + 4 = n + 2 * (sizeOf w + sizeOf nonFollowers) + 5 := by omega
  rw [down] at V F
  rw [up, call_eq _ rfl]
  generalize n + 2 * (sizeOf w + sizeOf nonFollowers) = k at *
  simp only [Visibility.Rule.truth]
  have Y : call W (k+5) "Truth::and" [.ctor "Truth::True" [], truthVal (r.cond.eval c.truth)] = _ :=
    run_and W (k+3) .yes (r.cond.eval c.truth)
  rcases audience_names ha with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
  · have A := run_everyone W (k+3)
    simp only [audienceVal] at A
    simp only [de, runs, Src.evaluateRule, ruleVal, A, V, asRef_cond hw, Y]
    simp [Visibility.Audience.cond, Cond.eval, Cond.evalAll]
  · have A := run_nonAuthors W (k+3)
    simp only [audienceVal] at A
    have x : (Visibility.Audience.cond .NonAuthors).eval c.truth = (c.truth (.user .ViewerIsAuthor)).not := rfl
    rw [x]
    by_cases t : (c.truth (.user .ViewerIsAuthor)).not = .no <;>
      simp only [de, runs, Src.evaluateRule, ruleVal, A, V, L, nonAuthors, leafCond, asRef_cond hw, t, val_no,
        decide_false]
  · have A := run_nonFollowers W (k+3)
    simp only [audienceVal] at A
    by_cases t : (Visibility.Audience.cond .NonFollowers).eval c.truth = .no <;>
      (try simp only [t] at F) <;> simp only [nonFollowers, leafCond] at A F <;>
      simp only [de, runs, Src.evaluateRule, ruleVal, A, V, F, asRef_cond hw, t, val_no, decide_false]
  · have A := run_onlyAuthor W (k+3)
    simp only [audienceVal] at A
    have x : (Visibility.Audience.cond .OnlyAuthor).eval c.truth = c.truth (.user .ViewerIsAuthor) := rfl
    rw [x]
    by_cases t : c.truth (.user .ViewerIsAuthor) = .no <;>
      simp only [de, runs, Src.evaluateRule, ruleVal, A, V, L, leafCond, asRef_cond hw, t, val_no,
        decide_false]
end DecisionProof
