import GuardProof.Group
import GuardProof.Leaves

/-! # `evaluate_rule`, `RuleGuard::compile` and `rejects_labels` -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

variable (w : World)

/-! ## `evaluate_rule` -/

abbrev ruleStart : Rs := initOf (headOf (after 0 Src.evaluateRule.code))
literal ruleAudience := ruleStart
literal ruleRest := after 1 Src.evaluateRule.code
def ruleEnv (r x : Val) : Env := [("context", x), ("rule", r)]

theorem audience_value (c : Ctx) (v : Valid c) (r : SRule) (n : Nat)
    (h : (G (n + 10)).call "evaluate" [(audienceCond r.rule.audience).val w, ctxV w c] =
      some (truthV (r.rule.audience.cond.eval c.truth))) :
    val (exec (G (n + 10)) [] ruleAudience (ruleEnv (r.val w) (ctxV w c))) =
      some (truthV (r.rule.audience.cond.eval c.truth)) := by
  have ca := audience_condition w (n + 5) r.rule.audience
  have tl := truth_of w c v n
  have nt := truth_not (n + 8)
  have ta : (G (n + 10)).const "Truth::True" = none := by krfl
  have ta' : (G (n + 10)).ctor "Truth::True" = some ("Truth", "Truth::True", 0) := by krfl
  delta ruleAudience
  cases hu : r.rule.audience <;> rw [hu] at ca h <;> simp only [ruleEnv, SRule.val, hu] <;>
    simp only [audienceCond, SCond.val, SCond.vals, audienceV] at ca h ⊢ <;> rust <;> rw [ca] <;> rust
  · simp only [ta, ta']; rfl
  · rw [tl]; rust
    obtain ⟨m, fs, d⟩ : ∃ m fs, truthV (c.truth (.user .ViewerIsAuthor)) = .data "Truth" m fs := by
      cases c.truth (.user .ViewerIsAuthor) <;> exact ⟨_, _, rfl⟩
    have k := nt (c.truth (.user .ViewerIsAuthor))
    rw [d] at k ⊢; rust; rw [k]; rfl
  · rw [h]; rfl
  · rw [tl]; rfl
theorem rule_rest (n : Nat) (r x : Val) (q : Val) (a b : Truth) (hr : ∃ i y z, r = .data "Rule" "Rule" [("id", i), ("audience", y), ("when", q), z])
    (h : (G (n + 10)).call "evaluate" [q, x] = some (truthV b)) :
    (stmts (G (n + 10)) [] ruleRest (("audience", truthV a) :: ruleEnv r x)).map result =
      some (truthV (if a = .no then .no else a.and b)) := by
  obtain ⟨i, y, z, rfl⟩ := hr
  have an := truth_and (n + 7) a b
  have fa : (G (n + 10)).const "Truth::False" = none := by krfl
  have fa' : (G (n + 10)).ctor "Truth::False" = some ("Truth", "Truth::False", 1) := by krfl
  have ta : Val.data "Truth" "Truth::False" [] = truthV .no := rfl
  obtain ⟨m, fs, d⟩ : ∃ m fs, truthV a = .data "Truth" m fs := by cases a <;> exact ⟨_, _, rfl⟩
  delta ruleRest
  simp only [ruleEnv]
  rust
  simp only [fa, fa']
  rust
  rw [ta, binop_eq, equal_truth a .no (.inr rfl)]
  by_cases e : a = .no
  · subst e; simp only [decide_true, ite_true]; rust
  · simp only [decide_eq_false e, ite_eq_right e]; rust; rw [h]; rust
    rw [d] at an ⊢; rust; rw [an]

theorem evaluate_rule (c : Ctx) (v : Valid c) (r : SRule) :
    ∃ k, ∀ n, (G (n + k)).call "evaluate_rule" [r.val w, ctxV w c] = some (truthV (r.rule.truth c)) := by
  obtain ⟨j, ha⟩ := evaluate_cond w c v (audienceCond r.rule.audience)
  obtain ⟨k, hc⟩ := evaluate_cond w c v r.cond
  refine ⟨j + k + 11, fun n => ?_⟩
  have ha := ha (n + k + 10)
  have hc := hc (n + j + 10)
  rw [show n + k + 10 + j = n + j + k + 10 by omega, audienceCond_cond] at ha
  rw [show n + j + 10 + k = n + j + k + 10 by omega, r.same] at hc
  rw [show n + (j + k + 11) = (n + j + k) + 11 by omega]
  generalize n + j + k = n at *
  have one := audience_value w c v r n ha
  have two := rule_rest n (r.val w) (ctxV w c) (r.cond.val w) (r.rule.audience.cond.eval c.truth) (r.rule.cond.eval c.truth)
    ⟨_, _, _, rfl⟩ hc
  have ⟨as, e⟩ : ∃ as, ruleAudience = .mtch (.mcall (.field (.var "rule") "audience") "condition" .nil .nil) as := ⟨_, rfl⟩
  have three := stmts_let (S := G (n + 10)) (L := []) (p := .var "audience") (ty := .nil) (x := .nil) (t := ruleRest) one rfl
    (fun q b h => by rw [e] at h; cases h) (fun q h => by rw [e] at h; cases h)
  have shape : after 0 Src.evaluateRule.code = .cons (.letS (.var "audience") .nil ruleAudience .nil) ruleRest := by krfl
  rw [call_eq (n + 10) _ (r := Src.evaluateRule.code) (by krfl)]
  have start : runFn (G (n + 10)) Src.evaluateRule.code [r.val w, ctxV w c] =
      ((stmts (G (n + 10)) [] (after 0 Src.evaluateRule.code) (ruleEnv (r.val w) (ctxV w c))).map (Out.pop 2)).map result := by krfl
  have p (o : Option Out) : (o.map (Out.pop 2)).map result = o.map result := by
    cases o with | none => rfl | some o => cases o <;> rfl
  rw [start, p, shape, three]
  exact two
end GuardProof
