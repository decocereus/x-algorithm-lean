import GuardProof.Compile
import GuardProof.Leaves
import GuardProof.LabelSets

/-! # `RuleGuard::compile`, `rejects_labels` and the two contexts -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

/-- `rust` with the laws of `||` that a choice between two tests needs. -/
macro "run" : tactic => `(tactic| repeat (first | rust |
  simp only [Bool.true_or, Bool.or_true, Bool.or_false, Bool.false_or, ite_true]))

variable (w : World)

/-- What `RuleGuard::compile` returns for a rule whose guard is `g`: the mask, the expected bits and the rest. -/
def ruleGuardV (r : Rule) (g : Guard) : Val := .data "RuleGuard" "RuleGuard"
  [("requirements", hydratorsV r.requirements), ("required_tweet_label", optV (labelV w) g.tweet),
   ("required_author_label", optV authorLabelV g.author), ("kind", kindV r.action.kind), ("exact", .bool g.exact)]
def compiledV (r : Rule) : Val :=
  .tup [.tup [.int (bits r.guard.must ||| bits r.guard.mustNot), .int (bits r.guard.must)], ruleGuardV w r r.guard]

theorem contradiction (a b : List Fact) : (!(bits a &&& bits b == 0)) = a.any b.contains := by
  have : (bits a &&& bits b = 0) ↔ a.any b.contains = false := by
    constructor
    · intro h
      rw [List.any_eq_false]
      intro f m k
      have t := congrArg (·.testBit f.ctorIdx) h
      simp only [Nat.testBit_and, Nat.zero_testBit, testBit_bitsOf, Bool.and_eq_false_iff, List.any_eq_false,
        beq_iff_eq] at t
      rw [List.contains_iff_mem] at k
      rcases t with t | t
      · exact t f m rfl
      · exact t f k rfl
    · intro h
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit, testBit_bitsOf, testBit_bitsOf, Bool.eq_false_iff]
      intro k
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at k
      obtain ⟨⟨f, m, e⟩, g, m', e'⟩ := k
      cases Fact.idx_inj f g (e.trans e'.symm)
      rw [List.any_eq_false] at h
      exact h f m (List.contains_iff_mem.2 m')
  cases h : a.any b.contains
  · simp [this.2 h]
  · have : ¬ bits a &&& bits b = 0 := fun z => by rw [this.1 z] at h; cases h
    simp [this]

theorem rule_guard_compile (r : SRule) :
    ∃ k, ∀ n, (G (n + k)).call "RuleGuard::compile" [r.val w] = some (compiledV w r.rule) := by
  obtain ⟨j1, h1⟩ := compile_cond w (audienceCond r.rule.audience) true
  obtain ⟨j2, h2⟩ := compile_cond w r.cond true
  obtain ⟨j3, h3⟩ := cond_leaves w (audienceCond r.rule.audience)
  obtain ⟨j4, h4⟩ := cond_leaves w r.cond
  refine ⟨j1 + j2 + j3 + j4 + 8, fun n => ?_⟩
  have h1 := h1 (n + j2 + j3 + j4 + 7)
  have h2 := h2 (n + j1 + j3 + j4 + 7)
  have h3 := h3 (n + j1 + j2 + j4 + 5)
  have h4 := h4 (n + j1 + j2 + j3 + 5)
  rw [show n + j2 + j3 + j4 + 7 + j1 = n + j1 + j2 + j3 + j4 + 7 by omega, audienceCond_cond] at h1
  rw [show n + j1 + j3 + j4 + 7 + j2 = n + j1 + j2 + j3 + j4 + 7 by omega, r.same] at h2
  rw [show n + j1 + j2 + j4 + 5 + j3 = n + j1 + j2 + j3 + j4 + 5 by omega] at h3
  rw [show n + j1 + j2 + j3 + 5 + j4 = n + j1 + j2 + j3 + j4 + 5 by omega] at h4
  rw [show n + (j1 + j2 + j3 + j4 + 8) = (n + j1 + j2 + j3 + j4) + 8 by omega]
  generalize n + j1 + j2 + j3 + j4 = n at *
  have ca := audience_condition w (n + 2) r.rule.audience
  have an := guard_and w (n + 4) (r.rule.audience.cond.guard true) (r.rule.cond.guard true)
  have rq := rule_requirements w n r h3 h4
  have kd := action_kind (n + 4) r.rule.action r.payload
  have ct : (G (n + 7)).ctor "RuleGuard" = some ("RuleGuard", "RuleGuard", 0) := by krfl
  rw [call_eq (n + 7) _ (r := Src.ruleGuardCompile.code) (by krfl), Src.ruleGuardCompile.code_eq]
  simp only [SRule.val, audienceV, actionV] at rq ca kd ⊢
  have gd : ∃ fs, guardV w (r.rule.audience.cond.guard true) = .data "GuardAcc" "GuardAcc" fs := ⟨_, rfl⟩
  obtain ⟨fs, gd⟩ := gd
  rw [gd] at h1 an
  rust
  rw [ca]; rust; rw [h1]; rust; rw [h2]; rust; rw [an]
  simp only [compiledV, ruleGuardV, Rule.guard]
  generalize (r.rule.audience.cond.guard true).and (r.rule.cond.guard true) = g
  obtain ⟨gm, gn, gt, ga, gu, ge⟩ := g
  simp only [guardV]
  rust
  have z : equal (.int (bits gm &&& bits gn)) (.int 0) = some !(gm.any gn.contains) := by
    rw [← contradiction, Bool.not_not]; rfl
  rw [z]
  cases gu <;> cases gm.any gn.contains <;> run <;> simp only [rq, kd, ct] <;> run <;> rfl

/-! ## `rejects_labels` -/

theorem has_author_label (n : Nat) (a : List AuthorLabel) (l : AuthorLabel) :
    (G (n + 2)).call "AuthorLabelSet::has_label" [wrap "AuthorLabelSet" (.int (bitsOf (·.ctorIdx) a)), authorLabelV l] =
      some (.bool (a.contains l)) := by
  have inj : ∀ a b : AuthorLabel, a.ctorIdx = b.ctorIdx → a = b := by
    intro a b h
    have (a : AuthorLabel) : (AuthorLabel.ofNat a.ctorIdx) = a := by cases a <;> rfl
    rw [← this a, ← this b, h]
  refine bool_congr ?_ (bitsOf_test inj a l); cases l <;> krfl

/-- Whether an author and a post have the labels that a guard asks for. -/
def hasLabels (g : Guard) (a : Author) (p : Option Post) : Bool :=
  g.tweet.all (fun l => p.any (·.labels.has l)) && g.author.all a.labels.contains
theorem rejects_labels (n : Nat) (r : Rule) (g : Guard) (a : Author) (p : Option Post) :
    (G (n + 5)).call "RuleGuard::rejects_labels" [ruleGuardV w r g, authorV a, optV (postV w) p] =
      some (.bool !(hasLabels g a p)) := by
  obtain ⟨gm, gn, gt, ga, gu, ge⟩ := g
  have ha := has_author_label (n + 2) a.labels
  rw [call_eq (n + 4) _ (r := Src.ruleGuardRejectsLabels.code) (by krfl), Src.ruleGuardRejectsLabels.code_eq]
  cases gt with
  | none =>
    cases ga with
    | none => krfl
    | some m =>
      have h := ha m
      simp only [ruleGuardV, authorV, hasLabels, optV, Option.map_none, Option.map_some, wrap] at h ⊢
      run
      rw [h]
      cases k : a.labels.contains m <;> run <;> simp only [Option.all_none, Option.all_some, k] <;> rfl
  | some l =>
    cases p with
    | none => cases ga <;> krfl
    | some p =>
      have t := has_label w n p.labels l
      cases ga with
      | none =>
        simp only [ruleGuardV, authorV, postV, hasLabels, labelsV, labelV, optV, Option.map_none, Option.map_some, wrap] at t ⊢
        run
        rw [t]
        cases k : p.labels.has l <;> run <;> simp only [Option.all_none, Option.all_some, Option.any_some, k] <;> rfl
      | some m =>
        have h := ha m
        simp only [ruleGuardV, authorV, postV, hasLabels, labelsV, labelV, optV, Option.map_some, wrap] at t h ⊢
        run
        rw [t]
        cases k : p.labels.has l <;> run
        · simp only [Option.all_some, Option.any_some, k] <;> rfl
        · rw [h]
          cases k' : a.labels.contains m <;> run <;> simp only [Option.all_some, Option.any_some, k, k'] <;> rfl
end GuardProof
