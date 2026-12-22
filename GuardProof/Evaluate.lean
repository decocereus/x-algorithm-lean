import GuardProof.PostLeavesCalls
import GuardProof.UserLeaves
import GuardProof.Requirements

/-! # `truth_of`, `evaluate`, `group` and `evaluate_rule` -/
namespace GuardProof
open Visibility
open Bridge (Rs)
set_option maxRecDepth 20000

def truthV : Truth → Val
  | .yes => .data "Truth" "Truth::True" []
  | .no => .data "Truth" "Truth::False" []
  | .unknown b f => .data "Truth" "Truth::Unknown" [("default", .bool b), ("failed", hydratorsV f)]

/-! ## `Truth` -/

theorem union_ (n : Nat) (a b : Hydrators) :
    (G (n + 2)).call "Hydrators::union" [hydratorsV a, hydratorsV b] = some (hydratorsV (a ||| b)) := by
  rw [hydratorsV, hydratorsV, hydratorsV, BitVec.toNat_or]; krfl
theorem intersection_ (n : Nat) (a b : Hydrators) :
    (G (n + 2)).call "Hydrators::intersection" [hydratorsV a, hydratorsV b] = some (hydratorsV (a &&& b)) := by
  rw [hydratorsV, hydratorsV, hydratorsV, BitVec.toNat_and]; krfl
theorem is_empty (n : Nat) (a : Hydrators) :
    (G (n + 2)).call "Hydrators::is_empty" [hydratorsV a] = some (.bool (decide (a = 0))) := by
  have : (a.toNat == 0) = decide (a = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]; rfl
  rw [← this]; krfl
theorem truth_and (n : Nat) (a b : Truth) :
    (G (n + 3)).call "Truth::and" [truthV a, truthV b] = some (truthV (a.and b)) := by
  cases a <;> cases b <;> krfl
theorem truth_or (n : Nat) (a b : Truth) :
    (G (n + 3)).call "Truth::or" [truthV a, truthV b] = some (truthV (a.or b)) := by
  cases a <;> cases b <;> krfl
theorem truth_not (n : Nat) (a : Truth) :
    (G (n + 2)).call "Truth::not" [truthV a] = some (truthV a.not) := by cases a <;> krfl
theorem equal_truth (a b : Truth) (h : b = .yes ∨ b = .no) :
    equal (truthV a) (truthV b) = some (decide (a = b)) := by rcases h with rfl | rfl <;> cases a <;> rfl

/-! ## One leaf -/

variable (w : World) (c : Ctx)

theorem leaf_requirements (n : Nat) (l : Leaf) :
    (G (n + 6)).call "Predicate::requirements" [leafV w l] = some (hydratorsV l.requirements) := by
  cases l with
  | user l =>
    rw [call_eq (n + 5) _ (r := Src.predicateRequirements.code) (by krfl)]
    exact through (f := "UserLeaf::requirements") (us := [userLeafV l]) (fun h => by krfl) (user_requirements n l) (by krfl)
  | post l =>
    rw [call_eq (n + 5) _ (r := Src.predicateRequirements.code) (by krfl)]
    exact through (f := "PostLeaf::requirements") (us := [postLeafV w l]) (fun h => by krfl) (post_requirements w n l) (by krfl)
theorem narrow (n : Nat) (r : Hydrators) :
    (G (n + 1)).call "RuleContext::narrow" [ctxV w c, hydratorsV r] = some (ctxV w c) := by krfl

/-- `truth_of` is the model's truth value of a leaf. -/
theorem truth_of (v : Valid c) (n : Nat) (l : Leaf) :
    (G (n + 10)).call "truth_of" [leafV w l, ctxV w c] = some (truthV (c.truth l)) := by
  have rq := leaf_requirements w (n + 3) l
  have nr := narrow w c (n + 8) l.requirements
  have fl : (G (n + 9)).call "RuleContext::failed" [ctxV w c] = some (hydratorsV c.failed) := by krfl
  have ic := intersection_ (n + 7) c.failed l.requirements
  have em := is_empty (n + 7) (c.failed &&& l.requirements)
  have hd : (match l with
      | .user l => (G (n + 9)).call "UserLeaf::holds" [userLeafV l, ctxV w c]
      | .post l => (G (n + 9)).call "PostLeaf::holds" [postLeafV w l, ctxV w c]) = some (.bool (l.holds c)) := by
    cases l with
    | user l => exact user_holds w n c l
    | post l => exact post_holds w n c v l
  obtain ⟨xs, hx⟩ : ∃ xs, ctxV w c = .data "RuleContext" "RuleContext" xs := ⟨_, rfl⟩
  rw [call_eq (n + 9) _ (r := Src.truthOf.code) (by krfl), Src.truthOf.code_eq, Ctx.truth, Truth.of]
  generalize l.holds c = b at hd
  have uk : (G (n + 9)).ctor "Truth::Unknown" = some ("Truth", "Truth::Unknown", 2) := by krfl
  have tr : (G (n + 9)).const "Truth::True" = none := by krfl
  have tr' : (G (n + 9)).ctor "Truth::True" = some ("Truth", "Truth::True", 0) := by krfl
  have fa : (G (n + 9)).const "Truth::False" = none := by krfl
  have fa' : (G (n + 9)).ctor "Truth::False" = some ("Truth", "Truth::False", 1) := by krfl
  generalize l.requirements = r at *
  rw [hx] at nr fl hd ⊢
  have finish : ∀ o : Bool, o = decide (c.failed &&& r = 0) → (o = true → c.failed &&& r = 0) ∧ (o = false → ¬ c.failed &&& r = 0) := by
    intro o h; subst h; simp
  have uv (l : UserLeaf) : ∃ ys, userLeafV l = .data "UserLeaf" (userLeafName l) ys := ⟨_, rfl⟩
  have pv (l : PostLeaf) : ∃ ys, postLeafV w l = .data "PostLeaf" (postLeafName l) ys := ⟨_, rfl⟩
  cases l
  case' user l => obtain ⟨ys, hy⟩ := uv l
  case' post l => obtain ⟨ys, hy⟩ := pv l
  all_goals
    simp only [hydratorsV, wrap, leafV] at *
    rw [hy] at rq hd ⊢
    rust; rw [rq]; rust; rw [nr]; rust; rw [hd]; rust; rw [fl]; rust; rw [ic]; rust; rw [em]
    by_cases z : c.failed &&& r = 0
    · simp only [decide_eq_true z, ite_eq_left z]
      cases b <;> rust <;> simp only [tr, tr', fa, fa'] <;> rfl
    · simp only [decide_eq_false z, ite_eq_right z]
      rust; rw [uk]; rfl

end GuardProof
