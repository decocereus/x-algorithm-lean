import GuardProof.Compile

/-! # `requirements`: the hydrators that a leaf, an action and a rule read -/
namespace GuardProof
open Visibility
set_option maxRecDepth 20000

theorem user_requirements (n : Nat) (l : UserLeaf) :
    (G (n + 5)).call "UserLeaf::requirements" [userLeafV l] = some (hydratorsV (nodes l.requirements)) := by
  cases l <;> krfl!
theorem post_requirements (w : World) (n : Nat) (l : PostLeaf) :
    (G (n + 5)).call "PostLeaf::requirements" [postLeafV w l] = some (hydratorsV (nodes l.requirements)) := by
  cases l <;> krfl!
end GuardProof
