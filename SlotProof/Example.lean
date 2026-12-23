import SlotProof.Pages

/-!
Single pages that the kernel runs through the text of the selector, at the published defaults. They reach the bounds of the general results.
-/
namespace SlotProof.Example
open BlenderProof BlenderProof.Example Small SlotProof.Changed

theorem nine_ads : order (run published {} (page 35 ++ twelve)) = some full ∧ left (run published {} (page 35 ++ twelve)) = some 12 := by decide +kernel
theorem room_for_nine : order (run published {} (page 26 ++ twelve)) = some full ∧ left (run published {} (page 26 ++ twelve)) = some 3 := by decide +kernel
theorem four_moved : let risky := fun i => if i ≤ 2 then 4 else 1
    order (run published {} (page 6 risky ++ [ad 100 1])) = some [("Post", 3), ("Ad", 100), ("Post", 4), ("Post", 1), ("Post", 2), ("Post", 5), ("Post", 6)] := by decide +kernel
theorem one_too_many : order (run published {} (page 36 ++ [ad 100 1])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 34) ∧ left (run published {} (page 36 ++ [ad 100 1])) = some 2 := by decide +kernel

theorem not_placed : order (run published {} (bySeven ++ [avoids])) = some (posts 1 36) ∧ left (run published {} (bySeven ++ [avoids])) = some 1 := by decide +kernel

theorem kept_apart : order (run published {} lastMedium) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 2 ++ posts 5 5 ++ posts 4 4 ++ ("Ad", 101) :: posts 3 3) := by decide +kernel
end SlotProof.Example
