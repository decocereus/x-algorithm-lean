import SlotProof.Pages

/-!
The same pages with one text changed. The kernel runs each, and each breaks a result.
-/
namespace SlotProof.Example
open BlenderProof BlenderProof.Example Small SlotProof.Changed

theorem cut_early : left (run published {} (page 35 ++ [ad 100 1])) = some 1 ∧ left (run (with_ "blend" cutEarly) {} (page 35 ++ [ad 100 1])) = some 2 := by decide +kernel
theorem cut_always : order (run (with_ "blend" cutAlways) {} (bySeven ++ [avoids])) = some (posts 1 35) := by decide +kernel
theorem ad_first : order (run (with_ "blend" adFirst) {} (page 6 ++ [ad 100 1])) = some (("Ad", 100) :: posts 1 6) := by decide +kernel
theorem two_apart : order (run (with_ "spread_slots" tight) {} (page 9 ++ [ad 100 1, ad 101 4])) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 3 ++ ("Ad", 101) :: posts 4 9) := by decide +kernel
theorem post_gone : ids (run (with_ "assign" copied) {} (page 6 (fun i => if i ≤ 2 then 4 else 1) ++ [ad 100 1])) = some [3, 4, 2, 5, 6] := by decide +kernel

theorem not_apart : order (run (with_ "pick" twice) {} lastMedium) = some (posts 1 1 ++ ("Ad", 100) :: posts 2 3 ++ posts 5 5 ++ ("Ad", 101) :: posts 4 4) := by decide +kernel
end SlotProof.Example
