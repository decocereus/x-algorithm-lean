import LateSelectionProof.Examples

/-! The kernel runs the parsed selection and the parsed late filters on 51 posts of which two repost one post. `Distinct.lean` has 51 posts without such a pair. -/
namespace LateSelectionProof.Examples
/-- **51 posts, 50 places, 19 late removals, 31 posts in the response.** 50 and 51 have the same score, and 50 is earlier in memory, so 51 is not selected. The late filters remove
19 of the 50. Four places of the 35 stay empty, and 51 does not come back. -/
theorem fifty_run : fifty.run = some { selected := upTo 1 50, left := [51], kept := upTo 1 50 gone, removed := gone, response := upTo 1 50 gone } ∧
    gone.length = 19 ∧ (upTo 1 50 gone).length = 31 := by decide +kernel
end LateSelectionProof.Examples
