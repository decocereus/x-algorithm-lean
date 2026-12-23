import LateSelectionProof.Met

/-! The posts of `Witness.lean` with three missing scores, through the parsed `execute_stages` with the visibility hydrator alone. So this is another request, and 34 posts are left,
not 31. -/
namespace LateSelectionProof.Examples
/-- What the late filters remove when only the visibility hydrator ran, in the order in which they remove it. -/
def gone' : List Nat := [3, 7, 12, 20, 33, 41, 8, 9, 22, 34, 11, 21, 30, 31, 42, 44]
/-- **One request with 51 posts, through the parsed `execute_stages`.** 49, 50 and 51 have no score. `select` reads each as minus infinity, so they are equal and the
place in memory decides who gets the last two of the 50 places. 51 gets none. The late filters remove 16 of the 50, so that the response has 34 posts, one less than it could.
51 is in neither list. The hydrator of `ancestor_has_video` is off here, and so 15, 25 and 35 stay. -/
theorem unscored_run : through unscored = some (upTo 1 50 gone', gone') ∧ (upTo 1 50 gone').length = 34 := by decide +kernel
end LateSelectionProof.Examples
