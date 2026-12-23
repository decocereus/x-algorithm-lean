import LateSelectionProof.Met

/-! 51 posts with different ids and different originals: the late filters remove 19, and nothing fills the places. -/
namespace LateSelectionProof.Examples
open Bridge SelectorProof

/-- **All ids and all originals are different**, and the two parsed filters that remove copies before the scorers keep all 51 posts. In `fifty` they do not: 2 and 30 have
one original, so the second filter removes 30. -/
theorem distinct_copies :
    distinct51.rows.length = 51 ∧ (distinct51.rows.map Row.id).Nodup ∧ (distinct51.rows.map Row.original).Nodup ∧
    distinct51.copies Bridge.Src.dropDuplicatesFilter = some (distinct51.rows.map Row.id, []) ∧
    distinct51.copies Bridge.Src.retweetDedupFilter = some (distinct51.rows.map Row.id, []) ∧
    fifty.copies Bridge.Src.dropDuplicatesFilter = some (fifty.rows.map Row.id, []) ∧
    fifty.copies Bridge.Src.retweetDedupFilter = some ((fifty.rows.map Row.id).filter (· != 30), [30]) := by decide +kernel
/-- Which late filters run. -/
theorem distinct_gates : distinct51.running = ["VFFilter", "AncillaryVFFilter", "DedupConversationFilter"] ∧
    fifty.running = ["VFFilter", "AncillaryVFFilter", "AncestorVideoFilter", "DedupConversationFilter"] := by decide +kernel
/-- **The published 50 places.** 51 has the lowest score and is not selected. 19 posts are removed, 31 are left, and 51 stays out. -/
theorem distinct_run : distinct51.run = some { selected := upTo 1 50, left := [51], kept := upTo 1 50 hidden, removed := hidden, response := upTo 1 50 hidden } ∧
    hidden.length = 19 ∧ (upTo 1 50 hidden).length = 31 ∧ 51 ∉ upTo 1 50 hidden := by decide +kernel
/-- **The altered 51 places.** The same posts, filters and request. Now 51 is selected and is in the response. -/
theorem distinct_places : distinct51.places 51 = some { selected := upTo 1 51, left := [], kept := upTo 1 51 hidden, removed := hidden, response := upTo 1 51 hidden } ∧
    (upTo 1 51 hidden).length = 32 ∧ 51 ∈ upTo 1 51 hidden := by decide +kernel
/-- The same through the parsed `execute_stages`. -/
theorem distinct_through : through distinct51 = some (upTo 1 50 hidden, hidden) := by decide +kernel
end LateSelectionProof.Examples
