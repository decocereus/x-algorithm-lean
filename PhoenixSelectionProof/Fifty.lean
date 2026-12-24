import PhoenixSelectionProof.Cases

/-! 51 different posts through the whole parsed pipeline. -/
namespace PhoenixSelectionProof.Examples
open LateSelectionProof.Examples (upTo hidden)

/-- **51 posts, 50 places, 19 late removals, 31 posts in the response.** The 22 early filters are on and remove nothing, so the removed posts are those of the visibility filter. The kernel runs the
parsed `execute_stages`. -/
theorem distinct_through : through distinct = some (upTo 1 50 hidden, hidden) := by decide +kernel
end PhoenixSelectionProof.Examples
