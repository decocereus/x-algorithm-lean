import PhoenixSelectionProof.Cases

/-! Seven posts with copies, through the whole parsed pipeline. -/
namespace PhoenixSelectionProof.Examples

/-- **A second repost of one post does not come back, although it has the best score.** The early filters remove the second 1, then 5, 30 and 6, in this order. The late ones remove 4. The response has
1 and 2. The kernel runs the parsed `execute_stages` with all 22 early filters on. -/
theorem copies_through : through copies = some ([1, 2], [1, 5, 30, 6, 4]) := by decide +kernel
end PhoenixSelectionProof.Examples
