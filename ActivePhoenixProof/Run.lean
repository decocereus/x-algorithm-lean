import ActivePhoenixProof.Cases

/-! The request with both scorers on, through the whole parsed pipeline. The kernel runs it once, and the calls and the response are of that run. -/
namespace ActivePhoenixProof.Examples

/-- `ActivePhoenix.scored_in_one_run` explains the statement. -/
theorem active_report : report active = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.875), (4, 0.5, 0.75)])
    response := scores [(3, 0.0625, 0.875), (2, 0.125, 0.5)]
    removed := [1, 5, 30, 4, 1] } := by decide +kernel
end ActivePhoenixProof.Examples
