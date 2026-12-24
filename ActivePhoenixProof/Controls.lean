import ActivePhoenixProof.Cases

/-! The controls, each through the whole parsed pipeline. The posts and the filters are those of `active`. -/
namespace ActivePhoenixProof.Examples

/-- Phoenix predicts 0.9375 for 1 instead of 0.25. -/
theorem more_report : report predictedMore = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.9375), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.5), (1, 0.9375, 0.9375), (3, 0.0625, 0.875), (4, 0.5, 0.75)])
    response := scores [(1, 0.9375, 0.9375), (2, 0.125, 0.5)]
    removed := [1, 5, 30, 4, 3] } := by decide +kernel

/-- The ranker gives 3 the score 0.125 instead of 0.875. -/
theorem less_report : report rankedLess = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.5), (1, 0.25, 0.25), (3, 0.0625, 0.125), (4, 0.5, 0.75)])
    response := scores [(2, 0.125, 0.5), (1, 0.25, 0.25)]
    removed := [1, 5, 30, 4, 3] } := by decide +kernel

/-- The ranker does not answer, and each post gets its local score. -/
theorem down_report : report rankerDown = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ turn "VMRanker" (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)]) ++
      choice (scores [(2, 0.125, 0.125), (1, 0.25, 0.25), (3, 0.0625, 0.0625), (4, 0.5, 0.5)])
    response := scores [(1, 0.25, 0.25), (2, 0.125, 0.125)]
    removed := [1, 5, 30, 4, 3] } := by decide +kernel

/-- `VMRanker` is off. Phoenix still predicts, and no post gets a score. -/
theorem off_report : report rankingOff = some {
    calls := turn "PhoenixScorer" (bare [2, 1, 3, 4]) ++ choice (predictions [(2, 0.125), (1, 0.25), (3, 0.0625), (4, 0.5)])
    response := predictions [(2, 0.125), (1, 0.25)]
    removed := [1, 5, 30, 4, 3] } := by decide +kernel

/-- No scorer is on, and none is called. -/
theorem quiet_report : report bothOff = some { calls := choice (bare [2, 1, 3, 4]), response := bare [2, 1], removed := [1, 5, 30, 4, 3] } := by decide +kernel
end ActivePhoenixProof.Examples
