import FullPostFeedProof.Scored

/-! Negative controls for `Scored.lean`: one answer of a service changes, and the feed is another one. -/
namespace FullPostFeed.Scored
open ActivePhoenixProof.Examples (predictedMore rankedLess)
open FullPostFeed.Example (posts)

/-- **The answers of both services reach the feed.** If Phoenix predicts more for 1, the feed has 1 and 2. If the ranker gives 3 less, it has 2 and then 1. The posts, the filters and For You
are the same. -/
theorem answers_matter : posts (full predictedMore).stages 0 = some [1, 2] ∧ posts (full rankedLess).stages 0 = some [2, 1] := by decide +kernel

end FullPostFeed.Scored
