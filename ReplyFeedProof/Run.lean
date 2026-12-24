import ReplyFeedProof.Cases

/-! The requests through the whole parsed pipeline. The kernel runs each, and shows ids. `Rows.lean` has the scores. -/
namespace ReplyFeedProof

/-- The three calls to `run`, each with the same posts in the same order. -/
def same (ids : List Nat) : List (String × List Nat) := [("PhoenixScorer", ids), ("VMRanker", ids), ("TopKScoreSelector", ids)]

/-- `ReplyFeed.one_like_decides` explains the statements. -/
theorem parent_through : through parentAhead = some (same [2, 1, 3, 4], [1, 2], [1, 5, 30, 4, 3]) := by decide +kernel
theorem reply_through : through replyMore = some (same [2, 1, 3, 4], [3, 2], [1, 5, 30, 4, 1]) := by decide +kernel
theorem less_through : through parentLess = some (same [2, 1, 3, 4], [2, 3], [1, 5, 30, 4, 1]) := by decide +kernel
/-- With `exclude_videos` two more filters run. No post has a video, so they remove nothing. -/
theorem videos_through : through withoutVideos = through parentAhead := by decide +kernel
end ReplyFeedProof
