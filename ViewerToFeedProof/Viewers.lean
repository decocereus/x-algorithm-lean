import ViewerToFeedProof.Runs

/-! The requests of 5 and 9, from the handler to the response, with Phoenix inside. Both have muted someone. -/
namespace ViewerToFeed

theorem feed_five : feedOf (viewed table silent).stages 5 = some [1, 2] := by decide +kernel
theorem feed_nine : feedOf (viewed table silent).stages 9 = some [6] := by decide +kernel

theorem shown_five : Shown table silent 5 [1, 2] [1, 5, 30, 6, 4] [7] := shown_by (by decide) feed_five run_five
theorem shown_nine : Shown table silent 9 [6] [1, 5, 30, 2, 1, 4] [1] := shown_by (by decide) feed_nine run_nine

end ViewerToFeed
