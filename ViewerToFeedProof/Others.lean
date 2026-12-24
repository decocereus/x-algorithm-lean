import ViewerToFeedProof.Runs

/-! The requests of 8, who muted nobody, and of 10, for whom the lookup fails. -/
namespace ViewerToFeed

theorem feed_eight : feedOf (viewed table silent).stages 8 = some [6, 1, 2] := by decide +kernel
theorem feed_ten : feedOf (viewed table silent).stages 10 = some [6, 1, 2] := by decide +kernel

theorem shown_eight : Shown table silent 8 [6, 1, 2] [1, 5, 30, 4] [] := shown_by (by decide) feed_eight run_eight
theorem shown_ten : Shown table silent 10 [6, 1, 2] [1, 5, 30, 4] [] := shown_by (by decide) feed_ten run_ten

end ViewerToFeed
