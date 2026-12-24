import ViewerToFeedProof.Example

/-!
Four runs of Phoenix, on the queries that `enter` makes for four viewers. For You is not in them.

In each the kernel runs the text of the hydrator, the update, the text of `AuthorSocialgraphFilter` on seven posts, the other filters and the selector.
-/
namespace ViewerToFeed

/-- **5 muted the account 7**, the author of 6. The early filters remove the second 1, then 5, 30 and 6, and the visibility service drops 4. -/
theorem run_five : report (runOn table silent (entered silent 5 [])) = some ([1, 2], [1, 5, 30, 6, 4], 5, [7]) := by decide +kernel

/-- **8 muted nobody**, and 6 is first by its score. -/
theorem run_eight : report (runOn table silent (entered silent 8 [])) = some ([6, 1, 2], [1, 5, 30, 4], 8, []) := by decide +kernel

/-- **9 muted the account 1**, the author of all posts except 6. The filter removes 2, 1 and 4, in the order in which they came. -/
theorem run_nine : report (runOn table silent (entered silent 9 [])) = some ([6], [1, 5, 30, 2, 1, 4], 9, [1]) := by decide +kernel

/-- **For 10 the lookup fails.** The runner goes on with the empty list, so nothing is removed for a mute. -/
theorem run_ten : report (runOn table silent (entered silent 10 [])) = some ([6, 1, 2], [1, 5, 30, 4], 10, []) := by decide +kernel

end ViewerToFeed
