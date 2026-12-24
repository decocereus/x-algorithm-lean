import FullPostFeedProof.Example

/-! The same seven posts for a viewer with a pushed post. So the texts of For You act on the posts of the full run. -/
namespace FullPostFeed.Example
open PhoenixSelectionProof.Examples (copies)

/-- **A pushed post goes, and so does a repost of it.** With 1 pushed, only 2 is left. 2 reposts 900, so with 900 pushed only 1 is left. The service knows neither, so there is no push item either. -/
theorem pushed_feed : posts (full copies).stages 1 = some [2] ∧ posts (full copies).stages 900 = some [1] := by decide +kernel

end FullPostFeed.Example
