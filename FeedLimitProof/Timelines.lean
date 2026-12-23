import FeedLimitProof.Witness

/-!
The URT methods for the same request.
-/
namespace FeedLimit.Example
open PathProof OuterComposition.Example

/-- **86 entries.** `get_debug_for_you_feed_urt` has one entry for each of the 84 items and the two cursors. -/
theorem longest_timeline : (entriesOf full .urtDebug cards).map List.length = some 86 := by decide +kernel

/-- **50 entries** as published: 48 items and two cursors. -/
theorem timeline_as_published : (entriesOf full .urt cards).map List.length = some 50 := by decide +kernel

/-- The timeline of a test user has just the two cursors. -/
theorem timeline_of_test_user : (entriesOf full .urtDebug cards 123).map List.length = some 2 := by decide +kernel

end FeedLimit.Example
