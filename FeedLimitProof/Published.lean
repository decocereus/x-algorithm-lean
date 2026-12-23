import FeedLimitProof.Witness

/-!
The same request with the switches as published, and one item more.
-/
namespace FeedLimit.Example
open PathProof OuterComposition.Example

/-- **48 items and no frame of the server.** The plain method has no overrides, so naming them changes nothing. -/
theorem as_published : sizes (feedOf full .plain cards) = some (48, 35, 0) := by decide +kernel

/-- The debug method without overrides. -/
theorem debug_as_published : sizes (feedOf full .debug) = some (48, 35, 0) := by decide +kernel

/-- With one prompt more the pipeline cuts the last post, and its row is not made. The cut comes before the cards. -/
theorem one_more : sizes (feedOf { full with prompts := 14 } .debug cards) = some (83, 34, 35) := by decide +kernel

/-- **71 items without any prompt**: 35 posts, 35 rows and a trace frame. A feed over 48 needs no 13 modules. Only the 84 does. -/
theorem no_modules : sizes (feedOf { full with prompts := 0 } .debug cards) = some (71, 35, 36) := by decide +kernel

/-- **49 items without a card**: the switch for the cards is off, and the trace frame is new. -/
theorem trace_only : sizes (feedOf full .debug traceOnly) = some (49, 35, 1) := by decide +kernel

end FeedLimit.Example
