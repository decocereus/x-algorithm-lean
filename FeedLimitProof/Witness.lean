import FeedLimitProof.Example

/-!
Requests that the kernel runs from X's texts: the method, the server, both pipelines with the sources, filters and the selector, and the cards. `Published.lean` and `Timelines.lean` have more of them. They are apart
since each run takes the kernel much memory.

`Example.met` says that this server meets every assumption of `request_limits`. So the bounds there are reached, and the feed of the server can be longer than `FOR_YOU_MAX_RESULT_SIZE`.
-/
namespace FeedLimit.Example
open PathProof OuterComposition.Example

/-- 35 posts and 13 other items. Together they are the 48 that the pipeline may give. -/
def full : Case := { posts := 35, ads := [], prompts := 13 }

/-- **84 items.** `get_debug_for_you_feed` with the overrides `cards`: 35 posts, 35 rows with a card, 13 prompts and a trace frame. -/
theorem longest : sizes (feedOf full .debug cards) = some (84, 35, 36) := by decide +kernel

/-- **49 items** if the cards go on the posts. Only the trace frame is new. -/
theorem on_posts : sizes (feedOf full .debug onPosts) = some (49, 35, 1) := by decide +kernel

/-- A test user gets no item, whatever is overridden. -/
theorem test_user : feedOf full .debug cards 123 = some [] := by decide +kernel

end FeedLimit.Example
