import OuterFilterProof.Example

/-!
Whole requests to `get_for_you_feed_urt`, the method that answers with a timeline, for the server of `Example.lean`. The kernel runs each.

A timeline has the new order and no position. The ads have no entry, as this example has no text for them.
-/
namespace OuterFilter.Example

-- Each of these takes the kernel gigabytes, so one at a time.
set_option Elab.async false

/-- **With the switch off** post 5 comes before post 6. -/
theorem timeline_published : timeline false { servedIds := [1] } =
    some ["cursor-top-1001", "home-conversation-1", "tweet-5", "home-conversation-6", "tweet-7", "relevanceprompt-feed-survey-prompt", "cursor-bottom-995"] := by decide +kernel

/-- **With the switch on** post 6 comes before post 5. -/
theorem timeline_switched : timeline true { servedIds := [1] } =
    some ["cursor-top-1001", "home-conversation-1", "home-conversation-6", "tweet-5", "tweet-7", "relevanceprompt-feed-survey-prompt", "cursor-bottom-995"] := by decide +kernel

/-- **At launch the filter is off**, as this method copies the context into the query: the timeline is that of `timeline_published`. -/
theorem timeline_launch : timeline true { servedIds := [1], requestContext := "launch" } =
    some ["cursor-top-1001", "home-conversation-1", "tweet-5", "home-conversation-6", "tweet-7", "relevanceprompt-feed-survey-prompt", "cursor-bottom-995"] := by decide +kernel

end OuterFilter.Example
