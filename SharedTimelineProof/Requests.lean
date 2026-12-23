import SharedTimelineProof.Example

/-!
Requests to `get_for_you_feed_urt` that the kernel runs through the method, both pipelines, the two texts that share the cell, and
both conversions.
-/
namespace SharedTimeline.Example
open ServerProof (V requestV)
open OutputProof (Faced facesIn)
open OutputProof.Linked (settled)

/-- An entry: its ID, its sort index, and each post that it shows with the accounts below it. -/
structure Seen where
  id : String
  sort : Int
  posts : List Faced := []
  deriving DecidableEq, Repr

def seen : V Z → Option Seen
  | .struct _ [(_, .str id), (_, .int sort), (_, content), _] => some ⟨id, sort, facesIn content⟩
  | _ => none

inductive Got
  | entries (es : List Seen)
  | panicked | silent | stuck
  deriving DecidableEq, Repr

/-- The entries of a timeline. -/
def timeline : V Z → Got
  | .struct "TimelineResponse" [_, (_, .struct "Timeline" [_, (_, .list is), _, _])] => match is.getLast? with
    | .some (.con "TimelineInstruction::AddEntries" (.struct _ [(_, .list es)])) => match es.mapM seen with | some es => .entries es | none => .stuck
    | _ => .stuck
  | _ => .stuck

/-- `get_for_you_feed_urt`, from its text, for this viewer. -/
def request (viewer : Nat) : Got :=
  match settled U [] (ServerProof.run (server.server.world 6) ServerProof.Src.forYouUrtHandler
    [server.server.server, requestV (.other ()) (some { viewerId := viewer }) none] []) with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, .con "bytes" (.ext (.timeline v))) :: _)) :: _)), _) _ => timeline v
  | .panic _ => .panicked
  | .never _ => .silent
  | _ => .stuck

/-- An entry of one post. -/
def one (id : String) (sort tweet : Int) (users : Option (List Int) := none) : Seen := ⟨id, sort, [⟨tweet, users⟩]⟩
def none_ (id : String) (sort : Int) : Seen := ⟨id, sort, []⟩

/-- **A request in which replies change the timeline.** Viewer 5 gets the four root posts. 20 and 30 replied to post 1, and 20 to post 6.
Their entries are conversations with these accounts. Not 40, whom the viewer blocked, and not 10, who wrote post 1. 20 also replied
to post 7, but only two posts may have accounts. None of the seven replies has an entry. -/
theorem replies_show : request 5 = .entries
    [none_ "cursor-top-1001" 1001, one "home-conversation-1" 1000 1 (some [20, 30]), one "tweet-5" 999 5, one "home-conversation-6" 998 6 (some [20]),
     one "tweet-7" 997 7, none_ "relevanceprompt-feed-survey-prompt" 996, none_ "cursor-bottom-995" 995] := by decide +kernel

/-- The same posts in the same places, each in a plain entry. -/
def bare : Got := .entries
    [none_ "cursor-top-1001" 1001, one "tweet-1" 1000 1, one "tweet-5" 999 5, one "tweet-6" 998 6, one "tweet-7" 997 7,
     none_ "relevanceprompt-feed-survey-prompt" 996, none_ "cursor-bottom-995" 995]

/-- **When there are none.** Viewer 6 has 999 followers, for viewer 4 the number is unknown, and viewer 8 has the switch as published. -/
theorem no_accounts : request 6 = bare ∧ request 4 = bare ∧ request 8 = bare := by decide +kernel

/-- **When there is no timeline, or an empty one.** Thunder fails, panics, or never answers. -/
theorem no_posts : request 9 = .entries [none_ "cursor-top-1001" 1001, none_ "relevanceprompt-feed-survey-prompt" 1000, none_ "cursor-bottom-999" 999] ∧
    request 10 = .panicked ∧ request 11 = .silent := by decide +kernel

/-- **Accounts of an earlier request.** Post 1 comes from the cache, where it has 20. The hydrator removes that. For viewer 12 it is off, and
the timeline has 20 although Thunder was not asked. -/
theorem old_accounts :
    request 7 = .entries [none_ "cursor-top-1001" 1001, one "tweet-1" 1000 1, none_ "relevanceprompt-feed-survey-prompt" 999, none_ "cursor-bottom-998" 998] ∧
    request 12 = .entries [none_ "cursor-top-1001" 1001, one "home-conversation-1" 1000 1 (some [20]), none_ "relevanceprompt-feed-survey-prompt" 999,
      none_ "cursor-bottom-998" 998] := by decide +kernel

/-- The posts of the answer of `get_for_you_feed`, from its text, for this viewer. The URT methods encode the same feed. -/
def feed (viewer : Nat) : List ForYou.Entry.Post :=
  match ServerProof.run (server.server.world 6) ServerProof.Src.forYouHandler [server.server.server, requestV (.other ()) (some { viewerId := viewer }) none] [] with
  | .ok (.ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)), _) _ =>
    ((ServerProof.asItems v).getD []).filterMap fun i => match i.item with | .post p => some p | _ => none
  | _ => []

/-- **Accounts above the post that they replied to.** 50 replied to post 2, which is a reply to post 1. The candidate of post 2 has the
ancestor 1 but lost its parent ID. So the hydrator takes it for a root post and names 50, and a conversation of it shows 50 below both
posts, though 50 did not reply to post 1. The kernel does not run `mergeSort` on two IDs, so this is the feed and not the timeline. -/
theorem above : (feed 14).map (fun p => (p.tweetId, p.ancestors, p.inReplyToTweetId, p.followingRepliedUserIds)) = [(2, [1], 0, [50])] ∧
    (feed 14).map OutputProof.facesOf = [[⟨1, some [50]⟩, ⟨2, some [50]⟩]] := by decide +kernel

/-- **Phoenix's order is not in `answered`, because it need not last.** The selector of For You turns the list around for viewer 13. It meets
`Passes`, and the timeline has Phoenix's posts from last to first. Each keeps its accounts. -/
theorem other_order : request 13 = .entries
    [none_ "cursor-top-1001" 1001, none_ "relevanceprompt-feed-survey-prompt" 1000, one "tweet-7" 999 7, one "home-conversation-6" 998 6 (some [20]),
     one "tweet-5" 997 5, one "home-conversation-1" 996 1 (some [20, 30]), none_ "cursor-bottom-995" 995] := by decide +kernel

end SharedTimeline.Example
