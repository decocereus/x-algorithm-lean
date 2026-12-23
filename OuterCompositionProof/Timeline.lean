import OuterCompositionProof.Stages

/-!
Whole requests to `get_for_you_feed_urt`. The kernel runs the method, both pipelines with all the texts, and both conversions.
-/
namespace OuterComposition.Example
open ServerProof (requestV)
open PathProof
open OutputProof (Faced facesIn)

/-- An entry: its ID, its sort index, and the posts that it shows. -/
def seen : ServerProof.V Z → Option (String × Int × List Int)
  | .struct _ [(_, .str id), (_, .int sort), (_, content), _] => some (id, sort, (facesIn content).map (·.tweet))
  | _ => none

/-- The entries of a timeline. -/
def entries : ServerProof.V Z → Option (List (String × Int × List Int))
  | .struct "TimelineResponse" [_, (_, .struct "Timeline" [_, (_, .list is), _, _])] => match is.getLast? with
    | some (.con "TimelineInstruction::AddEntries" (.struct _ [(_, .list es)])) => es.mapM seen
    | _ => none
  | _ => none

/-- The timeline of `get_for_you_feed_urt` for a viewer whose request names this pushed post. 0 is no post. -/
def timeline (c : Case) (id : Nat) : Option (List (String × Int × List Int)) :=
  match ends U .urt [] (ServerProof.run ((SharedTimeline.liveLinked U (server c)).server.world 6) Method.urt.text
    [(SharedTimeline.liveLinked U (server c)).server.server, requestV (.other ⟨"", 0, 0, 0⟩) (some { viewerId := 5, pushToHomePostId := id }) (Method.urt.given [])] []) with
  | .ok (.ok (.struct "Response" ((_, .struct _ ((_, .con "bytes" (.ext (.timeline v))) :: _)) :: _)), _) _ => entries v
  | _ => none

/-- **The pushed post 6 is found.** It has one entry, the first after the cursor. The prompt, the posts and the ad follow in the order of the feed, and the sort index goes down by one. -/
theorem timeline_found : timeline {} 6 = some [("cursor-top-1001", 1001, []), ("push-to-home-6", 1000, [6]), ("relevanceprompt-feed-survey-prompt", 999, []), ("tweet-1", 998, [1]), ("promoted-tweet-100-ab", 997, []),
    ("tweet-2", 996, [2]), ("tweet-3", 995, [3]), ("tweet-4", 994, [4]), ("tweet-5", 993, [5]), ("tweet-7", 992, [7]), ("cursor-bottom-991", 991, [])] := by decide +kernel

/-- **It is not found.** Then no entry shows it. -/
theorem timeline_lost : timeline { look := .missing } 6 = some [("cursor-top-1001", 1001, []), ("relevanceprompt-feed-survey-prompt", 1000, []), ("tweet-1", 999, [1]), ("promoted-tweet-100-ab", 998, []),
    ("tweet-2", 997, [2]), ("tweet-3", 996, [3]), ("tweet-4", 995, [4]), ("tweet-5", 994, [5]), ("tweet-7", 993, [7]), ("cursor-bottom-992", 992, [])] := by decide +kernel

end OuterComposition.Example
