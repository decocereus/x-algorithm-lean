import SharedTimelineProof.Faces
import SharedTimelineProof.Cell
import ReplyProof.Changed

/-!
The five texts one after the other, without the pipelines: `source`, the hydrator, its `update` as `pairOf` has it,
`candidates_to_scored_posts` and `make_urt_timeline`. Then the same with one text that upstream does not have. Each edit cuts or
bends the way of the user ids at another place, and the timeline shows it.
-/
namespace SharedTimeline.Edited
open Bridge (Rs)
open OutputProof (run facesIn Faced World Outside)
open ForYou

-- A module without its facepile.
edited_output bareModule of OutputProof.Src.marshalConversation, "make_tweet_helper(id, facepile.clone(), None)" => "make_tweet_helper(id, None, None)"

-- The facepile under the ID of the post itself.
edited_output ownId of OutputProof.Src.facepile, ".map(|&id| id as i64)" => ".map(|&_id| post.tweet_id as i64)"

-- A facepile of another kind.
edited_output otherKind of OutputProof.Src.facepile, "TweetFacepileDisplayType::MUTUAL_REPLIED" => "TweetFacepileDisplayType::MUTUAL_FOLLOW"

-- `candidates_to_scored_posts` that takes another list of users.
edited_output otherUsers of OutputProof.Src.candidatesToScoredPosts, "candidate.following_replied_user_ids.clone()" => "candidate.ancestor_users.clone()"

-- `make_urt_timeline` that does not look at the ids.
edited_output rootsPlain of OutputProof.Src.makeUrtTimeline, "&& post.following_replied_user_ids.is_empty()" => "&& true"

abbrev X := Nat

structure Chain where
  replies : ReplyProof.Example.Case := {}
  posts : Rs := OutputProof.Src.candidatesToScoredPosts
  timeline : Rs := OutputProof.Src.makeUrtTimeline
  module_ : Rs := OutputProof.Src.marshalConversation
  facepile : Rs := OutputProof.Src.facepile

namespace Chain
variable (c : Chain)

def world : World X :=
  let O : Outside X := OutputProof.Example.plain
  let file := O.file [("ENTRY_NAMESPACE_TWEET", OutputProof.Src.tweetNamespace), ("ENTRY_NAMESPACE_CONVERSATION", OutputProof.Src.conversationNamespace),
    ("NUM_INTERMEDIATE_ANCESTORS", OutputProof.Src.intermediateAncestors)] (("following_replied_facepile", c.facepile, O.file [] []) :: O.helpers)
  O.file [("HEADS_CARD_ROUTE", OutputProof.Src.cardRoute)] (("convo_marshaller::marshal_conversation_module", c.module_, file) :: O.timelineFns)

/-- The root candidates of `source`, with what the hydrator gave for them. -/
def candidates : List Entry.Candidate := match c.replies.fetched with
  | .gave (.ok (.list ps)) cell => match ReplyProof.run (ReplyProof.Example.mapped c.replies.map c.replies.min c.replies.max) c.replies.hydrate
      [.unit, c.replies.query.val, .list ps] cell with
    | .gave (.list rs) _ => ((ps.zip rs).map fun x => { candidateOf (fun _ => 3) x.1 with
        followingRepliedUserIds := match x.2 with | .ok d => (candidateOf (fun _ => 3) d).followingRepliedUserIds | _ => [] }).filter (·.ancestors.isEmpty)
    | _ => []
  | _ => []

/-- The entries of the posts: the ID, and each post with its accounts. -/
def entries : Option (List (String × List Faced)) := match run (OutputProof.Example.needs.full (X := X)) c.posts [.unit, .list (c.candidates.map OutputProof.candV)] with
  | .ok (.list ps) =>
    let items := .list (ps.map fun p => .struct "FeedItem" [("position", .int 0), ("item", .some (.con "Item::Post" p))])
    match run c.world c.timeline (items :: (({} : OutputProof.Asked).args []).tail) with
    | .ok (.struct _ [_, (_, .struct _ [_, (_, .list is), _, _])]) => match is.getLast? with
      | .some (.con _ (.struct _ [(_, .list es)])) => some ((es.tail.dropLast).filterMap fun
        | .struct _ [(_, .str id), _, (_, content), _] => some (id, facesIn content)
        | _ => none)
      | _ => none
    | _ => none
  | _ => none

end Chain

def plain (id : Int) : String × List Faced := (s!"tweet-{id}", [⟨id, none⟩])
def with_ (id : Int) (users : List Int) : String × List Faced := (s!"home-conversation-{id}", [⟨id, some users⟩])

/-- **The published texts**, and what each of them adds. -/
theorem each_text_counts :
    ({} : Chain).entries = some [with_ 1 [20, 30], plain 5, with_ 6 [20], plain 7] ∧
    ({ replies := { source := ReplyProof.Edited.noWrite } } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ replies := { hydrate := ReplyProof.Edited.withSelf } } : Chain).entries = some [with_ 1 [10, 20, 30], plain 5, with_ 6 [20], plain 7] ∧
    ({ replies := { map := ReplyProof.Edited.withBlocked } } : Chain).entries = some [with_ 1 [20, 30, 40], plain 5, with_ 6 [20], plain 7] ∧
    ({ posts := otherUsers } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ timeline := rootsPlain } : Chain).entries = some [plain 1, plain 5, plain 6, plain 7] ∧
    ({ module_ := bareModule } : Chain).entries = some [("home-conversation-1", [⟨1, none⟩]), plain 5, ("home-conversation-6", [⟨6, none⟩]), plain 7] ∧
    ({ facepile := otherKind } : Chain).entries = some [("home-conversation-1", [⟨1, none⟩]), plain 5, ("home-conversation-6", [⟨6, none⟩]), plain 7] ∧
    ({ facepile := ownId } : Chain).entries = some [with_ 1 [1, 1], plain 5, with_ 6 [6], plain 7] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SharedTimeline.Edited
