import PushProof.ServerExample
import PushProof.Pushes

/-!
The same server with a selector that forges, and what of a lost post stays in the feed.
-/
namespace PushProof.Example
open BlenderProof (published)
open BlenderProof.Changed (with_)
open PushProof.Changed (pinAlways)
open ServerProof (Query FeedItem)
open WiringProof PathProof ForYou
open SharedTimeline.Example (Z)
open OuterFilter.Example (reads)
open OuterSource (Copy)
open OuterSource.Example (Look forms asked shown)

/-- `pin_push_to_home` makes an item for post 6 when there is none. -/
theorem forged : outcome (with_ "pin_push_to_home" pinAlways) .missing (some 6) = some (with6, some 6) := by decide +kernel

/-- **With a forging text the conclusion is false.** This server meets every premise of `push_from_source` and `no_push_given`, but that the text of its selector is `T` and not X's. The lookup finds nothing, and the
request finishes with a push item for post 6. So it is the text that decides. -/
theorem forged_push : let T := with_ "pin_push_to_home" pinAlways
    ((server T .missing).Sound ∧ (∀ h, OuterFilter.FromText (reads false) ((server T .missing).outer h).on ((server T .missing).outerRun h).leaves) ∧
      OuterSource.FromText OuterSource.Kind.text forms (server T .missing) ∧ Selects T kind (server T .missing)) ∧
    ∃ t r, (server T .missing).ForYouDid [] (asked (some 6)) t r ∧ r.query.pushToHomePostId = some 6 ∧ r.selected.map shown = with6 := ⟨met _ _, finished forged⟩

/-! ## What stays of a lost post -/

/-- Post 6 as an ordinary post and as a plain repost, an answer to it, a post that quotes its author, three other posts, an ad for it, and a carousel. -/
def around6 : List (FeedItem Z) := [⟨0, .post { tweetId := 6, authorId := 12 }⟩, ⟨0, .post { tweetId := 7, authorId := 13, retweetedTweetId := 6 }⟩,
  ⟨0, .post { tweetId := 8, authorId := 14, inReplyToTweetId := 6, ancestors := [6] }⟩, ⟨0, .post { tweetId := 9, authorId := 15, quotedUserId := 12 }⟩, ⟨0, .post { tweetId := 1, authorId := 10 }⟩,
  ⟨0, .post { tweetId := 2, authorId := 10 }⟩, ⟨0, .post { tweetId := 3, authorId := 10 }⟩, ⟨0, .other (.candidate { tweetId := 6, authorId := 900 })⟩, ⟨0, .other (.other ())⟩]

/-- Kind, position and ID of each item, and the ancestors and the quoted account of each post. -/
def remains : Option (List (Int × String × Int) × List (Nat × List Nat × Nat)) :=
  match BlenderProof.runSelector published outside 1000 (asked (some 6)) (OuterFilter.early (reads false) (asked (some 6)) around6).1 with
  | .ok r => some (r.items.map shown, r.items.filterMap fun i => match i.item with | .post p => some (p.tweetId, p.ancestors, p.quotedUserId) | _ => none)
  | .error _ => none

/-- **The filter and X's selector leave the answer, the quoting post, the ad and the carousel in the feed.** The carousel is `?`. Post 8 has post 6 as its ancestor, and post 9 quotes its author: a post in this model
has no ID of what it quotes. No ordinary copy and no push item is there. So "not in the feed as a post or a push item" is not "not in the feed". -/
theorem still_there : remains = some ([(0, "post", 8), (1, "ad", 6), (2, "post", 9), (3, "post", 1), (4, "post", 2), (6, "?", 0), (5, "post", 3)],
    [(8, [6], 0), (9, [], 12), (1, [], 0), (2, [], 0), (3, [], 0)]) := by decide +kernel

end PushProof.Example
