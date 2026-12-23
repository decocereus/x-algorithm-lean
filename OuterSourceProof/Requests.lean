import OuterSourceProof.Example

/-!
Requests to the server of `Example.lean`.

First the join of the seven sources and the two filters after it, which the kernel runs. Then whole requests through X's method, both pipelines, all eight sources and the three filters.
Those are `#guard`s: Lean's evaluator runs them when this file is compiled, and the kernel does not check them.
-/
namespace OuterSource.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof
open StageProof (sourceCall)
open ForYou
open SharedTimeline.Example (Z)
open OuterFilter.Example (reads)

/-- Position, kind and ID. A frame has its route. -/
def shown (i : FeedItem Z) : Int × String × Int := (i.position, match i.item with
  | .post p => ("post", p.tweetId) | .frame f => ("frame " ++ f.route, f.height) | .other (.candidate c) => ("ad", c.tweetId) | .other (.timeline (.con tag (.int n))) => (tag, n) | _ => ("?", 0))

def asked (pushed : Option Nat) : Query Z := OuterFilter.Small.queryOf (.other ()) [] pushed

/-- How the join of the seven sources ends, in the order of the constructor. `none` is an `Err`. -/
inductive Ends | gave (r : List (Option (List (Int × String × Int)))) | panicked | never | stuck
  deriving DecidableEq, Repr

def ends (look : Look) (pushed : Option Nat) (T : Kind → Bridge.Rs := Kind.text) : Ends :=
  match ((server look T).outerRun []).fetches.join (forYou.sources.tail.map (sourceCall (asked pushed))) [] with
  | .ok rs _ => .gave (rs.map (·.map (·.map shown))) | .panic _ => .panicked | .never _ => .never | .stuck => .stuck

/-- **Every source gives something, and none a post.** Two ads, one module, one prompt, the pushed post, one frame. The second frame source has one frame and cannot fetch it, so it fails. The
survey is at 12. -/
theorem all_seven : ends .found (some 6) = .gave [some [(0, "ad", 100), (0, "ad", 101)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], some [(0, "Item::PushToHome", 6)],
    some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] := by decide +kernel

/-- **When the pushed post is gone, nothing comes in its place.** If the lookup fails, the source fails. The others give what they gave. -/
theorem lost : ends .missing (some 6) = .gave [some [(0, "ad", 100), (0, "ad", 101)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], some [],
      some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] ∧
    ends .absent (some 6) = ends .missing (some 6) ∧
    ends .failed (some 6) = .gave [some [(0, "ad", 100), (0, "ad", 101)], some [(0, "Item::WhoToFollow", 0)], some [(0, "Item::Prompt", 0)], none,
      some [(0, "frame scores", 80)], none, some [(12, "Item::FeedSurvey", 0)]] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **One source that panics or hangs takes the join with it.** Without a pushed post the service is not asked. -/
theorem taken_down : ends .panics (some 6) = .panicked ∧ ends .never (some 6) = .never ∧ ends .panics none = ends .missing (some 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## With the filters -/

/-- Four posts, as `ScoredPostsSource` might give them. Post 7 is a plain repost of post 6. -/
def posts : List (FeedItem Z) := [⟨0, .post { tweetId := 1, authorId := 10 }⟩, ⟨0, .post { tweetId := 5, authorId := 11 }⟩, ⟨0, .post { tweetId := 6, authorId := 12 }⟩,
  ⟨0, .post { tweetId := 7, authorId := 13, retweetedTweetId := 6 }⟩]

/-- What the first two filters keep and take out, when the first source gives `posts` and the others run. -/
def filtered (look : Look) (pushed : Option Nat) (T : Kind → Bridge.Rs := Kind.text) : Option (List (Int × String × Int) × List (Int × String × Int)) :=
  match ((server look T).outerRun []).fetches.join (forYou.sources.tail.map (sourceCall (asked pushed))) [] with
  | .ok rs _ => let e := OuterFilter.early (reads false) (asked pushed) (posts ++ rs.flatMap (·.getD [])); some (e.1.map shown, e.2.map shown)
  | _ => none

/-- **The pushed post is there once**, as a push item. Its ordinary copy and its repost are taken out. -/
theorem one_copy : filtered .found (some 6) = some ([(0, "post", 1), (0, "post", 5), (0, "ad", 100), (0, "ad", 101), (0, "Item::WhoToFollow", 0), (0, "Item::Prompt", 0), (0, "Item::PushToHome", 6),
    (0, "frame scores", 80), (12, "Item::FeedSurvey", 0)], [(0, "post", 6), (0, "post", 7)]) := by decide +kernel

/-- **The pushed post is there not at all.** Its lookup found nothing or failed, and the filter took out the ordinary copy and the repost all the same. -/
theorem no_copy : filtered .missing (some 6) = some ([(0, "post", 1), (0, "post", 5), (0, "ad", 100), (0, "ad", 101), (0, "Item::WhoToFollow", 0), (0, "Item::Prompt", 0),
      (0, "frame scores", 80), (12, "Item::FeedSurvey", 0)], [(0, "post", 6), (0, "post", 7)]) ∧
    filtered .absent (some 6) = filtered .missing (some 6) ∧ filtered .failed (some 6) = filtered .missing (some 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Without a pushed ID both copies stay. -/
theorem not_pushed : (filtered .missing none).map (·.2) = some [] := by decide +kernel

/-! ## Whole requests -/

/-- The items in the answer of `get_for_you_feed`, from its text. Account 5 asks. -/
def feed (look : Look) (p : Entry.ProtoQuery) (T : Kind → Bridge.Rs := Kind.text) : Option (List (Int × String × Int)) :=
  match ServerProof.run ((server look T).server.world 6) ServerProof.Src.forYouHandler [(server look T).server.server, ServerProof.requestV (.other ()) (some { p with viewerId := 5 }) none] [] with
  | .ok (.ok (.struct "Response" ((_, .struct "ForYouFeedResponse" ((_, v) :: _)) :: _)), _) _ => (ServerProof.asItems v).map (·.map shown)
  | _ => none

/-- What a pushed post leaves of the feed when its lookup fails, with positions as the example's selector writes them. -/
def without6 : List (Int × String × Int) := [(0, "post", 1), (1, "ad", 100), (2, "ad", 101), (3, "post", 5), (4, "post", 7), (5, "Item::WhoToFollow", 0), (6, "Item::Prompt", 0),
  (7, "frame scores", 80), (8, "Item::FeedSurvey", 0)]

-- Without a pushed ID, post 6 is an ordinary post of the feed. With one it is a push item.
#guard feed .found {} = some [(0, "post", 1), (1, "ad", 100), (2, "ad", 101), (3, "post", 5), (4, "post", 6), (5, "post", 7), (6, "Item::WhoToFollow", 0), (7, "Item::Prompt", 0),
  (8, "frame scores", 80), (9, "Item::FeedSurvey", 0)]
#guard feed .found { pushToHomePostId := 6 } = some [(0, "post", 1), (1, "ad", 100), (2, "ad", 101), (3, "post", 5), (4, "post", 7), (5, "Item::WhoToFollow", 0), (6, "Item::Prompt", 0),
  (7, "Item::PushToHome", 6), (8, "frame scores", 80), (9, "Item::FeedSurvey", 0)]
-- If its lookup finds nothing or fails, the feed has no post 6 in any form.
#guard feed .missing { pushToHomePostId := 6 } = some without6
#guard feed .absent { pushToHomePostId := 6 } = some without6
#guard feed .failed { pushToHomePostId := 6 } = some without6
-- A panic of that service, or no answer, and the method has no answer either.
#guard feed .panics { pushToHomePostId := 6 } = none
#guard feed .never { pushToHomePostId := 6 } = none
#guard feed .panics {} = feed .found {}

end OuterSource.Example
