import OuterFilterProof.Example

/-!
Requests to the server of `Example.lean`.

First the stages of For You after the sources. `for_you_filters` says that a finished request is this. Then whole requests to `get_for_you_feed`: its text, both pipelines, the source between
them and the three filters. `Timelines.lean` has the other method.
-/
namespace OuterFilter.Example
open ServerProof (Query FeedItem)
open WiringProof PathProof
open ForYou
open SharedTimeline.Example (Z)

/-! ## The stages -/

/-- Four posts from Phoenix. Account 10 wrote post 1. Then the two ads and the prompt. -/
def items : List (FeedItem Z) := [⟨0, .post { tweetId := 1, authorId := 10 }⟩, ⟨0, .post { tweetId := 5, authorId := 11 }⟩, ⟨0, .post { tweetId := 6, authorId := 12 }⟩, ⟨0, .post { tweetId := 7, authorId := 13 }⟩,
  ⟨0, .other (.candidate { tweetId := 100, authorId := 900 })⟩, ⟨0, .other (.candidate { tweetId := 101, authorId := 10 })⟩, ⟨7, .other (.other ())⟩]

def asked (served : List Nat) (pushed : Option Nat := none) (bottom : Bool := false) (context : String := "") : Query Z :=
  { Small.queryOf (.other ()) served pushed with isBottomRequest := bottom, requestContext := context }

def shown (i : FeedItem Z) : Int × String × Int := (i.position, match i.item with | .post p => ("post", p.tweetId) | .other (.candidate c) => ("ad", c.tweetId) | .other _ => ("other", 0) | _ => ("?", 0))

/-- The selected items, and what the filters took out: `early`, the selector of the example, `late`. -/
def stages (adj : Bool) (q : Query Z) : List (Int × String × Int) × List (Int × String × Int) :=
  let e := early (reads adj) q items
  let l := late (reads adj) q ((outer adj).select forYou.selector q e.1).1
  ((l.1.take 48).map shown, (e.2 ++ l.2).map shown)

/-- **By default an ad stays next to a post that was served before.** Post 1 was, and ad 100 follows it. The ad of account 10 is gone, as 10 wrote post 1. -/
theorem as_published : stages false (asked [1]) = ([(0, "post", 1), (1, "ad", 100), (2, "post", 5), (3, "post", 6), (4, "post", 7), (5, "other", 0)], [(0, "ad", 101)]) := by decide +kernel

/-- **With the switch on, post 6 moves between them.** It goes from place 3 to place 1. Post 5 cannot be the one, as it is next to the ad. It goes down one place, and each item has its new position. -/
theorem switched_on : stages true (asked [1]) = ([(0, "post", 1), (1, "post", 6), (2, "ad", 100), (3, "post", 5), (4, "post", 7), (5, "other", 0)], [(0, "ad", 101)]) := by decide +kernel

/-- **If no post can move, the ad goes** and the posts close up. Here all four were served before. No post is lost. -/
theorem all_served : stages true (asked [1, 5, 6, 7]) = ([(0, "post", 1), (1, "post", 5), (2, "post", 6), (3, "post", 7), (4, "other", 0)], [(0, "ad", 101), (1, "ad", 100)]) := by decide +kernel

/-- **When the switch is on and nothing happens**: the request is for older posts, it came at launch, or no post was served before. -/
theorem left_alone : stages true (asked [1] (bottom := true)) = stages false (asked [1]) ∧ stages true (asked [1] (context := "launch")) = stages false (asked [1]) ∧
    stages true (asked []) = stages false (asked [1]) ∧ stages true (asked [3]) = stages false (asked [1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The post from a notification is taken out before the selector.** Post 6 is the pushed one. With the third switch on, post 7 fills the place at the ad. -/
theorem pushed : stages true (asked [1] (some 6)) = ([(0, "post", 1), (1, "post", 7), (2, "ad", 100), (3, "post", 5), (4, "other", 0)], [(0, "ad", 101), (0, "post", 6)]) := by decide +kernel

/-- **An ad can go for a post that is not in the feed.** The filter runs before the selector. Here a selector leaves out post 1, and the ad of its author is gone too. -/
theorem gone_for_nothing :
    let e := early (reads false) (asked []) items
    let l := late (reads false) (asked []) (e.1.filter fun i => shown i != (0, "post", 1))
    (l.1.map shown, (e.2 ++ l.2).map shown) = ([(0, "post", 5), (0, "post", 6), (0, "post", 7), (0, "ad", 100), (7, "other", 0)], [(0, "ad", 101)]) := by decide +kernel

/-! ## Whole requests -/

-- Each of these takes the kernel gigabytes, so one at a time.
set_option Elab.async false

/-! `get_for_you_feed` gives these items with their positions, from its text. Each is one of the feeds above. -/

theorem feed_published : feed false { servedIds := [1] } = some (stages false (asked [1])).1 := by decide +kernel
theorem feed_switched : feed true { servedIds := [1] } = some (stages true (asked [1])).1 := by decide +kernel

/-- **At launch the filter runs here all the same.** `get_for_you_feed` does not copy the context into the query. `timeline_launch` is the other method. -/
theorem feed_launch : feed true { servedIds := [1], requestContext := "launch" } = some (stages true (asked [1])).1 := by decide +kernel

-- More of them. Lean's evaluator runs these when it compiles the file, and the kernel does not check them.
#guard feed true { servedIds := [1, 5, 6, 7] } = some (stages true (asked [1, 5, 6, 7])).1
#guard feed true { servedIds := [1], isBottomRequest := true } = some (stages false (asked [1])).1
#guard feed true { servedIds := [1], pushToHomePostId := 6 } = some (stages true (asked [1] (some 6))).1

end OuterFilter.Example
